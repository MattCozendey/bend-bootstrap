# gc_all.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_inv.bend as In0
import ../../../../../Compiler/Runtime/proofs/gc_all.bend as Me0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_inv.bend as In
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_soon.bend as So
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ./plain_gc_scan.bend as Sc0
import ../../../../../Compiler/Runtime/proofs/gc_done.bend as Dn
import ../../../../../Compiler/Runtime/proofs/gc_look.bend as Lk
import ./plain_gc_done.bend as Dn0
import ../../../../../Compiler/Runtime/proofs/gc_scan.bend as Sc

def start(+own9: Gv9.Low, z: In.Zone, +m: List<&2, Nt.Wd>, +fine: In0.Zone.fine(own9, z), +ready: Me0.Ready(z, m)) -> In.Inv(z, In.Phase{m, m, Me0.Zone.base(z), Nil{}, In.Zone.at(z), 0n, Me0.Zone.roots(z), So.Flags.no(Sp.Tree.count(Me0.Zone.roots(z))), Me0.Zone.roots(z)}):
  match z fine ready:
    case In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} _ Tuple{Tuple{f, ek}, Tuple{e, Tuple{h, r}}}:
      (Mk.cells.start(new, m, Nil{}), ((Hp.keeps.refl(m, Nil{}, old), (f, (%Equal.sym(List<&2, Nt.Wd>, km, m, ek) : Hp.Keeps(_, Nil{}, old, m, Nil{}, old); Hp.keeps.refl(m, Nil{}, old) : Hp.Keeps(km, Nil{}, old, m, Nil{}, old)))), (Unit{}, (So.soon.same(xs, lo, hi, m, m, m, at, {==}), (K.le.refl(base), (K.le.trans(Nat.add(Mk.Left(new, m), base), Nat.add(Mk.Size(new), base), ens, L.le.right(Mk.Left(new, m), Mk.Size(new), base, Mk.left.size(new, m)), r),
        ({==}, (e, (e, (L.le.eq(Nat.add(Sp.Tree.count(xs), at), base, e), (h, (h, (h, (In.parts.refl(xs), (In.parts.refl(xs), (%Equal.sym(List<&2, Nt.Wd>, km, m, ek) : In.First(_, new, old, m, xs, at); (Hp.keeps.refl(m, new, old), {==})))))))))))))))))

def All(+own9: Gv9.Low, +v: Lk.Env, +z: In.Zone, +k: Nat, +m: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, top2 => Hp.Ex(List<&2, Sp.Spot>, ns2 => Hp.Ex(Sp.Tree, zs2 =>
    Sp.And({Sc0.Scan(own9, v, z, k, In.Zone.at(z), m, Me0.Zone.base(z)) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top2)} : Nt.Res},
      Sp.And(Dn.Heap.new(z, m2, top2, ns2, zs2), Sp.Le(top2, Nat.add(Sp.Tree.words(Me0.Zone.roots(z)), Me0.Zone.base(z)))))))))

def all.of(+own9: Gv9.Low, +v: Lk.Env, +z: In.Zone, +k: Nat, +m: List<&2, Nt.Wd>, +fine: In0.Zone.fine(own9, z), s: Sc0.Scanned(own9, v, z, Nat.add(Sp.Tree.words(Me0.Zone.roots(z)), Me0.Zone.base(z)), k, In.Zone.at(z), m, Me0.Zone.base(z))) -> All(own9, v, z, k, m):
  (+h2, (+m2, (+top2, (+ns2, (+j2, (+zs2, (e, (inv, le)))))))) = s
  (m2, (top2, (ns2, (zs2, (e, (Dn0.scan.end(own9, z, h2, m2, top2, ns2, j2, zs2, fine, inv), le))))))

def scan.all(+own9: Gv9.Low, +k: Nat, +v: Lk.Env, +z: In.Zone, +m: List<&2, Nt.Wd>, +fv: Lk.Env.fine(v), +fine: In0.Zone.fine(own9, z), +ready: Me0.Ready(z, m), +fuel: Sc.Fuel(z, k, In.Zone.at(z), Lk.Env.end(v)), +zf9: Gv9.Far(own9, z)) -> All(own9, v, z, k, m):
  +xs = Me0.Zone.roots(z)
  +base = Me0.Zone.base(z)
  all.of(own9, v, z, k, m, fine, Sc0.scan.run(own9, k, v, z, Nat.add(Sp.Tree.words(xs), base), m, m, base, Nil{}, In.Zone.at(z), 0n, xs, So.Flags.no(Sp.Tree.count(xs)), xs, fv, fine, start(own9, z, m, fine, ready), L.le.right(So.Due(xs, So.Flags.no(Sp.Tree.count(xs))), Sp.Tree.words(xs), base, So.due.no(xs)), fuel, zf9))

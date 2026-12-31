# The state of a lane in the law of a block, and that of its lemmas
# =================================================================
#
# Lane.tight of lanes_block.bend and Side of lane_here.bend say the same of a lane whose memory is not counted (Fix.lanes and Where.fine have the rest). FACT side: from the first to the second; FACT tight: back.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_own.bend as Lo
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_apart.bend as Ap
import ./lanes_block.bend as Bl
import ./lane_far.bend as Fa
import ./lane_here.bend as He
import ./lane_roots.bend as Rs

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# The words of a call
# -------------------

def all.of(xs: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), ws: Words(), h: Bl.Sees.each(xs, m, new, old, ks, ws)) -> Lo.Holds.all(xs, m, new, old, ks, ws):
  match xs ws h:
    case Gc.Tree.nil{} Nil{} _:
      Unit{}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (a, all.of(rest, m, new, old, ks, more, b))
    case Gc.Tree.nil{} Con{_, _} e:
      match e:
    case Gc.Tree.con{_, _} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} _ e:
      match e:
    case Gc.Tree.cell{_, _, _} _ e:
      match e:

def all.to(xs: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), ws: Words(), h: Lo.Holds.all(xs, m, new, old, ks, ws)) -> Bl.Sees.each(xs, m, new, old, ks, ws):
  match xs ws h:
    case Gc.Tree.nil{} Nil{} _:
      Unit{}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (a, all.to(rest, m, new, old, ks, more, b))
    case Gc.Tree.nil{} Con{_, _} e:
      match e:
    case Gc.Tree.con{_, _} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} _ e:
      match e:
    case Gc.Tree.cell{_, _, _} _ e:
      match e:

def all.count(xs: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), ws: Words(), h: Lo.Holds.all(xs, m, new, old, ks, ws)) -> {List.length(&2, Nt.Wd, ws) == Gc.Tree.count(xs) : Nat}:
  match xs ws h:
    case Gc.Tree.nil{} Nil{} _:
      {==}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nt.Wd, more), Gc.Tree.count(rest), all.count(rest, m, new, old, ks, more, b))
    case Gc.Tree.nil{} Con{_, _} e:
      match e:
    case Gc.Tree.con{_, _} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} _ e:
      match e:
    case Gc.Tree.cell{_, _, _} _ e:
      match e:

# The memory
# ----------

def far.eng(far: Maybe<&2, Nat>, +g: Hp.Eng) -> {Bl.Far.eng(far, g) == Fa.Eng(far, g) : Hp.Eng}:
  match far:
    case None{}:
      {==}
    case Some{_}:
      {==}

def far.in(far: Maybe<&2, Nat>, +g: Hp.Eng, +ks: Spots(), f: Bl.Far.fine(far, g, ks), s: Bl.Far.small(far)) -> Gc.And(Fa.Ok(far, g), Ap.Within(ks, 32n, Nat.mul(He.Pages(far, g), Nt.Page.words()))):
  match far f s:
    case None{} w _:
      (Unit{}, w)
    case Some{+n} Tuple{e, Tuple{l, w}} s0:
      ((e, (l, s0)), w)

def far.out(far: Maybe<&2, Nat>, +g: Hp.Eng, +ks: Spots(), h: Gc.And(Fa.Ok(far, g), Ap.Within(ks, 32n, Nat.mul(He.Pages(far, g), Nt.Page.words())))) -> Bl.Far.fine(far, g, ks):
  match far h:
    case None{} Tuple{_, w}:
      w
    case Some{+n} Tuple{Tuple{e, Tuple{l, _}}, w}:
      (e, (l, w))

# The watched frames
# ------------------

def seen.in(+ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +new: Spots(), +old: Spots(), +zs: Gc.Tree, +ys: Gc.Tree, st: Bl.Stands(zs, ys, m), +few: Gc.Le(Gc.Tree.count(zs), 958n), mk: Lq.Marks(m, w, Gc.Tree.count(ys), x), sv: Sh.Sees.list(ys, m, new, old, ks, 1n+w)) -> Ah.Stand(z => He.Seen(ks, w, x, m, new, old, z), m, zs):
  match st:
    case Inl{+e}:
      Inl{(few, ((%Equal.sym(Gc.Tree, zs, ys, e) : Lq.Marks(m, w, Gc.Tree.count(_), x); mk), (%Equal.sym(Gc.Tree, zs, ys, e) : Sh.Sees.list(_, m, new, old, ks, 1n+w); sv)))}
    case Inr{Tuple{+ds, Tuple{+dir, +rep}}}:
      Inr{(ds, (dir, (ys, (rep, ((%Rs.rep.count(ds, zs, ys, rep) : Gc.Le(_, 958n); few), (mk, sv))))))}

def Out(+ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +new: Spots(), +old: Spots(), +zs: Gc.Tree) -> Data:
  Hp.Ex(Gc.Tree, ys => Gc.And(Bl.Stands(zs, ys, m), Gc.And(Lq.Marks(m, w, Gc.Tree.count(ys), x), Sh.Sees.list(ys, m, new, old, ks, 1n+w))))

def seen.out(+ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +new: Spots(), +old: Spots(), +zs: Gc.Tree, h: Ah.Stand(z => He.Seen(ks, w, x, m, new, old, z), m, zs)) -> Out(ks, w, x, m, new, old, zs):
  match h:
    case Inl{Tuple{_, s}}:
      (zs, (Inl{{==}}, s))
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+ys, Tuple{rep, Tuple{_, s}}}}}}:
      (ys, (Inr{(ds, (dir, rep))}, s))

# The lane
# --------

# FACT
def side(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>,
  t: Bl.Lane.tight(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs), +s: Bl.Far.small(far), +few: Gc.Le(Gc.Tree.count(zs), 958n)) -> He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs):
  (place, ((+ys, (stand, (fit, (end, (eng, (least, (_, (mk, (sv, _))))))))), (ff, (em, (fl, room))))) = t
  (place, (seen.in(ks, w, x, m, new, old, zs, ys, stand, few, mk, sv), (fit, ((end, (eng, least)), (far.in(far, g, ks, ff, s), (em, (fl, room)))))))

def tight.of(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>,
  +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), out: Out(ks, w, x, m, new, old, zs)) -> Bl.Lane.tight(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs):
  (place, (_, (fit, ((end, (eng, least)), (fo, (em, (fl, room))))))) = side
  (+ys, (stand, (mk, sv))) = out
  (place, ((ys, (stand, (fit, (end, (eng, (least, ((Unit{}, Unit{}), (mk, (sv, Unit{}))))))))), (far.out(far, g, ks, fo), (em, (fl, room)))))

def side.seen(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> Ah.Stand(z => He.Seen(ks, w, x, m, new, old, z), m, zs):
  (_, (seen, _)) = side
  seen

# FACT
def tight(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>,
  +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> Bl.Lane.tight(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Bl.Where{q, us, ks, w, x, far}, Ss.Here{m, r, g, new, old}, zs):
  tight.of(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, side, seen.out(ks, w, x, m, new, old, zs, side.seen(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, side)))

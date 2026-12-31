# collector: the heap after a scan
# ================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_sim.bend as Sm
import ./gc_words.bend as W
import ./gc_marks.bend as Mk
import ./gc_inv.bend as In
import ./gc_went.bend as Gw
import ./gc_lows.bend as Lws

# Cells of two lists
# ------------------

def has.left(ks: List<&2, Sp.Spot>, +ps: List<&2, Sp.Spot>, +a: Nat, +k: Nat, h: Sp.Spots.has(ks, a, k)) -> Sp.Spots.has(Kp.app(ks, ps), a, k):
  match ks h:
    case Nil{} g:
      match g:
    case Con{Sp.Spot{_, _}, _} Inl{e}:
      Inl{e}
    case Con{Sp.Spot{_, _}, +rest} Inr{t}:
      Inr{has.left(rest, ps, a, k, t)}

# Places
# ------

# the k words at b are among the j words from at on, which have all become others
def part.at(+j: Nat, +lo: Nat, +hi: Nat, +at: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +b: Nat, +k: Nat, +mv: Sm.Moves(j, lo, hi, m, h, at, m, at), +e: {Nat.add(j, at) == top : Nat}, +le: Sp.Le(at, b), +hb: Sp.Le(Nat.add(k, b), top)) ->
  Sm.Moves(k, lo, hi, m, h, b, m, b):
  +c = Nat.sub(b, at)
  +s = Equal.trans(Nat, Nat.add(c, at), Nat.add(at, c), b, K.add.comm(c, at), K.le.sub(at, b, le))
  %s : Sm.Moves(k, lo, hi, m, h, _, m, _)
  W.moves.part(j, c, k, lo, hi, m, h, at, m, at, L.le.less(at, Nat.add(c, k), j,
    L.lin([at, c, k, j, b, top], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{0n}, L.V{3n}}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{4n}}, L.F{L.P{L.V{2n}, L.V{4n}}, L.V{5n}}, L.F{L.V{5n}, L.P{L.V{3n}, L.V{0n}}}],
      (L.le.eq(Nat.add(c, at), b, s), (hb, (L.eq.le(top, Nat.add(j, at), e), Unit{}))), {==})), mv)

def place.of(+a: Nat, +k: Nat, +lo: Nat, +hi: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +at: Nat, +base: Nat, +top: Nat, +j: Nat, +ns: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +some: Sp.Le(1n, k), +ens: Nat, +fo: Sm.Spots.far(old, lo, hi, at, ens), +ab: Sp.Le(at, base), +fit: Sp.Spots.fit(ns, base, top),
  +mv: Sm.Moves(j, lo, hi, m, h, at, m, at), +e: {Nat.add(j, at) == top : Nat}, +c: Mk.Cell.at(a, k, m, h, ns)) -> Sm.Place(a, k, lo, hi, m, h, m, Kp.app(ns, old)):
  match c:
    case Inl{s}:
      Inl{Kp.words.first(k, h, m, a, some, s)}
    case Inr{(+b, (mark, (has, ws)))}:
      Inr{(b, (mark, (has.left(ns, old, b, k, has), (Equal.trans(Bool, Sp.Spots.below(Kp.app(ns, old), b), Sp.Spots.below(old, b), False{}, Wr.below.app(ns, old, base, top, b, fit), Sm.far.below(old, lo, hi, at, ens, fo, b, K.le.trans(at, base, b, ab, Wr.has.start(ns, base, top, b, k, fit, has)))), W.moves.words(k, lo, hi, m, h, b, m, b, h, a, m, b, Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(k, h, b), Hp.Mem.words(k, h, a), ws), {==},
        part.at(j, lo, hi, at, h, m, top, b, k, mv, e, K.le.trans(at, base, b, ab, Wr.has.start(ns, base, top, b, k, fit, has)), Wr.has.end(ns, base, top, b, k, fit, has)))))))}

def places.of(ps: List<&2, Sp.Spot>, +lo0: Nat, +hi0: Nat, +lo: Nat, +hi: Nat, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +at: Nat, +base: Nat, +top: Nat, +j: Nat, +ns: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, fits: Sp.Spots.fit(ps, lo0, hi0), +ens: Nat, +fo: Sm.Spots.far(old, lo, hi, at, ens), +ab: Sp.Le(at, base),
  +fit: Sp.Spots.fit(ns, base, top), +mv: Sm.Moves(j, lo, hi, m, h, at, m, at), +e: {Nat.add(j, at) == top : Nat}, cells: Mk.Cells(ps, m, h, ns)) -> Sm.Places(ps, lo, hi, m, h, m, Kp.app(ns, old)):
  match ps fits cells:
    case Nil{} _ _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{some, Tuple{_, f}} Tuple{c, cs}:
      (place.of(a, k, lo, hi, h, m, at, base, top, j, ns, old, some, ens, fo, ab, fit, mv, e, c), places.of(rest, lo0, a, lo, hi, h, m, at, base, top, j, ns, old, f, ens, fo, ab, fit, mv, e, cs))

# The heap
# --------

# the cells of m; the roots at at; and all words from at to top, which hold the trees zs. The words of the cells that stay, and of the bottom frame, are those of km, and each pointer that the roots reach went where the marks say
def Heap.new(z: In.Zone, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +zs: Sp.Tree) -> Data:
  match z:
    case In.Zone{_, _, +at, +base, +ens, _, +old, +xs, +fl, +km}:
      +cs = Kp.app(ns, old)
      Sp.And(Lws.Low.is(m, fl), Sp.And(Sp.Holds.list(xs, m, Nil{}, cs, at), Sp.And(Sp.Holds.list(zs, m, Nil{}, cs, at), Sp.And(Sp.Spots.fit(ns, base, top),
        Sp.And({Nat.add(Sp.Tree.count(zs), at) == top : Nat}, Sp.And(Sp.Le(top, ens), Sp.And(In.Parts(zs, xs), Sp.And(Hp.Keeps(km, Nil{}, old, m, Nil{}, old), Gw.Went(xs, km, at, m, at)))))))))

def keeps.wide(+ns: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, keeps: Hp.Keeps(h, Nil{}, old, m, Nil{}, old)) -> Hp.Keeps(h, Nil{}, old, m, Nil{}, Kp.app(ns, old)):
  (_, (o, (_, (_, b)))) = keeps
  (Unit{}, (o, (Kp.more.refl(Nil{}), ((ns, {==}), b))))

# the roots at at in km: h is km with some cells more
def went.first(+xs: Sp.Tree, +lo: Nat, +hi: Nat, +at: Nat, +km: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +cs: List<&2, Sp.Spot>, +sim: Sm.Sim(lo, hi, at, m, h, m, new, old, cs), +kk: Hp.Keeps(km, new, old, h, new, old),
  +wk: {Hp.Mem.words(Sp.Tree.count(xs), h, at) == Hp.Mem.words(Sp.Tree.count(xs), km, at) : List<&2, Nt.Wd>}, +mv: Sm.Moves(Sp.Tree.count(xs), lo, hi, m, h, at, m, at), +hx: Sp.Holds.list(xs, h, new, old, at)) -> Gw.Went(xs, km, at, m, at):
  (+sn, (+so, (_, (_, +bot)))) = kk
  +back = {(Gw.same.back(new, km, h, sn), (Gw.same.back(old, km, h, so), (Kp.more.refl(new), (Kp.more.refl(old), Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(2n, h, Rt.Bottom.frame()), Hp.Mem.words(2n, km, Rt.Bottom.frame()), bot))))) : Hp.Keeps(h, new, old, km, new, old)}
  +hk = {Hp.keep.list(xs, h, new, old, km, new, old, back, at, Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(Sp.Tree.count(xs), h, at), Hp.Mem.words(Sp.Tree.count(xs), km, at), wk), hx) : Sp.Holds.list(xs, km, new, old, at)}
  Gw.trans(xs, km, at, h, at, m, at, Gw.stay(xs, km, h, new, old, at, at, (sn, bot), (so, bot), wk, hk), Gw.sim(xs, lo, hi, at, m, h, m, new, old, cs, sim, at, at, mv, hx))

def scan.end(z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +j: Nat, +zs: Sp.Tree, +fine: In.Zone.fine(z), +inv: In.Inv(z, In.Phase{h, m, top, ns, top, j, Sp.Tree.nil{}, Nil{}, zs})) -> Heap.new(z, m, top, ns, zs):
  match z fine inv:
    case In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} Tuple{Tuple{four, _}, Tuple{fn, Tuple{Tuple{_, fo}, ab}}} Tuple{cells, Tuple{Tuple{keeps, Tuple{fk, sk}}, Tuple{mv, Tuple{_, Tuple{fit, Tuple{left, Tuple{e, Tuple{_, Tuple{all, Tuple{r, Tuple{_, Tuple{hz, Tuple{hx, Tuple{_, Tuple{pz, Tuple{kk, wk}}}}}}}}}}}}}}}}:
      +cs = Kp.app(ns, old)
      +sim = {(four, (fn, (Sm.off.far(old, lo, hi, at, ens, fo), (places.of(new, lo, hi, lo, hi, h, m, at, base, top, j, ns, old, fn, ens, fo, ab, fit, mv, e, cells), keeps.wide(ns, old, h, m, keeps))))) : Sm.Sim(lo, hi, at, m, h, m, new, old, cs)}
      +bt = Wr.fit.le(ns, base, top, fit)
      +ej = L.le.eq(Nat.add(j, at), top, e)
      +tj = L.eq.le(top, Nat.add(j, at), e)
      +cx = Sp.Tree.count(xs)
      +cz = Sp.Tree.count(zs)
      +mx = {W.moves.take(j, cx, lo, hi, m, h, at, m, at,
          L.le.less(at, cx, j, L.lin([at, cx, j, base, top], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}, L.F{L.V{4n}, L.P{L.V{2n}, L.V{0n}}}], (r, (bt, (tj, Unit{}))), {==})), mv) : Sm.Moves(cx, lo, hi, m, h, at, m, at)}
      (fk, (Sm.sim.at(xs, lo, hi, at, m, h, m, new, old, cs, sim, Sp.At.list{at}, Sp.At.list{at}, mx, hx),
        (Sm.sim.at(zs, lo, hi, at, m, h, m, new, old, cs, sim, Sp.At.list{at}, Sp.At.list{at}, W.moves.take(j, cz, lo, hi, m, h, at, m, at,
            L.le.less(at, cz, j, L.lin([at, cz, j, top], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{3n}}, L.F{L.V{3n}, L.P{L.V{2n}, L.V{0n}}}], (L.le.eq(Nat.add(cz, at), top, all), (tj, Unit{})), {==})), mv), hz),
          (fit, (all, (K.le.trans(top, Nat.add(Mk.Left(new, m), top), ens, L.le.up(Mk.Left(new, m), top), left), (pz, (sk, went.first(xs, lo, hi, at, km, m, h, new, old, cs, sim, kk, wk, mx, hx)))))))))

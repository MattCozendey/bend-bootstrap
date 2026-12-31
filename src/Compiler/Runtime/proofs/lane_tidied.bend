# collector of a lane: how Rt.tidy ends
# =====================================
#
# As gc_tidy.bend: the roots hold the trees that they held, there is room, and the arrays that the trees need are kept. A sweep is for arrays of more pages than
# Rt.Sweep.pages, and only the first lane has arrays. Then each shown cell lies before the old space: what lies past it is not said of a sweep here.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu
import ../../../Shared/proofs/num.bend as N
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as Mm
import ./gc_keep.bend as Kp
import ./gc_list.bend as Li
import ./gc_does.bend as D
import ./gc_fits.bend as Ft
import ./gc_ensure.bend as En
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_funs.bend as Fu
import ./gc_major.bend as Mj
import ./gc_marks.bend as Mk
import ./gc_young.bend as Yo
import ./gc_write.bend as Wr
import ./gc_gather.bend as Ga
import ./gc_tidy.bend as Ti
import ./gc_kept.bend as Ke
import ./gc_olds.bend as Go
import ./gc_went.bend as Gw
import ./arr_spec.bend as A
import ./arr_state.bend as As
import ./arr_heap.bend as Ah
import ./arr_heal.bend as He
import ./arr_mem.bend as Am
import ./arr_sweep.bend as Sa
import ./lane_regs.bend as R
import ./lane_base.bend as Lb
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_major.bend as M
import ./lane_whole.bend as W
import ./lane_gather.bend as G
import ./lane_gathered.bend as Gd
import ./lane_sweep.bend as Sw
import ./lane_tidy.bend as Lt
import ./lane_olds.bend as Lo

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Blks() -> Data:
  List<&2, A.Blk>

# What it does
# ------------

# each shown cell ends at o or below
def Before(ks: Spots(), +o: Nat) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +n}, rest}:
      Sp.And(Sp.Le(Nat.add(n, a), o), Before(rest, o))

# no sweep is due, or the shown cells are before the old space
def Quiet(+f: Nt.Wd, +ks: Spots(), +o: Nat) -> Data:
  Sp.Alt(Ti.Small(f, Lt.Pages()), Before(ks, o))

# the result res of a collection from the engine g: the roots at r in m hold ys at its end, which stand for xs, with the arrays that they need. The memory of arrays had ds
def Kept(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +max: Nat, +ds: Blks(), +ks: Spots(), +us: Words(), +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +m: Words(), +r: Nat, +res: Nt.Res) -> Data:
  Hp.Ex(Rm.Got, e => Hp.Ex(Nt.Wd, f => Hp.Ex(Sp.Tree, ys => Sp.And({res == R.Res.wide(Rm.Got.res(e), us) : Nt.Res}, Sp.And(Lm.Got.is(y, q, lq, f, False{}, ks, Lm.Was{m, r, 0n}, g, ys, a, e), Ke.Flat.kept(f, max, ds, xs, ys))))))

def Tidied(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ds: Blks(), +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +u: Nat, +m: Words(), +rg: Sp.Regs, +g: Hp.Eng) -> Data:
  Kept(y, q, lq, Hp.Eng.max(g), ds, ks, us, g, xs, a, m, r, Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(r, Sp.Tree.count(xs), a, u), Lm.St(m, rg, g, us), fs))

# Words that a sweep leaves
# -------------------------

def low.at(q: Nat, +p: Nat, +m: Words(), +n: Words(), +lt: Sp.Le(1n+p, q), +h: Ah.Low(q, m, n)) -> {Nt.Mem.get(n, 2n+p) == Nt.Mem.get(m, 2n+p) : Nt.Wd}:
  L.fst({Nt.Mem.get(n, 2n+p) == Nt.Mem.get(m, 2n+p) : Nt.Wd}, Ah.Low(p, m, n), Ti.low.less(1n+p, q, m, n, lt, h))

def low.words(k: Nat, +b: Nat, +o: Nat, +m: Words(), +n: Words(), +le: Sp.Le(Nat.add(k, b), o), +h: Ah.Low(o, m, n)) -> {Hp.Mem.words(k, n, 2n+b) == Hp.Mem.words(k, m, 2n+b) : Words()}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +ih = low.words(p, 1n+b, o, m, n, (%Equal.sym(Nat, Nat.add(p, 1n+b), 1n+Nat.add(p, b), K.add.succ(p, b)) : Sp.Le(_, o); le), h)
      +e0 = low.at(o, b, m, n, K.le.trans(1n+b, 1n+Nat.add(p, b), o, L.le.up(p, b), le), h)
      %Equal.sym(Nt.Wd, Nt.Mem.get(n, 2n+b), Nt.Mem.get(m, 2n+b), e0) : {Con{_, Hp.Mem.words(p, n, 3n+b)} == Hp.Mem.words(1n+p, m, 2n+b) : Words()}
      Equal.cong(Words(), Words(), ws => Con{Nt.Mem.get(m, 2n+b), ws}, Hp.Mem.words(p, n, 3n+b), Hp.Mem.words(p, m, 3n+b), ih)

def low.cell(a: Nat, +k: Nat, +o: Nat, +m: Words(), +n: Words(), four: Sp.Le(4n, a), +le: Sp.Le(Nat.add(k, a), 2n+o), +h: Ah.Low(o, m, n)) -> {Hp.Mem.words(k, n, a) == Hp.Mem.words(k, m, a) : Words()}:
  match a four le:
    case 0n z _:
      K.ff({Hp.Mem.words(k, n, 0n) == Hp.Mem.words(k, m, 0n) : Words()}, z)
    case 1n+0n z _:
      K.ff({Hp.Mem.words(k, n, 1n) == Hp.Mem.words(k, m, 1n) : Words()}, z)
    case 1n+(1n+(+b)) _ +l:
      low.words(k, b, o, m, n, L.lin([k, b, o], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, L.P{L.C{2n}, L.V{2n}}}], (l, Unit{}), {==}), h)

def low.same(ks: Spots(), +o: Nat, +m: Words(), +n: Words(), hk: Sh.High(ks), be: Before(ks, 2n+o), +h: Ah.Low(o, m, n)) -> Hp.Spots.same(ks, m, n):
  match ks hk be:
    case Nil{} _ _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{f, t} Tuple{l, u}:
      (low.cell(a, k, o, m, n, f, l, h), low.same(rest, o, m, n, t, u, h))

def stays.low(+ks: Spots(), +o: Nat, +m: Words(), +n: Words(), +two: Sp.Le(2n, o), hk: Sh.High(ks), be: Before(ks, 2n+o), +h: Ah.Low(o, m, n)) -> Sh.Stays(ks, m, n):
  (low.same(ks, o, m, n, hk, be, h), low.words(2n, 0n, o, m, n, two, h))

# The end of a sweep
# ------------------

# the collection of all cells before it
def Full(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +f: Nt.Wd, +ks: Spots(), +m0: Words(), +r0: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +rg: Sp.Regs, +h: Hp.Eng, +cs: Spots()) -> Data:
  Lm.Got.is(y, q, lq, f, True{}, ks, Lm.Was{m0, r0, 0n}, g, xs, a, Rm.Got.goes{r, m, rg, h, cs})

def swept.goes(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +f: Nt.Wd, +ks: Spots(), +us: Words(), +m0: Words(), +r0: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +ds: Blks(), +r: Nat, +m: Words(), +rg: Sp.Regs, +h: Hp.Eng, +cs: Spots(), got: Full(y, q, lq, f, ks, m0, r0, g, xs, a, r, m, rg, h, cs),
  +n: Words(), +ans: List<&2, Bool>, +es: Blks(), +dr: As.Drops(Hp.Eng.oks(h), ans), flat: A.Flat.is(Nt.Mem.get(n, Nt.Flat.at()), es, Hp.Eng.max(g)), +st2: Sh.Stays(ks, m, n), +w: Nt.Wd, af: Lo.After(xs, m, n, cs, ks, ds, es, Sp.At.list{r}, w)) ->
  Kept(y, q, lq, Hp.Eng.max(g), ds, ks, us, g, xs, a, m0, r0, Nt.Res.ret{Nt.Wd.adr{r}, Lm.St(n, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}, us)}):
  (_, ((+or, (st, went)), (fit, (pg, (ok, (gr, (_, (room, (lims, (le, (topped, (te, _)))))))))))) = got
  (+ys, (hy, (+sm, wt))) = af
  +e = {Equal.sym(Nat, Sp.Tree.count(ys), Sp.Tree.count(xs), Go.sims.count(xs, ys, ds, es, sm)) : {Sp.Tree.count(xs) == Sp.Tree.count(ys) : Nat}}
  (Rm.Got.goes{r, n, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}, cs}, (Nt.Mem.get(n, Nt.Flat.at()), (ys, ({==},
    (({==}, ((or, (Lm.stays.trans(ks, m0, m, n, st, st2), Gw.trans(ys, m0, r0, m, r, n, r, Lo.went.sims(xs, ys, ds, es, m0, r0, m, r, sm, went), (Nil{}, wt)))),
      (fit, (pg, (Ti.engine.swept(h, ans, ok), (Ti.grown.swept(g, h, ans, gr, dr), (hy, (room, (lims, ((%e : Sp.Le(Nat.add(_, r), Sp.Regs.end(rg)); le), (topped, (te, Unit{})))))))))))),
      (es, (flat, sm)))))))

def topped.aged(+q: R.Places, rg: Sp.Regs, +cs: Spots(), h: Lm.Topped(q, rg, cs)) -> Hp.Ex(Nat, b => Sp.Spots.aged(cs, Lm.Old(q), Rm.Top(rg), b)):
  match rg h:
    case Sp.Regs{+hp, +lim, +from, +to, +top, _, _, _} Tuple{ag, _}:
      (Sp.Wd.place(from), Wr.old.aged(from, to, cs, Lm.Old(q), top, ag))

# the state t after it, with the registers of the lane
def Swept(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +max: Nat, +ds: Blks(), +ks: Spots(), +us: Words(), +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +m0: Words(), +r0: Nat, +r: Nat, +res: Nt.Res) -> Data:
  Hp.Ex(Nt.State, v => Sp.And({res == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res}, Kept(y, q, lq, max, ds, ks, us, g, xs, a, m0, r0, Nt.Res.ret{Nt.Wd.adr{r}, v})))

def swept.end(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +f: Nt.Wd, +ks: Spots(), +us: Words(), +m0: Words(), +r0: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +ds: Blks(), +r: Nat, +m: Words(), +rg: Sp.Regs, +h: Hp.Eng, +cs: Spots(), +got: Full(y, q, lq, f, ks, m0, r0, g, xs, a, r, m, rg, h, cs),
  +ck: Sh.Cells(ks), +hk: Sh.High(ks), +ag: Hp.Ex(Nat, b => Sp.Spots.aged(cs, Lm.Old(q), Rm.Top(rg), b)), +o: Nat, +two: Sp.Le(2n, o), +be: Before(ks, 2n+o), +in: Sp.And(Sp.Le(Lm.Old(q), r), Sp.Le(Nat.add(Sp.Tree.count(xs), r), Rm.Top(rg))), +mo: Sp.Le(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most())),
  +k: Nat, +ek: {Nat.add(k, Lm.Old(q)) == Rm.Top(rg) : Nat}, +res: Nt.Res, +t: Nt.State, +es: Blks(), +run: {res == Nt.Res.ret{Nt.Wd.num{0n}, R.State.wide(t, us)} : Nt.Res}, +flat: A.Flat.is(Nt.State.flat(t), es, Hp.Eng.max(g)),
  +sv: He.Sames(ds, es, Hp.Mem.words(k, m, Lm.Old(q)), Hp.Mem.words(k, Sp.State.mem(t), Lm.Old(q))), ps: Ti.Parts(o, m, rg, h, t)) -> Swept(y, q, lq, Hp.Eng.max(g), ds, ks, us, g, xs, a, m0, r0, r, res):
  (_, (_, (_, (_, (_, (_, (+see, _))))))) = got
  (+b, +ag0) = ag
  (+n, (+ans, (+et, (+low, dr0)))) = ps
  +dr = {dr0 : As.Drops(Hp.Eng.oks(h), ans)}
  +lo = Lm.Old(q)
  +hi = Rm.Top(rg)
  +fn = Nt.Mem.get(n, Nt.Flat.at())
  +fl = {(%et : A.Flat.is(Nt.State.flat(_), es, Hp.Eng.max(g)); flat) : A.Flat.is(fn, es, Hp.Eng.max(g))}
  +cl = {((ek, (%et : He.Sames(ds, es, Hp.Mem.words(k, m, lo), Hp.Mem.words(k, Sp.State.mem(_), lo)); sv)), (Ti.frame.stay(o, m, n, two, low), (mo, fl))) : Go.Swept(ds, es, fn, Hp.Eng.max(g), m, n, k, lo, hi)}
  +st = {stays.low(ks, o, m, n, two, hk, be, low) : Sh.Stays(ks, m, n)}
  (Lm.St(n, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}, us), ((%et : {res == Nt.Res.ret{Nt.Wd.num{0n}, R.State.wide(_, us)} : Nt.Res}; run),
    swept.goes(y, q, lq, f, ks, us, m0, r0, g, xs, a, ds, r, m, rg, h, cs, got, n, ans, es, dr, fl, st, Nt.Wd.none{},
      Lo.after(xs, m, n, cs, ks, ds, es, fn, Hp.Eng.max(g), k, lo, hi, cl, ck, st, Go.within.aged(cs, lo, hi, b, hi, K.le.refl(hi), ag0), Nt.Wd.none{}, Sp.At.list{r}, see, in))))

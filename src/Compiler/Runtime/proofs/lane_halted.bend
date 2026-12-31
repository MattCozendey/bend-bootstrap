# collector of a lane: Rt.gather in a stop
# ========================================
#
# In a stop the first lane collects what all lanes had, for one lane. The old space goes from o to the roots, and the nursery is a part of it: the old cells lie before the nursery or
# behind it. gp words of the old space, at most, are no cells. Reg.full and Reg.to are 0, so all cells move: first those of the nursery, then all, and the old space starts at z
# from then on, which is what Reg.slide says. Many lanes run only where memory is not counted.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as Mm
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_move.bend as Mv
import ./gc_inv.bend as In
import ./gc_pass.bend as Ps
import ./gc_look.bend as Lk
import ./gc_done.bend as Dn
import ./gc_all.bend as Al
import ./gc_lows.bend as Lws
import ./gc_slide.bend as Sl
import ./gc_ensure.bend as En
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_funs.bend as Fu
import ./gc_core.bend as Cr
import ./gc_major.bend as Mj
import ./gc_gather.bend as Ga
import ./gc_sim.bend as Sm
import ./gc_marks.bend as Mk
import ./gc_young.bend as Yo
import ./lane_regs.bend as R
import ./lane_base.bend as Lb
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_major.bend as M
import ./lane_scan.bend as Lc
import ./lane_sweep.bend as Sw
import ./lane_gather.bend as G
import ./lane_majored.bend as J
import ./lane_whole.bend as W
import ./lane_gathered.bend as Gd

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def May() -> Data:
  Maybe<&2, Nt.Wd>

def None() -> Sp.Lim:
  Sp.Lim.none{}

# Reg.to: a collection before a sweep of the arrays has o there, so that all cells move
def Unto(dn: Bool, +o: Nat) -> Nat:
  match dn:
    case True{}:
      o
    case False{}:
      0n

def unto.le(dn: Bool, +o: Nat) -> Sp.Le(Unto(dn, o), o):
  match dn:
    case True{}:
      K.le.refl(o)
    case False{}:
      K.le.of_zero(o)

# The end
# -------

# the registers from 8 on: vs when the cells moved, and else what they were or vs
def Then(+ex: Lm.Aim, +was: Lm.Was, e: Rm.Got, +us: Words(), +vs: Words(), +ws: Words()) -> Data:
  match e:
    case Rm.Got.goes{_, _, _, _, _}:
      {ws == vs : Words()}
    case Rm.Got.full{+m, _, _}:
      Lm.Ways(ex, was, us, vs, ws, m)

# before all cells move to z, when the old space ends at top and the memory is m
def Aimed(ex: Lm.Aim, was: Lm.Was, +y: Rt.Layout, +a: Nat, +z: Nat, +m: Words(), +top: Nat) -> Data:
  match ex was:
    case Lm.Aim{+f, +ps, _} Lm.Was{+m0, _, _}:
      Sp.And(Hp.Ex(Nat, t => Sp.And({f == M.Near(y, a, t, z) : Bool}, Sp.Le(t, top))), Hp.Spots.same(ps, m0, m))

def ways.vs(ex: Lm.Aim, was: Lm.Was, +y: Rt.Layout, +a: Nat, +z: Nat, +m1: Words(), +top: Nat, +us: Words(), +vs: Words(), +m: Words(), ai: Aimed(ex, was, y, a, z, m1, top), +x: {M.Near(y, a, top, z) == True{} : Bool}) -> Lm.Ways(ex, was, us, vs, vs, m):
  match ex was ai:
    case Lm.Aim{+f, +ps, _} Lm.Was{_, _, _} Tuple{Tuple{+t, Tuple{+ef, +le}}, _}:
      Inl{({==}, (%Equal.sym(Bool, f, M.Near(y, a, t, z), ef) : {_ == True{} : Bool}; K.le.trans(1n+t, 1n+top, Nat.add(Rt.Layout.spare(y), Nat.add(a, z)), le, x)))}

def ways.us(ex: Lm.Aim, was: Lm.Was, +y: Rt.Layout, +a: Nat, +z: Nat, +m1: Words(), +top: Nat, +us: Words(), +vs: Words(), +m: Words(), ai: Aimed(ex, was, y, a, z, m1, top), x: {m == m1 : Words()}) -> Lm.Ways(ex, was, us, vs, us, m):
  match ex was ai:
    case Lm.Aim{_, +ps, _} Lm.Was{+m0, _, _} Tuple{_, sm}:
      Inr{({==}, (%Equal.sym(Words(), m, m1, x) : Hp.Spots.same(ps, m0, _); sm))}

def then.vs(+ex: Lm.Aim, +was: Lm.Was, e: Rm.Got, +y: Rt.Layout, +a: Nat, +z: Nat, +m1: Words(), +top: Nat, +us: Words(), +vs: Words(), ai: Aimed(ex, was, y, a, z, m1, top), f: Lm.Fell(e, M.Near(y, a, top, z))) -> Then(ex, was, e, us, vs, vs):
  match e f:
    case Rm.Got.goes{_, _, _, _, _} _:
      {==}
    case Rm.Got.full{+m, _, _} +x:
      ways.vs(ex, was, y, a, z, m1, top, us, vs, m, ai, x)

def then.us(+ex: Lm.Aim, +was: Lm.Was, e: Rm.Got, +y: Rt.Layout, +a: Nat, +z: Nat, +m1: Words(), +top: Nat, +us: Words(), +vs: Words(), ai: Aimed(ex, was, y, a, z, m1, top), f: J.Is.full(e, m1)) -> Then(ex, was, e, us, vs, us):
  match e f:
    case Rm.Got.goes{_, _, _, _, _} g:
      match g:
    case Rm.Got.full{+m, _, _} x:
      ways.us(ex, was, y, a, z, m1, top, us, vs, m, ai, x)

# the registers after it: the old space starts at z, and there are no gaps
def After(+us: Words(), +z: Nat) -> Words():
  M.With.old(M.With.gaps(us), z)

def Moved(+ex: Lm.Aim, +dn: Bool, +y: Rt.Layout, +q2: R.Places, +fl: Nt.Wd, +ks: Spots(), +was: Lm.Was, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +us: Words(), +vs: Words(), +res: Nt.Res) -> Data:
  Hp.Ex(Rm.Got, e => Hp.Ex(Words(), ws => Sp.And({res == R.Res.wide(Rm.Got.res(e), ws) : Nt.Res}, Sp.And(Lm.Got.is(y, q2, None(), fl, dn, ks, was, g, xs, a, e), Then(ex, was, e, us, vs, ws)))))

# the code c ends so
def Ends(+ex: Lm.Aim, +dn: Bool, +y: Rt.Layout, +q2: R.Places, +fl: Nt.Wd, +ks: Spots(), +was: Lm.Was, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +us: Words(), +vs: Words(), +c: Nt.Ins, +k: Nat, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Hp.Ex(Words(), ws => Sp.And(D.Does(c, k, ls, s, fs, R.Res.wide(Rm.Got.res(e), ws)), Sp.And(Lm.Got.is(y, q2, None(), fl, dn, ks, was, g, xs, a, e), Then(ex, was, e, us, vs, ws)))))

# What is known
# -------------

# of the program, the registers of the lane, the roots xs and the words a that are asked for
def Known(+y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fs: List<&2, Nt.Fun>, +us: Words(), +ks: Spots(), +xs: Sp.Tree, +a: Nat) -> Data:
  Sp.And(Sp.Layout.fine(y), Sp.And(Sp.Funs.in(W.Funs(y), fs), Sp.And(Sp.And(Cr.Few(None(), Sp.Tree.count(xs)), Sp.And(Lm.Asked(None(), a), Sp.Le(a, U32.to_nat(Sp.Ask.most())))),
    Sp.And(R.Placed(us, R.Places{start, lim, o}), Sp.And({Nt.Wds.get(us, 6n) == Some{Nt.Wd.num{gp}} : May()}, Sp.And(M.Slides(us, z), Sp.And(Sh.Cells(ks), Sh.High(ks))))))))

# of the engine
def Held(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +g: Hp.Eng, +end: Nat) -> Data:
  Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(Rm.Enough(g, k), Sp.And(Lm.Places.fine(y, R.Places{start, lim, o}, end), Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g))))))

# before it, with the roots at r: the cells new are in the nursery, from start to hp, and the cells old in the old space, but not in the nursery
def Before(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Spots(), +xs: Sp.Tree, +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +g: Hp.Eng, +new: Spots(), +old: Spots()) -> Data:
  Sp.And(Held(k, y, start, lim, o, g, end), Sp.And(Sp.And(Sp.And(Sp.Le(4n, o), Sp.Le(o, start)), Sp.And(Sp.Le(hp, r), Sp.And(Sp.Le(o, z), Sp.Le(z, r)))), Sp.And(Sp.And(Sp.Spots.fit(new, start, hp), Sp.And(Sp.Spots.fit(old, o, r), Hp.Spots.apart(old, start, Nat.sub(hp, start)))),
    Sp.And(Sp.Le(Nat.add(gp, Mk.Size(old)), Nat.sub(r, o)), Sp.And(Sp.Le(Nat.add(Nat.sub(hp, start), Nat.add(Sp.Tree.count(xs), r)), end), Sp.And(Sh.Sees.list(xs, m, new, old, ks, r), Sp.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, W.Outside(ks, o, G.Most(g)))))))))

# after the scan of the nursery: all cells are in the old space, up to top
def Seen(+o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Spots(), +was: Lm.Was, +xs: Sp.Tree, +r: Nat, +m: Words(), +top: Nat, +cs: Spots()) -> Data:
  Sp.And(Sp.And(Sp.Spots.fit(cs, o, top), Sp.And(Sp.Le(Nat.add(gp, Mk.Size(cs)), Nat.sub(top, o)), Sp.Le(z, top))), Sp.And(Sh.Sees.list(xs, m, Nil{}, cs, ks, r), Sp.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, Sp.And(Lm.Since(0n, ks, was, xs, m, r), Sp.Le(Nat.add(Sp.Tree.count(xs), r), top)))))

# Places
# ------

def out.one(+c: Nat, +k: Nat, +lo: Nat, +n: Nat, h: Sp.Alt(Sp.Le(Nat.add(n, lo), c), Sp.Le(Nat.add(k, c), lo))) -> Sp.Alt(Sp.Le(Nat.add(k, c), lo), Sp.Le(Nat.add(n, lo), c)):
  match h:
    case Inl{e}:
      Inr{e}
    case Inr{e}:
      Inl{e}

# cells that are apart from the nursery, and end before the roots
def out.of(ps: Spots(), +o: Nat, +hi: Nat, +at: Nat, +lo: Nat, +n: Nat, h: Sp.Spots.fit(ps, o, hi), a: Hp.Spots.apart(ps, lo, n), +le: Sp.Le(hi, at)) -> Sm.Spots.out(ps, lo, Nat.add(n, lo), at):
  match ps h a:
    case Nil{} _ _:
      Unit{}
    case Con{Sp.Spot{+c, +k}, +rest} Tuple{_, Tuple{+e, f}} Tuple{b, t}:
      (out.one(c, k, lo, n, b), (K.le.trans(Nat.add(k, c), hi, at, e, le), out.of(rest, o, c, at, lo, n, f, t, K.le.trans(c, Nat.add(k, c), at, L.le.up(k, c), K.le.trans(Nat.add(k, c), hi, at, e, le)))))

def under.fit(ps: Spots(), +lo: Nat, +hi: Nat, h: Sp.Spots.fit(ps, lo, hi)) -> {Yo.Under(ps) == Nil{} : Spots()}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{e, _}:
      K.ff({Yo.Under(Con{Sp.Spot{a, 0n}, rest}) == Nil{} : Spots()}, e)
    case Con{Sp.Spot{+a, 1n+_}, +rest} Tuple{_, Tuple{_, f}}:
      under.fit(rest, lo, a, f)

def fit.app(ps: Spots(), +qs: Spots(), +o: Nat, +r: Nat, +base: Nat, +hi: Nat, h: Sp.Spots.fit(ps, base, hi), +g: Sp.Spots.fit(qs, o, r), +le: Sp.Le(r, base)) -> Sp.Spots.fit(Kp.app(ps, qs), o, hi):
  match ps h:
    case Nil{} e:
      Wr.fit.up(qs, o, r, hi, g, K.le.trans(r, base, hi, le, e))
    case Con{Sp.Spot{+c, +k}, +rest} Tuple{s, Tuple{e, f}}:
      (s, (e, fit.app(rest, qs, o, r, base, c, f, g, le)))

# the gaps and the cells have room in the old space, from its start on
def room.from(+x: Nat, +o: Nat, +r: Nat, +le: Sp.Le(o, r), +h: Sp.Le(x, Nat.sub(r, o))) -> Sp.Le(Nat.add(o, x), r):
  %K.le.sub(o, r, le) : Sp.Le(Nat.add(o, x), _)
  K.le.mono(o, x, Nat.sub(r, o), h)

def room.to(+x: Nat, +o: Nat, +r: Nat, +le: Sp.Le(o, r), +h: Sp.Le(Nat.add(o, x), r)) -> Sp.Le(x, Nat.sub(r, o)):
  L.le.less(o, x, Nat.sub(r, o), (%Equal.sym(Nat, Nat.add(o, Nat.sub(r, o)), r, K.le.sub(o, r, le)) : Sp.Le(Nat.add(o, x), _); h))

def room.cells(+gp: Nat, +old: Spots(), +ns: Spots(), +o: Nat, +r: Nat, +n: Nat, +top: Nat, +or: Sp.Le(o, r), +sz: Sp.Le(Nat.add(gp, Mk.Size(old)), Nat.sub(r, o)), +fit: Sp.Spots.fit(ns, Nat.add(n, r), top), +ot: Sp.Le(o, top)) -> Sp.Le(Nat.add(gp, Mk.Size(Kp.app(ns, old))), Nat.sub(top, o)):
  %Equal.sym(Nat, Mk.Size(Kp.app(ns, old)), Nat.add(Mk.Size(ns), Mk.Size(old)), Yo.size.app(ns, old)) : Sp.Le(Nat.add(gp, _), Nat.sub(top, o))
  +x = Mk.Size(ns)
  +w = Mk.Size(old)
  room.to(Nat.add(gp, Nat.add(x, w)), o, top, ot, L.lin([gp, x, w, o, r, n, top], L.P{L.V{3n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}, L.V{6n}, [L.F{L.P{L.V{3n}, L.P{L.V{0n}, L.V{2n}}}, L.V{4n}}, L.F{L.P{L.V{1n}, L.P{L.V{5n}, L.V{4n}}}, L.V{6n}}],
    (room.from(Nat.add(gp, w), o, r, or, sz), (Mk.size.le(ns, Nat.add(n, r), top, fit), Unit{})), {==}))

# where Rt.major puts the cells when all of them move
def dest.all(+z: Nat, +o: Nat) -> {M.Dest(z, o, o) == z : Nat}:
  %Equal.sym(Bool, Nat.is_eq(o, o), True{}, K.eq.refl(o)) : {Bool.pick(Nat, _, z, o) == z : Nat}
  {==}

def olds.all(+z: Nat, +o: Nat) -> {M.Olds(z, o, o) == z : Nat}:
  %Equal.sym(Nat, M.Dest(z, o, o), z, dest.all(z, o)) : {Bool.pick(Nat, Nat.is_eq(o, o), _, o) == z : Nat}
  %Equal.sym(Bool, Nat.is_eq(o, o), True{}, K.eq.refl(o)) : {Bool.pick(Nat, _, z, o) == z : Nat}
  {==}

# Rt.major
# --------

def moved.of(+ex: Lm.Aim, +dn: Bool, +y: Rt.Layout, +q2: R.Places, +fl: Nt.Wd, +ks: Spots(), +was: Lm.Was, +k: Nat, +r: Nat, +n: Nat, +a: Nat, +m: Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Words(), +vs: Words(), +xs: Sp.Tree, +fs: List<&2, Nt.Fun>, +z: Nat, +top: Nat, ai: Aimed(ex, was, y, a, z, m, top),
  h: Sp.Alt(J.Majored(M.Near(y, a, top, z), y, q2, None(), fl, dn, ks, was, k, r, n, a, m, rg, g, us, vs, xs, fs), J.Stuck(y, q2, None(), fl, dn, ks, was, k, r, n, a, m, rg, g, us, xs, fs))) ->
  Moved(ex, dn, y, q2, fl, ks, was, g, xs, a, us, vs, Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.major()}, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Lm.St(m, rg, g, us), fs)):
  match h:
    case Inl{Tuple{+e, Tuple{run, Tuple{got, fell}}}}:
      (e, (vs, (run, (got, then.vs(ex, was, e, y, a, z, m, top, us, vs, ai, fell)))))
    case Inr{Tuple{+e, Tuple{run, Tuple{got, f}}}}:
      (e, (us, (run, (got, then.us(ex, was, e, y, a, z, m, top, us, vs, ai, f)))))

# all cells move to z
def major.stop(+ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +r: Nat, +m: Words(), +top: Nat, +cs: Spots(), +next: Nt.Wd,
  +seen: Seen(o, z, gp, fl, ks, was, xs, r, m, top, cs), +four: Sp.Le(4n, o), +oz: Sp.Le(o, z), +h: Hp.Eng, +end1: Nat, +held: Held(k, y, start, lim, o, h, end1), +te: Sp.Le(top, end1), +out: W.Outside(ks, o, G.Most(h)), ai: Aimed(ex, was, y, a, z, m, top)) ->
  Moved(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, h, xs, a, us, After(us, z), Sp.Fn.run(2n+k, Nt.Fn.rt{Rt.Rt.major()}, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], Lm.St(m, J.Regs.at(start, lim, o, Nt.Wd.adr{Unto(dn, o)}, top, 0n, end1, next), h, us), fs)):
  (+fine, (+linked, (+asks, (+placed, (+eg, (+ez, (+ck, +hk))))))) = known
  ((+fc, (+sz, +zt)), (+see, (+wf, (+st, +rn)))) = seen
  (+pg, (+ok, (+enough, (+pf, +sp)))) = held
  +ed = {Equal.sym(Nat, M.Dest(z, o, o), z, dest.all(z, o)) : {z == M.Dest(z, o, o) : Nat}}
  +eo = {Equal.sym(Nat, M.Olds(z, o, o), z, olds.all(z, o)) : {z == M.Olds(z, o, o) : Nat}}
  +o2 = M.Olds(z, o, o)
  +d = M.Dest(z, o, o)
  +nu = {Equal.sym(Spots(), Yo.Under(cs), Nil{}, under.fit(cs, o, top, fc)) : {Nil{} == Yo.Under(cs) : Spots()}}
  +shut = {(%nu : Yo.Shut(_, o2, d); Equal.trans(Nat, d, z, o2, dest.all(z, o), eo)) : Yo.Shut(Yo.Under(cs), o2, d)}
  +size = {K.le.trans(Nat.add(gp, Mk.Size(Yo.Young(cs))), Nat.add(gp, Mk.Size(cs)), Nat.sub(top, o), K.le.mono(gp, Mk.Size(Yo.Young(cs)), Mk.Size(cs), G.size.young(cs)), sz) : Sp.Le(Nat.add(gp, Mk.Size(Yo.Young(cs))), Nat.sub(top, o))}
  +f4 = {(%eo : Sp.Le(4n, _); K.le.trans(4n, o, z, four, oz)) : Sp.Le(4n, o2)}
  +fr = {(%eo : M.Fresh(dn, _, d); %ed : M.Fresh(dn, z, _); G.fresh.old(dn, z)) : M.Fresh(dn, o2, d)}
  +od = {(%ed : Sp.Le(o, _); oz) : Sp.Le(o, d)}
  +dt = {(%ed : Sp.Le(_, top); zt) : Sp.Le(d, top)}
  +rg = J.Regs.at(start, lim, o, Nt.Wd.adr{Unto(dn, o)}, top, 0n, end1, next)
  moved.of(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, 2n+k, r, Sp.Tree.count(xs), a, m, rg, h, us, After(us, z), xs, fs, z, top, ai,
    (%dest.all(z, o) : Sp.Alt(J.Majored(M.Near(y, a, top, _), y, R.Places{start, lim, z}, None(), fl, dn, ks, was, 2n+k, r, Sp.Tree.count(xs), a, m, rg, h, us, After(us, z), xs, fs), J.Stuck(y, R.Places{start, lim, z}, None(), fl, dn, ks, was, 2n+k, r, Sp.Tree.count(xs), a, m, rg, h, us, xs, fs));
      %olds.all(z, o) : Sp.Alt(J.Majored(M.Near(y, a, top, M.Dest(z, o, o)), y, R.Places{start, lim, _}, None(), fl, dn, ks, was, 2n+k, r, Sp.Tree.count(xs), a, m, rg, h, us, M.With.old(M.With.gaps(us), _), xs, fs), J.Stuck(y, R.Places{start, lim, _}, None(), fl, dn, ks, was, 2n+k, r, Sp.Tree.count(xs), a, m, rg, h, us, xs, fs));
      J.major.run(k, y, start, lim, o, z, None(), fl, dn, ks, was, Rt.Runtime.funs.of(y), fs, xs, a, (fine, ((Sw.funs.self(y), linked), asks)), m, cs, us, gp, h, r, o, Nt.Wd.adr{Unto(dn, o)}, top, 0n, end1, next,
        (placed, (eg, ((Unit{}, ez), (pf, (pg, (ok, (enough, (sp, (((four, f4), (od, dt)), (Yo.fit.aged(cs, o, top, fc), (shut, (fr, (size, ((te, rn), ((Unit{}, (Unit{}, (Unit{}, Unit{}))), ((out, (ck, hk)), (st, (wf, see)))))))))))))))))))))

# The code of Rt.gather after the scan
# ------------------------------------

# the address up to which it wants the memory
def Late(+y: Rt.Layout, +o: Nat, +gp: Nat, +a: Nat, +top: Nat) -> Nat:
  Nat.add(Nat.add(Rt.Layout.again(y), Nat.add(a, a)), Nat.add(J.Held(top, o, gp), top))

def Late.exp(+y: Rt.Layout, +us: Words(), +o: Nat, +gp: Nat, +a: Nat, +top: Nat) -> Data:
  {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, Nt.Exp.op.run(Nt.Op.sub{}, Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{top}}, Nt.Wds.get(us, 5n)), Nt.Wds.get(us, 6n))),
    Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{a}), Some{Nt.Wd.num{Rt.Layout.again(y)}})), Some{Nil{}}) == Some{[Nt.Wd.adr{Late(y, o, gp, a, top)}]} : Maybe<&2, Words()>}

def late.exp(+y: Rt.Layout, +us: Words(), +o: Nat, +gp: Nat, +a: Nat, +top: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +again: Sp.Le(Rt.Layout.again(y), U32.to_nat(Sp.Again.most())), +te: Sp.Le(top, end), +ot: Sp.Le(o, top), +gt: Sp.Le(gp, Nat.sub(top, o)),
  eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()}, +eg: {Nt.Wds.get(us, 6n) == Some{Nt.Wd.num{gp}} : May()}) -> Late.exp(y, us, o, gp, a, top):
  +d = J.Held(top, o, gp)
  +ag = Rt.Layout.again(y)
  +x = Nat.add(ag, Nat.add(a, a))
  +w = U32.to_nat(Ft.Wide.most())
  +de = J.sub.most(Nat.sub(top, o), gp, end, gt, J.sub.most(top, o, end, ot, te))
  +hx = Ft.wide.twice(ag, a, again, ask)
  +p1 = J.Held.exp(top, o, Nt.Wds.get(us, 6n))
  +p2 = Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, p1)
  +p3 = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{a})
  +p4 = Nt.Exp.op.run(Nt.Op.add{}, p3, Some{Nt.Wd.num{ag}})
  %Equal.sym(May(), Nt.Wds.get(us, 5n), Some{Nt.Wd.adr{o}}, eo) : {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, Nt.Exp.op.run(Nt.Op.sub{}, Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{top}}, _), Nt.Wds.get(us, 6n))), p4), Some{Nil{}}) == Some{[Nt.Wd.adr{Late(y, o, gp, a, top)}]} : Maybe<&2, Words()>}
  Ps.one(Nt.Exp.op.run(Nt.Op.plus{}, p2, p4), Nt.Wd.adr{Late(y, o, gp, a, top)}, Sl.both(Nt.Op.plus{}, p2, p4, Nt.Wd.adr{Nat.add(d, top)}, Nt.Wd.num{x}, Some{Nt.Wd.adr{Late(y, o, gp, a, top)}},
    Mv.with.at(Nt.Op.plus{}, p1, Nt.Wd.adr{top}, Nt.Wd.num{d}, Some{Nt.Wd.adr{Nat.add(d, top)}}, J.held.exp(us, top, o, gp, end, c, te, ot, gt, eg),
      O.plus(top, d, Ft.near(Nat.add(d, top), end, c, Mj.low.two(d, top, end, U32.to_nat(Sp.Ask.most()), de, te)))),
    Mv.with(Nt.Op.add{}, p3, Nt.Wd.num{Nat.add(a, a)}, Nt.Wd.num{ag}, Some{Nt.Wd.num{x}}, O.add(a, a, Ft.wide(Nat.add(a, a), end, c, Ga.late.twice(ag, Nat.add(a, a), end, w, hx))), O.add(Nat.add(a, a), ag, Ft.wide(x, end, c, Ga.late.one(x, end, w, hx)))),
    O.plus(Nat.add(d, top), x, Ft.wide(Nat.add(x, Nat.add(d, top)), end, c, Ga.late.sum(x, d, top, end, w, hx, de, te)))))

def Major(+dn: Bool, +k: Nat, +start: Nat, +lim: Nat, +o: Nat, +fs: List<&2, Nt.Fun>, +us: Words(), +m: Words(), +r: Nat, +n: Nat, +a: Nat, +top: Nat, +end: Nat, +next: Nt.Wd, +h: Hp.Eng) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.major()}, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Lm.St(m, J.Regs.at(start, lim, o, Nt.Wd.adr{Unto(dn, o)}, top, 0n, end, next), h, us), fs)

def Now(+dn: Bool, +start: Nat, +lim: Nat, +o: Nat, +us: Words(), +m: Words(), +top: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng) -> Nt.State:
  G.Now(R.Places{start, lim, o}, us, m, o, Unto(dn, o), top, 0n, end, next, g)

# the memory is there, and the old space ends past Reg.to, which is not after o
def check.goes(+ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +n: Nat, +m: Words(), +top: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd, +g: Hp.Eng, +h: Hp.Eng, +ct: Sp.Le(Unto(dn, o), top), +gr: En.Grown(g, h),
  +exp: Late.exp(y, us, o, gp, a, top), +run: {G.Ensure(k, R.Places{start, lim, o}, fs, us, m, o, Unto(dn, o), top, 0n, end, next, g, Late(y, o, gp, a, top)) == Nt.Res.ret{Nt.Wd.num{0n}, Now(dn, start, lim, o, us, m, top, end1, next, h)} : Nt.Res},
  mj: Moved(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, h, xs, a, us, After(us, z), Major(dn, k, start, lim, o, fs, us, m, r, n, a, top, end1, next, h))) ->
  Ends(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, g, xs, a, us, After(us, z), G.Code.check(y), k, Ga.Ls(r, n, a, 0n, o, Unto(dn, o)), Now(dn, start, lim, o, us, m, top, end, next, g), fs):
  (+e, (+ws, (go, (got, th)))) = mj
  (e, (ws, (([Nt.Wd.adr{Late(y, o, gp, a, top)}], (Nt.Wd.num{0n}, (Now(dn, start, lim, o, us, m, top, end1, next, h), (exp, (run, Inr{({==}, Inr{(O.lt.no(top, Unto(dn, o), ct), ([Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], ({==}, go)))})}))))),
    (G.got.back(y, R.Places{start, lim, z}, None(), fl, dn, ks, was, g, h, xs, a, e, gr, got), th))))

# there is less memory
def check.less(+ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +n: Nat, +m: Words(), +top: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd, +g: Hp.Eng, +h: Hp.Eng, +gr: En.Grown(g, h), +eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()},
  +exp: Late.exp(y, us, o, gp, a, top), +run: {G.Ensure(k, R.Places{start, lim, o}, fs, us, m, o, Unto(dn, o), top, 0n, end, next, g, Late(y, o, gp, a, top)) == Nt.Res.ret{Nt.Wd.none{}, Now(dn, start, lim, o, us, m, top, end1, next, h)} : Nt.Res},
  mj: Moved(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, h, xs, a, us, After(us, z), Major(dn, k, start, lim, o, fs, us, m, r, n, a, top, end1, next, h))) ->
  Ends(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, g, xs, a, us, After(us, z), G.Code.check(y), k, Ga.Ls(r, n, a, 0n, o, Unto(dn, o)), Now(dn, start, lim, o, us, m, top, end, next, g), fs):
  (+e, (+ws, (go, (got, th)))) = mj
  (e, (ws, (([Nt.Wd.adr{Late(y, o, gp, a, top)}], (Nt.Wd.none{}, (Now(dn, start, lim, o, us, m, top, end1, next, h), (exp, (run, Inl{({==}, (Nt.Wd.adr{o}, (eo, ([Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], ({==}, go)))))}))))),
    (G.got.back(y, R.Places{start, lim, z}, None(), fl, dn, ks, was, g, h, xs, a, e, gr, got), th))))

def held.later(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +g: Hp.Eng, +end: Nat, +h: Hp.Eng, +end1: Nat, held: Held(k, y, start, lim, o, g, end), +pg1: {end1 == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +gr: En.Grown(g, h), +up: Sp.Le(end, end1)) -> Held(k, y, start, lim, o, h, end1):
  (_, (ok, (enough, ((s1, s2), sp)))) = held
  (pg1, (Re.engine.later(g, h, gr, ok), (Mj.enough.later(g, h, k, gr, enough), ((s1, K.le.trans(start, end, end1, s2, up)), J.pages.up(y, g, h, sp, gr)))))

def Alt.of(+y: Rt.Layout, +g: Hp.Eng, +h: Hp.Eng, +ok1: Bool, +arg: Nat, +end1: Nat) -> Data:
  Sp.Alt(Sp.And({ok1 == True{} : Bool}, Sp.Le(arg, end1)), Sp.And({ok1 == False{} : Bool}, Sp.And(Sp.Le(1n+end1, arg), En.Stopped(y, g, h))))

def check.alt(+ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +placed: R.Placed(us, R.Places{start, lim, o}), +linked: Sp.Funs.in(W.Funs(y), fs), +r: Nat, +m: Words(), +top: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng,
  +exp: Late.exp(y, us, o, gp, a, top), +h: Hp.Eng, +end1: Nat, +ok1: Bool, +ct: Sp.Le(Unto(dn, o), top), +gr: En.Grown(g, h),
  +run: {En.Ensure(2n+k, Late(y, o, gp, a, top), m, Lm.Rest.regs(R.Places{start, lim, o}, Ga.Rest.after(o, Unto(dn, o), top, 0n, end, next)), g, G.One(y)) == Nt.Res.ret{Bool.pick(Nt.Wd, ok1, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Lm.Rest.regs(R.Places{start, lim, o}, Ga.Rest.after(o, Unto(dn, o), top, 0n, end1, next)), h)} : Nt.Res},
  mj: Moved(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, h, xs, a, us, After(us, z), Major(dn, 2n+k, start, lim, o, fs, us, m, r, Sp.Tree.count(xs), a, top, end1, next, h)), alt: Alt.of(y, g, h, ok1, Late(y, o, gp, a, top), end1)) ->
  Ends(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, g, xs, a, us, After(us, z), G.Code.check(y), 2n+k, Ga.Ls(r, Sp.Tree.count(xs), a, 0n, o, Unto(dn, o)), Now(dn, start, lim, o, us, m, top, end, next, g), fs):
  match alt:
    case Inl{(e, _)}:
      +q = {R.Places{start, lim, o} : R.Places}
      +n = Sp.Tree.count(xs)
      +arg = Late(y, o, gp, a, top)
      +rg = Lm.Rest.regs(q, Ga.Rest.after(o, Unto(dn, o), top, 0n, end, next))
      +w = Hp.State.of(m, Lm.Rest.regs(q, Ga.Rest.after(o, Unto(dn, o), top, 0n, end1, next)), h)
      check.goes(ex, dn, 2n+k, y, start, lim, o, z, gp, fl, ks, was, fs, us, xs, a, r, n, m, top, end, end1, next, g, h, ct, gr, exp, G.ensure.run(2n+k, y, q, fs, M.Major.fun(y), us, placed, linked, m, o, Unto(dn, o), top, 0n, end, next, g, arg, Nt.Wd.num{0n}, end1, h,
        (%e : {En.Ensure(2n+k, arg, m, rg, g, G.One(y)) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), w} : Nt.Res}; run : {En.Ensure(2n+k, arg, m, rg, g, G.One(y)) == Nt.Res.ret{Nt.Wd.num{0n}, w} : Nt.Res})), mj)
    case Inr{(e, _)}:
      +q = {R.Places{start, lim, o} : R.Places}
      +n = Sp.Tree.count(xs)
      +arg = Late(y, o, gp, a, top)
      +rg = Lm.Rest.regs(q, Ga.Rest.after(o, Unto(dn, o), top, 0n, end, next))
      +w = Hp.State.of(m, Lm.Rest.regs(q, Ga.Rest.after(o, Unto(dn, o), top, 0n, end1, next)), h)
      check.less(ex, dn, 2n+k, y, start, lim, o, z, gp, fl, ks, was, fs, us, xs, a, r, n, m, top, end, end1, next, g, h, gr, W.old.get(us, start, lim, o, placed), exp, G.ensure.run(2n+k, y, q, fs, M.Major.fun(y), us, placed, linked, m, o, Unto(dn, o), top, 0n, end, next, g, arg, Nt.Wd.none{}, end1, h,
        (%e : {En.Ensure(2n+k, arg, m, rg, g, G.One(y)) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), w} : Nt.Res}; run : {En.Ensure(2n+k, arg, m, rg, g, G.One(y)) == Nt.Res.ret{Nt.Wd.none{}, w} : Nt.Res})), mj)

def check.of(+ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +r: Nat, +m: Words(), +top: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: Spots(),
  +held: Held(k, y, start, lim, o, g, end), +seen: Seen(o, z, gp, fl, ks, was, xs, r, m, top, cs), +four: Sp.Le(4n, o), +oz: Sp.Le(o, z), +te: Sp.Le(top, end), +out: W.Outside(ks, o, G.Most(g)), +ct: Sp.Le(Unto(dn, o), top), +exp: Late.exp(y, us, o, gp, a, top),
  ai: Aimed(ex, was, y, a, z, m, top), s: En.Ensured(y, 2n+k, Late(y, o, gp, a, top), m, Lm.Rest.regs(R.Places{start, lim, o}, Ga.Rest.after(o, Unto(dn, o), top, 0n, end, next)), g, G.One(y))) ->
  Ends(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, g, xs, a, us, After(us, z), G.Code.check(y), 2n+k, Ga.Ls(r, Sp.Tree.count(xs), a, 0n, o, Unto(dn, o)), Now(dn, start, lim, o, us, m, top, end, next, g), fs):
  (+fine, (+linked, (+asks, (+placed, (+eg, (+ez, (+ck, +hk))))))) = known
  (+h, (+end1, (+ok1, (+run, (+pg1, (+gr, (+up, alt))))))) = s
  +kn = {(fine, (linked, (asks, (placed, (eg, (ez, (ck, hk))))))) : Known(y, start, lim, o, z, gp, fs, us, ks, xs, a)}
  +mj = {major.stop(ex, dn, k, y, start, lim, o, z, gp, fl, ks, was, fs, us, xs, a, kn, r, m, top, cs, next, seen, four, oz, h, end1, held.later(k, y, start, lim, o, g, end, h, end1, held, pg1, gr, up), K.le.trans(top, end, end1, te, up), Gd.grown.most(ks, o, g, h, gr, out), ai) :
    Moved(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, h, xs, a, us, After(us, z), Major(dn, 2n+k, start, lim, o, fs, us, m, r, Sp.Tree.count(xs), a, top, end1, next, h))}
  check.alt(ex, dn, k, y, start, lim, o, z, gp, fl, ks, was, fs, us, xs, a, placed, linked, r, m, top, end, next, g, exp, h, end1, ok1, ct, gr, run, mj, alt)

# Reg.from and Reg.to come back, and the old space ends past the limit 0
def after.late(+ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +fl: Nt.Wd, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +n: Nat, +m: Words(), +hp: Nat, +top: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +es: {Nt.Wds.get(us, 4n) == Some{Nt.Wd.adr{start}} : May()},
  h: Ends(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, g, xs, a, us, After(us, z), G.Code.check(y), k, Ga.Ls(r, n, a, 0n, o, Unto(dn, o)), Now(dn, start, lim, o, us, m, top, end, next, g), fs)) ->
  Ends(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, g, xs, a, us, After(us, z), G.Code.after(y), k, Ga.Ls(r, n, a, 0n, o, Unto(dn, o)), G.Past(R.Places{start, lim, o}, us, m, hp, top, 0n, end, next, g), fs):
  (+e, (+ws, (run, more))) = h
  (e, (ws, ((Nt.Wd.adr{start}, (es, (Nt.Wd.adr{o}, ({==}, (Nt.Wd.adr{Unto(dn, o)}, ({==}, Inr{(O.lt.no(top, 0n, K.le.of_zero(top)), run)})))))), more)))

def after(+ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +r: Nat, +m: Words(), +hp: Nat, +top: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: Spots(),
  +held: Held(k, y, start, lim, o, g, end), +seen: Seen(o, z, gp, fl, ks, was, xs, r, m, top, cs), +four: Sp.Le(4n, o), +oz: Sp.Le(o, z), +te: Sp.Le(top, end), +out: W.Outside(ks, o, G.Most(g)), ai: Aimed(ex, was, y, a, z, m, top)) ->
  Ends(ex, dn, y, R.Places{start, lim, z}, fl, ks, was, g, xs, a, us, After(us, z), G.Code.after(y), 2n+k, Ga.Ls(r, Sp.Tree.count(xs), a, 0n, o, Unto(dn, o)), G.Past(R.Places{start, lim, o}, us, m, hp, top, 0n, end, next, g), fs):
  (+fine, (+linked, ((+few, (+asks, +ask)), (+placed, (+eg, (+ez, (+ck, +hk))))))) = known
  (+pg, (+ok, (+enough, (+pf, +sp)))) = held
  ((+fc, (+sz, +zt)), _) = seen
  +ot = {K.le.trans(o, z, top, oz, zt) : Sp.Le(o, top)}
  +ct = {K.le.trans(Unto(dn, o), o, top, unto.le(dn, o), ot) : Sp.Le(Unto(dn, o), top)}
  +exp = {late.exp(y, us, o, gp, a, top, end, En.cap.of(g, end, ok, pg), ask, Ga.fine.again(y, fine), te, ot, K.le.trans(gp, Nat.add(gp, Mk.Size(cs)), Nat.sub(top, o), K.le.add(gp, Mk.Size(cs)), sz), W.old.get(us, start, lim, o, placed), eg) : Late.exp(y, us, o, gp, a, top)}
  +rg = Lm.Rest.regs(R.Places{start, lim, o}, Ga.Rest.after(o, Unto(dn, o), top, 0n, end, next))
  +en = {Re.ensured.eng(2n+k, y, G.One(y), Fu.ensure(y, G.One(y), Sw.funs.self(y)), Mj.fine.grow(y, fine), Late(y, o, gp, a, top), m, rg, g, pg, ok, K.le.trans(2n+Hp.Eng.max(g), k, 2n+k, Mj.steps.max(g, k, enough), L.le.up(2n, k))) : En.Ensured(y, 2n+k, Late(y, o, gp, a, top), m, rg, g, G.One(y))}
  after.late(ex, dn, 2n+k, y, start, lim, o, z, fl, ks, was, fs, us, xs, a, r, Sp.Tree.count(xs), m, hp, top, end, next, g, G.get.start(us, R.Places{start, lim, o}, placed),
    check.of(ex, dn, k, y, start, lim, o, z, gp, fl, ks, was, fs, us, xs, a, (fine, (linked, ((few, (asks, ask)), (placed, (eg, (ez, (ck, hk))))))), r, m, top, end, next, g, cs, held, seen, four, oz, te, out, ct, exp, ai, en))

# The scan of the nursery
# -----------------------

def scanned(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  +before: Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old)) ->
  Lc.Scanned(2n+k, G.Scan.env(y, R.Places{start, lim, o}, hp, 0n, end, next, g), start, hp, r, Nat.add(Sp.Tree.count(xs), r), G.Need(new, Sp.Tree.count(xs), r), new, old, ks, xs, m, us, fs):
  (_, (+linked, (_, (+placed, (_, (_, (+ck, _))))))) = known
  ((+pg, (+ok, (+enough, _))), (((+four, +os), (+hr, (+oz, +zr))), ((+fn, (+fo, +ap)), (_, (+ee, (+hx, (_, +out))))))) = before
  +q = {R.Places{start, lim, o} : R.Places}
  +n = Sp.Tree.count(xs)
  +e1 = G.Need(new, n, r)
  +ex = {G.need.reach(q, hp, n, r, new, fn) : Sp.Le(e1, G.Reach(q, hp, n, r))}
  +e2 = {K.le.trans(e1, G.Reach(q, hp, n, r), end, ex, ee) : Sp.Le(e1, end)}
  +f0 = G.One(y)
  +self = Sw.funs.self(y)
  +sh = {Wr.fit.le(new, start, hp, fn) : Sp.Le(start, hp)}
  +or = {K.le.trans(o, z, r, oz, zr) : Sp.Le(o, r)}
  +most = Rm.end.most(g, end, ok, pg)
  +eh = {Equal.trans(Nat, Nat.add(Nat.sub(hp, start), start), Nat.add(start, Nat.sub(hp, start)), hp, K.add.comm(Nat.sub(hp, start), start), K.le.sub(start, hp, sh)) : {Nat.add(Nat.sub(hp, start), start) == hp : Nat}}
  +off = {(%eh : Sm.Spots.out(old, start, _, r); out.of(old, o, r, r, start, Nat.sub(hp, start), fo, ap, K.le.refl(r))) : Sm.Spots.out(old, start, hp, r)}
  +hm = {K.le.trans(hp, end, G.Most(g), K.le.trans(hp, r, end, hr, K.le.trans(r, G.Reach(q, hp, n, r), end, K.le.trans(r, Nat.add(n, r), G.Reach(q, hp, n, r), L.le.up(n, r), L.le.up(Nat.sub(hp, start), Nat.add(n, r))), ee)), most) : Sp.Le(hp, G.Most(g))}
  +fuel = L.lin([hp, e1, k, r, end], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}, [L.F{L.V{1n}, L.V{4n}}, L.F{L.P{L.C{4n}, L.V{4n}}, L.V{2n}}, L.F{L.V{0n}, L.V{3n}}], (e2, (Rm.enough.end(k, end, G.Most(g), enough, most), (hr, Unit{}))), {==})
  Lc.scan.lane(2n+k, G.Scan.env(y, q, hp, 0n, end, next, g), start, hp, r, Nat.add(n, r), e1, new, old, ks, xs, m, y, q, us, placed, fs, Lb.base(y, q, f0, fs, Lm.Room.fun(y), M.Major.fun(y), self, linked),
    (pg, (En.cap.of(g, end, ok, pg), (Fu.scan(y, f0, self), (Fu.move(y, f0, self), (Fu.copy(y, f0, self), Fu.follow(y, f0, self)))))), K.le.trans(4n, o, start, four, os), fn, hr, L.le.up(n, r),
    Sm.far.of(old, start, hp, r, e1, off), W.outside.far(ks, o, G.Most(g), start, hp, r, e1, out, os, or, hm, K.le.trans(e1, end, G.Most(g), e2, most)), ck, {==}, hx,
    K.le.refl(e1), (e2, fuel))

# the same with more cells that stay: the words ps, before the roots and outside of the nursery
def scanned.more(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  +before: Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +ps: Spots(), +cp: Sh.Cells(ps), +op: Sm.Spots.out(ps, start, hp, r)) ->
  Lc.Scanned(2n+k, G.Scan.env(y, R.Places{start, lim, o}, hp, 0n, end, next, g), start, hp, r, Nat.add(Sp.Tree.count(xs), r), G.Need(new, Sp.Tree.count(xs), r), new, old, Kp.app(ks, ps), xs, m, us, fs):
  (_, (+linked, (_, (+placed, (_, (_, (+ck, _))))))) = known
  ((+pg, (+ok, (+enough, _))), (((+four, +os), (+hr, (+oz, +zr))), ((+fn, (+fo, +ap)), (_, (+ee, (+hx, (_, +out))))))) = before
  +q = {R.Places{start, lim, o} : R.Places}
  +n = Sp.Tree.count(xs)
  +e1 = G.Need(new, n, r)
  +ex = {G.need.reach(q, hp, n, r, new, fn) : Sp.Le(e1, G.Reach(q, hp, n, r))}
  +e2 = {K.le.trans(e1, G.Reach(q, hp, n, r), end, ex, ee) : Sp.Le(e1, end)}
  +f0 = G.One(y)
  +self = Sw.funs.self(y)
  +sh = {Wr.fit.le(new, start, hp, fn) : Sp.Le(start, hp)}
  +or = {K.le.trans(o, z, r, oz, zr) : Sp.Le(o, r)}
  +most = Rm.end.most(g, end, ok, pg)
  +eh = {Equal.trans(Nat, Nat.add(Nat.sub(hp, start), start), Nat.add(start, Nat.sub(hp, start)), hp, K.add.comm(Nat.sub(hp, start), start), K.le.sub(start, hp, sh)) : {Nat.add(Nat.sub(hp, start), start) == hp : Nat}}
  +off = {(%eh : Sm.Spots.out(old, start, _, r); out.of(old, o, r, r, start, Nat.sub(hp, start), fo, ap, K.le.refl(r))) : Sm.Spots.out(old, start, hp, r)}
  +hm = {K.le.trans(hp, end, G.Most(g), K.le.trans(hp, r, end, hr, K.le.trans(r, G.Reach(q, hp, n, r), end, K.le.trans(r, Nat.add(n, r), G.Reach(q, hp, n, r), L.le.up(n, r), L.le.up(Nat.sub(hp, start), Nat.add(n, r))), ee)), most) : Sp.Le(hp, G.Most(g))}
  +fuel = L.lin([hp, e1, k, r, end], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}, [L.F{L.V{1n}, L.V{4n}}, L.F{L.P{L.C{4n}, L.V{4n}}, L.V{2n}}, L.F{L.V{0n}, L.V{3n}}], (e2, (Rm.enough.end(k, end, G.Most(g), enough, most), (hr, Unit{}))), {==})
  Lc.scan.lane(2n+k, G.Scan.env(y, q, hp, 0n, end, next, g), start, hp, r, Nat.add(n, r), e1, new, old, Kp.app(ks, ps), xs, m, y, q, us, placed, fs, Lb.base(y, q, f0, fs, Lm.Room.fun(y), M.Major.fun(y), self, linked),
    (pg, (En.cap.of(g, end, ok, pg), (Fu.scan(y, f0, self), (Fu.move(y, f0, self), (Fu.copy(y, f0, self), Fu.follow(y, f0, self)))))), K.le.trans(4n, o, start, four, os), fn, hr, L.le.up(n, r),
    Sm.far.of(old, start, hp, r, e1, off), Lc.far.app(ks, ps, start, hp, r, e1, W.outside.far(ks, o, G.Most(g), start, hp, r, e1, out, os, or, hm, K.le.trans(e1, end, G.Most(g), e2, most)), Sm.far.of(ps, start, hp, r, e1, op)), Sh.cells.app(ks, ps, ck, cp), {==}, Sh.widen(xs, m, new, old, ks, Kp.app(ks, ps), Sh.sub.left(ks, ks, ps, Sh.sub.refl(ks)), Sp.At.list{r}, hx),
    K.le.refl(e1), (e2, fuel))

# The words ps stay in the scan
# -----------------------------

def Scan.at(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +us: Words(), +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +own: Spots(), +m2: Words(), +top: Nat) -> Data:
  +v = G.Scan.env(y, R.Places{start, lim, o}, hp, 0n, end, next, g)
  +n = Sp.Tree.count(xs)
  +z = Lc.Zone(start, hp, r, Nat.add(n, r), G.Need(new, n, r), new, own, xs, m)
  {Lc.Lane.scan(k, v, z, m, Nat.add(n, r), r, us, fs) == Nt.Res.ret{Nt.Wd.num{0n}, R.State.wide(Lk.Env.state(v, z, m2, top), us)} : Nt.Res}

def scan.mem(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +us: Words(), +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +own: Spots(), +m2: Words(), +top: Nat, +own3: Spots(), +m3: Words(), +top3: Nat,
  a: Scan.at(k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new, own, m2, top), b: Scan.at(k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new, own3, m3, top3)) -> {m3 == m2 : Words()}:
  +v = G.Scan.env(y, R.Places{start, lim, o}, hp, 0n, end, next, g)
  +n = Sp.Tree.count(xs)
  +z = Lc.Zone(start, hp, r, Nat.add(n, r), G.Need(new, n, r), new, own, xs, m)
  +q = Lc.Lane.scan(k, v, z, m, Nat.add(n, r), r, us, fs)
  Equal.trans(Words(), m3, Lc.Res.mem(q), m2, Equal.sym(Words(), Lc.Res.mem(q), m3, Equal.cong(Nt.Res, Words(), x => Lc.Res.mem(x), q, Nt.Res.ret{Nt.Wd.num{0n}, R.State.wide(Lk.Env.state(v, z, m3, top3), us)}, b)),
    Equal.cong(Nt.Res, Words(), x => Lc.Res.mem(x), q, Nt.Res.ret{Nt.Wd.num{0n}, R.State.wide(Lk.Env.state(v, z, m2, top), us)}, a))

def Sames(ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +us: Words(), +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots()) -> Data:
  match ex:
    case Lm.Aim{_, +ps, _}:
      Hp.Ex(Spots(), own => Hp.Ex(Words(), m2 => Hp.Ex(Nat, top => Sp.And(Scan.at(k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new, own, m2, top), Hp.Spots.same(ps, m, m2)))))

# f is that the old space, with the n roots at r behind it, may be so short; the words ps are before the roots, and none is in the nursery
def Stopping(ex: Lm.Aim, +y: Rt.Layout, +a: Nat, +z: Nat, +start: Nat, +hp: Nat, +r: Nat, +n: Nat) -> Data:
  match ex:
    case Lm.Aim{+f, +ps, _}:
      Sp.And(Hp.Ex(Nat, t => Sp.And({f == M.Near(y, a, t, z) : Bool}, Sp.Le(t, Nat.add(n, r)))), Sp.And(Sh.Cells(ps), Sm.Spots.out(ps, start, hp, r)))

def aimed.of(ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +us: Words(), +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +a: Nat, +z: Nat, +own: Spots(), +m2: Words(), +top: Nat, +nt: Sp.Le(Nat.add(Sp.Tree.count(xs), r), top),
  +run: Scan.at(k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new, own, m2, top), pre: Stopping(ex, y, a, z, start, hp, r, Sp.Tree.count(xs)), two: Sames(ex, k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new)) -> Aimed(ex, Lm.Was{m, r, 0n}, y, a, z, m2, top):
  match ex pre two:
    case Lm.Aim{+f, +ps, _} Tuple{Tuple{+t, Tuple{ef, +tn}}, _} Tuple{+own3, Tuple{+m3, Tuple{+top3, Tuple{+run3, +sm}}}}:
      ((t, (ef, K.le.trans(t, Nat.add(Sp.Tree.count(xs), r), top, tn, nt))), (%scan.mem(k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new, own, m2, top, own3, m3, top3, run, run3) : Hp.Spots.same(ps, m, _); sm))

# what Rt.gather does then
def Gathered(+ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +fl: Nt.Wd, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng) -> Data:
  Moved(ex, dn, y, R.Places{start, lim, z}, fl, ks, Lm.Was{m, r, 0n}, g, xs, a, us, After(us, z), Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lm.St(m, G.Gather.regs(R.Places{start, lim, o}, o, Unto(dn, o), hp, Nat.add(Sp.Tree.count(xs), r), 0n, end, next), g, us), fs))

def gathered(+ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +fl: Nt.Wd, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.gather()}) == Some{G.Gather.fun(y)} : Maybe<&2, Nt.Fun>},
  +es: {Nt.Wds.get(us, 4n) == Some{Nt.Wd.adr{start}} : May()}, +m2: Words(), +top2: Nat, +run: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{r}], G.Past(R.Places{start, lim, o}, us, m, hp, Nat.add(Sp.Tree.count(xs), r), 0n, end, next, g), fs) == Nt.Res.ret{Nt.Wd.num{0n}, G.Past(R.Places{start, lim, o}, us, m2, hp, top2, 0n, end, next, g)} : Nt.Res},
  h: Ends(ex, dn, y, R.Places{start, lim, z}, fl, ks, Lm.Was{m, r, 0n}, g, xs, a, us, After(us, z), G.Code.after(y), k, Ga.Ls(r, Sp.Tree.count(xs), a, 0n, o, Unto(dn, o)), G.Past(R.Places{start, lim, o}, us, m2, hp, top2, 0n, end, next, g), fs)) -> Gathered(ex, dn, 1n+k, y, start, lim, o, z, fl, ks, fs, us, xs, a, r, m, hp, end, next, g):
  (+e, (+ws, (rest, more))) = h
  +q = {R.Places{start, lim, o} : R.Places}
  (e, (ws, (D.fun.run(G.Gather.fun(y), k, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lm.St(m, G.Gather.regs(q, o, Unto(dn, o), hp, Nat.add(Sp.Tree.count(xs), r), 0n, end, next), g, us), fs, R.Res.wide(Rm.Got.res(e), ws), found, {==},
    (Nt.Wd.adr{o}, ({==}, (Nt.Wd.adr{Unto(dn, o)}, ({==}, (Nt.Wd.adr{start}, (es, (Nt.Wd.adr{hp}, ({==}, ([Nt.Wd.adr{r}], (Nt.Wd.num{0n}, (G.Past(q, us, m2, hp, top2, 0n, end, next, g), ({==}, (run, rest)))))))))))))), more)))

def gather.of(+ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  +before: Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old),
  +pre: Stopping(ex, y, a, z, start, hp, r, Sp.Tree.count(xs)), two: Sames(ex, 2n+k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new), s: Lc.Scanned(2n+k, G.Scan.env(y, R.Places{start, lim, o}, hp, 0n, end, next, g), start, hp, r, Nat.add(Sp.Tree.count(xs), r), G.Need(new, Sp.Tree.count(xs), r), new, old, ks, xs, m, us, fs)) ->
  Gathered(ex, dn, 3n+k, y, start, lim, o, z, fl, ks, fs, us, xs, a, r, m, hp, end, next, g):
  (_, (+linked, (_, (+placed, (_, (_, (_, +hk))))))) = known
  (+held, (((+four, +os), (+hr, (+oz, +zr))), ((+fn, (+fo, +ap)), (+sz, (+ee, (_, (+wf, +out))))))) = before
  (+js, ((+cj, (+cl, +sj)), (+m2, (+top, (+ns, (+zs, (+run, ((+wl, (+hx2, (_, (+fit, (_, (+tens, (_, (_, +went)))))))), (+sm, _))))))))) = s
  +q = {R.Places{start, lim, o} : R.Places}
  +n = Sp.Tree.count(xs)
  +te = {K.le.trans(top, G.Need(new, n, r), end, tens, K.le.trans(G.Need(new, n, r), G.Reach(q, hp, n, r), end, G.need.reach(q, hp, n, r, new, fn), ee)) : Sp.Le(top, end)}
  +or = {K.le.trans(o, z, r, oz, zr) : Sp.Le(o, r)}
  +nt = {Wr.fit.le(ns, Nat.add(n, r), top, fit) : Sp.Le(Nat.add(n, r), top)}
  +rt = {K.le.trans(r, Nat.add(n, r), top, L.le.up(n, r), nt) : Sp.Le(r, top)}
  +cs = Kp.app(ns, old)
  +fc = {fit.app(ns, old, o, r, Nat.add(n, r), top, fit, fo, L.le.up(n, r)) : Sp.Spots.fit(cs, o, top)}
  +see = {M.sees.of(xs, m, m2, cs, js, ks, r, cj, cl, sj, hk, M.high.fit(cs, o, top, four, fc), sm, (%Equal.sym(Spots(), Kp.app(cs, js), Kp.app(ns, Kp.app(old, js)), K.app.assoc(Sp.Spot, ns, old, js)) : Sp.Holds.list(xs, m2, Nil{}, _, r); hx2)) : Sh.Sees.list(xs, m2, Nil{}, cs, ks, r)}
  +seen = {((fc, (room.cells(gp, old, ns, o, r, n, top, or, sz, fit, K.le.trans(o, r, top, or, rt)), K.le.trans(z, r, top, zr, rt))), (see, (Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fl, Lws.flat(m2, Lws.Low{m, 2n}, wl), wf), ((K.le.of_zero(r), (sm, went)), nt)))) : Seen(o, z, gp, fl, ks, Lm.Was{m, r, 0n}, xs, r, m2, top, cs)}
  gathered(ex, dn, 2n+k, y, start, lim, o, z, fl, ks, fs, us, xs, a, r, m, hp, end, next, g, G.found.gather(y, fs, M.Major.fun(y), linked), G.get.start(us, q, placed), m2, top, run,
    after(ex, dn, k, y, start, lim, o, z, gp, fl, ks, Lm.Was{m, r, 0n}, fs, us, xs, a, known, r, m2, hp, top, end, next, g, cs, held, seen, four, oz, te, out, aimed.of(ex, 2n+k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new, a, z, Kp.app(old, js), m2, top, nt, run, pre, two)))

# LEMMA: what Rt.gather does in a stop, also before a sweep of the arrays (dn)
def sames.of(+ps: Spots(), +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  s: Lc.Scanned(2n+k, G.Scan.env(y, R.Places{start, lim, o}, hp, 0n, end, next, g), start, hp, r, Nat.add(Sp.Tree.count(xs), r), G.Need(new, Sp.Tree.count(xs), r), new, old, Kp.app(ks, ps), xs, m, us, fs)) ->
  Hp.Ex(Spots(), own => Hp.Ex(Words(), m2 => Hp.Ex(Nat, top => Sp.And(Scan.at(2n+k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new, own, m2, top), Hp.Spots.same(ps, m, m2))))):
  (+js, (_, (+m2, (+top, (_, (_, (run, (_, ((sm, _), _))))))))) = s
  (Kp.app(old, js), (m2, (top, (run, Lc.same.right(ks, ps, m, m2, sm)))))

def sames(ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  +before: Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), pre: Stopping(ex, y, a, z, start, hp, r, Sp.Tree.count(xs))) -> Sames(ex, 2n+k, y, start, lim, o, us, fs, xs, r, m, hp, end, next, g, new):
  match ex pre:
    case Lm.Aim{_, +ps, _} Tuple{_, Tuple{+cp, +op}}:
      sames.of(ps, k, y, start, lim, o, ks, us, fs, xs, r, m, hp, end, next, g, new, old, scanned.more(k, y, start, lim, o, z, gp, fl, ks, fs, us, xs, a, known, r, m, hp, end, next, g, new, old, before, ps, cp, op))

def gather.stop(+ex: Lm.Aim, +dn: Bool, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  +before: Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +pre: Stopping(ex, y, a, z, start, hp, r, Sp.Tree.count(xs))) -> Gathered(ex, dn, 3n+k, y, start, lim, o, z, fl, ks, fs, us, xs, a, r, m, hp, end, next, g):
  gather.of(ex, dn, k, y, start, lim, o, z, gp, fl, ks, fs, us, xs, a, known, r, m, hp, end, next, g, new, old, before, pre, sames(ex, k, y, start, lim, o, z, gp, fl, ks, fs, us, xs, a, known, r, m, hp, end, next, g, new, old, before, pre), scanned(k, y, start, lim, o, z, gp, fl, ks, fs, us, xs, a, known, r, m, hp, end, next, g, new, old, before))

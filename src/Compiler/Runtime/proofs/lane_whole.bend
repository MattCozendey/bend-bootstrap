# collector of a lane: Major.code, the whole function
# ===================================================
#
# The run of lane_major.bend from the copy of the roots on, and then from its start.

import Base
import ../../../Shared/proofs/kit.bend as K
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
import ./gc_list.bend as Li
import ./gc_copy.bend as Cp
import ./gc_sim.bend as Sm
import ./gc_look.bend as Lk
import ./gc_all.bend as Al
import ./gc_lows.bend as Lws
import ./gc_done.bend as Dn
import ./gc_low.bend as Lw
import ./gc_slide.bend as Sl
import ./gc_marks.bend as Mk
import ./gc_young.bend as Yo
import ./gc_funs.bend as Fu
import ./gc_ensure.bend as En
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_major.bend as Mj
import ./lane_regs.bend as R
import ./lane_base.bend as Lb
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_slide.bend as Ls
import ./lane_down.bend as Dl
import ./lane_major.bend as M
import ./gc_went.bend as Gw
import ../../../Shared/proofs/nums.bend as Nu

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# Programs
# --------

# the functions of a lane, with the repaired Room and Major
def Funs(+y: Rt.Layout) -> List<&2, Nt.Fun>:
  Lb.Lane.funs(y, Lm.Room.fun(y), M.Major.fun(y))

# fs is the program of a lane, and f0 the one with the runtime for one lane
def Linked(+y: Rt.Layout, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(Sp.Funs.in(Rt.Runtime.funs.of(y), f0), Sp.Funs.in(Funs(y), fs))

def found.room(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, new: Sp.Funs.in(Funs(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Lm.Room.fun(y)} : Maybe<&2, Nt.Fun>}:
  Fu.find(Funs(y), 16n, Lm.Room.fun(y), fs, new, {==})

def found.major(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, new: Sp.Funs.in(Funs(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.major()}) == Some{M.Major.fun(y)} : Maybe<&2, Nt.Fun>}:
  Fu.find(Funs(y), 17n, M.Major.fun(y), fs, new, {==})

def found.slide(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, new: Sp.Funs.in(Funs(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Ls.Slide.fun()} : Maybe<&2, Nt.Fun>}:
  Fu.find(Funs(y), 12n, Ls.Slide.fun(), fs, new, {==})

def eight(+m: Words(), rg: Sp.Regs, +g: Hp.Eng) -> R.Eight(Hp.State.of(m, rg, g)):
  match rg:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

# a function that names no place does in a lane what it does in f0
def lane.run(+u: Nat, +k: Nat, +ws: Words(), +m: Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Words(), +q: R.Places, +placed: R.Placed(us, q), +y: Rt.Layout, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +linked: Linked(y, f0, fs), in: {R.Nats.has(Lb.Base.funs(), u) == True{} : Bool}) ->
  {Sp.Fn.run(k, Nt.Fn.rt{u}, ws, Lm.St(m, rg, g, us), fs) == R.Res.wide(Sp.Fn.run(k, Nt.Fn.rt{u}, ws, Hp.State.of(m, rg, g), f0), us) : Nt.Res}:
  (+old, +new) = linked
  R.same(u, k, ws, Hp.State.of(m, rg, g), eight(m, rg, g), y, q, us, placed, Lb.Base.funs(), f0, fs, Lb.base(y, q, f0, fs, Lm.Room.fun(y), M.Major.fun(y), old, new), in)

# with what it gives there
def lane.ret(+u: Nat, +k: Nat, +ws: Words(), +m: Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Words(), +q: R.Places, +placed: R.Placed(us, q), +y: Rt.Layout, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +linked: Linked(y, f0, fs), in: {R.Nats.has(Lb.Base.funs(), u) == True{} : Bool},
  +r: Nt.Res, e: {Sp.Fn.run(k, Nt.Fn.rt{u}, ws, Hp.State.of(m, rg, g), f0) == r : Nt.Res}) -> {Sp.Fn.run(k, Nt.Fn.rt{u}, ws, Lm.St(m, rg, g, us), fs) == R.Res.wide(r, us) : Nt.Res}:
  %e : {Sp.Fn.run(k, Nt.Fn.rt{u}, ws, Lm.St(m, rg, g, us), fs) == R.Res.wide(_, us) : Nt.Res}
  lane.run(u, k, ws, m, rg, g, us, q, placed, y, f0, fs, linked, in)

# The memory of other lanes
# -------------------------

# each shown cell ends at lo or below, or starts at hi or later
def Outside(ks: Spots(), +lo: Nat, +hi: Nat) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +k}, rest}:
      Sp.And(Sp.Alt(Sp.Le(Nat.add(k, a), lo), Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(hi, a), {Nt.Nat.fits(a) == True{} : Bool}))), Outside(rest, lo, hi))

def outside.one(+a: Nat, +k: Nat, +lo: Nat, +hi: Nat, +b: Nat, +t: Nat, +at: Nat, +ens: Nat, h: Sp.Alt(Sp.Le(Nat.add(k, a), lo), Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(hi, a), {Nt.Nat.fits(a) == True{} : Bool}))), +lb: Sp.Le(lo, b), +la: Sp.Le(lo, at), +th: Sp.Le(t, hi), +eh: Sp.Le(ens, hi)) ->
  Sp.And(Sp.Alt(Sp.Le(Nat.add(k, a), b), Sp.Le(t, a)), Sp.Alt(Sp.Le(Nat.add(k, a), at), Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(ens, a), {Nt.Nat.fits(a) == True{} : Bool})))):
  match h:
    case Inl{+e}:
      (Inl{K.le.trans(Nat.add(k, a), lo, b, e, lb)}, Inl{K.le.trans(Nat.add(k, a), lo, at, e, la)})
    case Inr{(o, (+e, f))}:
      (Inr{K.le.trans(t, hi, a, th, e)}, Inr{(o, (K.le.trans(ens, hi, a, eh, e), f))})

def far.con(+a: Nat, +k: Nat, +rest: Spots(), +b: Nat, +t: Nat, +at: Nat, +ens: Nat, h: Sp.And(Sp.Alt(Sp.Le(Nat.add(k, a), b), Sp.Le(t, a)), Sp.Alt(Sp.Le(Nat.add(k, a), at), Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(ens, a), {Nt.Nat.fits(a) == True{} : Bool})))),
  g: Sm.Spots.far(rest, b, t, at, ens)) -> Sm.Spots.far(Con{Sp.Spot{a, k}, rest}, b, t, at, ens):
  (x, z) = h
  (x, (z, g))

def outside.far(ks: Spots(), +lo: Nat, +hi: Nat, +b: Nat, +t: Nat, +at: Nat, +ens: Nat, h: Outside(ks, lo, hi), +lb: Sp.Le(lo, b), +la: Sp.Le(lo, at), +th: Sp.Le(t, hi), +eh: Sp.Le(ens, hi)) -> Sm.Spots.far(ks, b, t, at, ens):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{e, f}:
      far.con(a, k, rest, b, t, at, ens, outside.one(a, k, lo, hi, b, t, at, ens, e, lb, la, th, eh), outside.far(rest, lo, hi, b, t, at, ens, f, lb, la, th, eh))

def outside.has(ks: Spots(), +lo: Nat, +hi: Nat, +a: Nat, +k: Nat, h: Outside(ks, lo, hi), g: Sp.Spots.has(ks, a, k)) -> Sp.Alt(Sp.Le(Nat.add(k, a), lo), Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(hi, a), {Nt.Nat.fits(a) == True{} : Bool}))):
  match ks h g:
    case Nil{} _ g0:
      match g0:
    case Con{Sp.Spot{+c, +j}, _} Tuple{e, _} Inl{Tuple{f, u}}:
      %f : Sp.Alt(Sp.Le(Nat.add(k, _), lo), Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(hi, _), {Nt.Nat.fits(_) == True{} : Bool})))
      %u : Sp.Alt(Sp.Le(Nat.add(_, c), lo), Sp.And(Sp.Le(1n, _), Sp.And(Sp.Le(hi, c), {Nt.Nat.fits(c) == True{} : Bool})))
      e
    case Con{Sp.Spot{_, _}, rest} Tuple{_, t} Inr{g0}:
      outside.has(rest, lo, hi, a, k, t, g0)

def outside.sub(js: Spots(), +ks: Spots(), +lo: Nat, +hi: Nat, +h: Outside(ks, lo, hi), s: Sh.Sub(js, ks)) -> Outside(js, lo, hi):
  match js s:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, rest} Tuple{g, t}:
      (outside.has(ks, lo, hi, a, k, h, g), outside.sub(rest, ks, lo, hi, h, t))

def far.app(ps: Spots(), +qs: Spots(), +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, a: Sm.Spots.far(ps, lo, hi, at, ens), b: Sm.Spots.far(qs, lo, hi, at, ens)) -> Sm.Spots.far(Kp.app(ps, qs), lo, hi, at, ens):
  match ps a:
    case Nil{} _:
      b
    case Con{Sp.Spot{_, _}, rest} Tuple{e, Tuple{f, t}}:
      (e, (f, far.app(rest, qs, lo, hi, at, ens, t, b)))

def apart.app(ps: Spots(), +qs: Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(ps, a, n), g: Hp.Spots.apart(qs, a, n)) -> Hp.Spots.apart(Kp.app(ps, qs), a, n):
  match ps h:
    case Nil{} _:
      g
    case Con{Sp.Spot{_, _}, rest} Tuple{e, t}:
      (e, apart.app(rest, qs, a, n, t, g))

# what the cells ps, or only the last ones ks, keep
def keeps.last(+ps: Spots(), +ks: Spots(), +m: Words(), +n: Words(), k: Hp.Keeps(m, Nil{}, Kp.app(ps, ks), n, Nil{}, Kp.app(ps, ks))) -> Sh.Stays(ks, m, n):
  (_, (s, (_, (_, b)))) = k
  (Kp.same.app(ps, ks, m, n, s), b)

def keeps.all(+ks: Spots(), +m: Words(), +n: Words(), k: Hp.Keeps(m, Nil{}, ks, n, Nil{}, ks)) -> Sh.Stays(ks, m, n):
  (_, (s, (_, (_, b)))) = k
  (s, b)

# The copy of the roots
# ---------------------

# the cells ks and the lane's own cells cs are not where the roots go
def copied.keeps(+m: Words(), +cs: Spots(), +ks: Spots(), +n: Nat, +r: Nat, +t: Nat, +o: Nat, +b: Nat, +hi: Nat, +ages: Sp.Spots.aged(cs, o, t, b), +out: Outside(ks, o, hi), +four: Sp.Le(4n, t), +ot: Sp.Le(o, t), +nt: Sp.Le(Nat.add(n, t), hi)) ->
  Hp.Keeps(m, Nil{}, Kp.app(cs, ks), Cp.Copied(n, m, r, t), Nil{}, Kp.app(cs, ks)):
  +ws = Hp.Mem.words(n, m, r)
  +k = List.length(&2, Nt.Wd, ws)
  +kt = {(%Equal.sym(Nat, k, n, Li.len.words(n, m, r)) : Sp.Le(Nat.add(_, t), hi); nt) : Sp.Le(Nat.add(k, t), hi)}
  Hp.put(m, Nil{}, Kp.app(cs, ks), ws, t, four, Unit{}, apart.app(cs, ks, t, k, Wr.aged.above(cs, o, t, b, ages, t, k, K.le.refl(t)),
    Sm.far.apart(ks, t, t, t, hi, outside.far(ks, o, hi, t, t, t, hi, out, ot, ot, K.le.trans(t, Nat.add(k, t), hi, L.le.up(k, t), kt), K.le.refl(hi)), t, k, K.le.refl(t), kt)))

# each pointer that the roots reach is the one that it was
def copied.went(+xs: Sp.Tree, +m: Words(), +cs: Spots(), +ks: Spots(), +r: Nat, +t: Nat, +o: Nat, +b: Nat, +hi: Nat, +ages: Sp.Spots.aged(cs, o, t, b), +out: Outside(ks, o, hi), +four: Sp.Le(4n, t), +ot: Sp.Le(o, t), +nt: Sp.Le(Nat.add(Sp.Tree.count(xs), t), hi), +c: Sh.Cells(ks),
  +see: Sh.Sees.list(xs, m, Nil{}, cs, ks, r)) -> Gw.Went(xs, m, r, Cp.Copied(Sp.Tree.count(xs), m, r, t), t):
  +n = Sp.Tree.count(xs)
  +m1 = Cp.Copied(n, m, r, t)
  Gw.kept(xs, m, m1, Kp.app(cs, ks), r, t, copied.keeps(m, cs, ks, n, r, t, o, b, hi, ages, out, four, ot, nt), Li.words.put(n, m, r, m, t), Sh.sees.gc(xs, m, Nil{}, cs, ks, c, Sp.At.list{r}, see))

# what the roots see at t: the cells that move are the young ones
def copied.sees(+xs: Sp.Tree, +m: Words(), +cs: Spots(), +js: Spots(), +r: Nat, +t: Nat, +o: Nat, +b: Nat, +hi: Nat, +ages: Sp.Spots.aged(cs, o, t, b), +out: Outside(js, o, hi), +fo: Sp.Le(4n, o), +ot: Sp.Le(o, t), +nt: Sp.Le(Nat.add(Sp.Tree.count(xs), t), hi),
  +c: Sh.Cells(js), +hj: Sh.High(js), cl: Sh.Closed(js, js, Cp.Copied(Sp.Tree.count(xs), m, r, t)), +see: Sh.Sees.list(xs, m, Nil{}, cs, js, r)) -> Sh.Sees.list(xs, Cp.Copied(Sp.Tree.count(xs), m, r, t), Yo.Young(cs), Yo.Under(cs), js, t):
  +n = Sp.Tree.count(xs)
  +m1 = Cp.Copied(n, m, r, t)
  +ys = Yo.Young(cs)
  +rest = Yo.Under(cs)
  +fy = Yo.parts.young(cs, o, t, b, ages)
  +shut = Yo.parts.under(cs, o, t, b, ages)
  +ob = L.fst(Sp.Le(o, b), Sp.Le(b, t), Wr.aged.from(cs, o, t, b, ages))
  +four = K.le.trans(4n, o, t, fo, ot)
  +hc = {(%Yo.parts.app(cs) : Sh.High(_); M.high.app(ys, rest, M.high.fit(ys, b, t, K.le.trans(4n, o, b, fo, ob), fy), M.high.shut(rest, o, b, fo, shut))) : Sh.High(cs)}
  +gc = Li.list.put(xs, m, Nil{}, Kp.app(cs, js), r, m1, Nil{}, Kp.app(cs, js), t, copied.keeps(m, cs, js, n, r, t, o, b, hi, ages, out, four, ot, nt), Li.words.put(n, m, r, m, t), Sh.sees.gc(xs, m, Nil{}, cs, js, c, Sp.At.list{r}, see))
  +sc = Sh.gc.sees(xs, m1, cs, js, c, cl, M.high.app(cs, js, hc, hj), hj, Sp.At.list{t}, gc)
  Sh.turn(xs, m1, ys, rest, js, o, b, t, fy, shut, Sp.At.list{t}, (%Equal.sym(Spots(), Kp.app(ys, rest), cs, Yo.parts.app(cs)) : Sh.Sees.list(xs, m1, Nil{}, _, js, t); sc : Sh.Sees.list(xs, m1, Nil{}, Kp.app(ys, rest), js, t)))

# The scan
# --------

def Res.mem(r: Nt.Res) -> Words():
  match r:
    case Nt.Res.ret{_, Nt.State{m, _, _, _, _}}:
      m
    case _:
      Nil{}

# the scan of a lane, from the memory m1 to m2
def Scanned(+k: Nat, +start: Nat, +lim: Nat, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: Words(), +fs: List<&2, Nt.Fun>, +ys: Spots(), +old: Spots(), +ks: Spots(), +xs: Sp.Tree, +fl: Nt.Wd, +m1: Words()) -> Data:
  +base = Nat.add(Sp.Tree.count(xs), t)
  Hp.Ex(Words(), m2 => Hp.Ex(Nat, top => Hp.Ex(Spots(), ns => Hp.Ex(Sp.Tree, zs =>
    Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{t}], Lm.St(m1, M.Regs.major(start, lim, b, t, base, full, end, next), g, us), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g, us)} : Nt.Res},
      Sp.And(Dn.Heap.new(M.Zone.of(b, t, ys, old, xs, fl, m1), m2, top, ns, zs), Sp.And(Sh.Stays(ks, m1, m2), Sp.Le(top, Nat.add(Sp.Tree.words(xs), base)))))))))

# the scan with the shown cells that the roots need, and the same one with all of them: the memory is the same
def two.scans(+k: Nat, +start: Nat, +lim: Nat, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: Words(), +fs: List<&2, Nt.Fun>, +f0: List<&2, Nt.Fun>, +ys: Spots(), +rest: Spots(), +old: Spots(), +ks: Spots(), +xs: Sp.Tree, +fl: Nt.Wd, +m1: Words(),
  one: Al.All(Lk.Env{start, lim, full, end, next, g, f0, end}, M.Zone.of(b, t, ys, old, xs, fl, m1), k, m1), two: Al.All(Lk.Env{start, lim, full, end, next, g, f0, end}, M.Zone.of(b, t, ys, Kp.app(rest, ks), xs, fl, m1), k, m1),
  wide: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{t}], Lm.St(m1, M.Regs.major(start, lim, b, t, Nat.add(Sp.Tree.count(xs), t), full, end, next), g, us), fs) ==
    R.Res.wide(Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{t}], Hp.State.of(m1, M.Regs.major(start, lim, b, t, Nat.add(Sp.Tree.count(xs), t), full, end, next), g), f0), us) : Nt.Res}) ->
  Scanned(k, start, lim, b, t, full, end, next, g, us, fs, ys, old, ks, xs, fl, m1):
  (+m2, (+top, (+ns, (+zs, (+run1, (new, le)))))) = one
  (+m3, (+top3, (_, (_, (+run2, (new2, _)))))) = two
  (_, (_, (_, (_, (_, (_, (_, (keep, _)))))))) = new2
  +n = Sp.Tree.count(xs)
  +s0 = Hp.State.of(m1, M.Regs.major(start, lim, b, t, Nat.add(n, t), full, end, next), g)
  +r0 = {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{t}], s0, f0) : Nt.Res}
  +r2 = {Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g)} : Nt.Res}
  +r3 = {Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m3, M.Regs.major(start, lim, b, t, top3, full, end, next), g)} : Nt.Res}
  +em = {Equal.cong(Nt.Res, Words(), r => Res.mem(r), r3, r2, Equal.trans(Nt.Res, r3, r0, r2, Equal.sym(Nt.Res, r0, r3, run2), run1)) : {m3 == m2 : Words()}}
  (m2, (top, (ns, (zs, (Equal.trans(Nt.Res, Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{t}], Lm.St(m1, M.Regs.major(start, lim, b, t, Nat.add(n, t), full, end, next), g, us), fs), R.Res.wide(r0, us), R.Res.wide(r2, us), wide, Equal.cong(Nt.Res, Nt.Res, r => R.Res.wide(r, us), r0, r2, run1)),
    (new, ((%em : Sh.Stays(ks, m1, _); keeps.last(rest, ks, m1, m3, keep)), le)))))))

# one scan of the old program
def one.scan(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +f0: List<&2, Nt.Fun>, +old: Sp.Funs.in(Rt.Runtime.funs.of(y), f0), +ys: Spots(), +rest: Spots(), +ps: Spots(), +xs: Sp.Tree, +fl: Nt.Wd, +m1: Words(),
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +o: Nat, +hi: Nat, +fo: Sp.Le(4n, o), +ob: Sp.Le(o, b), +bt: Sp.Le(b, t), +eh: Sp.Le(end, hi), +fy: Sp.Spots.fit(ys, b, t), +shut: Yo.Shut(rest, o, b), +out: Outside(ps, o, hi), +cp: Sh.Cells(ps),
  +see: Sh.Sees.list(xs, m1, ys, rest, ps, t), +f1: {Nt.Mem.get(m1, Nt.Flat.at()) == fl : Nt.Wd}, +he: Sp.Le(Nat.add(Mk.Size(ys), Nat.add(Sp.Tree.count(xs), t)), end), +fuel: Sp.Le(2n+Nat.add(t, Nat.add(Mk.Size(ys), Nat.add(Sp.Tree.count(xs), t))), Nat.add(k, t))) ->
  Al.All(Lk.Env{start, lim, full, end, next, g, f0, end}, M.Zone.of(b, t, ys, Kp.app(rest, ps), xs, fl, m1), k, m1):
  +n = Sp.Tree.count(xs)
  +ens = Nat.add(Mk.Size(ys), Nat.add(n, t))
  +te = K.le.trans(t, ens, end, K.le.trans(t, Nat.add(n, t), ens, L.le.up(n, t), L.le.up(Mk.Size(ys), Nat.add(n, t))), he)
  +fr = far.app(rest, ps, b, t, t, ens, Sm.far.of(rest, b, t, t, ens, Yo.shut.out(rest, o, b, b, t, t, shut, K.le.refl(b), bt)), outside.far(ps, o, hi, b, t, t, ens, out, ob, K.le.trans(o, b, t, ob, bt), K.le.trans(t, end, hi, te, eh), K.le.trans(ens, end, hi, he, eh)))
  Al.scan.all(k, Lk.Env{start, lim, full, end, next, g, f0, end}, M.Zone.of(b, t, ys, Kp.app(rest, ps), xs, fl, m1), m1, (pg, (c, (Fu.scan(y, f0, old), (Fu.move(y, f0, old), (Fu.copy(y, f0, old), Fu.follow(y, f0, old)))))),
    ((K.le.trans(4n, o, b, fo, ob), K.le.trans(2n, 4n, b, {==}, K.le.trans(4n, o, b, fo, ob))), (fy, ((K.le.refl(t), fr), L.le.up(n, t)))), ((Lws.refl(m1, 2n, {==}), {==}), ({==}, (Sh.sees.gc(xs, m1, ys, rest, ps, cp, Sp.At.list{t}, see), K.le.refl(ens)))), (he, fuel))

# The slide
# ---------

# after the scan: no cell that stays points to one that moves
def before.slide(+ws: Sp.Tree, +m1: Words(), +m2: Words(), +ns: Spots(), +rest: Spots(), +js: Spots(), +ks: Spots(), +o: Nat, +b: Nat, +t: Nat, +base: Nat, +top: Nat, +fo: Sp.Le(4n, o), +ob: Sp.Le(o, b), +bt: Sp.Le(b, base), +fit: Sp.Spots.fit(ns, base, top), +shut: Yo.Shut(rest, o, b),
  +c: Sh.Cells(js), cl: Sh.Closed(js, js, m1), +s: Sh.Sub(js, ks), +hk: Sh.High(ks), st: Sh.Stays(ks, m1, m2), h: Sp.Holds.list(ws, m2, Nil{}, Kp.app(ns, Kp.app(rest, js)), t)) -> Sp.Holds.list(ws, m2, ns, Kp.app(rest, js), t):
  (+sa, bot) = st
  +sj = Sh.same.sub(js, ks, m1, m2, sa, s)
  +hj = Sh.high.sub(js, ks, hk, s)
  +own = Kp.app(ns, rest)
  +fb = K.le.trans(4n, o, b, fo, ob)
  +ho = M.high.app(ns, rest, M.high.fit(ns, base, top, K.le.trans(4n, b, base, fb, bt), fit), M.high.shut(rest, o, b, fo, shut))
  +see = Sh.gc.sees(ws, m2, own, js, c, Sh.closed.stay(js, js, m1, m2, (sj, bot), sj, cl), M.high.app(own, js, ho, hj), hj, Sp.At.list{t},
    (%Equal.sym(Spots(), Kp.app(own, js), Kp.app(ns, Kp.app(rest, js)), K.app.assoc(Sp.Spot, ns, rest, js)) : Sp.Holds.list(ws, m2, Nil{}, _, t); h))
  Sh.sees.gc(ws, m2, ns, rest, js, c, Sp.At.list{t}, Sh.turn(ws, m2, ns, rest, js, o, b, top, Lw.fit.down(ns, b, base, top, bt, fit), shut, Sp.At.list{t}, see))

# the slide of a lane, from the memory m2 to m3
def Slid(+k: Nat, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +b: Nat, +t: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: Words(), +fs: List<&2, Nt.Fun>, +ns: Spots(), +rest: Spots(), +js: Spots(), +ks: Spots(), +xs: Sp.Tree, +zs: Sp.Tree, +fl: Nt.Wd, +m2: Words()) -> Data:
  Hp.Ex(Words(), m3 => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.slide()}, [Nt.Wd.adr{t}, Nt.Wd.adr{M.Dest(z, b, o)}], Lm.St(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g, us), fs) ==
    Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m3, M.Regs.major(start, lim, b, t, top, full, end, next), g, us)} : Nt.Res}, M.Slid.is(z, o, b, t, ns, rest, js, ks, xs, zs, fl, m2, m3)))

def slid(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +b: Nat, +t: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: Words(), +fs: List<&2, Nt.Fun>, +ns: Spots(), +rest: Spots(), +js: Spots(), +ks: Spots(), +xs: Sp.Tree, +zs: Sp.Tree, +fl: Nt.Wd, +m2: Words(), +q: R.Places, +placed: R.Placed(us, q),
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Ls.Slide.fun()} : Maybe<&2, Nt.Fun>}, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +o2: Nat, +hi: Nat, +fd: Sp.Le(4n, M.Dest(z, b, o)), +od: Sp.Le(o, M.Dest(z, b, o)), +dt: Sp.Le(M.Dest(z, b, o), t), +te: Sp.Le(top, end), +eh: Sp.Le(end, hi),
  +base: Nat, +tb: Sp.Le(t, base), +fit: Sp.Spots.fit(ns, base, top), +shut: Yo.Shut(rest, o2, M.Dest(z, b, o)), +out: Outside(ks, o, hi), +sj: Sh.Sub(js, ks), +hx: Sp.Holds.list(xs, m2, ns, Kp.app(rest, js), t), +hz: Sp.Holds.list(zs, m2, ns, Kp.app(rest, js), t), +sum: {Nat.add(Sp.Tree.count(zs), t) == top : Nat}, +nz: Sp.Le(Sp.Tree.count(xs), Sp.Tree.count(zs)),
  +f2: {Nt.Mem.get(m2, Nt.Flat.at()) == fl : Nt.Wd}, +fuel: Sp.Le(1n+Sp.Tree.count(zs), k)) -> Slid(k, start, lim, o, z, b, t, top, full, end, next, g, us, fs, ns, rest, js, ks, xs, zs, fl, m2):
  +d = M.Dest(z, b, o)
  +x = Nat.sub(t, d)
  +cz = Sp.Tree.count(zs)
  +m3 = Dl.Slid(cz, x, d, t, top, m2)
  +tt = K.le.trans(t, base, top, tb, Wr.fit.le(ns, base, top, fit))
  +ft = Lw.fit.down(ns, t, base, top, tb, fit)
  +fk = outside.far(ks, o, hi, d, top, d, top, out, od, od, K.le.trans(top, end, hi, te, eh), K.le.trans(top, end, hi, te, eh))
  +fj = outside.far(js, o, hi, d, top, d, top, outside.sub(js, ks, o, hi, out, sj), od, od, K.le.trans(top, end, hi, te, eh), K.le.trans(top, end, hi, te, eh))
  +fr = far.app(rest, js, d, top, d, top, Sm.far.of(rest, d, top, d, top, Yo.shut.out(rest, o2, d, d, top, d, shut, K.le.refl(d), K.le.refl(d))), fj)
  +ex = Equal.trans(Nat, Nat.add(x, d), Nat.add(d, x), t, K.add.comm(x, d), K.le.sub(d, t, dt))
  (m3, (Ls.slide.lane(k, cz, x, t, d, m2, start, lim, Nt.Wd.adr{b}, t, top, full, end, next, g, y, q, us, placed, fs, found, end, pg, c, K.le.trans(2n, 4n, d, {==}, fd), te, dt, {==}, Sl.sub.le(t, d, dt), K.le.trans(t, top, end, tt, te), tt, sum, fuel,
      Dl.slides.of(zs, x, d, t, top, m2, ns, Kp.app(rest, js), fd, dt, ft, fr, hz)),
    (M.flat.low(m2, Ls.Shift.words(x, t, top, Hp.Mem.words(cz, m2, t)), d, fl, K.le.trans(2n, 4n, d, {==}, fd), f2),
      (Dl.slid.list(xs, zs, x, d, t, top, m2, ns, Kp.app(rest, js), fd, ex, ft, fr, hz, sum, hx, nz), (Dl.slid.list(zs, zs, x, d, t, top, m2, ns, Kp.app(rest, js), fd, ex, ft, fr, hz, sum, hz, K.le.refl(cz)),
        (keeps.all(ks, m2, m3, Dl.slid.keeps(cz, x, d, t, top, m2, ks, fd, dt, sum, fk)), Dl.slid.went(xs, zs, x, d, t, top, m2, ns, Kp.app(rest, js), fd, ex, ft, fr, hz, sum, hx, nz)))))))

# The code from the scan on
# -------------------------

def slide.args(+us: Words(), +b: Nat, +d: Nat, +t: Nat, e: {M.Dest.exp(us, b) == Some{Nt.Wd.adr{d}} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.cons(Some{Nt.Wd.adr{t}}, Nt.Wds.cons(M.Dest.exp(us, b), Some{Nil{}})) == Some{[Nt.Wd.adr{t}, Nt.Wd.adr{d}]} : Maybe<&2, Words()>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, M.Dest.exp(us, b), Some{Nt.Wd.adr{d}}, e) : {Nt.Wds.cons(Some{Nt.Wd.adr{t}}, Nt.Wds.cons(_, Some{Nil{}})) == Some{[Nt.Wd.adr{t}, Nt.Wd.adr{d}]} : Maybe<&2, Words()>}
  {==}

def scan.wrap(+f: Bool, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +a: Nat, +t: Nat, +b: Nat, +w5: Nt.Wd, +w6: Nt.Wd, +m1: Words(), +start: Nat, +lim: Nat, +d: Nat, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: Words(), +vs: Words(), +xs: Sp.Tree,
  +c: Ft.Cap(Sp.Pages.most(), end), +nt: Sp.Le(Nat.add(n, t), end), +m2: Words(), +top: Nat, +m3: Words(),
  +run1: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{t}], Lm.St(m1, M.Regs.major(start, lim, b, t, Nat.add(n, t), full, end, next), g, M.With.gaps(us)), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us))} : Nt.Res},
  +ed: {M.Dest.exp(M.With.gaps(us), b) == Some{Nt.Wd.adr{d}} : Maybe<&2, Nt.Wd>}, +run2: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.slide()}, [Nt.Wd.adr{t}, Nt.Wd.adr{d}], Lm.St(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us)), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m3, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us))} : Nt.Res},
  low: M.Ends(f, y, q, lq, fl, dn, ks, was, g, xs, a, vs, M.Code.low(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Lm.St(m3, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us)), fs)) ->
  M.Ends(f, y, q, lq, fl, dn, ks, was, g, xs, a, vs, M.Code.scan(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6], Lm.St(m1, Sp.Regs{start, lim, Nt.Wd.adr{b}, to, t, full, end, next}, g, us), fs):
  (+e, (rest, got)) = low
  (e, ((Nt.Wd.adr{Nat.add(n, t)}, (O.plus(t, n, Ft.below(Nat.add(n, t), end, c, nt)), (Nt.Wd.adr{t}, ({==}, (Nt.Wd.num{0n}, ({==},
    ([Nt.Wd.adr{t}], (Nt.Wd.num{0n}, (Lm.St(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us)), ({==}, (run1,
      ([Nt.Wd.adr{t}, Nt.Wd.adr{d}], (Nt.Wd.num{0n}, (Lm.St(m3, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us)), (slide.args(M.With.gaps(us), b, d, t, ed), (run2, rest)))))))))))))))), got))

# The whole part
# --------------

# what is known of the program, the roots xs and the words a that are asked for
def Fixed(+y: Rt.Layout, +lq: Sp.Lim, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat) -> Data:
  Sp.And(Sp.Layout.fine(y), Sp.And(Linked(y, f0, fs), Sp.And(Lm.Few(lq, Sp.Tree.count(xs)), Sp.And(Lm.Asked(lq, a), Sp.Le(a, U32.to_nat(Sp.Ask.most()))))))

# where all is: the old space of the lane goes from o to t; its cells ys from b on move to M.Dest(z, b, o); its cells rest stay; the shown cells ks are not between o and hi, which
# the memory never passes. There are k steps for each word
def Here(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +dn: Bool, +ks: Spots(), +us: Words(), +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +hi: Nat, +ys: Spots(), +rest: Spots()) -> Data:
  +q2 = {R.Places{start, lim, M.Olds(z, b, o)} : R.Places}
  Sp.And(R.Placed(us, R.Places{start, lim, o}), Sp.And(Sp.And(Lm.Alone(lq, y, q2), M.Slides(us, z)), Sp.And(Lm.Places.fine(y, q2, end), Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(Rm.Enough(g, k),
    Sp.And(Sp.And(Sp.And(Sp.Le(4n, o), Sp.Le(4n, M.Olds(z, b, o))), Sp.And(Sp.Le(o, M.Dest(z, b, o)), Sp.Le(M.Dest(z, b, o), t))), Sp.And(Sp.And(Sp.Le(o, b), Sp.Le(b, t)), Sp.And(Sp.And(Yo.Shut(rest, o, b), Yo.Shut(rest, M.Olds(z, b, o), M.Dest(z, b, o))),
      Sp.And(Sp.Spots.fit(ys, b, t), Sp.And(M.Fresh(dn, M.Olds(z, b, o), M.Dest(z, b, o)), Sp.And(Sp.Le(Nat.add(Mk.Size(ys), Nat.add(Sp.Tree.count(xs), t)), end),
        Sp.And(Sp.And(M.Counted(lq, y, ys, Sp.Tree.count(xs), b, o, z, t), Sp.And(Re.Bound(y, lq, g, full), Mj.Later(y, lq, b, a, t, end))), Sp.And(Sp.And(Outside(ks, o, hi), Sp.Le(end, hi)), Sp.And(Sh.Cells(ks), Sh.High(ks))))))))))))))))

# what the roots at t see in m1
def Roots(+ks: Spots(), +was: Lm.Was, +m1: Words(), +xs: Sp.Tree, +t: Nat, +fl: Nt.Wd, +ys: Spots(), +rest: Spots(), +js: Spots()) -> Data:
  Sp.And(Sp.And(Sh.Cells(js), Sp.And(Sh.Closed(js, js, m1), Sh.Sub(js, ks))), Sp.And(Lm.Since(0n, ks, was, xs, m1, t), Sp.And({Nt.Mem.get(m1, Nt.Flat.at()) == fl : Nt.Wd}, Sh.Sees.list(xs, m1, ys, rest, js, t))))

# how many words there are to go over
def enough.words(+g: Hp.Eng, +k: Nat, +n: Nat, +end: Nat, +ok: En.Engine(g), +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +enough: Rm.Enough(g, k), +ne: Sp.Le(n, end)) -> Sp.Le(1n+n, 1n+k):
  Mj.steps.below(g, k, n, end, ok, pg, enough, ne)

def spare.end(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +end: Nat, +g: Hp.Eng, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, h: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g))) -> Sp.Le(Rt.Layout.spare(y), end):
  (_, (_, (+sn, (+op, _)))) = fine
  %Equal.sym(Nat, end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), pg) : Sp.Le(Rt.Layout.spare(y), _)
  K.le.trans(Rt.Layout.spare(y), Nat.mul(Rt.Layout.pages(y), Nt.Page.words()), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), K.le.trans(Rt.Layout.spare(y), Rt.Layout.old(y), Nat.mul(Rt.Layout.pages(y), Nt.Page.words()),
    K.le.trans(Rt.Layout.spare(y), Rt.Layout.nursery(y), Rt.Layout.old(y), sn, L.le.up(Rt.Layout.start(y), Rt.Layout.nursery(y))), op), L.le.mul(Rt.Layout.pages(y), Hp.Eng.pages(g), Nt.Page.words(), h))

def old.get(+us: Words(), +start: Nat, +lim: Nat, +o: Nat, h: R.Placed(us, R.Places{start, lim, o})) -> {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : Maybe<&2, Nt.Wd>}:
  (_, (_, e)) = h
  e

# the slide is done
def go.slid(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: Fixed(y, lq, f0, fs, xs, a), +us: Words(), +g: Hp.Eng, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +hi: Nat, +ys: Spots(), +rest: Spots(), +here: Here(k, y, start, lim, o, z, lq, dn, ks, us, g, xs, a, b, t, full, end, hi, ys, rest), +r: Nat, +to: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +m1: Words(), +js: Spots(), +ro: Roots(ks, was, m1, xs, t, fl, ys, rest, js), +m2: Words(), +top: Nat, +ns: Spots(), +zs: Sp.Tree,
  +run1: {Sp.Fn.run(1n+k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{t}], Lm.St(m1, M.Regs.major(start, lim, b, t, Nat.add(Sp.Tree.count(xs), t), full, end, next), g, M.With.gaps(us)), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us))} : Nt.Res},
  +new: Dn.Heap.new(M.Zone.of(b, t, ys, Kp.app(rest, js), xs, fl, m1), m2, top, ns, zs), +sm: Sh.Stays(ks, m1, m2),
  sl: Slid(1n+k, start, lim, o, z, b, t, top, full, end, next, g, M.With.gaps(us), fs, ns, rest, js, ks, xs, zs, fl, m2)) ->
  M.Ends(M.Near(y, a, t, M.Dest(z, b, o)), y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, g, xs, a, M.With.old(M.With.gaps(us), M.Olds(z, b, o)), M.Code.scan(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6],
    Lm.St(m1, Sp.Regs{start, lim, Nt.Wd.adr{b}, to, t, full, end, next}, g, us), fs):
  (+fine, ((+old, +new0), (+few, (+asks, +ask)))) = fx
  (+placed, ((+al, +ez), (+pf, (+pg, (+ok, (+enough, (((+fo, +fo2), (+od, +dt)), ((+ob, +bt), ((+shut, +shut2), (+fy, (+fr, (+he, ((+co, (+bd, +lt)), ((+out, +eh), (+ck, +hk))))))))))))))) = here
  (jj, (+st, (_, _))) = ro
  (_, (_, (_, (+fit, (_, (+tens, _)))))) = new
  (+m3, (+run2, +si)) = sl
  +n = Sp.Tree.count(xs)
  +d = M.Dest(z, b, o)
  +o2 = M.Olds(z, b, o)
  +q2 = {R.Places{start, lim, o2} : R.Places}
  +u1 = M.With.gaps(us)
  +vs = M.With.old(u1, o2)
  +c = En.cap.of(g, end, ok, pg)
  +pl1 = M.placed.gaps(us, R.Places{start, lim, o}, placed)
  +ez1 = {M.slides.gaps(us, z, ez) : M.Slides(u1, z)}
  +ntop = Wr.fit.le(ns, Nat.add(n, t), top, fit)
  +te = K.le.trans(top, Nat.add(Mk.Size(ys), Nat.add(n, t)), end, tens, he)
  +tt = K.le.trans(t, Nat.add(n, t), top, L.le.up(n, t), ntop)
  +tu = K.le.sub(t, top, tt)
  +u = Nat.sub(top, t)
  +eu = Equal.trans(Nat, Nat.add(u, t), Nat.add(t, u), top, K.add.comm(u, t), tu)
  +ud = K.le.trans(Nat.add(u, d), top, end, (%eu : Sp.Le(Nat.add(u, d), _); K.le.mono(u, d, t, dt)), te)
  +od2 = L.fst(Sp.Le(o2, d), Sp.Le(d, d), Wr.aged.from(rest, o2, d, d, Yo.shut.aged(rest, o2, d, shut2)))
  +bf = M.after.slide(y, start, lim, o, z, lq, fl, dn, ks, was, m1, u1, g, xs, a, asks, few, b, t, full, end, next, ys, rest, js, (pl1, (al, (pf, (pg, (ok, ((fo2, dt), (shut2, (jj, ((hk, st), (fr, (he, (co, (bd, lt))))))))))))), m2, top, ns, zs, new, sm, m3, si)
  +placed2 = {M.placed.old(u1, start, lim, o, o2, pl1) : R.Placed(vs, q2)}
  +rs = M.Low.rest(y, z, b, o, u, full, end, next)
  +rm = Lm.room.run(k, y, fine, q2, lq, fl, dn, ks, was, fs, found.room(y, fs, new0), d, a, ask, m3, rs, g, vs, M.Own(z, o, b, t, ns, rest), xs, bf, spare.end(y, fine, end, g, pg, sp), Mj.steps.max(g, k, enough),
    Lm.ensures.of(y, lq, k, vs, f0, fs, Fu.ensure(y, f0, old), Mj.fine.grow(y, fine), +e => +mm => +rr => +gg => lane.run(8n, k, [Nt.Wd.adr{e}], mm, rr, gg, vs, q2, placed2, y, f0, fs, (old, new0), {==})), Mm.le.or(Nat.add(a, start), lim))
  scan.wrap(M.Near(y, a, t, M.Dest(z, b, o)), 1n+k, y, q2, lq, fl, dn, ks, was, fs, r, n, a, t, b, w5, w6, m1, start, lim, d, to, full, end, next, g, us, vs, xs, c, K.le.trans(Nat.add(n, t), top, end, ntop, te), m2, top, m3, run1, M.dest.exp(u1, z, b, o, old.get(u1, start, lim, o, pl1), ez1), run2,
    M.ends.map(Lm.Short(y, q2, a, rs), M.Near(y, a, t, M.Dest(z, b, o)), y, q2, lq, fl, dn, ks, was, g, xs, a, vs, M.Code.low(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Lm.St(m3, M.Regs.major(start, lim, b, t, top, full, end, next), g, u1), fs, x => M.near.of(y, a, t, d, u, end, (%Equal.sym(Nat, Nat.add(u, t), top, eu) : Sp.Le(_, end); te), x),
      M.major.low(1n+k, y, start, lim, o, z, lq, fl, dn, ks, was, fs, r, n, a, t, b, w5, w6, Nt.Wd.num{0n}, Nt.Wd.num{0n}, m3, top, full, end, next, g, u1, xs, c, Mj.fine.slack(y, fine), tt, te, ud, od2, old.get(u1, start, lim, o, pl1), ez1, rm)))

# the scan is done
def go.scanned(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: Fixed(y, lq, f0, fs, xs, a), +us: Words(), +g: Hp.Eng, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +hi: Nat, +ys: Spots(), +rest: Spots(), +here: Here(k, y, start, lim, o, z, lq, dn, ks, us, g, xs, a, b, t, full, end, hi, ys, rest), +r: Nat, +to: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +m1: Words(), +js: Spots(), +ro: Roots(ks, was, m1, xs, t, fl, ys, rest, js),
  sc: Scanned(1n+k, start, lim, b, t, full, end, next, g, M.With.gaps(us), fs, ys, Kp.app(rest, js), ks, xs, fl, m1)) ->
  M.Ends(M.Near(y, a, t, M.Dest(z, b, o)), y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, g, xs, a, M.With.old(M.With.gaps(us), M.Olds(z, b, o)), M.Code.scan(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6],
    Lm.St(m1, Sp.Regs{start, lim, Nt.Wd.adr{b}, to, t, full, end, next}, g, us), fs):
  (+fine, ((+old, +new0), (+few, (+asks, +ask)))) = fx
  (+placed, ((+al, +ez), (+pf, (+pg, (+ok, (+enough, (((+fo, +fo2), (+od, +dt)), ((+ob, +bt), ((+shut, +shut2), (+fy, (+fr, (+he, ((+co, (+bd, +lt)), ((+out, +eh), (+ck, +hk))))))))))))))) = here
  ((+cj, (+cl, +sj)), (_, (+f1, _))) = ro
  (+m2, (+top, (+ns, (+zs, (+run1, ((+f2, (+hx, (+hz, (+fit, (+sum, (+tens, +more)))))), (+sm, +le))))))) = sc
  +n = Sp.Tree.count(xs)
  +base = Nat.add(n, t)
  +cz = Sp.Tree.count(zs)
  +c = En.cap.of(g, end, ok, pg)
  +te = K.le.trans(top, Nat.add(Mk.Size(ys), base), end, tens, he)
  +ntop = Wr.fit.le(ns, base, top, fit)
  +nz = L.le.less(t, n, cz, L.lin([t, n, cz, top], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{3n}}, L.F{L.V{3n}, L.P{L.V{2n}, L.V{0n}}}], (ntop, (L.eq.le(top, Nat.add(cz, t), sum), Unit{})), {==}))
  +cze = K.le.trans(cz, top, end, (%sum : Sp.Le(cz, _); K.le.add(cz, t) : Sp.Le(cz, top)), te)
  +tb = L.le.up(n, t)
  +bb = K.le.trans(b, t, base, bt, tb)
  +bx = before.slide(xs, m1, m2, ns, rest, js, ks, o, b, t, base, top, fo, ob, bb, fit, shut, cj, cl, sj, hk, sm, hx)
  +bz = before.slide(zs, m1, m2, ns, rest, js, ks, o, b, t, base, top, fo, ob, bb, fit, shut, cj, cl, sj, hk, sm, hz)
  go.slid(k, y, start, lim, o, z, lq, fl, dn, ks, was, f0, fs, xs, a, fx, us, g, b, t, full, end, next, hi, ys, rest, here, r, to, w5, w6, sp, m1, js, ro, m2, top, ns, zs, run1, (f2, (hx, (hz, (fit, (sum, (tens, more)))))), sm,
    slid(1n+k, y, start, lim, o, z, b, t, top, full, end, next, g, M.With.gaps(us), fs, ns, rest, js, ks, xs, zs, fl, m2, R.Places{start, lim, o}, M.placed.gaps(us, R.Places{start, lim, o}, placed), found.slide(y, fs, new0), pg, c, M.Olds(z, b, o), hi, K.le.trans(4n, o, M.Dest(z, b, o), fo, od), od, dt, te, eh,
      base, tb, fit, shut2, out, sj, bx, bz, sum, nz, Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m1, Nt.Flat.at()), fl, Lws.flat(m2, Lws.Low{m1, 2n}, f2), f1), enough.words(g, k, cz, end, ok, pg, enough, cze)))

# the roots are at t
def go.roots(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: Fixed(y, lq, f0, fs, xs, a), +us: Words(), +g: Hp.Eng, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +hi: Nat, +ys: Spots(), +rest: Spots(), +here: Here(k, y, start, lim, o, z, lq, dn, ks, us, g, xs, a, b, t, full, end, hi, ys, rest), +r: Nat, +to: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +m1: Words(), +js: Spots(), +ro: Roots(ks, was, m1, xs, t, fl, ys, rest, js)) ->
  M.Ends(M.Near(y, a, t, M.Dest(z, b, o)), y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, g, xs, a, M.With.old(M.With.gaps(us), M.Olds(z, b, o)), M.Code.scan(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6],
    Lm.St(m1, Sp.Regs{start, lim, Nt.Wd.adr{b}, to, t, full, end, next}, g, us), fs):
  (+fine, ((+old, +new0), (+few, (+asks, +ask)))) = fx
  (+placed, ((+al, +ez), (+pf, (+pg, (+ok, (+enough, (((+fo, +fo2), (+od, +dt)), ((+ob, +bt), ((+shut, +shut2), (+fy, (+fr, (+he, ((+co, (+bd, +lt)), ((+out, +eh), (+ck, +hk))))))))))))))) = here
  ((+cj, (+cl, +sj)), (_, (+f1, +see))) = ro
  +n = Sp.Tree.count(xs)
  +c = En.cap.of(g, end, ok, pg)
  +ens = Nat.add(Mk.Size(ys), Nat.add(n, t))
  +se = Rm.enough.end(1n+k, end, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), Mj.steps.up(g, k, enough), Rm.end.most(g, end, ok, pg))
  +fuel = L.lin([t, ens, k, end], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, [L.F{L.V{1n}, L.V{3n}}, L.F{L.P{L.C{4n}, L.V{3n}}, L.P{L.C{1n}, L.V{2n}}}], (he, (se, Unit{})), {==})
  +u1 = M.With.gaps(us)
  go.scanned(k, y, start, lim, o, z, lq, fl, dn, ks, was, f0, fs, xs, a, fx, us, g, b, t, full, end, next, hi, ys, rest, here, r, to, w5, w6, sp, m1, js, ro,
    two.scans(1n+k, start, lim, b, t, full, end, next, g, u1, fs, f0, ys, rest, Kp.app(rest, js), ks, xs, fl, m1,
      one.scan(1n+k, y, start, lim, b, t, full, end, next, g, f0, old, ys, rest, js, xs, fl, m1, pg, c, o, hi, fo, ob, bt, eh, fy, shut, outside.sub(js, ks, o, hi, out, sj), cj, see, f1, he, fuel),
      one.scan(1n+k, y, start, lim, b, t, full, end, next, g, f0, old, ys, rest, ks, xs, fl, m1, pg, c, o, hi, fo, ob, bt, eh, fy, shut, out, ck, Sh.widen(xs, m1, ys, rest, js, ks, sj, Sp.At.list{t}, see), f1, he, fuel),
      lane.run(11n, 1n+k, [Nt.Wd.adr{t}], m1, M.Regs.major(start, lim, b, t, Nat.add(n, t), full, end, next), g, u1, R.Places{start, lim, o}, M.placed.gaps(us, R.Places{start, lim, o}, placed), y, f0, fs, (old, new0), {==})))

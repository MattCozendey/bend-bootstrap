# collector of a lane: Gather.code, outside of a stop
# ===================================================
#
# As gc_gather.bend, with the places q of the lane in registers and with shown cells ks that stay. Outside of a stop there are no gaps, and the
# nursery of the lane lies before its old space. What Rt.major does is a premise (Majors): lane_major.bend and lane_whole.bend have it.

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

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# What is known
# -------------

# the words that the memory can have at most
def Most(+g: Hp.Eng) -> Nat:
  Nat.mul(Hp.Eng.max(g), Nt.Page.words())

# of the program fs, whatever its function major is; of the registers us of the lane; of the roots xs and the words a that are asked for
def Known(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +ks: Spots(), +xs: Sp.Tree, +a: Nat) -> Data:
  Sp.And(Sp.Layout.fine(y), Sp.And(Sp.Funs.in(Lb.Lane.funs(y, Lm.Room.fun(y), major), fs), Sp.And(Sp.And(Cr.Few(lq, Sp.Tree.count(xs)), Sp.And(Lm.Asked(lq, a), Sp.Le(a, U32.to_nat(Sp.Ask.most())))),
    Sp.And(R.Placed(us, q), Sp.And({Nt.Wds.get(us, 6n) == Some{Nt.Wd.num{0n}} : Maybe<&2, Nt.Wd>}, Sp.And(Sp.And(Lm.Alone(lq, y, q), {Nt.Wds.get(us, 12n) == Some{Nt.Wd.adr{Lm.Old(q)}} : Maybe<&2, Nt.Wd>}), Sp.And(Sh.Cells(ks), Sh.High(ks))))))))

# of the engine g, whose memory ends at end; there are k steps for each word
def Held(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +full: Nat, +g: Hp.Eng, +end: Nat) -> Data:
  Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(Rm.Enough(g, k), Sp.And(Lm.Places.fine(y, q, end), Sp.And(Sp.Le(Rt.Layout.spare(y), end), Re.Bound(y, lq, g, full))))))

# of the old space from o to top, whose young cells start at b: as gc_major.bend
def Aged(+o: Nat, +cs: Spots(), +n: Nat, +top: Nat, +b: Nat) -> Data:
  Sp.And(Sp.Spots.aged(cs, o, top, b), Sp.Le(Nat.add(Mk.Size(Yo.Young(cs)), Nat.add(n, b)), top))

# of the memory m after the scan of the nursery: was is that before
def Seen(+o: Nat, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +xs: Sp.Tree, +r: Nat, +m: Words(), +b: Nat, +top: Nat, +cs: Spots()) -> Data:
  Sp.And(Sp.And(Sp.Spots.aged(cs, o, top, b), Sp.And(Sp.Le(Nat.add(Mk.Size(Yo.Young(cs)), Nat.add(Sp.Tree.count(xs), b)), top), Sp.Le(Mk.Size(cs), Lm.Was.count(was)))), Sp.And(Sh.Sees.list(xs, m, Nil{}, cs, ks, r), Sp.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, Sp.And(Lm.Since(o, ks, was, xs, m, r), Sp.And(M.Fresh(dn, o, b), Sp.Le(Nat.add(Sp.Tree.count(xs), r), top))))))

# What Rt.major does
# ------------------

def Major.at(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +top: Nat, +full: Nat, +g0: Hp.Eng, +b: Nat, +g: Hp.Eng, +end: Nat, +cs: Spots()) -> Data:
  Sp.And(Held(k, y, q, lq, full, g, end), Sp.And(En.Grown(g0, g), Sp.And(Sp.Le(top, end), Sp.And(Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), Sp.And(Mj.Later(y, lq, b, a, top, end), Re.Roomy(y, lq, g, Mj.Major.arg(Sp.Tree.count(xs), top, b)))))))

def Majored(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +rg: Sp.Regs, +g: Hp.Eng) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.major()}, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], Lm.St(m, rg, g, us), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res}, Lm.Got.is(y, q, lq, fl, dn, ks, was, g, xs, a, e)))

# Rt.major from the state after the scan, with the young cells from b on, and with an engine g that has grown from g0
def Majors(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +c: Nat, +full: Nat, +next: Nt.Wd, +g0: Hp.Eng) -> Type:
  @+m: Words() -> @+top: Nat -> @+b: Nat -> @+g: Hp.Eng -> @+end: Nat -> @+cs: Spots() -> @+at: Major.at(k, y, q, lq, fl, dn, ks, was, xs, a, r, m, top, full, g0, b, g, end, cs) ->
    Majored(2n+k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end, next)), g)

# What Gather.code does
# ---------------------

def Gather.fun(+y: Rt.Layout) -> Nt.Fun:
  Nt.Fun{Nt.Fn.rt{Rt.Rt.gather()}, 4n, Rl.Gather.code(y)}

# when dn is True, all cells of the old space are collected: the limits say so
def Whole(dn: Bool, +o: Nat, +v: Nat, +b: Nat, +c: Nat) -> Data:
  match dn:
    case True{}:
      Sp.And({v == 0n : Nat}, Sp.And({b == o : Nat}, {c == o : Nat}))
    case False{}:
      Unit

# before it, with the roots at r, past the old space: the cells new are in the nursery, from the start of the lane to hp, and the cells old in its old space. No shown cell lies in
# the nursery, and each ends before the old space or starts where the memory never comes
def Before(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +xs: Sp.Tree, +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +new: Spots(), +old: Spots()) -> Data:
  +used = Nat.sub(hp, Lm.Start(q))
  Sp.And(Held(k, y, q, lq, full, g, end), Sp.And(Sp.And(Sp.Le(4n, Lm.Start(q)), Sp.And(Sp.Spots.fit(new, Lm.Start(q), hp), Sp.And(Sp.Spots.aged(old, Lm.Old(q), r, b), Sp.Le(hp, Lm.Old(q))))),
    Sp.And(Sp.Le(Nat.add(used, Nat.add(Sp.Tree.count(xs), r)), end), Sp.And(Sp.And(Ga.Rooted(y, lq, used, r, full, end), Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old)))), Sp.And(Sp.Le(v, full), Sp.And(Sh.Sees.list(xs, m, new, old, ks, r),
      Sp.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, Sp.And(Whole(dn, Lm.Old(q), v, b, c), Sm.Spots.far(ks, Lm.Start(q), hp, Lm.Old(q), Most(g))))))))))

def Gather.regs(+q: R.Places, +b: Nat, +c: Nat, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Sp.Regs:
  Sp.Regs{hp, Lm.Lim(q), Nt.Wd.adr{b}, Nt.Wd.adr{c}, top, full, end, next}

def Gathered(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +v: Nat, +m: Words(), +rg: Sp.Regs, +g: Hp.Eng) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, v), Lm.St(m, rg, g, us), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res}, Lm.Got.is(y, q, lq, fl, dn, ks, Lm.Was{m, r, 0n}, g, xs, a, e)))

# THE STATEMENT, which the lemma gather.lane is to prove
def Gathers(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +xs: Sp.Tree, +a: Nat) -> Type:
  @+known: Known(y, q, lq, fs, major, us, ks, xs, a) -> @+r: Nat -> @+m: Words() -> @+v: Nat -> @+b: Nat -> @+c: Nat -> @+hp: Nat -> @+full: Nat -> @+end: Nat -> @+next: Nt.Wd -> @+g: Hp.Eng -> @+new: Spots() -> @+old: Spots() ->
    @+before: Before(k, y, q, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old) -> @mj: Majors(k, y, q, lq, fl, dn, ks, Lm.Was{m, r, Nat.add(Mk.Size(new), Mk.Size(old))}, fs, us, xs, a, r, c, full, next, g) ->
      Gathered(3n+k, y, q, lq, fl, dn, ks, fs, us, xs, a, r, v, m, Gather.regs(q, b, c, hp, Nat.add(Sp.Tree.count(xs), r), full, end, next), g)

# Where memory is counted, there is one lane, and its places are those of the layout
# ----------------------------------------------------------------------------------

def get.start(+us: Words(), q: R.Places, h: R.Placed(us, q)) -> {Nt.Wds.get(us, 4n) == Some{Nt.Wd.adr{Lm.Start(q)}} : Maybe<&2, Nt.Wd>}:
  match q h:
    case R.Places{_, _, _} Tuple{e, _}:
      e

def get.old(+us: Words(), q: R.Places, h: R.Placed(us, q)) -> {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{Lm.Old(q)}} : Maybe<&2, Nt.Wd>}:
  match q h:
    case R.Places{_, _, _} Tuple{_, Tuple{_, e}}:
      e

def places.start(+y: Rt.Layout, +q: R.Places, e: {q == R.Places.of(y) : R.Places}) -> {Lm.Start(q) == Rt.Layout.start(y) : Nat}:
  Equal.cong(R.Places, Nat, p => Lm.Start(p), q, R.Places.of(y), e)

def Few(lq: Sp.Lim, +y: Rt.Layout, +used: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{_, _}:
      Sp.Le(used, Rt.Layout.nursery(y))

def few.of(lq: Sp.Lim, +y: Rt.Layout, +q: R.Places, +hp: Nat, al: Lm.Alone(lq, y, q), +ho: Sp.Le(hp, Lm.Old(q)), +st: Sp.Le(Lm.Start(q), hp)) -> Few(lq, y, Nat.sub(hp, Lm.Start(q))):
  match lq al:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} +e:
      %Equal.sym(Nat, Lm.Start(q), Rt.Layout.start(y), places.start(y, q, e)) : Sp.Le(Nat.sub(hp, _), Rt.Layout.nursery(y))
      Ga.used.le(y, hp, (%Lm.places.of(y, q, e) : Sp.Le(hp, _); ho), (%places.start(y, q, e) : Sp.Le(_, hp); st))

# the address up to which the memory is wanted
def Late(+y: Rt.Layout, +o: Nat, +a: Nat, +top: Nat) -> Nat:
  Nat.add(Nat.add(Rt.Layout.again(y), Nat.add(a, a)), Nat.add(Nat.sub(top, o), top))

def roomy.all(+y: Rt.Layout, +q: R.Places, lq: Sp.Lim, +g: Hp.Eng, +n: Nat, +r: Nat, +used: Nat, +top: Nat, +full: Nat, +end: Nat, al: Lm.Alone(lq, y, q), +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, b: Re.Bound(y, lq, g, full), k: Ga.Rooted(y, lq, used, r, full, end),
  few: Cr.Few(lq, n), fu: Few(lq, y, used), +ft: Sp.Le(top, Nat.add(used, Nat.add(n, r))), +ot: Sp.Le(Lm.Old(q), top)) -> Re.Roomy(y, lq, g, Mj.Major.arg(n, top, Lm.Old(q))):
  match lq al b k few fu:
    case Sp.Lim.none{} _ _ _ _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} +e +b0 +k0 +w0 +f0:
      %Equal.sym(Nat, Lm.Old(q), Rt.Layout.old(y), Lm.places.of(y, q, e)) : Re.Roomy(y, Sp.Lim.most{l, a0}, g, Mj.Major.arg(n, top, _))
      Ga.roomy.major(y, Sp.Lim.most{l, a0}, g, n, r, used, top, full, end, pg, b0, k0, w0, f0, ft, (%Lm.places.of(y, q, e) : Sp.Le(_, top); ot))

def roomy.young(+y: Rt.Layout, +q: R.Places, lq: Sp.Lim, +g: Hp.Eng, +n: Nat, +a: Nat, +b: Nat, +top: Nat, +end: Nat, al: Lm.Alone(lq, y, q), +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +h: Sp.Le(Late(y, Lm.Old(q), a, top), end), few: Cr.Few(lq, n),
  +lb: Sp.Le(Lm.Old(q), b), +bt: Sp.Le(b, top)) -> Re.Roomy(y, lq, g, Mj.Major.arg(n, top, b)):
  match lq al few:
    case Sp.Lim.none{} _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} +e +w0:
      Ga.roomy.young(y, Sp.Lim.most{l, a0}, g, n, a, b, top, end, pg, (%Lm.places.of(y, q, e) : Sp.Le(Late(y, _, a, top), end); h), w0, (%Lm.places.of(y, q, e) : Sp.Le(_, b); lb), bt)

# the memory is there for the next collection
def Ready(lq: Sp.Lim, +y: Rt.Layout, +a: Nat, +top: Nat, +end: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{_, _}:
      Sp.Regs.ready(y, Nat.add(a, top), end)

def ready.of(+y: Rt.Layout, +q: R.Places, lq: Sp.Lim, +a: Nat, +top: Nat, +end: Nat, al: Lm.Alone(lq, y, q), +h: Sp.Le(Late(y, Lm.Old(q), a, top), end), +ot: Sp.Le(Lm.Old(q), top)) -> Ready(lq, y, a, top, end):
  match lq al:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} +e:
      Ga.late.ready(y, a, top, end, (%Lm.places.of(y, q, e) : Sp.Le(Late(y, _, a, top), end); h), (%Lm.places.of(y, q, e) : Sp.Le(_, top); ot))

def ready.asks(+y: Rt.Layout, lq: Sp.Lim, +a: Nat, +top: Nat, +full: Nat, +end: Nat, h: Ready(lq, y, a, top, end)) -> Rm.Asks(y, lq, a, top, full, end):
  match lq h:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} r:
      Inr{r}

def ready.later(+y: Rt.Layout, lq: Sp.Lim, +b: Nat, +a: Nat, +top: Nat, +end: Nat, h: Ready(lq, y, a, top, end)) -> Mj.Later(y, lq, b, a, top, end):
  match lq h:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} r:
      Inr{r}

def later.all(+y: Rt.Layout, +q: R.Places, lq: Sp.Lim, +a: Nat, +top: Nat, +end: Nat, al: Lm.Alone(lq, y, q)) -> Mj.Later(y, lq, Lm.Old(q), a, top, end):
  match lq al:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} e:
      Inl{Lm.places.of(y, q, e)}

# The words of the code
# ---------------------

def sub.none(d: Nat) -> {Nat.sub(d, 0n) == d : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+(_):
      {==}

def sub.zero(+d: Nat, +f: {Nt.Nat.fits(d) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{d}, Nt.Wd.num{0n}) == Some{Nt.Wd.num{d}} : Maybe<&2, Nt.Wd>}:
  +e = sub.none(d)
  %e : {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{d}, Nt.Wd.num{0n}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.sub(d, 0n, K.le.of_zero(d), (%Equal.sym(Nat, Nat.sub(d, 0n), d, e) : {Nt.Nat.fits(_) == True{} : Bool}; f))

def Late.exp(+y: Rt.Layout, +us: Words(), +o: Nat, +a: Nat, +top: Nat) -> Data:
  {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, Nt.Exp.op.run(Nt.Op.sub{}, Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{top}}, Nt.Wds.get(us, 5n)), Nt.Wds.get(us, 6n))),
    Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{a}), Some{Nt.Wd.num{Rt.Layout.again(y)}})), Some{Nil{}}) == Some{[Nt.Wd.adr{Late(y, o, a, top)}]} : Maybe<&2, Words()>}

def late.exp(+y: Rt.Layout, +us: Words(), +o: Nat, +a: Nat, +top: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +again: Sp.Le(Rt.Layout.again(y), U32.to_nat(Sp.Again.most())), +te: Sp.Le(top, end), +ot: Sp.Le(o, top),
  eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : Maybe<&2, Nt.Wd>}, eg: {Nt.Wds.get(us, 6n) == Some{Nt.Wd.num{0n}} : Maybe<&2, Nt.Wd>}) -> Late.exp(y, us, o, a, top):
  +d = Nat.sub(top, o)
  +ag = Rt.Layout.again(y)
  +x = Nat.add(ag, Nat.add(a, a))
  +w = U32.to_nat(Ft.Wide.most())
  +de = K.le.trans(d, top, end, Sl.sub.le(top, o, ot), te)
  +fd = Ft.below(d, end, c, de)
  +hx = Ft.wide.twice(ag, a, again, ask)
  +p0 = Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{top}, Nt.Wd.adr{o})
  +p1 = Nt.Exp.op.run(Nt.Op.sub{}, p0, Some{Nt.Wd.num{0n}})
  +p2 = Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, p1)
  +p3 = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{a})
  +p4 = Nt.Exp.op.run(Nt.Op.add{}, p3, Some{Nt.Wd.num{ag}})
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(us, 5n), Some{Nt.Wd.adr{o}}, eo) : {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, Nt.Exp.op.run(Nt.Op.sub{}, Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{top}}, _), Nt.Wds.get(us, 6n))), p4), Some{Nil{}}) == Some{[Nt.Wd.adr{Late(y, o, a, top)}]} : Maybe<&2, Words()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(us, 6n), Some{Nt.Wd.num{0n}}, eg) : {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, Nt.Exp.op.run(Nt.Op.sub{}, p0, _)), p4), Some{Nil{}}) == Some{[Nt.Wd.adr{Late(y, o, a, top)}]} : Maybe<&2, Words()>}
  Ps.one(Nt.Exp.op.run(Nt.Op.plus{}, p2, p4), Nt.Wd.adr{Late(y, o, a, top)}, Sl.both(Nt.Op.plus{}, p2, p4, Nt.Wd.adr{Nat.add(d, top)}, Nt.Wd.num{x}, Some{Nt.Wd.adr{Late(y, o, a, top)}},
    Mv.with.at(Nt.Op.plus{}, p1, Nt.Wd.adr{top}, Nt.Wd.num{d}, Some{Nt.Wd.adr{Nat.add(d, top)}}, Mv.with(Nt.Op.sub{}, p0, Nt.Wd.num{d}, Nt.Wd.num{0n}, Some{Nt.Wd.num{d}}, O.span(top, o, ot, fd), sub.zero(d, fd)),
      O.plus(top, d, Ft.near(Nat.add(d, top), end, c, Mj.low.two(d, top, end, U32.to_nat(Sp.Ask.most()), de, te)))),
    Mv.with(Nt.Op.add{}, p3, Nt.Wd.num{Nat.add(a, a)}, Nt.Wd.num{ag}, Some{Nt.Wd.num{x}}, O.add(a, a, Ft.wide(Nat.add(a, a), end, c, Ga.late.twice(ag, Nat.add(a, a), end, w, hx))), O.add(Nat.add(a, a), ag, Ft.wide(x, end, c, Ga.late.one(x, end, w, hx)))),
    O.plus(Nat.add(d, top), x, Ft.wide(Nat.add(x, Nat.add(d, top)), end, c, Ga.late.sum(x, d, top, end, w, hx, de, te)))))

# The branches
# ------------

# the state after the scan, when Reg.from and Reg.to are back
def Now(+q: R.Places, +us: Words(), +m: Words(), +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng) -> Nt.State:
  Lm.St(m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end, next)), g, us)

# the state right after the scan
def Past(+q: R.Places, +us: Words(), +m: Words(), +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng) -> Nt.State:
  Lm.St(m, Sp.Regs{hp, Lm.Lim(q), Nt.Wd.adr{Lm.Start(q)}, Nt.Wd.adr{hp}, top, full, end, next}, g, us)

# as Ends of lane_major.bend, but nothing more is said of an end without memory
def Ends(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +vs: Words(), +c: Nt.Ins, +k: Nat, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And(D.Does(c, k, ls, s, fs, R.Res.wide(Rm.Got.res(e), vs)), Lm.Got.is(y, q, lq, fl, dn, ks, was, g, xs, a, e)))

def Code.check(+y: Rt.Layout) -> Nt.Ins:
  +top = {Rt.Reg(Nt.Reg.top()) : Nt.Exp}
  Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.Plus(top, Rl.Exp.held(Nt.Exp.reg{Rl.Reg.old()})), Rt.Add(Rt.Add(Rt.L(2n), Rt.L(2n)), Rt.N(Rt.Layout.again(y))))],
    Rt.If1(Nt.Test.none{}, Rt.L(7n), Nt.Ins.set{Nt.Reg.from(), Nt.Exp.reg{Rl.Reg.old()}, Ga.Go.major()}, Rt.Lt(top, Rt.L(5n), Ga.Go.room(), Ga.Go.major()))}

def Code.after(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.hp(), Nt.Exp.reg{Rl.Reg.start()}, Nt.Ins.set{Nt.Reg.from(), Rt.L(4n), Nt.Ins.set{Nt.Reg.to(), Rt.L(5n), Rt.Lt(Rt.Reg(Nt.Reg.top()), Rt.L(3n), Ga.Go.room(), Code.check(y))}}}

# a collection that began with g goes on with h
def got.back(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +g: Hp.Eng, +h: Hp.Eng, +xs: Sp.Tree, +a: Nat, e: Rm.Got, +gr: En.Grown(g, h), got: Lm.Got.is(y, q, lq, fl, dn, ks, was, h, xs, a, e)) -> Lm.Got.is(y, q, lq, fl, dn, ks, was, g, xs, a, e):
  match e got:
    case Rm.Got.goes{+r, +m, +rg, +k, +cs} Tuple{fm, Tuple{st, Tuple{f, Tuple{p, Tuple{ok, Tuple{gk, rest}}}}}}:
      (fm, (st, (f, (p, (ok, (Re.grown.join(g, h, k, gr, gk), rest))))))
    case Rm.Got.full{_, _, +k} Tuple{gk, Tuple{no, Tuple{why, st}}}:
      (Re.grown.join(g, h, k, gr, gk), (no, (Re.stopped.join(y, g, h, k, gr, why), st)))

# the old space is small enough
def after.room(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +n: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng,
  es: {Nt.Wds.get(us, 4n) == Some{Nt.Wd.adr{Lm.Start(q)}} : Maybe<&2, Nt.Wd>}, +lt: Sp.Le(1n+top, v), rm: Lm.Roomed(y, q, lq, fl, dn, ks, was, k, r, a, m, Ga.Rest.after(b, c, top, full, end, next), g, us, xs, fs)) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Code.after(y), k, Ga.Ls(r, n, a, v, b, c), Past(q, us, m, hp, top, full, end, next, g), fs):
  (+e, (run, (got, _))) = rm
  (e, ((Nt.Wd.adr{Lm.Start(q)}, (es, (Nt.Wd.adr{b}, ({==}, (Nt.Wd.adr{c}, ({==}, Inl{(O.lt.yes(top, v, lt), ([Nt.Wd.adr{r}, Nt.Wd.num{a}], ({==}, run)))})))))), got))

# it is not
def after.late(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +n: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng,
  es: {Nt.Wds.get(us, 4n) == Some{Nt.Wd.adr{Lm.Start(q)}} : Maybe<&2, Nt.Wd>}, +le: Sp.Le(v, top), h: Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Code.check(y), k, Ga.Ls(r, n, a, v, b, c), Now(q, us, m, b, c, top, full, end, next, g), fs)) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Code.after(y), k, Ga.Ls(r, n, a, v, b, c), Past(q, us, m, hp, top, full, end, next, g), fs):
  (+e, (run, got)) = h
  (e, ((Nt.Wd.adr{Lm.Start(q)}, (es, (Nt.Wd.adr{b}, ({==}, (Nt.Wd.adr{c}, ({==}, Inr{(O.lt.no(top, v, le), run)})))))), got))

def Ensure(+k: Nat, +q: R.Places, +fs: List<&2, Nt.Fun>, +us: Words(), +m: Words(), +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +arg: Nat) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{arg}], Now(q, us, m, b, c, top, full, end, next, g), fs)

# the memory is there now: the old space may get longer
def check.room(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +n: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd, +g: Hp.Eng, +h: Hp.Eng,
  exp: Late.exp(y, us, Lm.Old(q), a, top), run: {Ensure(k, q, fs, us, m, b, c, top, full, end, next, g, Late(y, Lm.Old(q), a, top)) == Nt.Res.ret{Nt.Wd.num{0n}, Now(q, us, m, b, c, top, full, end1, next, h)} : Nt.Res}, +lt: Sp.Le(1n+top, c), +gr: En.Grown(g, h),
  rm: Lm.Roomed(y, q, lq, fl, dn, ks, was, k, r, a, m, Ga.Rest.after(b, c, top, full, end1, next), h, us, xs, fs)) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Code.check(y), k, Ga.Ls(r, n, a, v, b, c), Now(q, us, m, b, c, top, full, end, next, g), fs):
  (+e, (go, (got, _))) = rm
  (e, (([Nt.Wd.adr{Late(y, Lm.Old(q), a, top)}], (Nt.Wd.num{0n}, (Now(q, us, m, b, c, top, full, end1, next, h), (exp, (run, Inr{({==}, Inl{(O.lt.yes(top, c, lt), ([Nt.Wd.adr{r}, Nt.Wd.num{a}], ({==}, go)))})}))))),
    got.back(y, q, lq, fl, dn, ks, was, g, h, xs, a, e, gr, got)))

# or its young cells move
def check.young(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd, +g: Hp.Eng, +h: Hp.Eng,
  exp: Late.exp(y, us, Lm.Old(q), a, top), run: {Ensure(k, q, fs, us, m, b, c, top, full, end, next, g, Late(y, Lm.Old(q), a, top)) == Nt.Res.ret{Nt.Wd.num{0n}, Now(q, us, m, b, c, top, full, end1, next, h)} : Nt.Res}, +le: Sp.Le(c, top), +gr: En.Grown(g, h),
  mj: Majored(k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end1, next)), h)) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Code.check(y), k, Ga.Ls(r, Sp.Tree.count(xs), a, v, b, c), Now(q, us, m, b, c, top, full, end, next, g), fs):
  (+e, (go, got)) = mj
  (e, (([Nt.Wd.adr{Late(y, Lm.Old(q), a, top)}], (Nt.Wd.num{0n}, (Now(q, us, m, b, c, top, full, end1, next, h), (exp, (run, Inr{({==}, Inr{(O.lt.no(top, c, le), ([Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], ({==}, go)))})}))))),
    got.back(y, q, lq, fl, dn, ks, was, g, h, xs, a, e, gr, got)))

# there is less memory: all cells are collected now
def check.all(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd, +g: Hp.Eng, +h: Hp.Eng,
  eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{Lm.Old(q)}} : Maybe<&2, Nt.Wd>}, exp: Late.exp(y, us, Lm.Old(q), a, top), run: {Ensure(k, q, fs, us, m, b, c, top, full, end, next, g, Late(y, Lm.Old(q), a, top)) == Nt.Res.ret{Nt.Wd.none{}, Now(q, us, m, b, c, top, full, end1, next, h)} : Nt.Res}, +gr: En.Grown(g, h),
  mj: Majored(k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, m, Lm.Rest.regs(q, Ga.Rest.after(Lm.Old(q), c, top, full, end1, next)), h)) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Code.check(y), k, Ga.Ls(r, Sp.Tree.count(xs), a, v, b, c), Now(q, us, m, b, c, top, full, end, next, g), fs):
  (+e, (go, got)) = mj
  (e, (([Nt.Wd.adr{Late(y, Lm.Old(q), a, top)}], (Nt.Wd.none{}, (Now(q, us, m, b, c, top, full, end1, next, h), (exp, (run, Inl{({==}, (Nt.Wd.adr{Lm.Old(q)}, (eo, ([Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], ({==}, go)))))}))))),
    got.back(y, q, lq, fl, dn, ks, was, g, h, xs, a, e, gr, got)))

# What holds when all cells are collected
# ---------------------------------------

def whole.fresh(dn: Bool, +o: Nat, +v: Nat, +b: Nat, +c: Nat, al: Whole(dn, o, v, b, c)) -> M.Fresh(dn, o, b):
  match dn al:
    case True{} Tuple{_, Tuple{e, _}}:
      Equal.sym(Nat, b, o, e)
    case False{} _:
      Unit{}

def fresh.old(dn: Bool, +o: Nat) -> M.Fresh(dn, o, o):
  match dn:
    case True{}:
      {==}
    case False{}:
      Unit{}

# such a collection does not end before it moves them
def whole.limit(dn: Bool, +q: R.Places, +v: Nat, +b: Nat, +c: Nat, +m: Words(), +cs: Spots(), +ks: Spots(), +top: Nat, +n: Nat, +r: Nat, +xs: Sp.Tree, al: Whole(dn, Lm.Old(q), v, b, c), +lt: Sp.Le(1n+top, v)) -> Lm.Dense(dn, q, m, cs, ks, top, n, r, xs):
  match dn al:
    case True{} Tuple{e, _}:
      K.ff(Lm.Dense(True{}, q, m, cs, ks, top, n, r, xs), (%e : Sp.Le(1n+top, _); lt))
    case False{} _:
      Unit{}

def whole.far(dn: Bool, +q: R.Places, +v: Nat, +b: Nat, +c: Nat, +m: Words(), +cs: Spots(), +ks: Spots(), +top: Nat, +n: Nat, +r: Nat, +xs: Sp.Tree, al: Whole(dn, Lm.Old(q), v, b, c), +lt: Sp.Le(1n+top, c), +ot: Sp.Le(Lm.Old(q), top)) -> Lm.Dense(dn, q, m, cs, ks, top, n, r, xs):
  match dn al:
    case True{} Tuple{_, Tuple{_, e}}:
      K.ff(Lm.Dense(True{}, q, m, cs, ks, top, n, r, xs), L.lin([top], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{0n}}], (K.le.trans(1n+top, Lm.Old(q), top, (%e : Sp.Le(1n+top, _); lt), ot), Unit{}), {==}))
    case False{} _:
      Unit{}

# The functions that it calls
# ---------------------------

def eight(+m: Words(), rg: Sp.Regs, +g: Hp.Eng) -> R.Eight(Hp.State.of(m, rg, g)):
  match rg:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def One(+y: Rt.Layout) -> List<&2, Nt.Fun>:
  Rt.Runtime.funs.of(y)

def ensure.wide(+k: Nat, +y: Rt.Layout, +q: R.Places, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +placed: R.Placed(us, q), +linked: Sp.Funs.in(Lb.Lane.funs(y, Lm.Room.fun(y), major), fs), +e: Nat, +m: Words(), +rg: Sp.Regs, +g: Hp.Eng) ->
  {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Lm.St(m, rg, g, us), fs) == R.Res.wide(En.Ensure(k, e, m, rg, g, One(y)), us) : Nt.Res}:
  R.same(8n, k, [Nt.Wd.adr{e}], Hp.State.of(m, rg, g), eight(m, rg, g), y, q, us, placed, Lb.Base.funs(), One(y), fs, Lb.base(y, q, One(y), fs, Lm.Room.fun(y), major, Sw.funs.self(y), linked), {==})

def ensures(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +placed: R.Placed(us, q), +linked: Sp.Funs.in(Lb.Lane.funs(y, Lm.Room.fun(y), major), fs)) -> Lm.Ensures(y, lq, k, us, fs):
  Lm.ensures.of(y, lq, k, us, One(y), fs, Fu.ensure(y, One(y), Sw.funs.self(y)), Mj.fine.grow(y, fine), +e => +m => +r => +g => ensure.wide(k, y, q, fs, major, us, placed, linked, e, m, r, g))

def found.room(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +linked: Sp.Funs.in(Lb.Lane.funs(y, Lm.Room.fun(y), major), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Lm.Room.fun(y)} : Maybe<&2, Nt.Fun>}:
  Fu.find(Lb.Lane.funs(y, Lm.Room.fun(y), major), 16n, Lm.Room.fun(y), fs, linked, {==})

def found.gather(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +linked: Sp.Funs.in(Lb.Lane.funs(y, Lm.Room.fun(y), major), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.gather()}) == Some{Gather.fun(y)} : Maybe<&2, Nt.Fun>}:
  Fu.find(Lb.Lane.funs(y, Lm.Room.fun(y), major), 15n, Gather.fun(y), fs, linked, {==})

# the engine has grown
def held.later(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +full: Nat, +g: Hp.Eng, +end: Nat, +h: Hp.Eng, +end1: Nat, +held: Held(k, y, q, lq, full, g, end), +pg1: {end1 == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +gr: En.Grown(g, h), +up: Sp.Le(end, end1)) -> Held(k, y, q, lq, full, h, end1):
  (_, (ok, (enough, ((s1, s2), (sp, bd))))) = held
  (pg1, (Re.engine.later(g, h, gr, ok), (Mj.enough.later(g, h, k, gr, enough), ((s1, K.le.trans(Lm.Start(q), end, end1, s2, up)), (K.le.trans(Rt.Layout.spare(y), end, end1, sp, up), Re.bound.later(y, lq, g, h, full, gr, bd))))))

def roomed(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Words(), +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: Spots(),
  +held: Held(k, y, q, lq, full, g, end), +seen: Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), +te: Sp.Le(top, end), dense: Lm.Dense(dn, q, m, cs, ks, top, Sp.Tree.count(xs), r, xs), asks: Rm.Asks(y, lq, a, top, full, end)) ->
  Lm.Roomed(y, q, lq, fl, dn, ks, was, 2n+k, r, a, m, Ga.Rest.after(b, c, top, full, end, next), g, us, xs, fs):
  (+fine, (+linked, ((_, (_, +ask)), (+placed, (_, ((+al, _), _)))))) = known
  (+pg, (+ok, (+enough, (+pf, (+sp, +bd))))) = held
  ((+ages, _), (+hx, (+wf, (+st, (_, +rn))))) = seen
  Lm.room.run(1n+k, y, fine, q, lq, fl, dn, ks, was, fs, found.room(y, fs, major, linked), r, a, ask, m, Ga.Rest.after(b, c, top, full, end, next), g, us, cs, xs,
    (placed, (al, (pf, (hx, (wf, (st, (dense, (pg, (En.cap.of(g, end, ok, pg), (ok, (({==}, ({==}, ages)), (te, (rn, (bd, asks)))))))))))))),
    sp, K.le.succ(2n+Hp.Eng.max(g), k, Mj.steps.max(g, k, enough)), ensures(1n+k, y, fine, q, lq, fs, major, us, placed, linked), Mm.le.or(Nat.add(a, Lm.Start(q)), Lm.Lim(q)))

# After Rt.ensure
# ---------------

# such a memory is enough for Rt.major too
def there(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Words(), +b: Nat, +top: Nat, +full: Nat, +cs: Spots(),
  +seen: Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), +h: Hp.Eng, +end1: Nat, +held: Held(k, y, q, lq, full, h, end1), +le: Sp.Le(Late(y, Lm.Old(q), a, top), end1)) -> Sp.And(Mj.Later(y, lq, b, a, top, end1), Re.Roomy(y, lq, h, Mj.Major.arg(Sp.Tree.count(xs), top, b))):
  (_, (_, ((+few, _), (_, (_, ((+al, _), _)))))) = known
  ((+ages, _), _) = seen
  (+pg1, _) = held
  +old = Lm.Old(q)
  +fr = Wr.aged.from(cs, old, top, b, ages)
  +lb = L.fst(Sp.Le(old, b), Sp.Le(b, top), fr)
  +bt = L.snd(Sp.Le(old, b), Sp.Le(b, top), fr)
  (ready.later(y, lq, b, a, top, end1, ready.of(y, q, lq, a, top, end1, al, le, K.le.trans(old, b, top, lb, bt))), roomy.young(y, q, lq, h, Sp.Tree.count(xs), a, b, top, end1, al, pg1, le, few, lb, bt))

def there.room(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +next: Nt.Wd, +cs: Spots(),
  +seen: Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), +wh: Whole(dn, Lm.Old(q), v, b, c), +h: Hp.Eng, +end1: Nat, +held: Held(k, y, q, lq, full, h, end1), +te: Sp.Le(top, end1), +le: Sp.Le(Late(y, Lm.Old(q), a, top), end1), +lt: Sp.Le(1n+top, c)) ->
  Lm.Roomed(y, q, lq, fl, dn, ks, was, 2n+k, r, a, m, Ga.Rest.after(b, c, top, full, end1, next), h, us, xs, fs):
  (_, (_, (_, (_, (_, ((+al, _), _)))))) = known
  ((+ages, _), _) = seen
  +ot = Wr.aged.le(cs, Lm.Old(q), top, b, ages)
  roomed(k, y, q, lq, fl, dn, ks, was, fs, major, us, xs, a, known, r, m, b, c, top, full, end1, next, h, cs, held, seen, te, whole.far(dn, q, v, b, c, m, cs, ks, top, Sp.Tree.count(xs), r, xs, wh, lt, ot), ready.asks(y, lq, a, top, full, end1, ready.of(y, q, lq, a, top, end1, al, le, ot)))

def check.there(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: Spots(),
  +seen: Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), +wh: Whole(dn, Lm.Old(q), v, b, c), +exp: Late.exp(y, us, Lm.Old(q), a, top), +h: Hp.Eng, +end1: Nat, +held: Held(k, y, q, lq, full, h, end1), +gr: En.Grown(g, h), +te: Sp.Le(top, end1), +le: Sp.Le(Late(y, Lm.Old(q), a, top), end1),
  +run: {Ensure(2n+k, q, fs, us, m, b, c, top, full, end, next, g, Late(y, Lm.Old(q), a, top)) == Nt.Res.ret{Nt.Wd.num{0n}, Now(q, us, m, b, c, top, full, end1, next, h)} : Nt.Res}, mj: Majors(k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, c, full, next, g), o: Sp.Alt(Sp.Le(c, top), Sp.Le(1n+top, c))) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Code.check(y), 2n+k, Ga.Ls(r, Sp.Tree.count(xs), a, v, b, c), Now(q, us, m, b, c, top, full, end, next, g), fs):
  match o:
    case Inl{far}:
      check.young(2n+k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, m, v, b, c, top, full, end, end1, next, g, h, exp, run, far, gr,
        mj(m, top, b, h, end1, cs, (held, (gr, (te, (seen, there(k, y, q, lq, fl, dn, ks, was, fs, major, us, xs, a, known, r, m, b, top, full, cs, seen, h, end1, held, le)))))))
    case Inr{+lt}:
      check.room(2n+k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, Sp.Tree.count(xs), m, v, b, c, top, full, end, end1, next, g, h, exp, run, lt, gr, there.room(k, y, q, lq, fl, dn, ks, was, fs, major, us, xs, a, known, r, m, v, b, c, top, full, next, cs, seen, wh, h, end1, held, te, le, lt))

# Without a mark
# --------------

# each cell of ps is one of qs
def Under(ps: Spots(), +qs: Spots()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +n}, rest}:
      Sp.And(Sp.Alt({n == 0n : Nat}, Sp.Spots.has(qs, a, n)), Under(rest, qs))

def under.no(-G: Type, +n: Nat, +k: Nat, +some: Sp.Le(1n, n), z: {k == 0n : Nat}, e: {k == n : Nat}) -> G:
  K.ff(G, (%Equal.trans(Nat, n, k, 0n, Equal.sym(Nat, k, n, e), z) : Sp.Le(1n, _); some))

def under.head(+a: Nat, +n: Nat, +k: Nat, +qs: Spots(), +some: Sp.Le(1n, n), e: {k == n : Nat}, u: Sp.Alt({k == 0n : Nat}, Sp.Spots.has(qs, a, k))) -> Sp.Spots.has(qs, a, n):
  match u:
    case Inl{z}:
      under.no(Sp.Spots.has(qs, a, n), n, k, some, z, e)
    case Inr{h}:
      %e : Sp.Spots.has(qs, a, _)
      h

def under.has(ps: Spots(), +qs: Spots(), +a: Nat, +n: Nat, +some: Sp.Le(1n, n), u: Under(ps, qs), h: Sp.Spots.has(ps, a, n)) -> Sp.Spots.has(qs, a, n):
  match ps u h:
    case Nil{} _ g:
      match g:
    case Con{Sp.Spot{+b, +k}, _} Tuple{u0, _} Inl{Tuple{ea, en}}:
      %ea : Sp.Spots.has(qs, _, n)
      under.head(b, n, k, qs, some, en, u0)
    case Con{Sp.Spot{_, _}, +rest} Tuple{_, us} Inr{t}:
      under.has(rest, qs, a, n, some, us, t)

def under.past(ps: Spots(), +qs: Spots(), u: Under(ps, qs)) -> Under(Sp.Spots.past(ps), qs):
  match ps u:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{_, 0n}, _} Tuple{_, t}:
      t
    case Con{Sp.Spot{_, 1n+_}, +rest} Tuple{_, t}:
      under.past(rest, qs, t)

def under.pick(b: Bool, +ps: Spots(), +qs: Spots(), +u: Under(ps, qs)) -> Under(Bool.pick(Spots(), b, Sp.Spots.past(ps), ps), qs):
  match b:
    case True{}:
      under.past(ps, qs, u)
    case False{}:
      u

def under.more(ps: Spots(), +qs: Spots(), +p: Sp.Spot, u: Under(ps, qs)) -> Under(ps, Con{p, qs}):
  match ps p u:
    case Nil{} _ _:
      Unit{}
    case Con{Sp.Spot{_, _}, +rest} Sp.Spot{+c, +j} Tuple{Inl{z}, t}:
      (Inl{z}, under.more(rest, qs, Sp.Spot{c, j}, t))
    case Con{Sp.Spot{_, _}, +rest} Sp.Spot{+c, +j} Tuple{Inr{h}, t}:
      (Inr{Inr{h}}, under.more(rest, qs, Sp.Spot{c, j}, t))

def under.refl(ps: Spots()) -> Under(ps, ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Sp.Spot{+a, +n}, +rest}:
      (Inr{Inl{({==}, {==})}}, under.more(rest, rest, Sp.Spot{a, n}, under.refl(rest)))

def under.plain(ps: Spots()) -> Under(ps, Yo.Plain(ps)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Sp.Spot{_, 0n}, +rest}:
      (Inl{{==}}, under.refl(rest))
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest}:
      (Inr{Inl{({==}, {==})}}, under.more(rest, Yo.Plain(rest), Sp.Spot{a, 1n+n}, under.plain(rest)))

def cells.fit(ps: Spots(), +lo: Nat, +hi: Nat, h: Sp.Spots.fit(ps, lo, hi)) -> Sh.Cells(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{some, _}:
      K.ff(Sh.Cells(Con{Sp.Spot{a, 0n}, rest}), some)
    case Con{Sp.Spot{+a, 1n+_}, +rest} Tuple{_, Tuple{_, t}}:
      cells.fit(rest, lo, a, t)

def gen.cells(+qs: Spots(), +a: Nat, c: Sh.Cells(qs)) -> {Sp.Spots.gen(qs, a) == qs : Spots()}:
  %Equal.sym(Bool, Sp.Spots.below(qs, a), False{}, Sh.below.none(qs, a, c)) : {Bool.pick(Spots(), _, Sp.Spots.past(qs), qs) == qs : Spots()}
  {==}

def Unders(+xs: Sp.Tree, +m: Words(), +qs: Spots(), +ks: Spots()) -> Type:
  @+new: Spots() -> @+ps: Spots() -> @+a: Nat -> @+u: Under(ps, qs) -> Sh.Sees.list(xs, m, new, ps, ks, a) -> Sh.Sees.list(xs, m, new, qs, ks, a)

def unmark.where(+t: Nt.Cell, +xs: Sp.Tree, +m: Words(), +new: Spots(), +ps: Spots(), +qs: Spots(), +ks: Spots(), +a: Nat, +c: Sh.Cells(qs), +u: Under(ps, qs), +some: Sp.Le(1n, Sp.Tree.count(xs)), wh: Sh.Where(t, xs, m, new, ps, ks, a), ih: Unders(xs, m, qs, ks)) -> Sh.Where(t, xs, m, new, qs, ks, a):
  match wh:
    case Inl{(has, kids)}:
      Inl{(has, ih(new, ps, a, u, kids))}
    case Inr{Inl{(has, kids)}}:
      Inr{Inl{(under.has(ps, qs, a, Sp.Tree.count(xs), some, u, has), (%Equal.sym(Spots(), Sp.Spots.gen(qs, a), qs, gen.cells(qs, a, c)) : Sh.Sees.list(xs, m, Nil{}, _, ks, a);
        ih(Nil{}, Sp.Spots.gen(ps, a), a, under.pick(Sp.Spots.below(ps, a), ps, qs, u), kids)))}}
    case Inr{Inr{Inl{f}}}:
      Inr{Inr{Inl{f}}}
    case Inr{Inr{Inr{f}}}:
      Inr{Inr{Inr{f}}}

def unmark.cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +new: Spots(), +ps: Spots(), +qs: Spots(), +ks: Spots(), +c: Sh.Cells(qs), +u: Under(ps, qs), +w: Nt.Wd, h: Sh.Cell.of(t, d, xs, m, new, ps, ks, w), ih: Unders(xs, m, qs, ks)) -> Sh.Sees.at(Sp.Tree.cell{t, d, xs}, m, new, qs, ks, Sp.At.word{w}):
  (+a, (+o, (e, (size, (+some, wh))))) = h
  Sh.cell.out(t, d, xs, m, new, qs, ks, a, o, w, e, (size, (some, unmark.where(t, xs, m, new, ps, qs, ks, a, c, u, some, wh, ih))))

# what holds with a mark holds without it
def unmark(x: Sp.Tree, +m: Words(), +new: Spots(), +ps: Spots(), +qs: Spots(), +ks: Spots(), +c: Sh.Cells(qs), +u: Under(ps, qs), p: Sp.At, h: Sh.Sees.at(x, m, new, ps, ks, p)) -> Sh.Sees.at(x, m, new, qs, ks, p):
  match x p h:
    case Sp.Tree.leaf{_} Sp.At.word{_} g:
      g
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} g:
      unmark.cell(t, d, xs, m, new, ps, qs, ks, c, u, w, Sh.cell.inv(t, d, xs, m, new, ps, ks, w, g), +new1 => +ps1 => +a => +u1 => h0 => unmark(xs, m, new1, ps1, qs, ks, c, u1, Sp.At.list{a}, h0))
    case Sp.Tree.nil{} Sp.At.list{_} _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Tuple{g, gs}:
      (unmark(z, m, new, ps, qs, ks, c, u, Sp.At.word{Nt.Mem.get(m, a)}, g), unmark(xs, m, new, ps, qs, ks, c, u, Sp.At.list{1n+a}, gs))
    case Sp.Tree.leaf{_} Sp.At.list{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} g:
      match g:
    case Sp.Tree.nil{} Sp.At.word{_} g:
      match g:
    case Sp.Tree.con{_, _} Sp.At.word{_} g:
      match g:

def size.plain(ps: Spots()) -> {Mk.Size(Yo.Plain(ps)) == Mk.Size(ps) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Sp.Spot{_, 0n}, _}:
      {==}
    case Con{Sp.Spot{_, 1n+(+n)}, +rest}:
      Equal.cong(Nat, Nat, k => Nat.add(1n+n, k), Mk.Size(Yo.Plain(rest)), Mk.Size(rest), size.plain(rest))

def size.young(ps: Spots()) -> Sp.Le(Mk.Size(Yo.Young(ps)), Mk.Size(ps)):
  match ps:
    case Nil{}:
      {==}
    case Con{Sp.Spot{_, 0n}, +rest}:
      K.le.of_zero(Mk.Size(rest))
    case Con{Sp.Spot{_, 1n+(+n)}, +rest}:
      K.le.mono(n, Mk.Size(Yo.Young(rest)), Mk.Size(rest), size.young(rest))

# without the memory all cells of the old space are young ones
def seen.all(+q: R.Places, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +xs: Sp.Tree, +r: Nat, +m: Words(), +b: Nat, +top: Nat, +cs: Spots(), seen: Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs)) -> Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, Lm.Old(q), top, Yo.Plain(cs)):
  ((+ages, (+sz, +si)), (hx, (wf, (st, (_, rn))))) = seen
  +o = Lm.Old(q)
  +ps = Yo.Plain(cs)
  +fp = Yo.plain.fit(cs, o, top, b, ages)
  ((Yo.fit.aged(ps, o, top, fp), (Yo.size.all(cs, o, Sp.Tree.count(xs), b, top, ages, sz), (%Equal.sym(Nat, Mk.Size(ps), Mk.Size(cs), size.plain(cs)) : Sp.Le(_, Lm.Was.count(was)); si))), (unmark(xs, m, Nil{}, cs, ps, ks, cells.fit(ps, o, top, fp), under.plain(cs), Sp.At.list{r}, hx), (wf, (st, (fresh.old(dn, o), rn)))))

# the memory was used up to here before the collection
def Used(+y: Rt.Layout, +lq: Sp.Lim, +used: Nat, +r: Nat, +n: Nat, +top: Nat, +full: Nat, +end: Nat) -> Data:
  Sp.And(Ga.Rooted(y, lq, used, r, full, end), Sp.And(Few(lq, y, used), Sp.Le(top, Nat.add(used, Nat.add(n, r)))))

# the run of Rt.ensure in the program of the lane
def ensure.run(+k: Nat, +y: Rt.Layout, +q: R.Places, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +placed: R.Placed(us, q), +linked: Sp.Funs.in(Lb.Lane.funs(y, Lm.Room.fun(y), major), fs), +m: Words(), +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +arg: Nat, +w: Nt.Wd, +end1: Nat, +h: Hp.Eng,
  run: {En.Ensure(k, arg, m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end, next)), g, One(y)) == Nt.Res.ret{w, Hp.State.of(m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end1, next)), h)} : Nt.Res}) ->
  {Ensure(k, q, fs, us, m, b, c, top, full, end, next, g, arg) == Nt.Res.ret{w, Now(q, us, m, b, c, top, full, end1, next, h)} : Nt.Res}:
  +rg = Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end, next))
  Equal.trans(Nt.Res, Ensure(k, q, fs, us, m, b, c, top, full, end, next, g, arg), R.Res.wide(En.Ensure(k, arg, m, rg, g, One(y)), us), Nt.Res.ret{w, Now(q, us, m, b, c, top, full, end1, next, h)}, ensure.wide(k, y, q, fs, major, us, placed, linked, arg, m, rg, g),
    Equal.cong(Nt.Res, Nt.Res, z => R.Res.wide(z, us), En.Ensure(k, arg, m, rg, g, One(y)), Nt.Res.ret{w, Hp.State.of(m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end1, next)), h)}, run))

# there was not as much memory
def check.less(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: Spots(),
  +seen: Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), +te: Sp.Le(top, end), +used: Nat, +us0: Used(y, lq, used, r, Sp.Tree.count(xs), top, full, end), +exp: Late.exp(y, us, Lm.Old(q), a, top), +h: Hp.Eng, +end1: Nat, +held: Held(k, y, q, lq, full, h, end1), +gr: En.Grown(g, h), +up: Sp.Le(end, end1),
  +run: {Ensure(2n+k, q, fs, us, m, b, c, top, full, end, next, g, Late(y, Lm.Old(q), a, top)) == Nt.Res.ret{Nt.Wd.none{}, Now(q, us, m, b, c, top, full, end1, next, h)} : Nt.Res}, mj: Majors(k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, c, full, next, g)) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Code.check(y), 2n+k, Ga.Ls(r, Sp.Tree.count(xs), a, v, b, c), Now(q, us, m, b, c, top, full, end, next, g), fs):
  (_, (_, ((+few, _), (+placed, (_, ((+al, _), _)))))) = known
  ((+ages, _), _) = seen
  (+rt, (+fu, +ft)) = us0
  (+pg1, (_, (_, (_, (_, +bd1))))) = held
  +o = Lm.Old(q)
  check.all(2n+k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, m, v, b, c, top, full, end, end1, next, g, h, get.old(us, q, placed), exp, run, gr,
    mj(m, top, o, h, end1, Yo.Plain(cs), (held, (gr, (K.le.trans(top, end, end1, te, up), (seen.all(q, fl, dn, ks, was, xs, r, m, b, top, cs, seen), (later.all(y, q, lq, a, top, end1, al),
      roomy.all(y, q, lq, h, Sp.Tree.count(xs), r, used, top, full, end1, al, pg1, bd1, Ga.rooted.later(y, lq, used, r, full, end, end1, rt, up), few, fu, ft, Wr.aged.le(cs, o, top, b, ages)))))))))

def check.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: Spots(),
  +held: Held(k, y, q, lq, full, g, end), +seen: Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), +wh: Whole(dn, Lm.Old(q), v, b, c), +te: Sp.Le(top, end), +used: Nat, +us0: Used(y, lq, used, r, Sp.Tree.count(xs), top, full, end), +exp: Late.exp(y, us, Lm.Old(q), a, top),
  s: En.Ensured(y, 2n+k, Late(y, Lm.Old(q), a, top), m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end, next)), g, One(y)), mj: Majors(k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, c, full, next, g)) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Code.check(y), 2n+k, Ga.Ls(r, Sp.Tree.count(xs), a, v, b, c), Now(q, us, m, b, c, top, full, end, next, g), fs):
  (_, (+linked, (_, (+placed, _)))) = known
  (+h, (+end1, (+ok1, (+run, (+pg1, (+gr, (+up, alt))))))) = s
  match alt:
    case Inl{(e, le)}:
      +arg = Late(y, Lm.Old(q), a, top)
      +rg = Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end, next))
      +w = Hp.State.of(m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end1, next)), h)
      check.there(k, y, q, lq, fl, dn, ks, was, fs, major, us, xs, a, known, r, m, v, b, c, top, full, end, next, g, cs, seen, wh, exp, h, end1, held.later(k, y, q, lq, full, g, end, h, end1, held, pg1, gr, up), gr, K.le.trans(top, end, end1, te, up), le,
        ensure.run(2n+k, y, q, fs, major, us, placed, linked, m, b, c, top, full, end, next, g, arg, Nt.Wd.num{0n}, end1, h,
          (%e : {En.Ensure(2n+k, arg, m, rg, g, One(y)) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), w} : Nt.Res}; run : {En.Ensure(2n+k, arg, m, rg, g, One(y)) == Nt.Res.ret{Nt.Wd.num{0n}, w} : Nt.Res})), mj, Mm.le.or(c, top))
    case Inr{(e, _)}:
      +arg = Late(y, Lm.Old(q), a, top)
      +rg = Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end, next))
      +w = Hp.State.of(m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end1, next)), h)
      check.less(k, y, q, lq, fl, dn, ks, was, fs, major, us, xs, a, known, r, m, v, b, c, top, full, end, next, g, cs, seen, te, used, us0, exp, h, end1, held.later(k, y, q, lq, full, g, end, h, end1, held, pg1, gr, up), gr, up,
        ensure.run(2n+k, y, q, fs, major, us, placed, linked, m, b, c, top, full, end, next, g, arg, Nt.Wd.none{}, end1, h,
          (%e : {En.Ensure(2n+k, arg, m, rg, g, One(y)) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), w} : Nt.Res}; run : {En.Ensure(2n+k, arg, m, rg, g, One(y)) == Nt.Res.ret{Nt.Wd.none{}, w} : Nt.Res})), mj)

# the old space ends past the limit
def check.go(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: Spots(),
  +held: Held(k, y, q, lq, full, g, end), +seen: Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), +wh: Whole(dn, Lm.Old(q), v, b, c), +te: Sp.Le(top, end), +used: Nat, +us0: Used(y, lq, used, r, Sp.Tree.count(xs), top, full, end), mj: Majors(k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, c, full, next, g)) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Code.check(y), 2n+k, Ga.Ls(r, Sp.Tree.count(xs), a, v, b, c), Now(q, us, m, b, c, top, full, end, next, g), fs):
  (+fine, (_, ((_, (_, +ask)), (+placed, (+gaps, _))))) = known
  (+pg, (+ok, (+enough, _))) = held
  ((+ages, _), _) = seen
  +o = Lm.Old(q)
  check.of(k, y, q, lq, fl, dn, ks, was, fs, major, us, xs, a, known, r, m, v, b, c, top, full, end, next, g, cs, held, seen, wh, te, used, us0,
    late.exp(y, us, o, a, top, end, En.cap.of(g, end, ok, pg), ask, Ga.fine.again(y, fine), te, Wr.aged.le(cs, o, top, b, ages), get.old(us, q, placed), gaps),
    Re.ensured.eng(2n+k, y, One(y), Fu.ensure(y, One(y), Sw.funs.self(y)), Mj.fine.grow(y, fine), Late(y, o, a, top), m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end, next)), g, pg, ok, K.le.trans(2n+Hp.Eng.max(g), k, 2n+k, Mj.steps.max(g, k, enough), L.le.up(2n, k))), mj)

def after(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: Spots(),
  +held: Held(k, y, q, lq, full, g, end), +seen: Seen(Lm.Old(q), fl, dn, ks, was, xs, r, m, b, top, cs), +wh: Whole(dn, Lm.Old(q), v, b, c), +te: Sp.Le(top, end), +used: Nat, +us0: Used(y, lq, used, r, Sp.Tree.count(xs), top, full, end), +vf: Sp.Le(v, full), mj: Majors(k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, c, full, next, g),
  o: Sp.Alt(Sp.Le(v, top), Sp.Le(1n+top, v))) ->
  Ends(y, q, lq, fl, dn, ks, was, g, xs, a, us, Code.after(y), 2n+k, Ga.Ls(r, Sp.Tree.count(xs), a, v, b, c), Past(q, us, m, hp, top, full, end, next, g), fs):
  match known o:
    case Tuple{+fine, Tuple{+linked, Tuple{+asks, Tuple{+placed, +rest}}}} Inl{le}:
      after.late(2n+k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, Sp.Tree.count(xs), m, v, b, c, hp, top, full, end, next, g, get.start(us, q, placed), le,
        check.go(k, y, q, lq, fl, dn, ks, was, fs, major, us, xs, a, (fine, (linked, (asks, (placed, rest)))), r, m, v, b, c, top, full, end, next, g, cs, held, seen, wh, te, used, us0, mj))
    case Tuple{+fine, Tuple{+linked, Tuple{Tuple{+few, Tuple{+asks, +ask}}, Tuple{+placed, +rest}}}} Inr{+lt}:
      after.room(2n+k, y, q, lq, fl, dn, ks, was, fs, us, xs, a, r, Sp.Tree.count(xs), m, v, b, c, hp, top, full, end, next, g, get.start(us, q, placed), lt,
        roomed(k, y, q, lq, fl, dn, ks, was, fs, major, us, xs, a, (fine, (linked, ((few, (asks, ask)), (placed, rest)))), r, m, b, c, top, full, end, next, g, cs, held, seen, te, whole.limit(dn, q, v, b, c, m, cs, ks, top, Sp.Tree.count(xs), r, xs, wh, lt),
          Lm.asked.room(y, lq, a, top, full, end, asks, K.le.trans(1n+top, v, full, lt, vf))))

# The scan
# --------

def high.aged(ps: Spots(), +lo: Nat, +hi: Nat, +b: Nat, +four: Sp.Le(4n, lo), h: Sp.Spots.aged(ps, lo, hi, b)) -> Sh.High(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{_, Tuple{_, +f}}:
      (K.le.trans(4n, lo, a, four, Wr.fit.le(rest, lo, a, f)), M.high.fit(rest, lo, a, four, f))
    case Con{Sp.Spot{+a, 1n+_}, +rest} Tuple{_, +t}:
      (K.le.trans(4n, lo, a, four, Wr.aged.le(rest, lo, a, b, t)), high.aged(rest, lo, a, b, four, t))

# the memory may end earlier than it can
def far.less(ps: Spots(), +lo: Nat, +hi: Nat, +at: Nat, +at2: Nat, +ens: Nat, +ens2: Nat, +up: Sp.Le(at, at2), +dn: Sp.Le(ens2, ens), h: Sm.Spots.far(ps, lo, hi, at, ens)) -> Sm.Spots.far(ps, lo, hi, at2, ens2):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +n}, +rest} Tuple{o, Tuple{Inl{e}, t}}:
      (o, (Inl{K.le.trans(Nat.add(n, a), at, at2, e, up)}, far.less(rest, lo, hi, at, at2, ens, ens2, up, dn, t)))
    case Con{Sp.Spot{+a, +n}, +rest} Tuple{o, Tuple{Inr{Tuple{s, Tuple{e, f}}}, t}}:
      (o, (Inr{(s, (K.le.trans(ens2, ens, a, dn, e), f))}, far.less(rest, lo, hi, at, at2, ens, ens2, up, dn, t)))

# the address that the memory reaches: the roots at r, and a copy of the nursery
def Reach(+q: R.Places, +hp: Nat, +n: Nat, +r: Nat) -> Nat:
  Nat.add(Nat.sub(hp, Lm.Start(q)), Nat.add(n, r))

def Scan.env(+y: Rt.Layout, +q: R.Places, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng) -> Lk.Env:
  Lk.Env{hp, Lm.Lim(q), full, end, next, g, One(y), end}

# the roots, and the words that move
def Need(+new: Spots(), +n: Nat, +r: Nat) -> Nat:
  Nat.add(Mk.Size(new), Nat.add(n, r))

def need.reach(+q: R.Places, +hp: Nat, +n: Nat, +r: Nat, +new: Spots(), +fn: Sp.Spots.fit(new, Lm.Start(q), hp)) -> Sp.Le(Need(new, n, r), Reach(q, hp, n, r)):
  Al.left.start(Mk.Size(new), Lm.Start(q), hp, Nat.add(n, r), Reach(q, hp, n, r), Mk.size.le(new, Lm.Start(q), hp, fn), K.le.refl(Reach(q, hp, n, r)))

# the cells after the scan have no more words than those before it
def size.scan(+ns: Spots(), +new: Spots(), +old: Spots(), +c: Nat, +top: Nat, +fit: Sp.Spots.fit(ns, c, top), +tens: Sp.Le(top, Nat.add(Mk.Size(new), c))) -> Sp.Le(Mk.Size(Kp.app(ns, old)), Nat.add(Mk.Size(new), Mk.Size(old))):
  %Equal.sym(Nat, Mk.Size(Kp.app(ns, old)), Nat.add(Mk.Size(ns), Mk.Size(old)), Yo.size.app(ns, old)) : Sp.Le(_, Nat.add(Mk.Size(new), Mk.Size(old)))
  L.lin([Mk.Size(ns), Mk.Size(new), Mk.Size(old), c, top], L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.P{L.V{0n}, L.V{3n}}, L.V{4n}}, L.F{L.V{4n}, L.P{L.V{1n}, L.V{3n}}}], (Mk.size.le(ns, c, top, fit), (tens, Unit{})), {==})

def scanned(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  +before: Before(k, y, q, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old)) ->
  Lc.Scanned(2n+k, Scan.env(y, q, hp, full, end, next, g), Lm.Start(q), hp, r, Nat.add(Sp.Tree.count(xs), r), Need(new, Sp.Tree.count(xs), r), new, old, ks, xs, m, us, fs):
  (_, (+linked, (_, (+placed, (_, (_, (+ck, _))))))) = known
  ((+pg, (+ok, (+enough, _))), ((+four, (+fn, (+fo, +ho))), (+ee, (_, (_, (+hx, (_, (_, +fk)))))))) = before
  +n = Sp.Tree.count(xs)
  +lo = Lm.Start(q)
  +o = Lm.Old(q)
  +e1 = Need(new, n, r)
  +ex = need.reach(q, hp, n, r, new, fn)
  +e2 = K.le.trans(e1, Reach(q, hp, n, r), end, ex, ee)
  +f0 = One(y)
  +self = Sw.funs.self(y)
  +or = Wr.aged.le(old, o, r, b, fo)
  +hr = K.le.trans(hp, o, r, ho, or)
  +most = Rm.end.most(g, end, ok, pg)
  +se = Rm.enough.end(k, end, Most(g), enough, most)
  +fuel = L.lin([hp, e1, k, r, end], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}, [L.F{L.V{1n}, L.V{4n}}, L.F{L.P{L.C{4n}, L.V{4n}}, L.V{2n}}, L.F{L.V{0n}, L.V{3n}}], (e2, (se, (hr, Unit{}))), {==})
  Lc.scan.lane(2n+k, Scan.env(y, q, hp, full, end, next, g), lo, hp, r, Nat.add(n, r), e1, new, old, ks, xs, m, y, q, us, placed, fs, Lb.base(y, q, f0, fs, Lm.Room.fun(y), major, self, linked),
    (pg, (En.cap.of(g, end, ok, pg), (Fu.scan(y, f0, self), (Fu.move(y, f0, self), (Fu.copy(y, f0, self), Fu.follow(y, f0, self)))))), four, fn, hr, L.le.up(n, r),
    Sm.far.of(old, lo, hp, r, e1, Yo.aged.over(old, o, r, b, fo, lo, hp, r, ho, K.le.refl(r))), far.less(ks, lo, hp, o, r, Most(g), e1, or, K.le.trans(e1, end, Most(g), e2, most), fk), ck, {==}, hx,
    K.le.refl(e1), (e2, fuel))

# how many words there were does not count in the end
def got.words(+z: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +m: Words(), +r: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, e: Rm.Got, h: Lm.Got.is(y, q, lq, fl, dn, ks, Lm.Was{m, r, z}, g, xs, a, e)) -> Lm.Got.is(y, q, lq, fl, dn, ks, Lm.Was{m, r, 0n}, g, xs, a, e):
  match e h:
    case Rm.Got.goes{_, _, _, _, _} g0:
      g0
    case Rm.Got.full{_, _, _} g0:
      g0

def gathered(+z: Nat, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.gather()}) == Some{Gather.fun(y)} : Maybe<&2, Nt.Fun>},
  es: {Nt.Wds.get(us, 4n) == Some{Nt.Wd.adr{Lm.Start(q)}} : Maybe<&2, Nt.Wd>}, +m2: Words(), +top2: Nat, +run: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{r}], Past(q, us, m, hp, top, full, end, next, g), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Past(q, us, m2, hp, top2, full, end, next, g)} : Nt.Res},
  h: Ends(y, q, lq, fl, dn, ks, Lm.Was{m, r, z}, g, xs, a, us, Code.after(y), k, Ga.Ls(r, Sp.Tree.count(xs), a, v, b, c), Past(q, us, m2, hp, top2, full, end, next, g), fs)) -> Gathered(1n+k, y, q, lq, fl, dn, ks, fs, us, xs, a, r, v, m, Gather.regs(q, b, c, hp, top, full, end, next), g):
  (+e, (rest, got)) = h
  (e, (D.fun.run(Gather.fun(y), k, Ga.Gather.words(r, Sp.Tree.count(xs), a, v), Lm.St(m, Gather.regs(q, b, c, hp, top, full, end, next), g, us), fs, R.Res.wide(Rm.Got.res(e), us), found, {==},
    (Nt.Wd.adr{b}, ({==}, (Nt.Wd.adr{c}, ({==}, (Nt.Wd.adr{Lm.Start(q)}, (es, (Nt.Wd.adr{hp}, ({==}, ([Nt.Wd.adr{r}], (Nt.Wd.num{0n}, (Past(q, us, m2, hp, top2, full, end, next, g), ({==}, (run, rest)))))))))))))), got.words(z, y, q, lq, fl, dn, ks, m, r, g, xs, a, e, got)))

def gather.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: Known(y, q, lq, fs, major, us, ks, xs, a), +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  +before: Before(k, y, q, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old), mj: Majors(k, y, q, lq, fl, dn, ks, Lm.Was{m, r, Nat.add(Mk.Size(new), Mk.Size(old))}, fs, us, xs, a, r, c, full, next, g),
  s: Lc.Scanned(2n+k, Scan.env(y, q, hp, full, end, next, g), Lm.Start(q), hp, r, Nat.add(Sp.Tree.count(xs), r), Need(new, Sp.Tree.count(xs), r), new, old, ks, xs, m, us, fs)) ->
  Gathered(3n+k, y, q, lq, fl, dn, ks, fs, us, xs, a, r, v, m, Gather.regs(q, b, c, hp, Nat.add(Sp.Tree.count(xs), r), full, end, next), g):
  (_, (+linked, (_, (+placed, (_, ((+al, _), (_, +hk))))))) = known
  (+held, ((+four, (+fn, (+fo, +ho))), (+ee, ((+rt, +wi), (+vf, (_, (+wf, (+wh, _)))))))) = before
  (+js, ((+cj, (+cl, +sj)), (+m2, (+top, (+ns, (+zs, (+run, ((+wl, (+hx2, (_, (+fit, (_, (+tens, (_, (_, +went)))))))), (+sm, _))))))))) = s
  +n = Sp.Tree.count(xs)
  +o = Lm.Old(q)
  +te = K.le.trans(top, Need(new, n, r), Reach(q, hp, n, r), tens, need.reach(q, hp, n, r, new, fn))
  +st = Wr.fit.le(new, Lm.Start(q), hp, fn)
  +or = Wr.aged.le(old, o, r, b, fo)
  +cs = Kp.app(ns, old)
  +fo4 = K.le.trans(4n, Lm.Start(q), o, four, K.le.trans(Lm.Start(q), hp, o, st, ho))
  +hc = M.high.app(ns, old, M.high.fit(ns, Nat.add(n, r), top, K.le.trans(4n, r, Nat.add(n, r), K.le.trans(4n, o, r, fo4, or), L.le.up(n, r)), fit), high.aged(old, o, r, b, fo4, fo))
  +see = M.sees.of(xs, m, m2, cs, js, ks, r, cj, cl, sj, hk, hc, sm, (%Equal.sym(Spots(), Kp.app(cs, js), Kp.app(ns, Kp.app(old, js)), K.app.assoc(Sp.Spot, ns, old, js)) : Sp.Holds.list(xs, m2, Nil{}, _, r); hx2))
  +seen = {((Wr.aged.app(ns, old, o, r, Nat.add(n, r), top, b, fit, fo, L.le.up(n, r)), (Yo.size.new(ns, old, o, n, r, b, top, fit, fo), size.scan(ns, new, old, Nat.add(n, r), top, fit, tens))), (see, (Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fl, Lws.flat(m2, Lws.Low{m, 2n}, wl), wf), ((or, (sm, went)), (whole.fresh(dn, o, v, b, c, wh), Wr.fit.le(ns, Nat.add(n, r), top, fit)))))) : Seen(o, fl, dn, ks, Lm.Was{m, r, Nat.add(Mk.Size(new), Mk.Size(old))}, xs, r, m2, b, top, cs)}
  gathered(Nat.add(Mk.Size(new), Mk.Size(old)), 2n+k, y, q, lq, fl, dn, ks, fs, us, xs, a, r, m, v, b, c, hp, Nat.add(n, r), full, end, next, g, found.gather(y, fs, major, linked), get.start(us, q, placed), m2, top, run,
    after(k, y, q, lq, fl, dn, ks, Lm.Was{m, r, Nat.add(Mk.Size(new), Mk.Size(old))}, fs, major, us, xs, a, known, r, m2, v, b, c, hp, top, full, end, next, g, cs, held, seen, wh, K.le.trans(top, Reach(q, hp, n, r), end, te, ee), Nat.sub(hp, Lm.Start(q)), (rt, (few.of(lq, y, q, hp, al, ho, st), te)), vf, mj, Mm.le.or(v, top)))

# LEMMA: what Rt.gather does in a lane, outside of a stop
def gather.lane(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +xs: Sp.Tree, +a: Nat) -> Gathers(k, y, q, lq, fl, dn, ks, fs, major, us, xs, a):
  +known => +r => +m => +v => +b => +c => +hp => +full => +end => +next => +g => +new => +old => +before => mj =>
    gather.of(k, y, q, lq, fl, dn, ks, fs, major, us, xs, a, known, r, m, v, b, c, hp, full, end, next, g, new, old, before, mj, scanned(k, y, q, lq, fl, dn, ks, fs, major, us, xs, a, known, r, m, v, b, c, hp, full, end, next, g, new, old, before))

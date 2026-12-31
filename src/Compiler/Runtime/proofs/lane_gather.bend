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
import ./gc_slide.bend as Sl
import ./gc_ensure.bend as En
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_funs.bend as Fu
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
  Sp.And(Sp.Layout.fine(y), Sp.And(Sp.Funs.in(Lb.Lane.funs(y, Lm.Room.fun(y), major), fs), Sp.And(Sp.And(Sp.Le(Sp.Tree.count(xs), Nu.n40()), Sp.And(Sp.Lim.asks(lq, xs, a), Sp.Le(a, U32.to_nat(Sp.Ask.most())))),
    Sp.And(R.Placed(us, q), Sp.And({Nt.Wds.get(us, 6n) == Some{Nt.Wd.num{0n}} : Maybe<&2, Nt.Wd>}, Sp.And(Lm.Alone(lq, y, q), Sp.And(Sh.Cells(ks), Sh.High(ks))))))))

# of the engine g, whose memory ends at end; there are k steps for each word
def Held(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +full: Nat, +g: Hp.Eng, +end: Nat) -> Data:
  Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(Rm.Enough(g, k), Sp.And(Lm.Places.fine(y, q, end), Sp.And(Sp.Le(Rt.Layout.spare(y), end), Re.Bound(y, lq, g, full))))))

# of the old space from o to top, whose young cells start at b: as gc_major.bend
def Aged(+o: Nat, +cs: Spots(), +n: Nat, +top: Nat, +b: Nat) -> Data:
  Sp.And(Sp.Spots.aged(cs, o, top, b), Sp.Le(Nat.add(Mk.Size(Yo.Young(cs)), Nat.add(n, b)), top))

# of the memory m after the scan of the nursery: m0 is that before
def Seen(+o: Nat, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +m0: Words(), +xs: Sp.Tree, +r: Nat, +m: Words(), +b: Nat, +top: Nat, +cs: Spots()) -> Data:
  Sp.And(Aged(o, cs, Sp.Tree.count(xs), top, b), Sp.And(Sh.Sees.list(xs, m, Nil{}, cs, ks, r), Sp.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, Sp.And(Sh.Stays(ks, m0, m), Sp.And(M.Fresh(dn, o, b), Sp.Le(Nat.add(Sp.Tree.count(xs), r), top))))))

# What Rt.major does
# ------------------

def Major.at(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +m0: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +top: Nat, +full: Nat, +g0: Hp.Eng, +b: Nat, +g: Hp.Eng, +end: Nat, +cs: Spots()) -> Data:
  Sp.And(Held(k, y, q, lq, full, g, end), Sp.And(En.Grown(g0, g), Sp.And(Sp.Le(top, end), Sp.And(Seen(Lm.Old(q), fl, dn, ks, m0, xs, r, m, b, top, cs), Sp.And(Mj.Later(y, lq, b, a, top, end), Re.Roomy(y, lq, g, Mj.Major.arg(Sp.Tree.count(xs), top, b)))))))

def Majored(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +m0: Words(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +rg: Sp.Regs, +g: Hp.Eng) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.major()}, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], Lm.St(m, rg, g, us), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res}, Lm.Got.is(y, q, lq, fl, dn, ks, m0, g, xs, a, e)))

# Rt.major from the state after the scan, with the young cells from b on, and with an engine g that has grown from g0
def Majors(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +m0: Words(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +c: Nat, +full: Nat, +next: Nt.Wd, +g0: Hp.Eng) -> Type:
  @+m: Words() -> @+top: Nat -> @+b: Nat -> @+g: Hp.Eng -> @+end: Nat -> @+cs: Spots() -> @+at: Major.at(k, y, q, lq, fl, dn, ks, m0, xs, a, r, m, top, full, g0, b, g, end, cs) ->
    Majored(2n+k, y, q, lq, fl, dn, ks, m0, fs, us, xs, a, r, m, Lm.Rest.regs(q, Ga.Rest.after(b, c, top, full, end, next)), g)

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
    Sp.And(Sp.Le(Nat.add(used, Nat.add(Sp.Tree.count(xs), r)), end), Sp.And(Ga.Rooted(y, lq, used, r, full, end), Sp.And(Sp.Le(v, full), Sp.And(Sh.Sees.list(xs, m, new, old, ks, r),
      Sp.And({Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, Sp.And(Whole(dn, Lm.Old(q), v, b, c), Sm.Spots.far(ks, Lm.Start(q), hp, Lm.Old(q), Most(g))))))))))

def Gather.regs(+q: R.Places, +b: Nat, +c: Nat, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Sp.Regs:
  Sp.Regs{hp, Lm.Lim(q), Nt.Wd.adr{b}, Nt.Wd.adr{c}, top, full, end, next}

def Gathered(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +v: Nat, +m: Words(), +rg: Sp.Regs, +g: Hp.Eng) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, v), Lm.St(m, rg, g, us), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res}, Lm.Got.is(y, q, lq, fl, dn, ks, m, g, xs, a, e)))

# THE STATEMENT, which the lemma gather.lane is to prove
def Gathers(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +xs: Sp.Tree, +a: Nat) -> Type:
  @+known: Known(y, q, lq, fs, major, us, ks, xs, a) -> @+r: Nat -> @+m: Words() -> @+v: Nat -> @+b: Nat -> @+c: Nat -> @+hp: Nat -> @+full: Nat -> @+end: Nat -> @+next: Nt.Wd -> @+g: Hp.Eng -> @+new: Spots() -> @+old: Spots() ->
    @+before: Before(k, y, q, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old) -> @mj: Majors(k, y, q, lq, fl, dn, ks, m, fs, us, xs, a, r, c, full, next, g) ->
      Gathered(3n+k, y, q, lq, fl, dn, ks, fs, us, xs, a, r, v, m, Gather.regs(q, b, c, hp, Nat.add(Sp.Tree.count(xs), r), full, end, next), g)

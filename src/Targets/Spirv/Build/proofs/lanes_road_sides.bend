# The rule of a lane leaves alone what is not its own
# ===================================================
#
# From where a lane stands (Bl.Lane.tight, Bl.Where.is), for the rule of ./lanes_kept_rule.bend (near) and the one of ./lanes_kept_behind.bend (behind): the run with the shown cells alone keeps the rule of the lane (LEMMA more), a rule with more steps allows less (LEMMA less),
# and the words of the other lanes, the bottom frame and the word before the first frame of the first lane are shut (LEMMA others).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_more.bend as Cm
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/own_seen.bend as Os
import ../../../../Compiler/Runtime/proofs/low_seen.bend as Lw9
import ../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ./lanes_block.bend as Bl
import ./lanes_says.bend as Sy
import ./lanes_apart.bend as Ap
import ./kept_here.bend as Hk
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_turns.bend as Tu
import ./lanes_kept_rule.bend as Kr
import ./lanes_kept_behind.bend as Kb
import ./lanes_road_rule.bend as Rr
import ./lanes_road_shown.bend as Rs

def Spots() -> Data:
  List<&2, Gc.Spot>

def sides(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Bl.Words(), +ks: Spots(), +w: Nat, +xk: Nat, +fa: Maybe<&2, Nat>, +m: Bl.Words(), +r: Gc.Regs, +pg: Nat, +mx: Nat, +ok: List<&2, Bool>, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +n: Nat, +le: Gc.Le(Rr.sum(ks), n),
  h: Bl.Lane.tight(Ss.Fix{y, lq, max, st, ps}, Bl.Where{q, us, ks, w, xk, fa}, Ss.Here{m, r, Hp.Eng{pg, mx, ok}, new, old}, zs)) -> Gc.And(Rr.Sides(y, q, w, max, n, ks), Gc.Le(Nat.add(960n, w), Lm.Start(q))):
  ((_, (_, ((four, (sta, _)), (ce, (ap, +fa2))))), (_, (_, (+em, _)))) = h
  ((four, (ce, (le, (ap, (%em : Sm.Spots.far(ks, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), Nat.mul(_, Nt.Page.words())); fa2))))), sta)

# The word before the first frame of the first lane
# -------------------------------------------------

# base: the first word behind the watched ones
def Home(+l: Nat, +s0: Nat, +far: Maybe<&2, Nat>, +base: Nat) -> Data:
  Gc.Alt(Gc.And({l == 0n : Nat}, Gc.And({far == None{} : Maybe<&2, Nat>}, {base == s0 : Nat})), Gc.And(Gc.Le(1n, l), Gc.And(Hp.Ex(Nat, n => {far == Some{n} : Maybe<&2, Nat>}), Gc.Le(Nat.add(960n, s0), base))))

def le.less(k: Nat, +a: Nat, +b: Nat, h: Gc.Le(Nat.add(k, a), Nat.add(k, b))) -> Gc.Le(a, b):
  match k:
    case 0n:
      h
    case 1n+(+p):
      le.less(p, a, b, h)

def below(s0: Nat, +z: Nat, +y: Rt.Layout, +q: R.Places, +w: Nat, +kk: Spots(), +max: Nat, +n: Nat, +four: Gc.Le(4n, w), two: Gc.Le(2n, s0), +h: Gc.Le(s0, w)) -> Cm.Into(Rr.Off(z, y, q, w, kk, max, n), Nat.sub(s0, 1n), 1n):
  match s0 two h:
    case 0n two _:
      K.ff(Cm.Into(Rr.Off(z, y, q, w, kk, max, n), 0n, 1n), two)
    case 1n+0n two _:
      K.ff(Cm.Into(Rr.Off(z, y, q, w, kk, max, n), 0n, 1n), two)
    case 2n+(+t) _ +h:
      %Equal.sym(Nat, Nat.sub(1n+t, 0n), 1n+t, K.sub.zero(1n+t)) : Cm.Into(Rr.Off(z, y, q, w, kk, max, n), _, 1n)
      Inl{(K.le.of_zero(t), Rr.before(w, z, 2n+t, four, h))}

def word(+l: Nat, +s0: Nat, +far: Maybe<&2, Nat>, +base: Nat, +z: Nat, +y: Rt.Layout, +q: R.Places, +w: Nat, +kk: Spots(), +max: Nat, +n: Nat, +four: Gc.Le(4n, w), +sta: Gc.Le(Nat.add(960n, w), Lm.Start(q)), +two: Gc.Le(2n, s0), +eb: {Nat.add(w, 960n) == base : Nat}, h: Home(l, s0, far, base)) -> Cm.Into(Rr.Off(z, y, q, w, kk, max, n), Nat.sub(s0, 1n), 1n):
  match h:
    case Inl{Tuple{_, Tuple{_, +e}}}:
      +e2 = {Equal.trans(Nat, Nat.add(960n, w), Nat.add(w, 960n), s0, K.add.comm(960n, w), Equal.trans(Nat, Nat.add(w, 960n), base, s0, eb, e)) : {Nat.add(960n, w) == s0 : Nat}}
      %e2 : Cm.Into(Rr.Off(z, y, q, w, kk, max, n), Nat.sub(_, 1n), 1n)
      Inr{Inr{Rr.gap.to(Lm.Start(q), Nat.add(959n, w), Hk.Shut(y, q, kk), 0n, Nat.add(959n, w), K.le.refl(Nat.add(959n, w)), sta)}}
    case Inr{Tuple{_, Tuple{_, +le}}}:
      below(s0, z, y, q, w, kk, max, n, four, two, le.less(960n, s0, w, (%Equal.sym(Nat, Nat.add(960n, w), Nat.add(w, 960n), K.add.comm(960n, w)) : Gc.Le(Nat.add(960n, s0), _); (%Equal.sym(Nat, Nat.add(w, 960n), base, eb) : Gc.Le(Nat.add(960n, s0), _); le))))

def shut.all(+z: Nat, +c: Nat, +y: Rt.Layout, +q: R.Places, +w: Nat, +ks: Spots(), +max: Nat, +n: Nat, +l: Nat, +y0: Rt.Layout, +cs: S.Cells, +far: Maybe<&2, Nat>, +base: Nat, +ek: {ks == Bl.Some.words(N.Lane.apart(l, y0, cs)) : Spots()}, +two: Gc.Le(2n, Rt.Layout.start(y0)), +eb: {Nat.add(w, 960n) == base : Nat}, h: Home(l, Rt.Layout.start(y0), far, base),
  k: Gc.And(Rr.Sides(y, q, w, max, n, ks), Gc.Le(Nat.add(960n, w), Lm.Start(q)))) -> {Sy.Shut(N.Lane.others(l, y0, cs), Gv9.rule(Rr.Wide(z, c, y, q, w, ks, max, n))) == True{} : Bool}:
  ((+four, sd), +sta) = k
  +off = Rr.Off(z, y, q, w, ks, max, n)
  Rr.shut(N.Lane.others(l, y0, cs), Gv9.Wide.looks(Rr.Wide(z, c, y, q, w, ks, max, n)), off,
    (Inl{({==}, Rr.before(w, z, 4n, four, four))}, (word(l, Rt.Layout.start(y0), far, base, z, y, q, w, ks, max, n, four, sta, two, eb, h), (%ek : Rr.In(_, off); Rr.cells(ks, z, y, q, w, ks, max, n, (four, sd))))))

# The two rules
# -------------

# the steps that the rule needs for the cells of the lane
def Sum(p: Bl.Where) -> Nat:
  match p:
    case Bl.Where{_, _, ks, _, _, _}:
      Rr.sum(ks)

def Fix.y(x: Ss.Fix) -> Rt.Layout:
  match x:
    case Ss.Fix{y, _, _, _, _}:
      y

def first(+y: Rt.Layout, +q: R.Places, +w: Nat, +max: Nat, +n: Nat, +ks: Spots(), h: Gc.And(Rr.Sides(y, q, w, max, n, ks), Gc.Le(Nat.add(960n, w), Lm.Start(q)))) -> Rr.Sides(y, q, w, max, n, ks):
  (a, _) = h
  a

# LEMMA
def more.near(+l: Nat, +y0: Rt.Layout, +n0: Nat, +n: Nat, +ln: Gc.Le(n0, n), x: Ss.Fix, p: Bl.Where, cs: S.Cells, s: S.Space, +m: Bl.Words(), e: Hp.Eng, +zs: Gc.Tree, le: Gc.Le(Sum(p), n), wi: Bl.Where.is(l, y0, cs, s, p), h: Bl.Lane.tight(x, p, Bl.Space.here(s, m, e), zs)) -> Cm.More(Kr.Rule(n, x, Tu.Shown(p, cs)), Kr.Rule(n0, x, p)):
  match x p cs s e le wi h:
    case Ss.Fix{+y, +lq, +max, +st, +ps} Bl.Where{+q, +us, +ks, +w, +xk, +fa} S.Cells{+m9, +shown, +notes, +ss} S.Space{+a1, +a2, +base, +a3, +r, S.Lay{+new, +old}} Hp.Eng{+pg, +mx, +ok} +le Tuple{_, Tuple{+ek, _}} h:
      Rr.more(0n, Nat.add(959n, w), y, q, w, ks, Bl.Some.words(shown), max, n0, n, ln, (%Equal.sym(Spots(), ks, Bl.Some.words(Ap.app(shown, Rs.Rest(l, y0, S.Cells{m9, shown, notes, ss}))), ek) : Cm.Within(Os.Spans.of(Bl.Some.words(shown)), Os.Spans.of(_)); Rr.shown(shown, Rs.Rest(l, y0, S.Cells{m9, shown, notes, ss}))), first(y, q, w, max, n, ks, sides(y, lq, max, st, ps, q, us, ks, w, xk, fa, m, r, pg, mx, ok, new, old, zs, n, le, h)))

# LEMMA
def less.near(+n0: Nat, +n: Nat, +ln: Gc.Le(n0, n), x: Ss.Fix, p: Bl.Where, s: S.Space, +m: Bl.Words(), e: Hp.Eng, +zs: Gc.Tree, le: Gc.Le(Sum(p), n), h: Bl.Lane.tight(x, p, Bl.Space.here(s, m, e), zs)) -> Cm.More(Kr.Rule(n, x, p), Kr.Rule(n0, x, p)):
  match x p s e le h:
    case Ss.Fix{+y, +lq, +max, +st, +ps} Bl.Where{+q, +us, +ks, +w, +xk, +fa} S.Space{+a1, +a2, +base, +a3, +r, S.Lay{+new, +old}} Hp.Eng{+pg, +mx, +ok} +le h:
      Rr.more(0n, Nat.add(959n, w), y, q, w, ks, ks, max, n0, n, ln, Cm.within.refl(Os.Spans.of(ks)), first(y, q, w, max, n, ks, sides(y, lq, max, st, ps, q, us, ks, w, xk, fa, m, r, pg, mx, ok, new, old, zs, n, le, h)))

# LEMMA
def others.near(+l: Nat, +y0: Rt.Layout, +two: Gc.Le(2n, Rt.Layout.start(y0)), +n: Nat, x: Ss.Fix, p: Bl.Where, +cs: S.Cells, s: S.Space, +m: Bl.Words(), e: Hp.Eng, +zs: Gc.Tree, le: Gc.Le(Sum(p), n), wi: Bl.Where.is(l, y0, cs, s, p), h: Bl.Lane.tight(x, p, Bl.Space.here(s, m, e), zs)) -> {Sy.Shut(N.Lane.others(l, y0, cs), Kr.Rule(n, x, p)) == True{} : Bool}:
  match x p s e le wi h:
    case Ss.Fix{+y, +lq, +max, +st, +ps} Bl.Where{+q, +us, +ks, +w, +xk, +fa} S.Space{+a1, +a2, +base, +a3, +r, S.Lay{+new, +old}} Hp.Eng{+pg, +mx, +ok} +le Tuple{_, Tuple{+ek, Tuple{+eb, Tuple{_, ho}}}} h:
      shut.all(0n, Nat.add(959n, w), y, q, w, ks, max, n, l, y0, cs, fa, base, ek, two, eb, ho, sides(y, lq, max, st, ps, q, us, ks, w, xk, fa, m, r, pg, mx, ok, new, old, zs, n, le, h))

# LEMMA
def more.behind(+l: Nat, +y0: Rt.Layout, +n0: Nat, +n: Nat, +ln: Gc.Le(n0, n), x: Ss.Fix, p: Bl.Where, cs: S.Cells, s: S.Space, +m: Bl.Words(), e: Hp.Eng, +zs: Gc.Tree, le: Gc.Le(Sum(p), n), wi: Bl.Where.is(l, y0, cs, s, p), h: Bl.Lane.tight(x, p, Bl.Space.here(s, m, e), zs)) -> Cm.More(Kb.Rule(n, x, Tu.Shown(p, cs)), Kb.Rule(n0, x, p)):
  match x p cs s e le wi h:
    case Ss.Fix{+y, +lq, +max, +st, +ps} Bl.Where{+q, +us, +ks, +w, +xk, +fa} S.Cells{+m9, +shown, +notes, +ss} S.Space{+a1, +a2, +base, +a3, +r, S.Lay{+new, +old}} Hp.Eng{+pg, +mx, +ok} +le Tuple{_, Tuple{+ek, _}} h:
      Rr.more(960n, Nat.add(960n, w), y, q, w, ks, Bl.Some.words(shown), max, n0, n, ln, (%Equal.sym(Spots(), ks, Bl.Some.words(Ap.app(shown, Rs.Rest(l, y0, S.Cells{m9, shown, notes, ss}))), ek) : Cm.Within(Os.Spans.of(Bl.Some.words(shown)), Os.Spans.of(_)); Rr.shown(shown, Rs.Rest(l, y0, S.Cells{m9, shown, notes, ss}))), first(y, q, w, max, n, ks, sides(y, lq, max, st, ps, q, us, ks, w, xk, fa, m, r, pg, mx, ok, new, old, zs, n, le, h)))

# LEMMA
def less.behind(+n0: Nat, +n: Nat, +ln: Gc.Le(n0, n), x: Ss.Fix, p: Bl.Where, s: S.Space, +m: Bl.Words(), e: Hp.Eng, +zs: Gc.Tree, le: Gc.Le(Sum(p), n), h: Bl.Lane.tight(x, p, Bl.Space.here(s, m, e), zs)) -> Cm.More(Kb.Rule(n, x, p), Kb.Rule(n0, x, p)):
  match x p s e le h:
    case Ss.Fix{+y, +lq, +max, +st, +ps} Bl.Where{+q, +us, +ks, +w, +xk, +fa} S.Space{+a1, +a2, +base, +a3, +r, S.Lay{+new, +old}} Hp.Eng{+pg, +mx, +ok} +le h:
      Rr.more(960n, Nat.add(960n, w), y, q, w, ks, ks, max, n0, n, ln, Cm.within.refl(Os.Spans.of(ks)), first(y, q, w, max, n, ks, sides(y, lq, max, st, ps, q, us, ks, w, xk, fa, m, r, pg, mx, ok, new, old, zs, n, le, h)))

# LEMMA
def others.behind(+l: Nat, +y0: Rt.Layout, +two: Gc.Le(2n, Rt.Layout.start(y0)), +n: Nat, x: Ss.Fix, p: Bl.Where, +cs: S.Cells, s: S.Space, +m: Bl.Words(), e: Hp.Eng, +zs: Gc.Tree, le: Gc.Le(Sum(p), n), wi: Bl.Where.is(l, y0, cs, s, p), h: Bl.Lane.tight(x, p, Bl.Space.here(s, m, e), zs)) -> {Sy.Shut(N.Lane.others(l, y0, cs), Kb.Rule(n, x, p)) == True{} : Bool}:
  match x p s e le wi h:
    case Ss.Fix{+y, +lq, +max, +st, +ps} Bl.Where{+q, +us, +ks, +w, +xk, +fa} S.Space{+a1, +a2, +base, +a3, +r, S.Lay{+new, +old}} Hp.Eng{+pg, +mx, +ok} +le Tuple{_, Tuple{+ek, Tuple{+eb, Tuple{_, ho}}}} h:
      shut.all(960n, Nat.add(960n, w), y, q, w, ks, max, n, l, y0, cs, fa, base, ek, two, eb, ho, sides(y, lq, max, st, ps, q, us, ks, w, xk, fa, m, r, pg, mx, ok, new, old, zs, n, le, h))

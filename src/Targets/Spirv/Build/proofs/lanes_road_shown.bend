# The lane with the shown cells alone, and the lane with all that is not its own
# ===============================================================================
#
# Turns.law of ./lanes_turns.bend asks for the next call with the shown cells alone (Shown), for the machine shows no other ones there. So the run of Native is asked for Shown(p, cs), and what it says holds for p too: the next call, and each step keeps the rule of p, which allows more (./lanes_road_rule.bend).
# LEMMA goal: this for the whole answer of Kept.next.law. LEMMA tight, LEMMA all: the lane stands at the next call with the cells of p.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_more.bend as Cm
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/checked_passes_more.bend as Pm
import ../../../../Compiler/Native/proofs/passes.bend as Ps
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_below.bend as Be
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ./wrong_near.bend as Wn
import ./lane_called.bend as Lq
import ./lanes_apart.bend as Ap
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_kept_next.bend as Kn
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_quits.bend as Qt
import ./lanes_state.bend as S
import ./lanes_turns.bend as Tu

def Spots() -> Data:
  List<&2, Gc.Spot>

# The cells
# ---------

# what the lane p may see beside the shown cells
def twice(ps: Spots(), +qs: Spots()) -> {Bl.Some.words(Ap.app(Bl.Some.words(ps), qs)) == Bl.Some.words(Ap.app(ps, qs)) : Spots()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Gc.Spot{_, 0n}, +rest}:
      twice(rest, qs)
    case Con{Gc.Spot{+a, 1n+(+k)}, +rest}:
      Equal.cong(Spots(), Spots(), ys => Con{Gc.Spot{a, 1n+k}, ys}, Bl.Some.words(Ap.app(Bl.Some.words(rest), qs)), Bl.Some.words(Ap.app(rest, qs)), twice(rest, qs))

def sees(+x: Gc.Tree, +m: Bl.Words(), +new: Spots(), +old: Spots(), +ps: Spots(), +qs: Spots(), +t: Gc.At, h: Sh.Sees.at(x, m, new, old, Bl.Some.words(ps), t)) -> Sh.Sees.at(x, m, new, old, Bl.Some.words(Ap.app(ps, qs)), t):
  %twice(ps, qs) : Sh.Sees.at(x, m, new, old, _, t)
  Lq.wide(x, m, new, old, Bl.Some.words(ps), qs, t, h)

def each(xs: Gc.Tree, +m: Bl.Words(), +new: Spots(), +old: Spots(), +ps: Spots(), +qs: Spots(), ws: Bl.Words(), h: Bl.Sees.each(xs, m, new, old, Bl.Some.words(ps), ws)) -> Bl.Sees.each(xs, m, new, old, Bl.Some.words(Ap.app(ps, qs)), ws):
  match xs ws h:
    case Gc.Tree.nil{} Nil{} _:
      Unit{}
    case Gc.Tree.con{+x, rest} Con{+w, more} Tuple{Inl{g}, t}:
      (Inl{sees(x, m, new, old, ps, qs, Gc.At.word{w}, g)}, each(rest, m, new, old, ps, qs, more, t))
    case Gc.Tree.con{+x, rest} Con{+w, more} Tuple{Inr{Tuple{+ds, Tuple{dir, Tuple{+y, Tuple{rep, g}}}}}, t}:
      (Inr{(ds, (dir, (y, (rep, sees(y, m, new, old, ps, qs, Gc.At.word{w}, g)))))}, each(rest, m, new, old, ps, qs, more, t))
    case Gc.Tree.nil{} Con{_, _} e:
      match e:
    case Gc.Tree.con{_, _} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} _ e:
      match e:
    case Gc.Tree.cell{_, _, _} _ e:
      match e:

# the other cells of the lane l
def Rest(+l: Nat, +y: Rt.Layout, c: S.Cells) -> Spots():
  match c:
    case S.Cells{_, _, +notes, +ss}:
      List.append(&2, Gc.Spot, notes, S.Spaces.spans(P.Lanes.less(ss, l), y))

# LEMMA
def all(+l: Nat, +y: Rt.Layout, cs: S.Cells, s: S.Space, p: Bl.Where, +k: Ss.Here, +xs: Gc.Tree, +ws: Bl.Words(), wi: Bl.Where.is(l, y, cs, s, p), h: Bl.Lane.all(Tu.Shown(p, cs), k, xs, ws)) -> Bl.Lane.all(p, k, xs, ws):
  match cs s p k wi h:
    case S.Cells{_, +shown, +notes, +ss} S.Space{_, _, _, _, _, _} Bl.Where{+q, +us, +ks, +w, +x, +far} Ss.Here{+m, +r, +g, +new, +old} Tuple{_, Tuple{+e, _}} h:
      %Equal.sym(Spots(), ks, Bl.Some.words(Ap.app(shown, Rest(l, y, S.Cells{m, shown, notes, ss}))), e) : Bl.Sees.each(xs, m, new, old, _, ws)
      each(xs, m, new, old, shown, Rest(l, y, S.Cells{m, shown, notes, ss}), ws, h)

def Here.end(h: Ss.Here) -> Nat:
  match h:
    case Ss.Here{_, r, _, _, _}:
      Gc.Regs.end(r)

def higher(ps: Spots(), +lo: Nat, +hi: Nat, +to: Nat, +le: Gc.Le(hi, to), h: Ap.Within(ps, lo, hi)) -> Ap.Within(ps, lo, to):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{a1, a2}, t}:
      ((a1, K.le.trans(Nat.add(n, a), hi, to, a2, le)), higher(rest, lo, hi, to, le, t))

def far(f: Maybe<&2, Nat>, +g: Hp.Eng, +d: Hp.Eng, +ks: Spots(), +kk: Spots(), +le: Gc.Le(Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), Nat.mul(Hp.Eng.pages(d), Nt.Page.words())), a: Bl.Far.fine(f, g, ks), b: Bl.Far.fine(f, d, kk)) -> Bl.Far.fine(f, d, ks):
  match f a b:
    case None{} a _:
      higher(ks, Bl.Low(), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), Nat.mul(Hp.Eng.pages(d), Nt.Page.words()), le, a)
    case Some{+n} Tuple{_, Tuple{_, a}} Tuple{b1, Tuple{b2, _}}:
      (b1, (b2, a))

# LEMMA. h0: where the lane was at c
def tight(+l: Nat, +y: Rt.Layout, cs: S.Cells, s: S.Space, x: Ss.Fix, p: Bl.Where, h0: Ss.Here, k: Ss.Here, +zs: Gc.Tree, +ys: Gc.Tree, +le: Gc.Le(Here.end(h0), Here.end(k)), wi: Bl.Where.is(l, y, cs, s, p), a: Bl.Lane.tight(x, p, h0, zs), h: Bl.Lane.tight(x, Tu.Shown(p, cs), k, ys)) -> Bl.Lane.tight(x, p, k, ys):
  match cs s x p h0 k le wi a h:
    case S.Cells{+m9, +shown, +notes, +ss} S.Space{_, _, _, _, _, _} Ss.Fix{+y1, +lq, +max, +st, +ps} Bl.Where{+q, +us, +ks, +w, +xk, +fa} Ss.Here{+m0, +r0, Hp.Eng{+pg, +mx, +ok}, +new0, +old0} Ss.Here{+m, +r, Hp.Eng{+pg2, +mx2, +ok2}, +new, +old} +le Tuple{_, Tuple{+ek, _}}
      Tuple{pl, Tuple{Tuple{+y0, Tuple{_, Tuple{_, Tuple{+en0, _}}}}, Tuple{+f0, Tuple{+em, _}}}} Tuple{_, Tuple{Tuple{+y2, Tuple{sd, Tuple{ft, Tuple{+en, Tuple{eg, Tuple{pa, Tuple{li, Tuple{mk, Tuple{se, _}}}}}}}}}, Tuple{+f1, Tuple{+em2, fl}}}}:
      +kk = Bl.Some.words(shown)
      +q0 = Rest(l, y, S.Cells{m9, shown, notes, ss})
      +e3 = {Equal.trans(Nat, mx, max, mx2, em, Equal.sym(Nat, mx2, max, em2)) : {mx == mx2 : Nat}}
      +lw = {(%en0 : Gc.Le(_, Nat.mul(pg2, Nt.Page.words())); (%en : Gc.Le(Gc.Regs.end(r0), _); le)) : Gc.Le(Nat.mul(pg, Nt.Page.words()), Nat.mul(pg2, Nt.Page.words()))}
      +s2 = {(%Equal.sym(Spots(), ks, Bl.Some.words(Ap.app(shown, q0)), ek) : Sh.Sees.list(y2, m, new, old, _, 1n+w); sees(y2, m, new, old, shown, q0, Gc.At.list{1n+w}, se)) : Sh.Sees.list(y2, m, new, old, ks, 1n+w)}
      ((%e3 : Lc.Place(y1, q, lq, ks, us, w, Nat.mul(_, Nt.Page.words())); pl), ((y2, (sd, (ft, (en, (eg, (pa, (li, (mk, (s2, Unit{}))))))))), (far(fa, Hp.Eng{pg, mx, ok}, Hp.Eng{pg2, mx2, ok2}, ks, kk, lw, f0, f1), (em2, fl))))

# The run
# -------

def not.bad(+r: Nt.Res, e: {Cm.Bad(r) == True{} : Bool}, h: Qt.Is.end(r, 0n)) -> Empty:
  match r h:
    case Nt.Res.ret{_, _} _:
      K.ff(Empty, e)
    case Nt.Res.trap{} _:
      K.ff(Empty, e)
    case Nt.Res.wrong{} h:
      h
    case Nt.Res.more{} _:
      K.ff(Empty, e)

def end.of(+a: Nt.Res, +b: Nt.Res, +r: Nt.Res, +e: {a == r : Nt.Res}, +ie: Qt.Is.end(r, 0n), h: Cm.Sub(a, b)) -> {b == r : Nt.Res}:
  match h:
    case Inl{+w}:
      Empty.absurd({b == r : Nt.Res}, not.bad(r, (%e : {Cm.Bad(_) == True{} : Bool}; w), ie))
    case Inr{+s}:
      %s : {_ == r : Nt.Res}
      e

# no run reads the other cells
def call.up(+x: Ss.Fix, p: Bl.Where, cs: S.Cells, h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +d: Ss.Call, +j: Nat, +o2: Ss.Go, +us2: Bl.Words(), k: Ss.Here, a: Bl.Next.call(x, Tu.Shown(p, cs), h, n, o, ws, d, j, o2, us2, k)) -> Bl.Next.call(x, p, h, n, o, ws, d, j, o2, us2, k):
  match p cs h k a:
    case Bl.Where{+wq, +us, +ks, +w, +xk, +fa} S.Cells{_, +shown, _, _} Ss.Here{+m1, +r1, +g1, +nw1, +od1} Ss.Here{+m2, +r2, +g2, +nw2, +od2} Tuple{+f, Tuple{+f2, Tuple{+j1, Tuple{+f1, Tuple{+vs, Tuple{Ss.Here{+m3, +r3, +g3, +nw3, +od3}, a}}}}}}:
      (f, (f2, (j1, (f1, (vs, (Ss.Here{m3, r3, g3, nw3, od3}, a))))))

def quits.up(+x: Ss.Fix, p: Bl.Where, cs: S.Cells, +j: Nat, +c: Nt.Ins, +vs: Bl.Words(), h: Ss.Here, +r: Nt.Res, a: Bl.Quits.with(x, Tu.Shown(p, cs), j, c, vs, h, r)) -> Bl.Quits.with(x, p, j, c, vs, h, r):
  match p cs h a:
    case Bl.Where{+wq, +us, +ks, +w, +xk, +fa} S.Cells{_, +shown, _, _} Ss.Here{+m1, +r1, +g1, +nw1, +od1} Inl{a}:
      Inl{a}
    case Bl.Where{+wq, +us, +ks, +w, +xk, +fa} S.Cells{_, +shown, _, _} Ss.Here{+m1, +r1, +g1, +nw1, +od1} Inr{Tuple{+i, Tuple{+us2, Tuple{Ss.Here{+m2, +r2, +g2, +nw2, +od2}, a}}}}:
      Inr{(i, (us2, (Ss.Here{m2, r2, g2, nw2, od2}, a)))}

def end.up(+x: Ss.Fix, p: Bl.Where, cs: S.Cells, h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res, a: Bl.Next.end(x, Tu.Shown(p, cs), h, n, o, ws, r)) -> Bl.Next.end(x, p, h, n, o, ws, r):
  match p cs h a:
    case Bl.Where{+wq, +us, +ks, +w, +xk, +fa} S.Cells{+m, +shown, +notes, +ss} Ss.Here{+m1, +r1, +g1, +nw1, +od1} Tuple{+f, Tuple{+j1, Tuple{+f1, Tuple{+vs, Tuple{Ss.Here{+m2, +r2, +g2, +nw2, +od2}, Tuple{+c, Tuple{a, Tuple{b, Tuple{e, q}}}}}}}}}:
      (f, (j1, (f1, (vs, (Ss.Here{m2, r2, g2, nw2, od2}, (c, (a, (b, (e, quits.up(x, Bl.Where{wq, us, ks, w, xk, fa}, S.Cells{m, shown, notes, ss}, j1, c, vs, Ss.Here{m2, r2, g2, nw2, od2}, r, q))))))))))

def near.up(+x: Ss.Fix, p: Bl.Where, cs: S.Cells, h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +j: Nat, +o2: Ss.Go, +us2: Bl.Words(), k: Ss.Here, a: Tu.Near.call(x, Tu.Shown(p, cs), h, n, o, ws, j, o2, us2, k)) -> Tu.Near.call(x, p, h, n, o, ws, j, o2, us2, k):
  match p cs h k a:
    case Bl.Where{+wq, +us, +ks, +w, +xk, +fa} S.Cells{_, +shown, _, _} Ss.Here{+m1, +r1, +g1, +nw1, +od1} Ss.Here{+m2, +r2, +g2, +nw2, +od2} a:
      a

def near.end(+x: Ss.Fix, p: Bl.Where, cs: S.Cells, h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res, a: Tu.Near.end(x, Tu.Shown(p, cs), h, n, o, ws, r)) -> Tu.Near.end(x, p, h, n, o, ws, r):
  match p cs h a:
    case Bl.Where{+wq, +us, +ks, +w, +xk, +fa} S.Cells{_, +shown, _, _} Ss.Here{+m1, +r1, +g1, +nw1, +od1} a:
      a

def cells.up(p: Bl.Where, cs: S.Cells, h: Ss.Here, +i: Nat, +c: Ss.Call, +ws: Bl.Words(), +d: Ss.Call, +us2: Bl.Words(), k: Ss.Here, a: Bl.Cells.same(Tu.Shown(p, cs), h, i, c, ws, d, us2, k)) -> Bl.Cells.same(p, h, i, c, ws, d, us2, k):
  match p cs h k a:
    case Bl.Where{+wq, +us, +ks, +w, +xk, +fa} S.Cells{_, +shown, _, _} Ss.Here{+m1, +r1, +g1, +nw1, +od1} Ss.Here{+m2, +r2, +g2, +nw2, +od2} a:
      a

def kept.up(p: Bl.Where, cs: S.Cells, +c: Ss.Call, +zs: Gc.Tree, +i: Nat, a: Bl.Kept(Tu.Shown(p, cs), c, zs, i)) -> Bl.Kept(p, c, zs, i):
  match p cs a:
    case Bl.Where{+wq, +us, +ks, +w, +xk, +fa} S.Cells{_, +shown, _, _} a:
      a

def ends.up(+o: Ck.Rule, +q: Ck.Rule, +mo: Cm.More(o, q), +x: Ss.Fix, p: Bl.Where, cs: S.Cells, h: Ss.Here, +n: Nat, +go: Ss.Go, +ws: Bl.Words(), +r: Nt.Res, +ie: Qt.Is.end(r, 0n), k: Kr.Ends.kept(o, x, Tu.Shown(p, cs), h, n, go, ws, r)) -> Kr.Ends.kept(q, x, p, h, n, go, ws, r):
  match p cs h k:
    case Bl.Where{+wq, +us, +ks, +w, +xk, +fa} S.Cells{_, +shown, _, _} Ss.Here{+m1, +r1, +g1, +nw1, +od1} Tuple{+f, Tuple{+c, Tuple{a, Tuple{b, +e}}}}:
      +st = Bl.Lane.state(Bl.Where{wq, us, ks, w, xk, fa}, Ss.Here{m1, r1, g1, nw1, od1})
      (f, (c, (a, (b, end.of(Ck.Ins.run(o, n, c, ws, st, Bl.Lane.fs(x)), Ck.Ins.run(q, n, c, ws, st, Bl.Lane.fs(x)), r, e, ie, Cm.ins(o, q, mo, n, c, ws, st, Bl.Lane.fs(x)))))))

def goes.up(+o: Ck.Rule, +q: Ck.Rule, +mo: Cm.More(o, q), +x: Ss.Fix, p: Bl.Where, cs: S.Cells, h: Ss.Here, +n: Nat, +go: Ss.Go, +ws: Bl.Words(), +j: Nat, +o2: Ss.Go, +us2: Bl.Words(), k: Ss.Here, g: Kr.Goes.kept(o, x, Tu.Shown(p, cs), h, n, go, ws, j, o2, us2, k)) -> Kr.Goes.kept(q, x, p, h, n, go, ws, j, o2, us2, k):
  match p cs h k g:
    case Bl.Where{+wq, +us, +ks, +w, +xk, +fa} S.Cells{_, +shown, _, _} Ss.Here{+m1, +r1, +g1, +nw1, +od1} Ss.Here{+m2, +r2, +g2, +nw2, +od2} Tuple{+f, Tuple{+c, Tuple{+f2, Tuple{a, Tuple{b, e}}}}}:
      +p9 = {Bl.Where{wq, us, ks, w, xk, fa} : Bl.Where}
      (f, (c, (f2, (a, (b, Pm.passes(o, q, mo, n, c, ws, Bl.Lane.state(p9, Ss.Here{m1, r1, g1, nw1, od1}), Bl.Lane.fs(x), Ps.Stop{j, f2, us2, Bl.Lane.state(p9, Ss.Here{m2, r2, g2, nw2, od2})}, e))))))

# as Kn.Is.next, but at d the lane stands with the shown cells
def Is.next(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +cs: S.Cells, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +d: Ss.Call, +j: Nat, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Data:
  Hp.Ex(Ss.Go, o2 => Hp.Ex(Bl.Words(), us => Hp.Ex(Ss.Here, k => Hp.Ex(Nat, i => Gc.And(Gc.And(Bl.Kept(p, c, zs, i), Gc.And(Bl.Cells.same(p, h, i, c, ws, d, us, k), Bl.Next.call(x, p, h, n, o, ws, d, j, o2, us, k))),
    Gc.And(Bl.Calls.at(x, Tu.Shown(p, cs), h, zs, d, j, o2, us, k, i, n, o, ws), Gc.And(Kr.Goes.kept(q, x, p, h, n, o, ws, j, o2, us, k), Tu.Near.call(x, p, h, n, o, ws, j, o2, us, k))))))))

def Ends.call(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +cs: S.Cells, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, d => Hp.Ex(Nat, j => Gc.And(Ss.Path(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s), Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step},
    Gc.And(Gc.And(Th.Ends.in(s, d), Be.Keeps(Ss.Fix.bs(x), c)), Gc.And(Rd.Fuel(n, 3n, j), Is.next(q, x, p, cs, h, zs, c, d, j, n, o, ws)))))))))

def Ends.pass(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +cs: S.Cells, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Data:
  Hp.Ex(Ss.Call, d => Hp.Ex(Nat, j => Gc.And({Ss.Call.step(Ss.Fix.bs(x), c) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, Gc.And(Th.Goes.over(c, d), Gc.And(Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c)),
    Gc.And(Rd.Fuel(n, 3n, j), Is.next(q, x, p, cs, h, zs, c, d, j, n, o, ws)))))))

# z: the run. An end is one that the lane p has too
def Goal(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +cs: S.Cells, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +z: Nt.Res) -> Data:
  Gc.Alt(Wn.Block(x, c), Gc.Alt(Gc.And(Gc.And(Ss.Ends.stuck(x, Ss.Call.step(Ss.Fix.bs(x), c), z), Qt.Is.end(z, 0n)), Kn.Ends.last(q, x, p, h, n, o, ws, z)),
    Gc.Alt(Gc.And(Gc.And(Ss.Ends.memory(x, Ss.Call.step(Ss.Fix.bs(x), c), z), Qt.Is.end(z, 0n)), Kn.Ends.last(q, x, p, h, n, o, ws, z)), Gc.Alt(Ends.call(q, x, p, cs, h, zs, c, n, o, ws), Ends.pass(q, x, p, cs, h, zs, c, n, o, ws)))))

def stuck.end(+r: Nt.Res, h: Gc.Alt(Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res}), {r == Nt.Res.trap{} : Nt.Res})) -> Qt.Is.end(r, 0n):
  match h:
    case Inl{Tuple{+s, +e}}:
      %Equal.sym(Nt.Res, r, Nt.Res.ret{Nt.Status.none(), s}, e) : Qt.Is.end(_, 0n)
      Inl{{==}}
    case Inr{+e}:
      %Equal.sym(Nt.Res, r, Nt.Res.trap{}, e) : Qt.Is.end(_, 0n)
      {==}

def memory.end(+r: Nt.Res, h: Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res})) -> Qt.Is.end(r, 0n):
  (+s, +e) = h
  %Equal.sym(Nt.Res, r, Nt.Res.ret{Nt.Status.memory(), s}, e) : Qt.Is.end(_, 0n)
  Inr{{==}}

def last.up(+o: Ck.Rule, +q: Ck.Rule, +mo: Cm.More(o, q), +x: Ss.Fix, +p: Bl.Where, +cs: S.Cells, +h: Ss.Here, +n: Nat, +go: Ss.Go, +ws: Bl.Words(), +r: Nt.Res, +ie: Qt.Is.end(r, 0n), k: Kn.Ends.last(o, x, Tu.Shown(p, cs), h, n, go, ws, r)) -> Kn.Ends.last(q, x, p, h, n, go, ws, r):
  match k:
    case Inl{Tuple{ne, Tuple{ke, nr}}}:
      Inl{(end.up(x, p, cs, h, n, go, ws, r, ne), (ends.up(o, q, mo, x, p, cs, h, n, go, ws, r, ie, ke), near.end(x, p, cs, h, n, go, ws, r, nr)))}
    case Inr{k}:
      Inr{k}

def next.up(+o: Ck.Rule, +q: Ck.Rule, +mo: Cm.More(o, q), +x: Ss.Fix, +p: Bl.Where, +cs: S.Cells, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +d: Ss.Call, +j: Nat, +n: Nat, +go: Ss.Go, +ws: Bl.Words(), k: Kn.Is.next(o, x, Tu.Shown(p, cs), h, zs, c, d, j, n, go, ws)) -> Is.next(q, x, p, cs, h, zs, c, d, j, n, go, ws):
  match k:
    case Tuple{+o2, Tuple{+us2, Tuple{+k2, Tuple{+i, Tuple{Tuple{ke, Tuple{cm, nc}}, Tuple{ca, Tuple{gk, nr}}}}}}}:
      (o2, (us2, (k2, (i, ((kept.up(p, cs, c, zs, i, ke), (cells.up(p, cs, h, i, c, ws, d, us2, k2, cm), call.up(x, p, cs, h, n, go, ws, d, j, o2, us2, k2, nc))), (ca, (goes.up(o, q, mo, x, p, cs, h, n, go, ws, j, o2, us2, k2, gk), near.up(x, p, cs, h, n, go, ws, j, o2, us2, k2, nr))))))))

# LEMMA
def goal(+o: Ck.Rule, +q: Ck.Rule, +mo: Cm.More(o, q), +x: Ss.Fix, +p: Bl.Where, +cs: S.Cells, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +go: Ss.Go, +n: Nat, +z: Nt.Res, k: Kn.Goal(o, x, Tu.Shown(p, cs), h, zs, c, ws, go, n, z)) -> Goal(q, x, p, cs, h, zs, c, ws, go, n, z):
  match k:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{Tuple{Tuple{+st, +r}, e9}}}:
      +ie = {stuck.end(z, r) : Qt.Is.end(z, 0n)}
      Inr{Inl{(((st, r), ie), last.up(o, q, mo, x, p, cs, h, n, go, ws, z, ie, e9))}}
    case Inr{Inr{Inl{Tuple{Tuple{+r, +li}, e9}}}}:
      +ie = {memory.end(z, r) : Qt.Is.end(z, 0n)}
      Inr{Inr{Inl{(((r, li), ie), last.up(o, q, mo, x, p, cs, h, n, go, ws, z, ie, e9))}}}
    case Inr{Inr{Inr{Inl{Tuple{+i, Tuple{+u, Tuple{+d, Tuple{+j, Tuple{pa, Tuple{st, Tuple{ek, Tuple{fu, nx}}}}}}}}}}}}:
      Inr{Inr{Inr{Inl{(i, (u, (d, (j, (pa, (st, (ek, (fu, next.up(o, q, mo, x, p, cs, h, zs, c, d, j, n, go, ws, nx)))))))))}}}}
    case Inr{Inr{Inr{Inr{Tuple{+d, Tuple{+j, Tuple{st, Tuple{ov, Tuple{rk, Tuple{fu, nx}}}}}}}}}}:
      Inr{Inr{Inr{Inr{(d, (j, (st, (ov, (rk, (fu, next.up(o, q, mo, x, p, cs, h, zs, c, d, j, n, go, ws, nx)))))))}}}}

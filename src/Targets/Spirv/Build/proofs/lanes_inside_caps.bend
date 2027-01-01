# The word of the cap over a turn of the lane
# ===========================================
#
# The last of the watched words says how many roots a collection of the lane keeps (Cap.now of ./lanes_sees.bend). No turn of the lane stores in it, and the mode stays. LEMMA cap: so the word is the one of this mode also after the turn.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/may_first.bend as Fi
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_walk_turn.bend as Wt
import ./lanes_inside_store.bend as Sr
import ./lanes_inside_links.bend as Il2
import ../../Machine/proofs/together_step.bend as Tp
import ./lanes_cap_stays.bend as Cs
import ./lanes_sees.bend as Lse
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_inside_stays.bend as Sy
import ./kept_here.bend as Hk
import ../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as Rr
import ./lanes_own_rule.bend as Or
import ./lanes_jump_rest.bend as Jr
import ./lanes_inside_counts.bend as Ct
import ./lanes_here_thin.bend as Ht
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Vs() -> Data:
  List<&2, U32>

# The low half of the word of the cap is not stored
# -------------------------------------------------

def Low(+w: Nat) -> Nat:
  Nat.add(Nat.double(w), 1918n)

def low.fits(+w: Nat, +sm: Yes(Nu.fits(Nms.n32(), Ct.Cap(w)))) -> Yes(Nu.fits(Nms.n32(), Low(w))):
  Nu.fits.le(Nms.n32(), Low(w), Ct.Cap(w), Li.le([w], Nil{}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1918n}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1919n}}, Unit{}, {==}), sm)

def not.it(+w: Nat, +x: Nat, +n: Nat, +lo: Gc.Le(Nat.add(x, x), n), +hi: Gc.Le(n, 1n+Nat.add(x, x)), +e1: Gc.Le(n, Nat.add(Nat.add(w, w), 1918n)), +e2: Gc.Le(Nat.add(Nat.add(w, w), 1918n), n), h: Gc.Alt(Gc.Le(1n+x, Nat.add(959n, w)), Gc.Le(Nat.add(960n, w), x))) -> Empty:
  match h:
    case Inl{+g}:
      K.ff(Empty, Li.lin([w, x, n], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.k{1918n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{959n}, Li.Ex.v{0n}}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (hi, (e2, (g, {==})))))
    case Inr{+g}:
      K.ff(Empty, Li.lin([w, x, n], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.k{1918n}}}, Li.Hy{2n, Li.Ex.add{Li.Ex.k{960n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (lo, (e1, (g, {==})))))

def off(+w: Nat, +sm: Yes(Nu.fits(Nms.n32(), Ct.Cap(w))), h: Gc.Alt(Gc.Le(1n+Mo.Word.of(Gr.U(Low(w))), Nat.add(959n, w)), Gc.Le(Nat.add(960n, w), Mo.Word.of(Gr.U(Low(w)))))) -> Empty:
  +i = Gr.U(Low(w))
  +x = Mo.Word.of(i)
  +n = {U32.to_nat(i) : Nat}
  +e = {Equal.trans(Nat, n, Low(w), Nat.add(Nat.add(w, w), 1918n), Pc.to.u(Low(w), low.fits(w, sm)), Equal.cong(Nat, Nat, z => Nat.add(z, 1918n), Nat.double(w), Nat.add(w, w), Cs.twice(w))) : {n == Nat.add(Nat.add(w, w), 1918n) : Nat}}
  not.it(w, x, n, (%Cs.twice(x) : Gc.Le(_, n); Or.low(i)), (%Cs.twice(x) : Gc.Le(n, 1n+_); Or.high(i)), Cs.eq.le(n, Nat.add(Nat.add(w, w), 1918n), e), Cs.eq.le(Nat.add(Nat.add(w, w), 1918n), n, Equal.sym(Nat, n, Nat.add(Nat.add(w, w), 1918n), e)), h)

def shut.at(+n9: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +old: Nat, +w: Nat, +kk: Or.Spots(), +max: Nat, +sm: Yes(Nu.fits(Nms.n32(), Ct.Cap(w))), +base: Gc.Le(Nat.add(960n, w), start), +o: Yes(Mo.Touch.may(Gv9.rule(Hk.Wd(y, Rr.Places{start, lim, old}, w, kk, max, n9)), T.Touch{True{}, 1, Gr.U(Low(w))}))) -> Empty:
  +i = Gr.U(Low(w))
  off(w, sm, Cs.open(n9, y, start, lim, old, w, kk, max, Mo.Word.of(i), base, Cs.put.out(Gv9.Off(Hk.Wd(y, Rr.Places{start, lim, old}, w, kk, max, n9)), Mo.Word.of(i), o)))

def shut(x: Ss.Fix, s: S.Space, p: Bl.Where, +n9: Nat, +l: Nat, +y: Rt.Layout, +cs: S.Cells, +ts: T.Touches(), wh: Bl.Where.is(l, y, cs, s, p), +ey: {Jr.Fix.y(x) == y : Rt.Layout}, ne: Ct.Near(s, p), may: Yes(Mo.Touches.may(Kr.Rule(n9, x, p), ts)), g: Tp.In(T.Touch{True{}, 1, Gr.U(Low(Ct.Foot(p)))}, ts)) -> Empty:
  match x s p wh ne may:
    case Ss.Fix{+y2, +lq, +max, +st, +ps} S.Space{+start, +lim, +base, +old, +r, +ly} Bl.Where{+q, _, +kk, +w, _, _} Tuple{+eq, _} Tuple{+le, +sm} +may:
      +b = {(%eq : Yes(Mo.Touches.may(Gv9.rule(Hk.Wd(y2, _, w, kk, max, n9)), ts)); may) : Yes(Mo.Touches.may(Gv9.rule(Hk.Wd(y2, Rr.Places{start, lim, old}, w, kk, max, n9)), ts))}
      shut.at(n9, y2, start, lim, old, w, kk, max, sm, le, Cs.may.in(ts, Gv9.rule(Hk.Wd(y2, Rr.Places{start, lim, old}, w, kk, max, n9)), T.Touch{True{}, 1, Gr.U(Low(w))}, b, g))


def low.word(s: S.Space, p: Bl.Where, +l: Nat, +y: Rt.Layout, +cs: S.Cells, wh: Bl.Where.is(l, y, cs, s, p)) -> {Gr.U(Low(Ct.Foot(p))) == Lse.Cap.at(s) : U32}:
  match s p wh:
    case S.Space{_, _, +base, _, _, _} Bl.Where{_, _, _, +w, _, _} Tuple{_, Tuple{_, Tuple{+eb, _}}}:
      %Or.base.sub(w, base, eb) : {Gr.U(Low(_)) == Gr.U(Nat.add(Nat.double(Nat.sub(base, S.Watch.words())), 1918n)) : U32}
      {==}

# The cap is as it was
# --------------------

def moved(+v: Mm.Buffers, +v2: Mm.Buffers, +i: U32, +x: U32, +e: Sy.Keep(v, v2, 1, i), +h: {Me.Read(v, 1, i) == Some{x} : Mu()}) -> {Me.Read(v2, 1, i) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(v2, 1, i), Me.Read(v, 1, i), Some{x}, e, h)

def cap.of(l: Nat, +s: S.Space, +two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +e: Sy.Keep(v, v2, 1, Lse.Cap.at(s)), +li: Il2.Links(two, v, v2), h: Lse.Cap.now(l, s, v, two)) -> Lse.Cap.now(l, s, v2, two):
  match l h:
    case 0n Tuple{+m, Tuple{+mo, +rd}}:
      (m, (Equal.trans(Mu(), S.Link(v2, two, G.At.mode()), S.Link(v, two, G.At.mode()), Some{m}, Il2.link(two, v, v2, 49n, Inl{{==}}, li), mo), moved(v, v2, Lse.Cap.at(s), U32.from_nat(Lse.Cap.of(m)), e, rd)))
    case 1n+_ +rd:
      moved(v, v2, Lse.Cap.at(s), 0, e, rd)

# LEMMA. v, v2: what the lane has before and after the turn. ts: what the turn touches
def cap(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +t: Mm.Buffers, +v: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +ts: T.Touches(), st: Sr.Stand(n9, g, x, l, cs, m, ks, s, p), +ne: Ct.Near(s, p), +may: Yes(Mo.Touches.may(Kr.Rule(n9, x, p), ts)), +lo: Yes(Fi.Touches.may(Gr.U(N.Prog.two(g)), ts)), +d: Wt.Same(t, v, ts, t2, v2), h: Lse.Cap.now(l, s, v, N.Prog.two(g))) -> Lse.Cap.now(l, s, v2, N.Prog.two(g)):
  (((_, +ey), (+wh, _)), (_, (_, +ro))) = st
  +k = {Ht.Thin(l, m, ks, s) : S.Cells}
  +y = {N.Prog.layout(g) : Rt.Layout}
  +i = {Gr.U(Low(Ct.Foot(p))) : U32}
  cap.of(l, s, N.Prog.two(g), v, v2, (%low.word(s, p, l, y, k, wh) : Sy.Keep(v, v2, 1, _); Ct.none(t, v, ts, t2, v2, i, d, g => shut(x, s, p, n9, l, y, k, ts, wh, ey, ne, may, g))), Sy.links(N.Prog.two(g), t, v, ts, t2, v2, ro, lo, d), h)

# No turn of a walk writes the word of the cap
# =============================================
#
# The last one of the watched frames says how many of them a collection of the lane keeps (Cap.at of ./lanes_sees.bend). The rule of a lane (./kept_here.bend) lets a run load this word, and store it never. LEMMA stays: so a turn on
# the way from a call to the next one (./lanes_kept_rule.bend) leaves it as it was.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/own_seen.bend as Os
import ../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_step.bend as Ts
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/stores.bend as St
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_block.bend as Bl
import ./kept_here.bend as Hk
import ./lanes_kept_rule.bend as Kr
import ./lanes_inside_like.bend as Il
import ./lanes_own_rule.bend as Or

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The word
# --------

def Half(+w: Nat) -> Nat:
  Nat.add(Nat.double(w), 1918n)

# the half of the word w+959 is a number
def Small(+w: Nat) -> Data:
  {U32.to_nat(Gr.U(Half(w))) == Half(w) : Nat}

# the word x of this half is w+959
def not.it(+w: Nat, +x: Nat, +n: Nat, +lo: Gc.Le(Nat.add(x, x), n), +hi: Gc.Le(n, 1n+Nat.add(x, x)), +e1: Gc.Le(n, Nat.add(Nat.add(w, w), 1918n)), +e2: Gc.Le(Nat.add(Nat.add(w, w), 1918n), n), h: Gc.Alt(Gc.Le(1n+x, Nat.add(959n, w)), Gc.Le(Nat.add(960n, w), x))) -> Empty:
  match h:
    case Inl{+g}:
      K.ff(Empty, Li.lin([w, x, n], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.k{1918n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{959n}, Li.Ex.v{0n}}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (hi, (e2, (g, {==})))))
    case Inr{+g}:
      K.ff(Empty, Li.lin([w, x, n], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.k{1918n}}}, Li.Hy{2n, Li.Ex.add{Li.Ex.k{960n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (lo, (e1, (g, {==})))))

def twice(a: Nat) -> {Nat.double(a) == Nat.add(a, a) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), Equal.trans(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), 1n+Nat.add(p, p), K.add.succ(p, p), {==})) : {2n+Nat.double(p) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, z => 2n+z, Nat.double(p), Nat.add(p, p), twice(p))

def eq.le(+a: Nat, +b: Nat, e: {a == b : Nat}) -> Gc.Le(a, b):
  %e : Gc.Le(a, _)
  K.le.refl(a)

# a store that the rule allows is not to this word
def off(+w: Nat, +sm: Small(w), h: Gc.Alt(Gc.Le(1n+Mo.Word.of(Gr.U(Half(w))), Nat.add(959n, w)), Gc.Le(Nat.add(960n, w), Mo.Word.of(Gr.U(Half(w)))))) -> Empty:
  +i = Gr.U(Half(w))
  +x = Mo.Word.of(i)
  +n = {U32.to_nat(i) : Nat}
  +e = {Equal.trans(Nat, n, Half(w), Nat.add(Nat.add(w, w), 1918n), sm, Equal.cong(Nat, Nat, z => Nat.add(z, 1918n), Nat.double(w), Nat.add(w, w), twice(w))) : {n == Nat.add(Nat.add(w, w), 1918n) : Nat}}
  not.it(w, x, n, (%twice(x) : Gc.Le(_, n); Or.low(i)), (%twice(x) : Gc.Le(n, 1n+_); Or.high(i)), eq.le(n, Nat.add(Nat.add(w, w), 1918n), e), eq.le(Nat.add(Nat.add(w, w), 1918n), n, Equal.sym(Nat, n, Nat.add(Nat.add(w, w), 1918n), e)), h)

# The rule
# --------

def far.of(+w: Nat, +start: Nat, +x: Nat, +base: Gc.Le(Nat.add(960n, w), start), h: Gc.Alt(Gc.Le(1n+x, Nat.add(959n, w)), Gc.Le(Nat.add(Nat.sub(start, Nat.add(959n, w)), Nat.add(959n, w)), x))) -> Gc.Alt(Gc.Le(1n+x, Nat.add(959n, w)), Gc.Le(Nat.add(960n, w), x)):
  match h:
    case Inl{g}:
      Inl{g}
    case Inr{+g}:
      Inr{K.le.trans(Nat.add(960n, w), start, x, base, K.le.trans(start, Nat.add(Nat.sub(start, Nat.add(959n, w)), Nat.add(959n, w)), x, Or.up(start, Nat.add(959n, w)), g))}

# what the rule does not shut is before this word or behind it
def open(+n9: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +old: Nat, +w: Nat, +kk: Or.Spots(), +max: Nat, +x: Nat, +base: Gc.Le(Nat.add(960n, w), start), h: No(Ck.In(Gv9.Off(Hk.Wd(y, R.Places{start, lim, old}, w, kk, max, n9)), x))) -> Gc.Alt(Gc.Le(1n+x, Nat.add(959n, w)), Gc.Le(Nat.add(960n, w), x)):
  +hi = Nat.mul(max, Nt.Page.words())
  +ps = {Kp.app(Hk.First(R.Places{start, lim, old}, w), Hk.Shut(y, R.Places{start, lim, old}, kk)) : Or.Spots()}
  +r2 = Ck.In(Con{Ck.Span{hi, 1n+n9}, Os.Spans.of(ps)}, x)
  +h1 = {Or.out(1n, 3n+Nat.sub(w, 4n), x, r2, h) : Gc.And(Gc.Alt(Gc.Le(1n+x, 1n), Gc.Le(Nat.add(3n+Nat.sub(w, 4n), 1n), x)), No(r2))}
  +h2 = {Or.out(hi, 1n+n9, x, Os.In(ps, x), L.snd(Gc.Alt(Gc.Le(1n+x, 1n), Gc.Le(Nat.add(3n+Nat.sub(w, 4n), 1n), x)), No(r2), h1)) : Gc.And(Gc.Alt(Gc.Le(1n+x, hi), Gc.Le(Nat.add(1n+n9, hi), x)), No(Os.In(ps, x)))}
  far.of(w, start, x, base, L.fst(Gc.Alt(Gc.Le(1n+x, Nat.add(959n, w)), Gc.Le(Nat.add(Nat.sub(start, Nat.add(959n, w)), Nat.add(959n, w)), x)), No(Os.In(Hk.Shut(y, R.Places{start, lim, old}, kk), x)),
    Or.gap.out(Nat.sub(start, Nat.add(959n, w)), Nat.add(959n, w), Hk.Shut(y, R.Places{start, lim, old}, kk), x, L.snd(Gc.Alt(Gc.Le(1n+x, hi), Gc.Le(Nat.add(1n+n9, hi), x)), No(Os.In(ps, x)), h2))))

def put.out(+zo: Ck.Spans(), +x: Nat, h: Yes(Nat.is_le(0n, x) && (Bool.not(Ck.In(zo, x)) && True{}))) -> No(Ck.In(zo, x)):
  Or.not.no(Ck.In(zo, x), K.and.l(Bool.not(Ck.In(zo, x)), True{}, K.and.r(Nat.is_le(0n, x), Bool.not(Ck.In(zo, x)) && True{}, h)))

def may.in(ts: T.Touches(), +zo: Ck.Rule, +t: T.Touch, +h: Yes(Mo.Touches.may(zo, ts)), g: Ts.In(t, ts)) -> Yes(Mo.Touch.may(zo, t)):
  match ts h g:
    case Nil{} _ z:
      Empty.absurd(Yes(Mo.Touch.may(zo, t)), z)
    case Con{+x, +rest} +h Inl{+e}:
      %Equal.sym(T.Touch, t, x, e) : Yes(Mo.Touch.may(zo, _))
      K.and.l(Mo.Touch.may(zo, x), Mo.Touches.may(zo, rest), h)
    case Con{+x, +rest} +h Inr{z}:
      may.in(rest, zo, t, K.and.r(Mo.Touch.may(zo, x), Mo.Touches.may(zo, rest), h), z)

# The writes of the turn
# ----------------------

def one(p: Bool, q: Bool, +n9: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +old: Nat, +w: Nat, +kk: Or.Spots(), +max: Nat, +c: U32, +j: U32, +e: {U32.is_eq(c, 1) == p : Bool}, +f: {U32.is_eq(j, Gr.U(Half(w))) == q : Bool}, +sm: Small(w), +base: Gc.Le(Nat.add(960n, w), start),
  +o: Yes(Mo.Touch.may(Gv9.rule(Hk.Wd(y, R.Places{start, lim, old}, w, kk, max, n9)), T.Touch{True{}, c, j}))) -> Yes(Bool.not(Bool.and(p, q))):
  match p q:
    case True{} True{}:
      +zo = Gv9.rule(Hk.Wd(y, R.Places{start, lim, old}, w, kk, max, n9))
      +i = Gr.U(Half(w))
      +a = {(%Q.eq.of(c, 1, e) : Yes(Mo.Touch.may(zo, T.Touch{True{}, _, i})); (%Q.eq.of(j, i, f) : Yes(Mo.Touch.may(zo, T.Touch{True{}, c, _})); o)) : Yes(Mo.Touch.may(zo, T.Touch{True{}, 1, i}))}
      Empty.absurd(Yes(False{}), off(w, sm, open(n9, y, start, lim, old, w, kk, max, Mo.Word.of(i), base, put.out(Gv9.Off(Hk.Wd(y, R.Places{start, lim, old}, w, kk, max, n9)), Mo.Word.of(i), a))))
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def not.at(cs: St.Stores(), +ts: T.Touches(), +n9: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +old: Nat, +w: Nat, +kk: Or.Spots(), +max: Nat, +sm: Small(w), +base: Gc.Le(Nat.add(960n, w), start), +may: Yes(Mo.Touches.may(Gv9.rule(Hk.Wd(y, R.Places{start, lim, old}, w, kk, max, n9)), ts)), m: Il.Made(cs, ts)) -> Yes(St.Not(cs, 1, Gr.U(Half(w)))):
  match cs m:
    case Nil{} _:
      {==}
    case Con{St.Store{+c, +j, _}, +rest} Tuple{g, r}:
      +i = Gr.U(Half(w))
      K.and.i(Bool.not(St.Same(c, j, 1, i)), St.Not(rest, 1, i), one(U32.is_eq(c, 1), U32.is_eq(j, i), n9, y, start, lim, old, w, kk, max, c, j, {==}, {==}, sm, base, may.in(ts, Gv9.rule(Hk.Wd(y, R.Places{start, lim, old}, w, kk, max, n9)), T.Touch{True{}, c, j}, may, g)),
        not.at(rest, ts, n9, y, start, lim, old, w, kk, max, sm, base, may, r))

def wrote(+v: Mm.Buffers, +ts: T.Touches(), +u: Mm.Buffers, +n9: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +old: Nat, +w: Nat, +kk: Or.Spots(), +max: Nat, +sm: Small(w), +base: Gc.Le(Nat.add(960n, w), start), +may: Yes(Mo.Touches.may(Gv9.rule(Hk.Wd(y, R.Places{start, lim, old}, w, kk, max, n9)), ts)), h: Il.Wrote(v, ts, u)) -> {Me.Read(v, 1, Gr.U(Half(w))) == Me.Read(u, 1, Gr.U(Half(w))) : Mu()}:
  (+cs, (+e, (+t, m))) = h
  Il.word.view(cs, v, u, e, t, 1, Gr.U(Half(w)), not.at(cs, ts, n9, y, start, lim, old, w, kk, max, sm, base, may, m))

# the lane has its watched frames before its nursery, and the half of the cap is a number
def Before(s: S.Space, p: Bl.Where) -> Data:
  match s p:
    case S.Space{+start, _, _, _, _, _} Bl.Where{_, _, _, +w, _, _}:
      Gc.And(Gc.Le(Nat.add(960n, w), start), Small(w))

# LEMMA. v, u: the buffers before and after a turn that touches ts
def stays(+n9: Nat, +l: Nat, +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, p: Bl.Where, +cs: S.Cells, s: S.Space, +ts: T.Touches(), +v: Mm.Buffers, +u: Mm.Buffers, wh: Bl.Where.is(l, y, cs, s, p), be: Before(s, p),
  may: Yes(Mo.Touches.may(Kr.Rule(n9, Ss.Fix{y, lq, max, st, ps}, p), ts)), h: Il.Wrote(v, ts, u)) -> {Me.Read(v, 1, Se.Cap.at(s)) == Me.Read(u, 1, Se.Cap.at(s)) : Mu()}:
  match p s wh be:
    case Bl.Where{+q, _, +kk, +x, _, _} S.Space{+start, +lim, +base, +old, +r, +ly} Tuple{+eq, Tuple{_, Tuple{+eb, _}}} Tuple{+le, +sm}:
      %Equal.sym(Nat, Nat.sub(base, S.Watch.words()), x, Or.base.sub(x, base, eb)) : {Me.Read(v, 1, Gr.U(Nat.add(Nat.double(_), 1918n))) == Me.Read(u, 1, Gr.U(Nat.add(Nat.double(_), 1918n))) : Mu()}
      wrote(v, ts, u, n9, y, start, lim, old, x, kk, max, sm, le, (%eq : Yes(Mo.Touches.may(Gv9.rule(Hk.Wd(y, _, x, kk, max, n9)), ts)); may), h)

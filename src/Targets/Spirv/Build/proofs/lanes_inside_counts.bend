# The two counting words of a lane over a turn
# =============================================
#
# The first word of the watched frames of a lane says how many there are, and the last one how many a collection keeps. The high half of each is 0 in a parked program. No turn of a walk stores in the last one: the rule of the lane shuts it (./lanes_cap_stays.bend). A collection in the walk may store in the first
# one: then the lane has there what the walk has. LEMMA counts: so they are as they were, or 0 (Counts of ./lanes_inside_slice.bend), when it is so in the walk.

import Base
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/may_memory.bend as Mo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_walk_turn.bend as Wt
import ./lanes_inside_store.bend as Sr
import ./lanes_holds.bend as H
import ./lanes_inside_slice.bend as Is
import ../../Machine/proofs/together_step.bend as Tp
import ./lanes_cap_stays.bend as Cs
import ./lanes_sees.bend as Lse
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/state.bend as Lst
import ./lanes_inside_stays.bend as Sy
import ./kept_here.bend as Hk
import ../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as Rr
import ./lanes_own_rule.bend as Or
import ./lanes_jump_rest.bend as Jr
import ./lanes_here_thin.bend as Ht
import ./lanes_rest_notes.bend as No2

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Vs() -> Data:
  List<&2, U32>

# Where they are
# --------------

def Cap(+w: Nat) -> Nat:
  Nat.add(Nat.double(w), 1919n)

# the lane has its watched frames, from w on, before its nursery, and the halves are numbers
def Near(s: S.Space, p: Bl.Where) -> Data:
  match s p:
    case S.Space{+start, _, _, _, _, _} Bl.Where{_, _, _, +w, _, _}:
      Gc.And(Gc.Le(Nat.add(960n, w), start), Yes(Nu.fits(Nms.n32(), Cap(w))))

def first.nat(+w: Nat) -> {Nat.sub(Nat.add(Nat.sub(Nat.add(w, 960n), 959n), 0n), 1n) == w : Nat}:
  %K.add.comm(960n, w) : {Nat.sub(Nat.add(Nat.sub(_, 959n), 0n), 1n) == w : Nat}
  Equal.trans(Nat, Nat.sub(Nat.add(w, 0n), 0n), Nat.add(w, 0n), w, K.sub.zero(Nat.add(w, 0n)), K.add.zero(w))

def first.at(+w: Nat) -> {U32.add(Lst.At(Nat.sub(Nat.add(Nat.sub(Nat.add(w, 960n), 959n), 0n), 1n)), 1) == Gr.U(Nat.add(Nat.double(w), 1n)) : U32}:
  %Equal.sym(Nat, Nat.sub(Nat.add(Nat.sub(Nat.add(w, 960n), 959n), 0n), 1n), w, first.nat(w)) : {U32.add(Lst.At(_), 1) == Gr.U(Nat.add(Nat.double(w), 1n)) : U32}
  No2.index(w, 1)

def cap.nat(+w: Nat) -> {Nat.add(Nat.sub(Nat.add(w, 960n), 959n), 958n) == Nat.add(w, 959n) : Nat}:
  %K.add.comm(960n, w) : {Nat.add(Nat.sub(_, 959n), 958n) == Nat.add(w, 959n) : Nat}
  Equal.sym(Nat, Nat.add(w, 959n), 1n+Nat.add(w, 958n), K.add.succ(w, 958n))

def cap.half(+w: Nat) -> {Nat.add(Nat.double(Nat.add(w, 959n)), 1n) == Cap(w) : Nat}:
  Li.le.eq(Nat.add(Nat.double(Nat.add(w, 959n)), 1n), Cap(w), Li.le([w], Nil{}, Li.E.a{Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.k{959n}}}, Li.E.k{1n}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1919n}}, Unit{}, {==}),
    Li.le([w], Nil{}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1919n}}, Li.E.a{Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.k{959n}}}, Li.E.k{1n}}, Unit{}, {==}))

def cap.at(+w: Nat) -> {U32.add(Lst.At(Nat.add(Nat.sub(Nat.add(w, 960n), 959n), 958n)), 1) == Gr.U(Cap(w)) : U32}:
  %Equal.sym(Nat, Nat.add(Nat.sub(Nat.add(w, 960n), 959n), 958n), Nat.add(w, 959n), cap.nat(w)) : {U32.add(Lst.At(_), 1) == Gr.U(Cap(w)) : U32}
  %cap.half(w) : {U32.add(Lst.At(Nat.add(w, 959n)), 1) == Gr.U(_) : U32}
  No2.index(Nat.add(w, 959n), 1)

# The word of the cap is not stored
# ---------------------------------

def not.it(+w: Nat, +x: Nat, +n: Nat, +lo: Gc.Le(Nat.add(x, x), n), +hi: Gc.Le(n, 1n+Nat.add(x, x)), +e1: Gc.Le(n, Nat.add(Nat.add(w, w), 1919n)), +e2: Gc.Le(Nat.add(Nat.add(w, w), 1919n), n), h: Gc.Alt(Gc.Le(1n+x, Nat.add(959n, w)), Gc.Le(Nat.add(960n, w), x))) -> Empty:
  match h:
    case Inl{+g}:
      K.ff(Empty, Li.lin([w, x, n], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.k{1919n}}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{959n}, Li.Ex.v{0n}}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (hi, (e2, (g, {==})))))
    case Inr{+g}:
      K.ff(Empty, Li.lin([w, x, n], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.k{1919n}}}, Li.Hy{2n, Li.Ex.add{Li.Ex.k{960n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (lo, (e1, (g, {==})))))

def off(+w: Nat, +sm: Yes(Nu.fits(Nms.n32(), Cap(w))), h: Gc.Alt(Gc.Le(1n+Mo.Word.of(Gr.U(Cap(w))), Nat.add(959n, w)), Gc.Le(Nat.add(960n, w), Mo.Word.of(Gr.U(Cap(w)))))) -> Empty:
  +i = Gr.U(Cap(w))
  +x = Mo.Word.of(i)
  +n = {U32.to_nat(i) : Nat}
  +e = {Equal.trans(Nat, n, Cap(w), Nat.add(Nat.add(w, w), 1919n), Pc.to.u(Cap(w), sm), Equal.cong(Nat, Nat, z => Nat.add(z, 1919n), Nat.double(w), Nat.add(w, w), Cs.twice(w))) : {n == Nat.add(Nat.add(w, w), 1919n) : Nat}}
  not.it(w, x, n, (%Cs.twice(x) : Gc.Le(_, n); Or.low(i)), (%Cs.twice(x) : Gc.Le(n, 1n+_); Or.high(i)), Cs.eq.le(n, Nat.add(Nat.add(w, w), 1919n), e), Cs.eq.le(Nat.add(Nat.add(w, w), 1919n), n, Equal.sym(Nat, n, Nat.add(Nat.add(w, w), 1919n), e)), h)

def shut.at(+n9: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +old: Nat, +w: Nat, +kk: Or.Spots(), +max: Nat, +sm: Yes(Nu.fits(Nms.n32(), Cap(w))), +base: Gc.Le(Nat.add(960n, w), start), +o: Yes(Mo.Touch.may(Gv9.rule(Hk.Wd(y, Rr.Places{start, lim, old}, w, kk, max, n9)), T.Touch{True{}, 1, Gr.U(Cap(w))}))) -> Empty:
  +i = Gr.U(Cap(w))
  off(w, sm, Cs.open(n9, y, start, lim, old, w, kk, max, Mo.Word.of(i), base, Cs.put.out(Gv9.Off(Hk.Wd(y, Rr.Places{start, lim, old}, w, kk, max, n9)), Mo.Word.of(i), o)))

def Foot(p: Bl.Where) -> Nat:
  match p:
    case Bl.Where{_, _, _, w, _, _}:
      w

def base.at(+w: Nat, +base: Nat, +eb: {Nat.add(w, S.Watch.words()) == base : Nat}) -> {Nat.add(w, 960n) == base : Nat}:
  eb

def first.word(s: S.Space, p: Bl.Where, +l: Nat, +y: Rt.Layout, +cs: S.Cells, wh: Bl.Where.is(l, y, cs, s, p)) -> {U32.add(Lst.At(Nat.sub(S.Space.watch(s, 0n), 1n)), 1) == Gr.U(Nat.add(Nat.double(Foot(p)), 1n)) : U32}:
  match s p wh:
    case S.Space{_, _, +base, _, _, _} Bl.Where{_, _, _, +w, _, _} Tuple{_, Tuple{_, Tuple{+eb, _}}}:
      %base.at(w, base, eb) : {U32.add(Lst.At(Nat.sub(Nat.add(Nat.sub(_, 959n), 0n), 1n)), 1) == Gr.U(Nat.add(Nat.double(w), 1n)) : U32}
      first.at(w)

def cap.word(s: S.Space, p: Bl.Where, +l: Nat, +y: Rt.Layout, +cs: S.Cells, wh: Bl.Where.is(l, y, cs, s, p)) -> {U32.add(Lst.At(S.Space.watch(s, 958n)), 1) == Gr.U(Cap(Foot(p))) : U32}:
  match s p wh:
    case S.Space{_, _, +base, _, _, _} Bl.Where{_, _, _, +w, _, _} Tuple{_, Tuple{_, Tuple{+eb, _}}}:
      %base.at(w, base, eb) : {U32.add(Lst.At(Nat.add(Nat.sub(_, 959n), 958n)), 1) == Gr.U(Cap(w)) : U32}
      cap.at(w)

def Own960(+p: Bl.Where, +t: Mm.Buffers, +v: Mm.Buffers) -> Data:
  S.Words.both(Nat.double(960n), t, 1, Nat.double(Foot(p)), v, 1, Nat.double(Foot(p)))

def first.spot(s: S.Space, p: Bl.Where, +l: Nat, +y: Rt.Layout, +cs: S.Cells, +t: Mm.Buffers, +v: Mm.Buffers, wh: Bl.Where.is(l, y, cs, s, p), h: Lse.Spots.both(S.Space.spans(y, s), t, v)) -> Own960(p, t, v):
  match s p wh h:
    case S.Space{+start, +lim, +base, +old, +r, +ly} Bl.Where{_, _, _, +w, _, _} Tuple{_, Tuple{_, Tuple{+eb, _}}} Tuple{+a, _}:
      %Or.base.sub(w, base, eb) : S.Words.both(Nat.double(960n), t, 1, Nat.double(_), v, 1, Nat.double(_))
      a

def shut(x: Ss.Fix, s: S.Space, p: Bl.Where, +n9: Nat, +l: Nat, +y: Rt.Layout, +cs: S.Cells, +ts: T.Touches(), wh: Bl.Where.is(l, y, cs, s, p), +ey: {Jr.Fix.y(x) == y : Rt.Layout}, ne: Near(s, p), may: Yes(Mo.Touches.may(Kr.Rule(n9, x, p), ts)), g: Tp.In(T.Touch{True{}, 1, Gr.U(Cap(Foot(p)))}, ts)) -> Empty:
  match x s p wh ne may:
    case Ss.Fix{+y2, +lq, +max, +st, +ps} S.Space{+start, +lim, +base, +old, +r, +ly} Bl.Where{+q, _, +kk, +w, _, _} Tuple{+eq, _} Tuple{+le, +sm} +may:
      +b = {(%eq : Yes(Mo.Touches.may(Gv9.rule(Hk.Wd(y2, _, w, kk, max, n9)), ts)); may) : Yes(Mo.Touches.may(Gv9.rule(Hk.Wd(y2, Rr.Places{start, lim, old}, w, kk, max, n9)), ts))}
      shut.at(n9, y2, start, lim, old, w, kk, max, sm, le, Cs.may.in(ts, Gv9.rule(Hk.Wd(y2, Rr.Places{start, lim, old}, w, kk, max, n9)), T.Touch{True{}, 1, Gr.U(Cap(w))}, b, g))

def none.of(+v: Mm.Buffers, +v2: Mm.Buffers, +ts: T.Touches(), +i: U32, h: Gc.Alt(Sy.Keep(v, v2, 1, i), Tp.In(T.Touch{True{}, 1, i}, ts)), no: Tp.In(T.Touch{True{}, 1, i}, ts) -> Empty) -> Sy.Keep(v, v2, 1, i):
  match h:
    case Inl{e}:
      e
    case Inr{g}:
      Empty.absurd(Sy.Keep(v, v2, 1, i), no(g))

# a word is as it was, when no store is to it
def none(+t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +t2: Mm.Buffers, +v2: Mm.Buffers, +i: U32, d: Wt.Same(t, v, ts, t2, v2), no: Tp.In(T.Touch{True{}, 1, i}, ts) -> Empty) -> Sy.Keep(v, v2, 1, i):
  none.of(v, v2, ts, i, Sy.stands(t, v, ts, t2, v2, 1, i, d), no)

# The word that counts the watched frames
# ---------------------------------------

def sub.in(xs: T.Touches(), +ts: T.Touches(), +t: T.Touch, s: Xt.Subs(xs, ts), g: Tp.In(t, xs)) -> Tp.In(t, ts):
  match xs s g:
    case Nil{} _ z:
      Empty.absurd(Tp.In(t, ts), z)
    case Con{+x, _} Tuple{a, _} Inl{+e}:
      %Equal.sym(T.Touch, t, x, e) : Tp.In(_, ts)
      a
    case Con{_, +rest} Tuple{_, r} Inr{z}:
      sub.in(rest, ts, t, r, z)

def walk.of(+ps: O.Ps(), +ts: T.Touches(), +b: Bool, +q: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +p: Bl.Where, +e: {O.Puts(ps, w) == Some{t} : Maybe<&2, Mm.Buffers>}, fr: O.Frees(ps, ts), +g: Tp.In(T.Touch{b, 1, Gr.U(Nat.add(Nat.double(Foot(p)), q))}, ts), +lt: Gc.Le(1n+q, Nat.double(960n)), sp: Own960(p, t, v)) -> {Me.Read(w, 1, Gr.U(Nat.add(Nat.double(Foot(p)), q))) == Me.Read(v, 1, Gr.U(Nat.add(Nat.double(Foot(p)), q))) : Mu()}:
  +i = {Gr.U(Nat.add(Nat.double(Foot(p)), q)) : U32}
  Equal.trans(Mu(), Me.Read(w, 1, i), Me.Read(t, 1, i), Me.Read(v, 1, i), Wt.puts.read(ps, ts, b, 1, i, w, t, fr, e, g), Wt.one(Nat.double(960n), q, 1, Nat.double(Foot(p)), t, v, lt, sp))

def walk.by(+l: Nat, +y: Rt.Layout, +k: S.Cells, +ys: N.Halfs(), +n: Nat, +s: S.Space, +p: Bl.Where, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +b: Bool, +q: Nat, wh: Bl.Where.is(l, y, k, s, p), +lt: Gc.Le(1n+q, Nat.double(960n)), +g: Tp.In(T.Touch{b, 1, Gr.U(Nat.add(Nat.double(Foot(p)), q))}, ts), fr: O.Frees(On.Notes(ys, n, s), ts), sp: Lse.Spots.both(S.Space.spans(y, s), t, v),
  h: Hp.Ex(O.Ps(), ps => Gc.And(Wt.Kept(ys, n, s, ps), {O.Puts(ps, w) == Some{t} : Maybe<&2, Mm.Buffers>}))) -> {Me.Read(w, 1, Gr.U(Nat.add(Nat.double(Foot(p)), q))) == Me.Read(v, 1, Gr.U(Nat.add(Nat.double(Foot(p)), q))) : Mu()}:
  (+ps, (+kk, +e)) = h
  walk.of(ps, ts, b, q, w, t, v, p, e, Wt.frees.of(ys, n, s, ps, ts, kk, fr), g, lt, first.spot(s, p, l, y, k, t, v, wh, sp))

# the walk has the same there as the lane
def walk.as(+l: Nat, +y: Rt.Layout, +k: S.Cells, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +p: Bl.Where, +two: Nat, +last: Bool, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +b: Bool, +q: Nat, wh: Bl.Where.is(l, y, k, s, p), +lt: Gc.Le(1n+q, Nat.double(960n)), +g: Tp.In(T.Touch{b, 1, Gr.U(Nat.add(Nat.double(Foot(p)), q))}, ts), fr: O.Frees(On.Notes(ys, n, s), ts), h: Wt.Sees(l, y, ks, ys, n, s, two, last, w, t, v)) -> {Me.Read(w, 1, Gr.U(Nat.add(Nat.double(Foot(p)), q))) == Me.Read(v, 1, Gr.U(Nat.add(Nat.double(Foot(p)), q))) : Mu()}:
  (_, (+kp, ((_, (+sp, _)), _))) = h
  walk.by(l, y, k, ys, n, s, p, w, t, v, ts, b, q, wh, lt, g, fr, sp, Wt.kept.to(ys, n, s, w, t, kp))

def first.of(+w: Mm.Buffers, +v: Mm.Buffers, +w2: Mm.Buffers, +v2: Mm.Buffers, +i: U32, +a: {Me.Read(w, 1, i) == Me.Read(v, 1, i) : Mu()}, +b: {Me.Read(w2, 1, i) == Me.Read(v2, 1, i) : Mu()}, h: Is.Kept.zero(w, w2, i)) -> Is.Kept.zero(v, v2, i):
  match h:
    case Inl{e}:
      Inl{K.trans3(Mu(), Me.Read(v2, 1, i), Me.Read(w2, 1, i), Me.Read(w, 1, i), Me.Read(v, 1, i), Equal.sym(Mu(), Me.Read(w2, 1, i), Me.Read(v2, 1, i), b), e, a)}
    case Inr{e}:
      Inr{Equal.trans(Mu(), Me.Read(v2, 1, i), Me.Read(w2, 1, i), Some{0}, Equal.sym(Mu(), Me.Read(w2, 1, i), Me.Read(v2, 1, i), b), e)}

def Sides(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +w2: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +ts: T.Touches()) -> Data:
  Gc.And(Sy.Two(l, y, ks, ys, n, s, two, last, w, t, v, w2, t2, v2), O.Frees(On.Notes(ys, n, s), ts))

def first.if(+l: Nat, +y: Rt.Layout, +k: S.Cells, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +p: Bl.Where, +two: Nat, +last: Bool, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +w2: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +ts: T.Touches(), +wh: Bl.Where.is(l, y, k, s, p), d: Sides(l, y, ks, ys, n, s, two, last, w, t, v, w2, t2, v2, ts),
  h: Gc.Alt(Sy.Keep(v, v2, 1, Gr.U(Nat.add(Nat.double(Foot(p)), 1n))), Tp.In(T.Touch{True{}, 1, Gr.U(Nat.add(Nat.double(Foot(p)), 1n))}, ts)), z: Is.Kept.zero(w, w2, Gr.U(Nat.add(Nat.double(Foot(p)), 1n)))) -> Is.Kept.zero(v, v2, Gr.U(Nat.add(Nat.double(Foot(p)), 1n))):
  match d h:
    case _ Inl{e}:
      Inl{e}
    case Tuple{Tuple{+a, +b}, +fr} Inr{+g}:
      first.of(w, v, w2, v2, Gr.U(Nat.add(Nat.double(Foot(p)), 1n)), walk.as(l, y, k, ks, ys, n, s, p, two, last, w, t, v, ts, True{}, 1n, wh, {==}, g, fr, a), walk.as(l, y, k, ks, ys, n, s, p, two, False{}, w2, t2, v2, ts, True{}, 1n, wh, {==}, g, fr, b), z)

def back(+v: Mm.Buffers, +v2: Mm.Buffers, +a: U32, +b: U32, +e: {a == b : U32}, h: Is.Kept.zero(v, v2, b)) -> Is.Kept.zero(v, v2, a):
  %Equal.sym(U32, a, b, e) : Is.Kept.zero(v, v2, _)
  h

# LEMMA. v, v2: what the lane has before and after the turn, w, w2: what the walk has. ts: what the turn of the lane touches
def counts(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +w2: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +ts: T.Touches(), st: Sr.Stand(n9, g, x, l, cs, m, ks, s, p), +ne: Near(s, p), +may: Yes(Mo.Touches.may(Kr.Rule(n9, x, p), ts)), +d: Wt.Same(t, v, ts, t2, v2), sd: Sides(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w, t, v, w2, t2, v2, ts), z: Is.Kept.zero(w, w2, U32.add(Lst.At(Nat.sub(S.Space.watch(s, 0n), 1n)), 1))) -> Is.Counts(s, v, v2):
  (((_, +ey), (+wh, _)), _) = st
  +k = {Ht.Thin(l, m, ks, s) : S.Cells}
  +y = {N.Prog.layout(g) : Rt.Layout}
  +e1 = first.word(s, p, l, y, k, wh)
  +e2 = cap.word(s, p, l, y, k, wh)
  +i1 = {Gr.U(Nat.add(Nat.double(Foot(p)), 1n)) : U32}
  +i2 = {Gr.U(Cap(Foot(p))) : U32}
  (back(v, v2, U32.add(Lst.At(Nat.sub(S.Space.watch(s, 0n), 1n)), 1), i1, e1, first.if(l, y, k, ks, ys, n, s, p, N.Prog.two(g), last, w, t, v, w2, t2, v2, ts, wh, sd, Sy.stands(t, v, ts, t2, v2, 1, i1, d), (%e1 : Is.Kept.zero(w, w2, _); z))),
    back(v, v2, U32.add(Lst.At(S.Space.watch(s, 958n)), 1), i2, e2, Inl{none(t, v, ts, t2, v2, i2, d, g => shut(x, s, p, n9, l, y, k, ts, wh, ey, ne, may, g))}))

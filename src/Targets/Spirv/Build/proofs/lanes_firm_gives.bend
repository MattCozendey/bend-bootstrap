# The kinds pops and joins have only jumps that are Firm
# ======================================================
#
# What the kind says (./lanes_value_deed.bend): the instruction is the return, not with the word of a collection, and its key is a frame. LEMMAs pops and joins: Rest.law of ./lanes_behind_law.bend, so nothing is left there.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_firm.bend as Fm
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_law.bend as Bl2
import ./lanes_behind_valued.bend as Va
import ./lanes_firm_facts.bend as Ff
import ./lanes_jumps.bend as J
import ./lanes_kinds.bend as Kd
import ./lanes_lane.bend as L
import ./lanes_now.bend as N
import ./lanes_inside_step.bend as St
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd

def sure(+n: U32, x: Me.St, +l: Tl.Long(x), +hc: {Tl.D(x, Ma.Code()) == 66 : U32}, +no: {U32.is_eq(Tl.D(x, Ma.XHi()), 1920) == False{} : Bool}) -> {L.Is(N.Sure(), n, x) == True{} : Bool}:
  match x l hc no:
    case Me.St{+vs, +bs} +l +hc +no:
      +x = {Me.St{vs, bs} : Me.St}
      Vd.bit(N.Sure(), n, x, True{}, l, Va.sure(vs, bs, Tl.D(x, Ma.XHi()), (%hc : S.Vars.has(vs, Ma.Code(), _); Tl.has(x, Ma.Code(), l, {==})), Tl.has(x, Ma.XHi(), l, {==}), no))

def frame(+n: U32, +x: Me.St, +l: Tl.Long(x), +hc: {Tl.D(x, Ma.Code()) == 66 : U32}, +fr: {J.Jump.is_frame(Tl.D(x, Ma.YHi())) == True{} : Bool}) -> {L.Is(G.IsFrame(G.V(G.KH())), n, Kd.Keys(n, x)) == True{} : Bool}:
  Equal.trans(Bool, L.Is(G.IsFrame(G.V(G.KH())), n, Kd.Keys(n, x)), J.Jump.is_frame(Ff.Key(x)), True{}, Ff.frame.is(n, x, l),
    (%Equal.sym(U32, Tl.D(x, Ma.Code()), 66, hc) : {J.Jump.is_frame(Ff.Kh(_, Tl.D(x, Ma.XHi()), Tl.D(x, Ma.YHi()))) == True{} : Bool}; fr))

def value(+k: Nat, +n: U32, +x: Me.St, +l: Tl.Long(x), h: Vd.Value(k, n, x)) -> {(L.Is(N.Sure(), n, x) && L.Is(G.IsFrame(G.V(G.KH())), n, Kd.Keys(n, x))) == True{} : Bool}:
  match h:
    case Tuple{Tuple{+hc, Tuple{+fr, Tuple{_, Tuple{_, Tuple{+no, _}}}}}, _}:
      K.and.i(L.Is(N.Sure(), n, x), L.Is(G.IsFrame(G.V(G.KH())), n, Kd.Keys(n, x)), sure(n, x, l, hc, no), frame(n, x, l, hc, fr))

# LEMMA
def firm(+k: Nat, +n: U32, +x: Me.St, +l: Tl.Long(x), h: Vd.Deeds(k, n, x)) -> {Fm.Framed(n, x) == True{} : Bool}:
  (_, v) = h
  value(k, n, Kd.Fetched(n, x), Tl.len(L.Fetch.code(), n, x, l), v)

def long(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +s: S.Space, g: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> Tl.Long(x):
  match g:
    case Tuple{Tuple{_, Tuple{Tuple{_, +len}, _}}, _}:
      len

def none(-X: Type, +q: L.Deed, +k: Nat, +n: U32, +x: Me.St, +l: Tl.Long(x), +e: {L.Deed.of(n, x) == q : L.Deed}, +s: {Fm.Still(q, n, x) == True{} : Bool}, +h: Vd.Deeds(k, n, x), +f: {Fm.Firm(n, x) == False{} : Bool}) -> X:
  K.ft(X, Equal.trans(Bool, True{}, Fm.Firm(n, x), False{}, Equal.sym(Bool, Fm.Firm(n, x), True{}, Fm.of(q, n, x, e, s, firm(k, n, x, l, h))), f))

def pops.of(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +s: S.Space, +dq: {L.Deed.of(L.Here.n(h), x) == L.Deed.pops{} : L.Deed}, +f: {Fm.Firm(L.Here.n(h), x) == False{} : Bool}, +gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> Sk.Goes(h, x, u, a, Some{cs}):
  +l = {long(h, x, u, a, i, cs, xs, ys, own, c, es, s, gr) : Tl.Long(x)}
  none(Sk.Goes(h, x, u, a, Some{cs}), L.Deed.pops{}, 3n, L.Here.n(h), x, l, dq, {==}, Vd.pops(L.Here.n(h), x, l, dq), f)

def joins.of(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +s: S.Space, +dq: {L.Deed.of(L.Here.n(h), x) == L.Deed.joins{} : L.Deed}, +f: {Fm.Firm(L.Here.n(h), x) == False{} : Bool}, +gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> Sk.Goes(h, x, u, a, Some{cs}):
  +l = {long(h, x, u, a, i, cs, xs, ys, own, c, es, s, gr) : Tl.Long(x)}
  none(Sk.Goes(h, x, u, a, Some{cs}), L.Deed.joins{}, 5n, L.Here.n(h), x, l, dq, {==}, Vd.joins(L.Here.n(h), x, l, dq), f)

# LEMMAs
def pops() -> Bl2.Rest.law(L.Deed.pops{}):
  h => x => u => a => i => cs => xs => ys => own => c => es => s => _ => _ => _ => _ => dq => f => gr => pops.of(h, x, u, a, i, cs, xs, ys, own, c, es, s, dq, f, gr)

def joins() -> Bl2.Rest.law(L.Deed.joins{}):
  h => x => u => a => i => cs => xs => ys => own => c => es => s => _ => _ => _ => _ => dq => f => gr => joins.of(h, x, u, a, i, cs, xs, ys, own, c, es, s, dq, f, gr)

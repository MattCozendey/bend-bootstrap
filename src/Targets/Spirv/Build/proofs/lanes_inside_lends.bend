# A lane with a task of an offer is lent
# ======================================
#
# Lent of ./lanes_fails_law.bend: the lane is a helper, or it is the first lane and has the place of the program in its variable Aside (./lanes_inside_parked.bend). LEMMA holds: Lent.law of ./lanes_inside_trap.bend

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_inside_ahead.bend as Ah
import ./lanes_lane.bend as L
import ./lanes_inside_goes.bend as Go
import ./lanes_inside_step.bend as Ist
import ./lanes_inside_parked.bend as Pk
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_end_lanes.bend as Enl
import ./lanes_fails_law.bend as Fa
import ./lanes_inside_trap.bend as Tr2
import ./lanes_inside_stay.bend as Isy
import ./lanes_inside_turned.bend as Itd
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Shared/proofs/half.bend as Hf
import ./lanes_end_other.bend as Ot
import ./lanes_end_run.bend as Ru

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def own.none(+o: S.Own, e: {None{} == Some{o} : Maybe<&2, S.Own>}) -> Empty:
  K.ff(Empty, Equal.cong(Maybe<&2, S.Own>, Bool, m => Maybe.is_some(&2, S.Own, m), None{}, Some{o}, e))

def or.if(b: Bool, +m: U32, +a: U32, +e: {U32.is_eq(U32.or(m, a), 0) == b : Bool}, +n: {U32.is_eq(m, 0) == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({Bool.not(True{}) == True{} : Bool}, (%Itd.or.zero(m, a, U32p.u32.eq(U32.or(m, a), 0, e)) : {U32.is_eq(_, 0) == False{} : Bool}; n))

def wide(+vs: Vs(), +vm: Vs(), +more: Vs(), +a: U32, cu: Ah.Cut(vs, vm, more), +ha: Gt.Own(more, G.Aside(), a)) -> S.Vars.has(vs, G.Aside(), a):
  (+ev, +f) = cu
  %Equal.sym(Vs(), vs, Gt.Lane.vars(vm, more), ev) : S.Vars.has(_, G.Aside(), a)
  Gt.own(vm, more, G.Aside(), a, f, {==}, ha)

# a helper has its number in Me, the first lane the place of the program in Aside
def lent.at(l: Nat, own: Maybe<&2, S.Own>, +vs: Vs(), +vm: Vs(), +more: Vs(), +cu: Ah.Cut(vs, vm, more), +hl: Gc.Le(1n+l, 64n), +hm: S.Vars.has(vs, G.Me(), Gr.U(l)), +o: S.Own, e: {own == Some{o} : Maybe<&2, S.Own>}, as: Hp.Ex(U32, x => S.Vars.has(vs, G.Aside(), x)), p: Isy.Parked(l, own, more)) -> Fa.Lent(vs):
  match l own hl hm e as p:
    case 0n None{} _ _ e _ _:
      Empty.absurd(Fa.Lent(vs), own.none(o, e))
    case 0n Some{_} _ +hm _ _ Tuple{+a, Tuple{+ha, +na}}:
      (0, (a, (hm, (wide(vs, vm, more, a, cu, ha), (%Equal.sym(U32, U32.or(0, a), a, Hf.u32.zero.or(a)) : {U32.is_ne(_, 0) == True{} : Bool}; na)))))
    case 1n+(+i) _ +hl +hm _ Tuple{+a, +ha} _:
      (Gr.U(1n+i), (a, (hm, (ha, or.if(U32.is_eq(U32.or(Gr.U(1n+i), a), 0), Gr.U(1n+i), a, {==}, Ot.nonzero(i, Enl.number(i, hl)))))))

def lent.of(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +o: S.Own, e: {own == Some{o} : Maybe<&2, S.Own>}, p: Isy.Parked(L.Here.l(h), own, more), k: Go.Known(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s)) -> Fa.Lent(C.St.vs(x)):
  match k:
    case Tuple{Tuple{_, Tuple{+cu, _}}, Tuple{Tuple{Tuple{Tuple{+hl, _}, _}, _}, Tuple{Tuple{_, Tuple{Tuple{_, Tuple{Tuple{+rm, _}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+hm, _}}}}}}}, _}}, _}}}:
      lent.at(L.Here.l(h), own, C.St.vs(x), vm, more, cu, hl, hm, o, e, Ru.val(C.St.vs(x), G.Aside(), rm, {==}), p)

# LEMMA. Lent.law of ./lanes_inside_trap.bend holds, for each kind
def holds(+q: L.Deed) -> Tr2.Lent.law(q):
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +vm => +more => +s => +o => e => +kn =>
    lent.of(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, o, e, Pk.parked(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, kn), kn)


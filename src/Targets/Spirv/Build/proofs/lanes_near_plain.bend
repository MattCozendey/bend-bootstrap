# Act.law for the kinds plain and arrays
# ======================================
#
# LEMMA mute: Act.law of ./lanes_near_turning.bend, for a kind that changes no mark, from
#   Did.law   MINE: on the place of the walk, the turn of the machine ends on the slice, touches what it may, and the word at its place is no goto_one with the mark (Did of ./lanes_near_mute.bend)

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as St
import ./lanes_bulk.bend as Bk
import ./lanes_inside_ahead.bend as Ah
import ./lanes_behind_ground.bend as Bg
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_state.bend as Ts
import ./lanes_near_walk.bend as Wk
import ./lanes_near_mute.bend as Mt1
import ./lanes_near_turning.bend as Tg
import ./lanes_inside_kind.bend as Ki
import ./lanes_inside_mute.bend as Mu
import ./lanes_main.bend as Lms
import ./lanes_inside_goes.bend as Go

def Es() -> Data:
  List<&2, S.Entry>

def Vs() -> Data:
  List<&2, U32>

# MINE
def Did.law(+q0: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space -> @+pc: U32 -> {L.Here.l(h) == 0n : Nat} -> {L.Deed.of(L.Here.n(h), x) == q0 : L.Deed} -> Ts.Has(C.St.vs(x), Ma.Pc(), pc) ->
    I.Wide(h) -> L.Bounds(h) -> Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s) -> Wk.Where(h, x, u, a, i, cs, xs, ys, own, c, es, s) -> Mt1.Did(L.Here.two(h), Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x)), Bg.V0(h, x), pc)

def own.of(+h: L.Here, +x: Me.St, +q: L.Deed, +vm: Vs(), +more: Vs(), la: Ki.Lane(h, x, q, vm, more)) -> Ki.Own(L.Here.l(h), Go.Two(h), Lms.Turn.w(I.Tn(h)), q, vm, more, C.St.bs(x), Bg.V0(h, x)):
  match la:
    case Tuple{+a, _}:
      a

def lane(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +q0: L.Deed, +dq: {L.Deed.of(L.Here.n(h), x) == q0 : L.Deed}, g: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> Gc.And(Ah.Cut(C.St.vs(x), Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x))), Ki.Own(L.Here.l(h), Go.Two(h), Lms.Turn.w(I.Tn(h)), q0, Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x)), C.St.bs(x), Bg.V0(h, x))):
  match g:
    case Tuple{Tuple{_, Tuple{Tuple{+ct, +ln}, Tuple{+iv, Tuple{+wk, +sv}}}}, _}:
      (ct, own.of(h, x, q0, Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x)), Ki.lane.of(h, x, u, q0, Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x)), dq, ct, ((ct, ln), (iv, (wk, sv))))))

def whole(+two: Nat, +vs: Vs(), +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +pc: U32, c: Ah.Cut(vs, vm, more), a: Tg.Act(two, Gt.Lane.vars(vm, more), v, pc)) -> Tg.Act(two, vs, v, pc):
  match c:
    case Tuple{+e, _}:
      %Equal.sym(Vs(), vs, Gt.Lane.vars(vm, more), e) : Tg.Act(two, _, v, pc)
      a

def two.is(h: L.Here) -> {Go.Two(h) == L.Here.two(h) : Nat}:
  match h:
    case L.Here{N.Turn{N.Prog{_, _, _, _, _, _}, _, _, _, _, _}, _, _, _, _, _, _, _}:
      {==}

def act(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +q0: L.Deed, +pc: U32, +mu: Mu.Mute(q0), o: Gc.And(Ah.Cut(C.St.vs(x), Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x))), Ki.Own(L.Here.l(h), Go.Two(h), Lms.Turn.w(I.Tn(h)), q0, Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x)), C.St.bs(x), Bg.V0(h, x))), d: Mt1.Did(L.Here.two(h), Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x)), Bg.V0(h, x), pc)) -> Tg.Act(L.Here.two(h), C.St.vs(x), Bg.V0(h, x), pc):
  match o:
    case Tuple{+ct, +ow}:
      +ow2 = {(%two.is(h) : Ki.Own(L.Here.l(h), _, Lms.Turn.w(I.Tn(h)), q0, Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x)), C.St.bs(x), Bg.V0(h, x)); ow) : Ki.Own(L.Here.l(h), L.Here.two(h), Lms.Turn.w(I.Tn(h)), q0, Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x)), C.St.bs(x), Bg.V0(h, x))}
      whole(L.Here.two(h), C.St.vs(x), Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x)), Bg.V0(h, x), pc, ct, Mt1.act(L.Here.l(h), L.Here.two(h), Lms.Turn.w(I.Tn(h)), q0, Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x)), C.St.bs(x), Bg.V0(h, x), pc, ow2, mu, d))

# LEMMA
def mute(+q0: L.Deed, +mu: Mu.Mute(q0), did: Did.law(q0)) -> Tg.Act.law(q0):
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +s => +pc => +l0 => +dq => +hp => me => +wi => +bd => +gr => +w =>
    (me, act(h, x, u, a, i, cs, xs, ys, own, c, es, s, q0, pc, mu, lane(h, x, u, a, i, cs, xs, ys, own, c, es, s, q0, dq, gr), did(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(s)(pc)(l0)(dq)(hp)(wi)(bd)(gr)(w)))

# The turn of the first lane, without what its slice says by itself
# ================================================================
#
# Turn.law of ./lanes_near_open.bend from a smaller premise. The slice that the lane sees is the one of the place 0, and its variables say where the machine is: so it has a frame, another one, and a place in the program.
#
# PREMISE Takes.law: the turn runs on the slice, both frames are in their places, and the instruction there does what a step of the machine does.
# LEMMA turn.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/turn_state.bend as Ts
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_ground.bend as Bg
import ./lanes_inside_goes.bend as Go
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as St
import ./lanes_inside_view.bend as Iv
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_near_open.bend as No
import ./lanes_near_pass.bend as Np
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_saves_on.bend as So
import ./lanes_shows_runs.bend as Sr
import ./lanes_state.bend as S
import ./lanes_turn_head.bend as Hd
import ./lanes_turn_puts.bend as P

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Mst() -> Data:
  Maybe<&2, Me.St>

# What is asked of the turn
# -------------------------

# fp, alt: the two frames. pc: the place in the program, with the word kw
def Does(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +pc: U32) -> Data:
  Sigma<&2, &2, Me.St, t => Sigma<&2, &2, U32, kw => K.P2({Me.Read(v, 3, pc) == Some{kw} : Maybe<&2, U32>}, K.P2({U32.is_eq(U32.and(kw, 255), 194) == False{} : Bool}, Hd.Plain(Ma.Turn(), U32.and(U32.and(kw, 255), 127), two, vs, v, t)))>>

def Takes(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +fp: U32, +alt: U32, +pc: U32) -> Data:
  K.P2(Sigma<&2, &2, Me.St, s => {Me.Code.run(G.Group.turn(), 0, 0, 0, vs, v) == Some{s} : Mst()}>, K.P2(K.P2(P.Frame(two, fp), P.Frame(two, alt)), Does(two, vs, v, pc)))

# LAW, open
def Takes.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space -> @+fp: U32 -> @+alt: U32 -> @+pc: U32 -> {L.Here.l(h) == 0n : Nat} ->
    Ts.Has(C.St.vs(x), Ma.Fp(), fp) -> Ts.Has(C.St.vs(x), Ma.Alt(), alt) -> Ts.Has(C.St.vs(x), Ma.Pc(), pc) -> M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> I.Wide(h) -> L.Bounds(h) -> Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s) ->
      N.Means(I.Tn(h), a) & Takes(L.Here.two(h), C.St.vs(x), Bg.V0(h, x), fp, alt, pc)

# The slice and the variables
# ---------------------------

def sees(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +us: Mm.Buffers, la: Iv.Lane(l, two, vs, bs, v, us)) -> S.View.of(bs, l, two, v):
  match la:
    case Tuple{Tuple{+se, _}, _}:
      Sr.view.of(l, two, vs, v, bs, se)

def first(l: Nat, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +l0: {l == 0n : Nat}, h: S.View.of(bs, l, two, v)) -> S.View.of(bs, 0n, two, v):
  %l0 : S.View.of(bs, _, two, v)
  h

def room(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +us: Mm.Buffers, la: Iv.Lane(l, two, vs, bs, v, us)) -> Le.Room(vs):
  match la:
    case Tuple{_, Tuple{Tuple{+r, _}, _}}:
      r

def some.of(m: Maybe<&2, U32>, h: {Maybe.is_some(&2, U32, m) == True{} : Bool}) -> Sigma<&2, &2, U32, x => {m == Some{x} : Maybe<&2, U32>}>:
  match m:
    case Some{+x}:
      (x, {==})
    case None{}:
      K.ff(Sigma<&2, &2, U32, x => {None{} == Some{x} : Maybe<&2, U32>}>, h)

def some(+vs: Vs(), +k: U32, +r: Le.Room(vs), +g: {Le.Ok(k) == True{} : Bool}) -> Sigma<&2, &2, U32, x => Ts.Has(vs, k, x)>:
  some.of(Me.At(U32, vs, k, 0), Le.there(vs, k, r, g))

def lane(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, g: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> Iv.Lane(L.Here.l(h), Bg.Two(h), C.St.vs(x), C.St.bs(x), Bg.V0(h, x), C.St.bs(u)):
  match g:
    case Tuple{Tuple{_, +ln}, _}:
      Go.lane.of(h, x, u, ln)

# Together
# --------

def joined(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +fp: U32, +alt: U32, +pc: U32, +vw: S.View.of(bs, 0n, two, v), +hf: Ts.Has(vs, Ma.Fp(), fp), +ha: Ts.Has(vs, Ma.Alt(), alt), +hp: Ts.Has(vs, Ma.Pc(), pc), t: Takes(two, vs, v, fp, alt, pc)) -> Np.Turning(two, vs, bs):
  match t:
    case Tuple{Tuple{+s, +r}, Tuple{+fr, Tuple{+e, Tuple{+kw, +k}}}}:
      (v, (s, (e, (fp, (alt, ((vw, r), (fr, ((hf, ha), (pc, (kw, (hp, k)))))))))))

def kept(-A: Type, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +fp: U32, +alt: U32, +pc: U32, +vw: S.View.of(bs, 0n, two, v), +hf: Ts.Has(vs, Ma.Fp(), fp), +ha: Ts.Has(vs, Ma.Alt(), alt), +hp: Ts.Has(vs, Ma.Pc(), pc), o: A & Takes(two, vs, v, fp, alt, pc)) -> A & Np.Turning(two, vs, bs):
  match o:
    case Tuple{me, +t}:
      (me, joined(two, vs, bs, v, fp, alt, pc, vw, hf, ha, hp, t))

def with(rule: Takes.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +l0: {L.Here.l(h) == 0n : Nat}, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +wi: I.Wide(h), +bd: L.Bounds(h), +gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s), +vw: S.View.of(C.St.bs(x), 0n, L.Here.two(h), Bg.V0(h, x)),
  f: Sigma<&2, &2, U32, y => Ts.Has(C.St.vs(x), Ma.Fp(), y)>, g: Sigma<&2, &2, U32, y => Ts.Has(C.St.vs(x), Ma.Alt(), y)>, p: Sigma<&2, &2, U32, y => Ts.Has(C.St.vs(x), Ma.Pc(), y)>) -> N.Means(I.Tn(h), a) & Np.Turning(L.Here.two(h), C.St.vs(x), C.St.bs(x)):
  match f g p:
    case Tuple{+fp, +hf} Tuple{+alt, +ha} Tuple{+pc, +hp}:
      kept(N.Means(I.Tn(h), a), L.Here.two(h), C.St.vs(x), C.St.bs(x), Bg.V0(h, x), fp, alt, pc, vw, hf, ha, hp, rule(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(s)(fp)(alt)(pc)(l0)(hf)(ha)(hp)(right)(me)(wi)(bd)(gr))

# the size of the program is the one of the turn
def view(h: L.Here, +x: Me.St, +us: Mm.Buffers, +l0: {L.Here.l(h) == 0n : Nat}, la: Iv.Lane(L.Here.l(h), Bg.Two(h), C.St.vs(x), C.St.bs(x), Bg.V0(h, x), us)) -> S.View.of(C.St.bs(x), 0n, L.Here.two(h), Bg.V0(h, x)):
  match h l0 la:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} +l0 +la:
      +two = N.Prog.two(g)
      +v = Bg.V0(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), x)
      first(l, two, C.St.bs(x), v, l0, sees(l, two, C.St.vs(x), C.St.bs(x), v, us, la))

def of(rule: Takes.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +l0: {L.Here.l(h) == 0n : Nat}, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +wi: I.Wide(h), +bd: L.Bounds(h), +gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s), +la: Iv.Lane(L.Here.l(h), Bg.Two(h), C.St.vs(x), C.St.bs(x), Bg.V0(h, x), C.St.bs(u))) -> N.Means(I.Tn(h), a) & Np.Turning(L.Here.two(h), C.St.vs(x), C.St.bs(x)):
  +rm = room(L.Here.l(h), Bg.Two(h), C.St.vs(x), C.St.bs(x), Bg.V0(h, x), C.St.bs(u), la)
  with(rule, h, x, u, a, i, cs, xs, ys, own, c, es, s, l0, right, me, wi, bd, gr, view(h, x, C.St.bs(u), l0, la), some(C.St.vs(x), Ma.Fp(), rm, {==}), some(C.St.vs(x), Ma.Alt(), rm, {==}), some(C.St.vs(x), Ma.Pc(), rm, {==}))

# LEMMA
def turn(rule: Takes.law()) -> No.Turn.law():
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +s => +l0 => right => me => +wi => +bd => +gr => of(rule, h, x, u, a, i, cs, xs, ys, own, c, es, s, l0, right, me, wi, bd, gr, lane(h, x, u, a, i, cs, xs, ys, own, c, es, s, gr))

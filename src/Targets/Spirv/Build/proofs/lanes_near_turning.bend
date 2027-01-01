# The turn of the first lane on its way, from the place of its walk
# =================================================================
#
# LEMMA takes: Takes.law of ./lanes_near_takes.bend, from
#   Nx.Next.law   where the walk of a lane is                            ./lanes_next_turn.bend
#   Pc.Laws       both frames are in their places                        ./lanes_near_places.bend
#   Act.law       for the kind of the turn: it runs on the slice, and does what a step of the machine does
# Here the meaning is used for the walk only. Act.law is told the place as data (Where of ./lanes_near_walk.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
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
import ./lanes_next_turn.bend as Nx
import ./lanes_behind_ground.bend as Bg
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_state.bend as Ts
import ./lanes_near_frames.bend as Fm
import ./lanes_near_walk.bend as Wk
import ./lanes_near_places.bend as Pc
import ./lanes_near_takes.bend as Nt2
import ./lanes_placed.bend as Pl
import ./lanes_turn_puts.bend as P
import ./lanes_calls_way.bend as Cw
import ./lanes_turns.bend as Tu
import ./lanes_behind_start.bend as Bs
import ../../tuning.bend as Tnn
import ./lane_named.bend as Nn
import ../../../../Compiler/Runtime/impl.bend as Rt

def Es() -> Data:
  List<&2, S.Entry>

def Vs() -> Data:
  List<&2, U32>

# What a kind has to say
# ----------------------

def Act(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +pc: U32) -> Data:
  K.P2(Sigma<&2, &2, Me.St, s => {Me.Code.run(G.Group.turn(), 0, 0, 0, vs, v) == Some{s} : Maybe<&2, Me.St>}>, Nt2.Does(two, vs, v, pc))

# MINE for the kinds plain and arrays, else OTHER
def Act.law(+q0: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space -> @+pc: U32 -> {L.Here.l(h) == 0n : Nat} -> {L.Deed.of(L.Here.n(h), x) == q0 : L.Deed} -> Ts.Has(C.St.vs(x), Ma.Pc(), pc) ->
    N.Means(I.Tn(h), a) -> I.Wide(h) -> L.Bounds(h) -> Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s) -> Wk.Where(h, x, u, a, i, cs, xs, ys, own, c, es, s) -> N.Means(I.Tn(h), a) & Act(L.Here.two(h), C.St.vs(x), Bg.V0(h, x), pc)

# The frames
# ----------

def same(+vs: Vs(), +i: U32, +a: U32, +b: U32, +h: Ts.Has(vs, i, a), +k: Ts.Has(vs, i, b)) -> {a == b : U32}:
  Equal.cong(Maybe<&2, U32>, U32, y => Maybe.default(&2, U32, y, 0), Some{a}, Some{b}, Equal.trans(Maybe<&2, U32>, Some{a}, Me.At(U32, vs, i, 0), Some{b}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Some{a}, h), k))

def whole(+vs: Vs(), +bs: Mm.Buffers, +i: U32, +x: U32, c: Ah.Cut(vs, Bk.Of.machine(vs), Bk.Of.lane(vs)), +h: S.Vars.has(Bk.Of.machine(vs), i, x)) -> Ts.Has(vs, i, x):
  match c:
    case Tuple{+e, _}:
      %Equal.sym(Vs(), vs, Gt.Lane.vars(Bk.Of.machine(vs), Bk.Of.lane(vs)), e) : Ts.Has(_, i, x)
      Cw.up(Bk.Of.machine(vs), Bk.Of.lane(vs), bs, i, x, h)

def frames(+top: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +fp: U32, +alt: U32, +e: {two == Nat.double(top) : Nat}, +ge: Gc.Le(8n, top), +c: Ah.Cut(vs, Bk.Of.machine(vs), Bk.Of.lane(vs)), +hf: Ts.Has(vs, Ma.Fp(), fp), +ha: Ts.Has(vs, Ma.Alt(), alt), h: Pc.Seat(top, Bk.Of.machine(vs))) -> K.P2(P.Frame(two, fp), P.Frame(two, alt)):
  match h:
    case Tuple{S.Cpu{+pc, +f1, +a1, +sp, +acc}, Tuple{Tuple{_, Tuple{+hf1, Tuple{+ha1, _}}}, +b}}:
      +r = {Fm.framed(top, two, S.Cpu{pc, f1, a1, sp, acc}, e, ge, b) : K.P2(P.Frame(two, f1), P.Frame(two, a1))}
      %same(vs, Ma.Fp(), f1, fp, whole(vs, bs, Ma.Fp(), f1, c, hf1), hf) : K.P2(P.Frame(two, _), P.Frame(two, alt))
      %same(vs, Ma.Alt(), a1, alt, whole(vs, bs, Ma.Alt(), a1, c, ha1), ha) : K.P2(P.Frame(two, f1), P.Frame(two, _))
      r

# The size of the program
# -----------------------

def Sizes(+top: Nat, +two: Nat) -> Data:
  Gc.And({two == Nat.double(top) : Nat}, Gc.Le(8n, top))

def sizes.of(q: Ss.Fix, g: N.Prog, +u: Mm.Buffers, h: Tu.Prog.has(g, q, u)) -> Sizes(Pl.Top(g), N.Prog.two(g)):
  match q g h:
    case Ss.Fix{_, _, _, _, _} N.Prog{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{Tuple{+e, _}, Tuple{_, Tuple{_, Tuple{+ge, _}}}}}}:
      (e, ge)

def sizes(h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, ol: I.Old(h, a, i, C.St.bs(u))) -> Sizes(Pl.Top(St.Prog(I.Tn(h))), L.Here.two(h)):
  match h ol:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +a0, +j0, +b0} +ol:
      sizes.of(q, g, C.St.bs(u), K.p2.fst(Tu.Prog.has(g, q, C.St.bs(u)), Gc.And({N.Prog.layout(g) == Tnn.layout() : Rt.Layout}, Nn.Fix.fine(q)), Bs.old(g, q, sp, r, e, wd, d, l, w0, most, a0, j0, b0, a, i, C.St.bs(u), ol)))

def ground(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, g: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> Gc.And(Sizes(Pl.Top(St.Prog(I.Tn(h))), L.Here.two(h)), Ah.Cut(C.St.vs(x), Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x)))):
  match g:
    case Tuple{Tuple{_, Tuple{Tuple{+c, _}, _}}, Tuple{Tuple{Tuple{+ol, _}, _}, _}}:
      (sizes(h, x, u, a, i, ol), c)

# Together
# --------

def joined(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +fp: U32, +alt: U32, +pc: U32, -A: Type, +f: K.P2(P.Frame(two, fp), P.Frame(two, alt)), o: A & Act(two, vs, v, pc)) -> A & Nt2.Takes(two, vs, v, fp, alt, pc):
  match o:
    case Tuple{me, Tuple{+r, +d}}:
      (me, (r, (f, d)))

def with(rules: Pc.Laws(), act: @+q0: L.Deed -> Act.law(q0), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +fp: U32, +alt: U32, +pc: U32, +l0: {L.Here.l(h) == 0n : Nat}, +hf: Ts.Has(C.St.vs(x), Ma.Fp(), fp), +hal: Ts.Has(C.St.vs(x), Ma.Alt(), alt), +hp: Ts.Has(C.St.vs(x), Ma.Pc(), pc), +wi: I.Wide(h), +bd: L.Bounds(h), +gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s),
  +sc: Gc.And(Sizes(Pl.Top(St.Prog(I.Tn(h))), L.Here.two(h)), Ah.Cut(C.St.vs(x), Bk.Of.machine(C.St.vs(x)), Bk.Of.lane(C.St.vs(x)))), o: N.Means(I.Tn(h), a) & Wk.Where(h, x, u, a, i, cs, xs, ys, own, c, es, s)) -> N.Means(I.Tn(h), a) & Nt2.Takes(L.Here.two(h), C.St.vs(x), Bg.V0(h, x), fp, alt, pc):
  match sc o:
    case Tuple{Tuple{+e, +ge}, +ct} Tuple{me, +w}:
      joined(L.Here.two(h), C.St.vs(x), Bg.V0(h, x), fp, alt, pc, N.Means(I.Tn(h), a), frames(Pl.Top(St.Prog(I.Tn(h))), L.Here.two(h), C.St.vs(x), Bg.V0(h, x), fp, alt, e, ge, ct, hf, hal, Pc.placed(rules, h, x, u, a, i, cs, xs, ys, own, c, es, s, l0, w)),
        act(L.Deed.of(L.Here.n(h), x))(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(s)(pc)(l0)({==})(hp)(me)(wi)(bd)(gr)(w))

# LEMMA
def takes(nx: Nx.Next.law(), rules: Pc.Laws(), act: @+q0: L.Deed -> Act.law(q0)) -> Nt2.Takes.law():
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +s => +fp => +alt => +pc => +l0 => +hf => +hal => +hp => right => me => +wi => +bd => +gr =>
    with(rules, act, h, x, u, a, i, cs, xs, ys, own, c, es, s, fp, alt, pc, l0, hf, hal, hp, wi, bd, gr, ground(h, x, u, a, i, cs, xs, ys, own, c, es, s, gr), Wk.walk(nx, h, x, u, a, i, cs, xs, ys, own, c, es, s, right, me, gr))

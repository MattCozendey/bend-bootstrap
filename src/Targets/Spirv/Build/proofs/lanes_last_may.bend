# When the first lane is done, it offers at most 8 entries
# ========================================================
#
# PROOF of Last.may.law of ./lanes_near_law.bend. What the lane saves says so (./lanes_end_few.bend), and between its loop and that the number stays, but for a lane whose work has no result: then the last code takes all
# entries away (Dropped of ../../Machine/proofs/end_drops.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/exp.bend as X
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/end_drops.bend as Ed
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/turn_state.bend as Tu
import ./lanes_bridge.bend as Br
import ./lanes_boots.bend as Boots
import ./lanes_end_banks.bend as Ba
import ./lanes_end_facts.bend as Ef
import ./lanes_end_few.bend as Few
import ./lanes_end_join.bend as J
import ./lanes_end_law.bend as En
import ./lanes_end_rests.bend as Re
import ./lanes_end_run.bend as Ru
import ./lanes_end_there.bend as Et
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_near_law.bend as Nl
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_still_end.bend as Ey
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as Ls

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Mu() -> Data:
  Maybe<&2, U32>

def Last(+vs: Vs(), +bs: Mm.Buffers) -> Data:
  Gc.Alt(Nl.Low(vs, G.Fc()), Ed.Dropped(vs, bs))

# Back from what the lane saves
# -----------------------------

def Same(+vs: Vs(), +ws: Vs()) -> Data:
  {Me.At(U32, ws, G.Fc(), 0) == Me.At(U32, vs, G.Fc(), 0) : Mu()}

def Saves() -> Sh.Code:
  G.Seq(G.Group.slice(Ma.Machine.save()), Ma.End())

def Drop() -> Sh.Code:
  Ed.Arm(Ed.Next(G.Group.slice(L.Fail.code())))

def Body() -> Sh.Code:
  Ed.Arm(Ed.Arm(Ed.Next(G.Group.slice(Ef.Front()))))

def front.is() -> {G.Group.slice(Ef.Front()) == G.Seq(Ed.First(), G.Seq(G.When(Ed.Drops(), Body()), Saves())) : Sh.Code}:
  {==}

def tested(z: Bool, +xs: Vs(), +w: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +a: U32, +e: {Me.Exp.eval(Ed.Drops(), 0, xs, w) == Some{a} : Mu()}, +ne: {U32.is_ne(a, 0) == z : Bool}, +r: {Me.St.then(Me.St.then(Bool.pick(Mst(), z, Ed.Run(Body(), xs, w), Some{Me.St{xs, w}}), as => cs => Some{Me.St{as, cs}}), as => cs => Ed.Run(Saves(), as, cs)) == Some{Me.St{us, ds}} : Mst()}) -> Gc.Alt(Same(xs, us), {U32.is_ne(a, 0) == True{} : Bool}):
  match z:
    case True{}:
      Inr{ne}
    case False{}:
      Inl{Ts.stays(Saves(), 0, 0, G.Fc(), xs, w, Me.St{us, ds}, {==}, r)}

def second(+vs: Vs(), +bs: Mm.Buffers, +xs: Vs(), +w: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +fc: U32, +h: Tu.Has(us, G.Fc(), fc), +le: Gc.Le(U32.to_nat(fc), 8n), +p: {Ed.Run(Ed.First(), vs, bs) == Some{Me.St{xs, w}} : Mst()}, +a: U32, +e: {Me.Exp.eval(Ed.Drops(), 0, xs, w) == Some{a} : Mu()}, x: Gc.Alt(Same(xs, us), {U32.is_ne(a, 0) == True{} : Bool})) -> Last(vs, bs):
  match x:
    case Inl{+s}:
      Inl{(fc, (Equal.trans(Mu(), Me.At(U32, vs, G.Fc(), 0), Me.At(U32, xs, G.Fc(), 0), Some{fc}, Equal.sym(Mu(), Me.At(U32, xs, G.Fc(), 0), Me.At(U32, vs, G.Fc(), 0), Ts.stays(Ed.First(), 0, 0, G.Fc(), vs, bs, Me.St{xs, w}, {==}, p)),
        Equal.trans(Mu(), Me.At(U32, xs, G.Fc(), 0), Me.At(U32, us, G.Fc(), 0), Some{fc}, Equal.sym(Mu(), Me.At(U32, us, G.Fc(), 0), Me.At(U32, xs, G.Fc(), 0), s), h)), le))}
    case Inr{+ne}:
      Inr{(xs, (w, (a, (p, (e, ne)))))}

def back(+vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +fc: U32, +h: Tu.Has(us, G.Fc(), fc), +le: Gc.Le(U32.to_nat(fc), 8n), +r: {Ed.Run(G.Seq(Ed.First(), G.Seq(G.When(Ed.Drops(), Body()), Saves())), vs, bs) == Some{Me.St{us, ds}} : Mst()}) -> Last(vs, bs):
  C.ran(Last(vs, bs), Ed.Run(Ed.First(), vs, bs), as => cs => Ed.Run(G.Seq(G.When(Ed.Drops(), Body()), Saves()), as, cs), Me.St{us, ds}, r, +xs => +w => +p => +q =>
    C.ran(Last(vs, bs), Ed.Run(G.When(Ed.Drops(), Body()), xs, w), as => cs => Ed.Run(Saves(), as, cs), Me.St{us, ds}, q, +ys => +v => +p2 => +q2 =>
      X.given(U32, Me.St, Last(vs, bs), Me.Exp.eval(Ed.Drops(), 0, xs, w), x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Ed.Run(Body(), xs, w), Some{Me.St{xs, w}}), as => cs => Some{Me.St{as, cs}}), Me.St{ys, v}, p2, +a => +e => +q3 =>
        second(vs, bs, xs, w, us, ds, fc, h, le, p, a, e, tested(U32.is_ne(a, 0), xs, w, us, ds, a, e, {==},
          (%Equal.sym(Mst(), Me.St.then(Bool.pick(Mst(), U32.is_ne(a, 0), Ed.Run(Body(), xs, w), Some{Me.St{xs, w}}), as => cs => Some{Me.St{as, cs}}), Some{Me.St{ys, v}}, q3) : {Me.St.then(_, as => cs => Ed.Run(Saves(), as, cs)) == Some{Me.St{us, ds}} : Mst()}; q2))))))

# From the state
# --------------

def vals(+two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +few: Ru.Few(0n, two, yb), +e: {T.Code(Ef.Front(), 0, vs, bs) == Some{Me.St{us, ds}} : Mst()}, +e2: {T.Code(Ef.Rest(), 0, us, ds) == Some{Me.St{yv, yb}} : Mst()}, +f: Ef.Fix(0n, two, b, w, us), +rm: Ls.Room(us), +g: Et.Longs(two, ds), x: Hp.Ex(Ru.Vals, v => Ru.Vals.has(v, us))) -> Last(vs, bs):
  match x:
    case Tuple{Ru.Vals{+as, +rp, +fc, +sp, +lo, +en, +jo, +rd}, Tuple{+h1, Tuple{+h2, Tuple{+h3, +h4}}}}:
      +v = {Ru.Vals{as, rp, fc, sp, lo, en, jo, rd} : Ru.Vals}
      back(vs, bs, us, ds, fc, h3, Ru.few(0n, two, b, w, v, us, ds, yv, yb, {==}, g, rm, f, e2, few, (h1, (h2, (h3, h4)))), e)

def middle(+two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +few: Ru.Few(0n, two, yb), x: Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, ds => Ru.Middle(0n, two, b, w, vs, bs, yv, yb, us, ds)))) -> Last(vs, bs):
  match x:
    case (+us, (+ds, (+e, (+e2, (+f, (+rm, +g)))))):
      vals(two, b, w, vs, bs, us, ds, yv, yb, few, e, e2, f, rm, g, Ru.vals(us, rm))

def Goal(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +b: S.All, +i: N.Far) -> Type:
  En.Parts(h, vs, bs, yv, yb, b, i) -> Last(vs, bs)

def ran(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +w0: Nat, +d: M.Disp, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +b: S.All, +i: N.Far, +rn: {T.Code(L.Save.code(), 0, vs, bs) == Some{Me.St{yv, yb}} : Mst()}, +op: L.Open.far(Some{i}, Ey.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, b, yb), +ft: M.Fits(d, N.Prog.two(g), Bn.Pow(c), yb),
  va: Gc.And(Le.Enough(vs), En.Vars(0n, N.Prog.two(g), Bool.not(r), Bn.Pow(c), vs, bs))) -> Last(vs, bs):
  match va:
    case (+en, +va):
      +two = {N.Prog.two(g) : Nat}
      +g0 = {Et.longs(d, N.Prog.two(g), Bn.Pow(c), yb, ft) : Et.Longs(N.Prog.two(g), yb)}
      middle(two, Bool.not(r), Bn.Pow(c), vs, bs, yv, yb,
        Few.first(g, q0, s, Me.Bit(r), e, Bn.Pow(c), w0, b, yb, Et.small(two, yb, g0), Re.view(0n, two, yb, {==}, g0), En.plain.open(Some{i}, Ey.Turn(g, q0, s, r, e, Bn.Pow(c)), 0n, w0, b, yb, op)),
        Ru.middle(0n, two, Bool.not(r), Bn.Pow(c), vs, bs, yv, yb, en, En.fix.vars(0n, two, Bool.not(r), Bn.Pow(c), vs, bs, va), g0, rn))

def parts(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +c: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +b: S.All, +i: N.Far, h: En.Parts(En.Hr(g, q0, s, Me.Bit(r), e, Bn.Pow(c), d, 0n, w0, most, a, j, b0), vs, bs, yv, yb, b, i)) -> Last(vs, bs):
  match h:
    case (+kn, (+rn, (+op, (+ft, _)))):
      ran(g, q0, s, r, e, c, w0, d, vs, bs, yv, yb, b, i, rn, op, ft, En.vars.of(d, 0n, N.Prog.two(g), r, Bn.Pow(c), vs, bs, yv, yb, {==}, rn, ft, kn))

def with.bank(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +c: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +b: S.All, +i: N.Far, +hr: {U32.is_lt(r, 2) == True{} : Bool}) -> Goal(En.Hr(g, q0, s, r, e, Bn.Pow(c), d, 0n, w0, most, a, j, b0), vs, bs, yv, yb, b, i):
  %Br.bit.of(r, hr) : Goal(En.Hr(g, q0, s, _, e, Bn.Pow(c), d, 0n, w0, most, a, j, b0), vs, bs, yv, yb, b, i)
  h => parts(g, q0, s, U32.is_eq(r, 1), e, c, d, w0, most, a, j, b0, vs, bs, yv, yb, b, i, h)

def with.width(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +b: S.All, +i: N.Far, +hr: {U32.is_lt(r, 2) == True{} : Bool}, h: Ba.Pow2(w)) -> Goal(En.Hr(g, q0, s, r, e, w, d, 0n, w0, most, a, j, b0), vs, bs, yv, yb, b, i):
  match h:
    case (+c, (_, +ew)):
      %ew : Goal(En.Hr(g, q0, s, r, e, _, d, 0n, w0, most, a, j, b0), vs, bs, yv, yb, b, i)
      with.bank(g, q0, s, r, e, c, d, w0, most, a, j, b0, vs, bs, yv, yb, b, i, hr)

def with.parts(+g: N.Prog, +q0: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +b: S.All, +i: N.Far, h: En.Parts(En.Hr(g, q0, s, r, e, w, d, 0n, w0, most, a, j, b0), vs, bs, yv, yb, b, i)) -> Last(vs, bs):
  match h:
    case (+kn, (+rn, (+op, (+ft, +x)))):
      with.width(g, q0, s, r, e, w, d, w0, most, a, j, b0, vs, bs, yv, yb, b, i, En.bank.low(yb, N.Prog.two(g), r, 0n, w, J.banks.open(Some{i}, g, q0, s, r, e, w, 0n, w0, b, yb, op)), En.wide(d, N.Prog.two(g), w, yb, ft))((kn, (rn, (op, (ft, x)))))

# LAW
def last.may(h: L.Here, x: Me.St, +l0: {L.Here.l(h) == 0n : Nat}, o: L.Over(h, x)) -> L.Over(h, x) & Last(C.St.vs(x), C.St.bs(x)):
  match h x l0 o:
    case L.Here{N.Turn{+g, +q0, +s0, +r, +e, +w}, +d, 0n, +w0, +most, +a, +j, +b0} Me.St{+vs, +bs} _ Tuple{+st, Tuple{+kn, Tuple{Me.St{+yv, +yb}, Tuple{+rn, Tuple{+b, Tuple{+i, Tuple{me, +pa}}}}}}}:
      ((st, (kn, (Me.St{yv, yb}, (rn, (b, (i, (me, pa))))))), with.parts(g, q0, s0, r, e, w, d, w0, most, a, j, b0, vs, bs, yv, yb, b, i, (kn, (rn, pa))))
    case L.Here{N.Turn{+g, +q0, +s0, +r, +e, +w}, +d, 1n+l, +w0, +most, +a, +j, +b0} Me.St{+vs, +bs} +l0 _:
      K.zero.succ(L.Over(L.Here{N.Turn{g, q0, s0, r, e, w}, d, 1n+l, w0, most, a, j, b0}, Me.St{vs, bs}) & Last(vs, bs), l, Equal.sym(Nat, 1n+l, 0n, l0))

def last.may.law() -> Nl.Last.may.law():
  +h => +x => +l0 => o => last.may(h, x, l0, o)

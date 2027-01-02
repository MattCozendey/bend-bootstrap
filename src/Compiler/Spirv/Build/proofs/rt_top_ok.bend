# SPIR-V Build: linear O(size) structural bounds on Nt.Fun for local-frame top and runtime closure
# ================================================================================================
#
# Proves linear bounds Funs.top and FunsAstRtOk directly on Nt.Fun (never reducing Cd.Ins.code on
# Rt.Runtime.funs.of(y)), giving fast O(size) proofs of:
#   - rt.top.le(y):     Lk.Bodies.top(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{}), 0n) <= 328n
#   - rt.ok.status(y):  FunsRtOkAt(128n, Rt.Runtime.funs.of(y)) == True{}
#   - rt.ok.full(y):    FunsRtOkAt(129n, Rt.Runtime.funs.of(y)) == True{}

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Shared/proofs/kit.bend as K
import ../../../Native/impl.bend as Nt
import ../../../Flat/proofs/asks.bend as As
import ../../../Runtime/impl.bend as Rt
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/arith.bend as A
import ../../../../Shared/proofs/lin.bend as L
import ../../Link/proofs/terms.bend as Te
import ./terms.bend as Te2

# Small helpers
# -------------

def Le(a: Nat, b: Nat) -> Data:
  K.Yes(Nat.is_le(a, b))

def max.chain(+x: Nat, +a: Nat, +y: Nat, +b: Nat, +r: Nat,
  hx: Le(x, Nat.max(a, y)), hy: Le(y, Nat.max(b, r))) ->
  Le(x, Nat.max(Nat.max(a, b), r)):
  K.le.trans(x, Nat.max(a, y), Nat.max(Nat.max(a, b), r), hx,
    A.max.le(a, y, Nat.max(Nat.max(a, b), r), K.le.trans(a, Nat.max(a, b), Nat.max(Nat.max(a, b), r), A.max.l(a, b), A.max.l(Nat.max(a, b), r)), K.le.trans(y, Nat.max(b, r), Nat.max(Nat.max(a, b), r), hy,
        As.max.two(b, r, Nat.max(a, b), r, A.max.r(a, b), K.le.refl(r)))))

def max.swap_chain(+x: Nat, +a: Nat, +y: Nat, +b: Nat, +r: Nat,
  hx: Le(x, Nat.max(a, y)), hy: Le(y, Nat.max(b, r))) ->
  Le(x, Nat.max(Nat.max(b, a), r)):
  K.le.trans(x, Nat.max(a, y), Nat.max(Nat.max(b, a), r), hx,
    A.max.le(a, y, Nat.max(Nat.max(b, a), r), K.le.trans(a, Nat.max(b, a), Nat.max(Nat.max(b, a), r), A.max.r(b, a), A.max.l(Nat.max(b, a), r)), K.le.trans(y, Nat.max(b, r), Nat.max(Nat.max(b, a), r), hy,
        As.max.two(b, r, Nat.max(b, a), r, A.max.l(b, a), K.le.refl(r)))))

def max.up(+x: Nat, +a: Nat, +b: Nat, +r: Nat,
  hx: Le(x, Nat.max(a, r)), hab: Le(a, b)) -> Le(x, Nat.max(b, r)):
  K.le.trans(x, Nat.max(a, r), Nat.max(b, r), hx, As.max.two(a, r, b, r, hab, K.le.refl(r)))

# Part 1: Linear local-frame top bound
# ------------------------------------

def Out.top(o: Cd.Out) -> Nat:
  match o:
    case Cd.Out{_, top, _}:
      top

def top.need(x: Nt.Exp, t: Nat, o: Cd.Out) -> Nat:
  Out.top(Cd.Exp.need(x, True{}, t, o))


def Body.top(b: Cd.Body) -> Nat:
  match b:
    case Cd.Body{_, top, _, _}:
      top

def out.ins.top(o: Cd.Out, +i: Cd.Instr) -> {Out.top(Cd.Out.ins(o, i)) == Out.top(o) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def out.uses.top(o: Cd.Out, +i: Nat) -> {Out.top(Cd.Out.uses(o, i)) == Nat.max(1n+i, Out.top(o)) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def put.top(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> {Out.top(Cd.Put(o, x, y, d, r)) == Out.top(r) : Nat}:
  out.ins.top(r, Te2.Instr.k(o, x, y, d))

def give.top(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> {Out.top(Cd.Give(o, x, y, d, r)) == Nat.max(1n+d, Out.top(r)) : Nat}:
  %put.top(o, x, y, d, r) : {Out.top(Cd.Give(o, x, y, d, r)) == Nat.max(1n+d, _) : Nat}
  out.uses.top(Cd.Put(o, x, y, d, r), d)

def test.top(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out) -> {Out.top(Cd.Test(o, x, y, k, r)) == Out.top(r) : Nat}:
  out.ins.top(r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)})

def go.top(+k: U32, +r: Cd.Out) -> {Out.top(Cd.Go(k, r)) == Out.top(r) : Nat}:
  out.ins.top(r, Te2.Instr.go(k, r))

def last.top(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out) -> {Out.top(Cd.Last(o, x, y, i, d, r)) == Out.top(r) : Nat}:
  out.ins.top(r, Cd.Instr{o, x, y, U32.from_nat(i), d})

def host.put.top(+s: U32, +x: Cd.Ref, +y: Cd.Ref, +r: Cd.Out) -> {Out.top(Cd.Host.put(s, x, y, r)) == Out.top(r) : Nat}:
  out.ins.top(r, Cd.Instr{Ma.Op.host{}, x, y, 0, Cd.Word32.k{s}})

def reg.put.top(+i: U32, +x: Cd.Ref, +r: Cd.Out) -> {Out.top(Cd.Reg.put(i, x, r)) == Out.top(r) : Nat}:
  out.ins.top(r, Cd.Instr{Ma.Op.set{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{i}})

def steps.top(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out) -> {Out.top(Cd.Steps.put(ss, h, k, r)) == Out.top(r) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      %steps.top(rest, h, k, r) : {Out.top(Cd.Test(o, x, y, k, Cd.Steps.put(rest, h, k, r))) == _ : Nat}
      test.top(o, x, y, k, Cd.Steps.put(rest, h, k, r))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      %steps.top(rest, h, k, r) : {Out.top(Cd.Test(Ma.Op.no{o}, x, y, h, Cd.Steps.put(rest, h, k, r))) == _ : Nat}
      test.top(Ma.Op.no{o}, x, y, h, Cd.Steps.put(rest, h, k, r))

def load.put.top(+x: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out) -> {Out.top(Cd.Load.put(x, i, d, r)) == Nat.max(1n+d, Out.top(r)) : Nat}:
  give.top(Ma.Op.load{}, x, Cd.Num(i), d, r)

def calc.top(c: Cd.Calc, +d: Nat, +r: Cd.Out) -> Le(Out.top(Cd.Calc.put(c, d, r)), Nat.max(1n+d, Out.top(r))):
  match c:
    case Cd.Calc{+o, +x, +y}:
      L.eq.le(Out.top(Cd.Give(o, x, y, d, r)), Nat.max(1n+d, Out.top(r)), give.top(o, x, y, d, r))
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      +o1 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      %Equal.sym(Nat, Out.top(Cd.Give(o, x, y, d, o1)), Nat.max(1n+d, Out.top(o1)), give.top(o, x, y, d, o1)) : Le(_, Nat.max(1n+d, Out.top(r)))
      %Equal.sym(Nat, Out.top(o1), Nat.max(1n+d, Out.top(r)), give.top(p, Cd.Ref.local{d}, z, d, r)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)))
      A.max.le(1n+d, Nat.max(1n+d, Out.top(r)), Nat.max(1n+d, Out.top(r)), A.max.l(1n+d, Out.top(r)), K.le.refl(Nat.max(1n+d, Out.top(r))))

def field.top.non(+s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  Le(Out.top(Te.Test.kind(x, i, d, r, s)), Nat.max(1n+d, Out.top(r))):
  +cell = Cd.Load.put(x, i, d, r)
  +g = Cd.Go(Cd.Out.count(r), cell)
  +ca = Cd.Calc.put(Cd.Special.field(s, i, x), d, g)
  %Equal.sym(Nat, Out.top(Te2.Test.kind(x, cell, ca)), Out.top(ca), test.top(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), ca)) : Le(_, Nat.max(1n+d, Out.top(r)))
  K.le.trans(Out.top(ca), Nat.max(1n+d, Out.top(g)), Nat.max(1n+d, Out.top(r)),
    calc.top(Cd.Special.field(s, i, x), d, g),
    (%Equal.sym(Nat, Out.top(g), Out.top(cell), go.top(Cd.Out.count(r), cell)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)));
     %Equal.sym(Nat, Out.top(cell), Nat.max(1n+d, Out.top(r)), load.put.top(x, i, d, r)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)));
     A.max.le(1n+d, Nat.max(1n+d, Out.top(r)), Nat.max(1n+d, Out.top(r)), A.max.l(1n+d, Out.top(r)), K.le.refl(Nat.max(1n+d, Out.top(r))))))

def field.top(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) -> Le(Out.top(Cd.Field.put(s, i, x, d, r)), Nat.max(1n+d, Out.top(r))):
  match s:
    case Nt.Special.none{}:
      L.eq.le(Out.top(Cd.Load.put(x, i, d, r)), Nat.max(1n+d, Out.top(r)), load.put.top(x, i, d, r))
    case Nt.Special.zero{}:
      field.top.non(s, i, x, d, r)
    case Nt.Special.succ{}:
      field.top.non(s, i, x, d, r)
    case Nt.Special.wnil{}:
      field.top.non(s, i, x, d, r)
    case Nt.Special.wcon{}:
      field.top.non(s, i, x, d, r)
    case Nt.Special.u32{}:
      field.top.non(s, i, x, d, r)

def grow.put.top(+b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Grow.put(b, x, d, t, r)), Nat.max(Nat.max(1n+d, 2n+t), Out.top(r))):
  +t1 = Cd.Const(65536, 0)
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = Cd.Give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +go_no = Cd.Go(Cd.Out.count(r), no)
  +reg_no = Cd.Reg.put(p, l, go_no)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, reg_no)
  +nn = Cd.Out.count(no)
  +t_yes = Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, nn, yes)
  +r_yes = Cd.Reg.put(q, Cd.Ref.reg{2}, t_yes)
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, r_yes)
  +g1 = Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)
  +t2 = Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), g1)
  +t3 = Cd.Test(Ma.Op.lt{}, l, t1, nn, t2)
  +g2 = Cd.Give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, t3)
  +m = Nat.max(1n+d, 2n+t)
  +eno : {Out.top(no) == Nat.max(1n+d, Out.top(r)) : Nat} = give.top(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +ereg_no : {Out.top(reg_no) == Out.top(no) : Nat} =
    %go.top(Cd.Out.count(r), no) : {Out.top(reg_no) == _ : Nat}
    reg.put.top(p, l, go_no)
  +hyes : Le(Out.top(yes), Nat.max(1n+d, Out.top(r))) =
    (%Equal.sym(Nat, Out.top(yes), Nat.max(1n+d, Out.top(reg_no)), give.top(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, reg_no)) : Le(_, Nat.max(1n+d, Out.top(r)));
     %Equal.sym(Nat, Out.top(reg_no), Out.top(no), ereg_no) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)));
     %Equal.sym(Nat, Out.top(no), Nat.max(1n+d, Out.top(r)), eno) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)));
     A.max.le(1n+d, Nat.max(1n+d, Out.top(r)), Nat.max(1n+d, Out.top(r)), A.max.l(1n+d, Out.top(r)), K.le.refl(Nat.max(1n+d, Out.top(r)))))
  +eask : {Out.top(ask) == Out.top(yes) : Nat} =
    %test.top(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, nn, yes) : {Out.top(ask) == _ : Nat}
    %reg.put.top(q, Cd.Ref.reg{2}, t_yes) : {Out.top(ask) == _ : Nat}
    host.put.top(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, r_yes)
  +hask : Le(Out.top(ask), Nat.max(1n+d, Out.top(r))) =
    (%Equal.sym(Nat, Out.top(ask), Out.top(yes), eask) : Le(_, Nat.max(1n+d, Out.top(r))); hyes)
  +hg1 : Le(Out.top(g1), Nat.max(m, Out.top(r))) =
    max.swap_chain(Out.top(g1), 2n+t, Out.top(ask), 1n+d, Out.top(r),
      L.eq.le(Out.top(g1), Nat.max(2n+t, Out.top(ask)), give.top(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)), hask)
  +et3 : {Out.top(t3) == Out.top(g1) : Nat} =
    %test.top(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), g1) : {Out.top(t3) == _ : Nat}
    test.top(Ma.Op.lt{}, l, t1, nn, t2)
  +hg2 : Le(Out.top(g2), Nat.max(m, Out.top(r))) =
    (%Equal.sym(Nat, Out.top(g2), Nat.max(1n+t, Out.top(t3)), give.top(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, t3)) : Le(_, Nat.max(m, Out.top(r)));
     %Equal.sym(Nat, Out.top(t3), Out.top(g1), et3) : Le(Nat.max(1n+t, _), Nat.max(m, Out.top(r)));
     A.max.le(1n+t, Out.top(g1), Nat.max(m, Out.top(r)), K.le.trans(1n+t, m, Nat.max(m, Out.top(r)),
         K.le.trans(1n+t, 2n+t, m, K.succ.refl(t), A.max.r(1n+d, 2n+t)),
         A.max.l(m, Out.top(r))), hg1))
  %Equal.sym(Nat, Out.top(Cd.Test(Ma.Op.lt{}, x, t1, nn, g2)), Out.top(g2), test.top(Ma.Op.lt{}, x, t1, nn, g2)) : Le(_, Nat.max(m, Out.top(r)))
  hg2

# Linear structural top functions on Nt.Exp / Nt.Ins / Nt.Fun
# -----------------------------------------------------------

def Exp.top(e: Nt.Exp, +d: Nat, +t: Nat) -> Nat:
  match e:
    case Nt.Exp.loc{_}:
      1n+d
    case Nt.Exp.imm{_}:
      1n+d
    case Nt.Exp.reg{_}:
      1n+d
    case Nt.Exp.load{+x, _}:
      Nat.max(1n+d, Bool.pick(Nat, Te2.is_some.of4(x), 0n, Exp.top(x, t, t)))
    case Nt.Exp.field{_, +x, _}:
      Nat.max(1n+d, Bool.pick(Nat, Te2.is_some.of4(x), 0n, Exp.top(x, t, t)))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      Nat.max(1n+d, Nat.max(
        Bool.pick(Nat, Te2.is_some.of3(x), 0n, Exp.top(x, t, t)),
        Bool.pick(Nat, Te2.is_some.of2(y, ok), 0n, Exp.top(y, u, u))))
    case Nt.Exp.op{_, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      Nat.max(1n+d, Nat.max(
        Bool.pick(Nat, Te2.is_some.of3(x), 0n, Exp.top(x, t, t)),
        Bool.pick(Nat, Te2.is_some.of2(y, ok), 0n, Exp.top(y, u, u))))
    case Nt.Exp.if{_, +x, +y, a, b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      Nat.max(
        Nat.max(
          Bool.pick(Nat, Te2.is_some.of3(x), 0n, Exp.top(x, t, t)),
          Bool.pick(Nat, Te2.is_some.of2(y, ok), 0n, Exp.top(y, u, u))),
        Nat.max(Exp.top(a, d, t), Exp.top(b, d, t)))

def Exp.need.top(+e: Nt.Exp, ok: Bool, +t: Nat) -> Nat:
  Bool.pick(Nat, Te2.is_some.of2(e, ok), 0n, Exp.top(e, t, t))

def max.top(x: Nt.Exp, t: Nat, y: Nt.Exp, ok: Bool, u: Nat) -> Nat:
  Nat.max(Exp.need.top(x, True{}, t), Exp.need.top(y, ok, u))


def Args.two.top(+x: Nt.Exp, +y: Nt.Exp, +t: Nat) -> Nat:
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  max.top(x, t, y, ok, u)

def Jump.top(es: List<&2, Nt.Exp>, +t: Nat) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{x, Nil{}}:
      Exp.need.top(x, False{}, t)
    case Con{+x, Con{y, Nil{}}}:
      Nat.max(Exp.need.top(x, False{}, t), Exp.need.top(y, False{}, Cd.Exp.next(x, False{}, t)))
    case Con{x, Con{y, Con{z, rest}}}:
      Nat.max(Args.two.top(x, y, t), Jump.top(Con{z, rest}, t))

def Goto.top(es: List<&2, Nt.Exp>, +g: Nt.Exp, +t: Nat) -> Nat:
  match es:
    case Nil{}:
      Exp.need.top(g, False{}, t)
    case Con{y, Nil{}}:
      Nat.max(Exp.need.top(g, False{}, t), Exp.need.top(y, False{}, Cd.Exp.next(g, False{}, t)))
    case Con{x, Con{y, Nil{}}}:
      Nat.max(Exp.need.top(x, True{}, t), Goto.top(Con{y, Nil{}}, g, t))
    case Con{x, Con{y, Con{z, rest}}}:
      Nat.max(Args.two.top(x, y, t), Goto.top(Con{z, rest}, g, t))

def Call.top(es: List<&2, Nt.Exp>, +d: Nat, +t: Nat) -> Nat:
  match es:
    case Nil{}:
      1n+d
    case Con{x, Nil{}}:
      Nat.max(Exp.need.top(x, False{}, t), 1n+d)
    case Con{x, Con{y, Nil{}}}:
      Nat.max(Exp.need.top(x, True{}, t), Call.top(Con{y, Nil{}}, d, t))
    case Con{x, Con{y, Con{z, rest}}}:
      Nat.max(Args.two.top(x, y, t), Call.top(Con{z, rest}, d, t))

def Exps.need.top(es: List<&2, Nt.Exp>, +t: Nat) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{+e, rest}:
      Nat.max(Exp.need.top(e, False{}, t), Exps.need.top(rest, Cd.Exp.next(e, False{}, t)))

def Cell.fields.top(ty: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat) -> Nat:
  match ty es:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Con{y, Nil{}}}:
      Nat.max(Exp.need.top(x, False{}, i), Exp.need.top(y, True{}, Cd.Exp.next(x, False{}, i)))
    case _ Con{+x, Con{y, Nil{}}}:
      Nat.max(Exp.need.top(x, True{}, i), Exp.need.top(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i)))
    case _ es0:
      Exps.need.top(es0, i)

def Ins.top(c: Nt.Ins, +n: Nat) -> Nat:
  match c:
    case Nt.Ins.let{e, d}:
      Nat.max(Exp.top(e, n, n), Ins.top(d, 1n+n))
    case Nt.Ins.if{_, +x, y, a, b}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      Nat.max(max.top(x, n, y, ok, u), Nat.max(Ins.top(a, n), Ins.top(b, n)))
    case Nt.Ins.cell{t, es, d}:
      Nat.max(Nat.max(Cell.fields.top(t, es, n), 1n+n), Ins.top(d, 1n+n))
    case Nt.Ins.call{_, es, d}:
      Nat.max(Call.top(es, n, n), Ins.top(d, 1n+n))
    case Nt.Ins.fix{_, +x, y, a, _, es, d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      Nat.max(max.top(x, n, y, ok, u),
        Nat.max(Exp.top(a, n, n), Nat.max(Call.top(es, n, n), Ins.top(d, 1n+n))))
    case Nt.Ins.store{+a, _, e, d}:
      +u = Cd.Exp.next(a, False{}, n)
      Nat.max(Nat.max(Exp.need.top(a, False{}, n), Exp.need.top(e, True{}, u)), Ins.top(d, n))
    case Nt.Ins.set{_, e, d}:
      Nat.max(Exp.need.top(e, True{}, n), Ins.top(d, n))
    case Nt.Ins.put{+a, x, e, d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      Nat.max(max.top(a, n, x, ok, u),
        Nat.max(1n+n, Nat.max(Exp.need.top(e, True{}, 1n+n), Ins.top(d, n))))
    case Nt.Ins.grow{e, d}:
      Nat.max(Exp.need.top(e, False{}, n), Nat.max(3n+n, Ins.top(d, 1n+n)))
    case Nt.Ins.flat_get{e, d}:
      Nat.max(Exp.need.top(e, True{}, n), Nat.max(1n+n, Ins.top(d, 1n+n)))
    case Nt.Ins.flat_set{+a, e, d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      Nat.max(max.top(a, n, e, ok, u), Ins.top(d, n))
    case Nt.Ins.flat_grow{e, d}:
      Nat.max(Exp.need.top(e, False{}, n), Nat.max(3n+n, Ins.top(d, 1n+n)))
    case Nt.Ins.jump{_, es}:
      Jump.top(es, n)
    case Nt.Ins.goto{e, es}:
      Goto.top(es, e, n)
    case Nt.Ins.ret{e}:
      Exp.need.top(e, True{}, n)
    case Nt.Ins.trap{}:
      0n

def Fun.top(f: Nt.Fun) -> Nat:
  match f:
    case Nt.Fun{_, +n, c}:
      Nat.max(Ins.top(c, n), n)

def Funs.top(fs: List<&2, Nt.Fun>, m: Nat) -> Nat:
  match fs:
    case Nil{}:
      m
    case Con{f, rest}:
      Funs.top(rest, Nat.max(Fun.top(f), m))

def need.pick.top(b: Bool, +o1: Cd.Out, +o2: Cd.Out, +k: Nat, +r: Cd.Out,
  h1: Le(Out.top(o1), Out.top(r)),
  h2: Le(Out.top(o2), Nat.max(k, Out.top(r)))) ->
  Le(Out.top(Bool.pick(Cd.Out, b, o1, o2)), Nat.max(Bool.pick(Nat, b, 0n, k), Out.top(r))):
  match b:
    case True{}:
      K.le.trans(Out.top(o1), Out.top(r), Nat.max(0n, Out.top(r)), h1, A.max.r(0n, Out.top(r)))
    case False{}:
      h2

def exp.put.top(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Exp.put(e, d, t, r)), Nat.max(Exp.top(e, d, t), Out.top(r))):
  match e:
    case Nt.Exp.loc{+i}:
      L.eq.le(Out.top(Cd.Give(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r)), Nat.max(1n+d, Out.top(r)), give.top(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r))
    case Nt.Exp.imm{+w}:
      L.eq.le(Out.top(Cd.Give(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r)), Nat.max(1n+d, Out.top(r)), give.top(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r))
    case Nt.Exp.reg{+i}:
      L.eq.le(Out.top(Cd.Give(Ma.Op.move{}, Te.reg.of2(i), Cd.Ref.any{}, d, r)), Nat.max(1n+d, Out.top(r)), give.top(Ma.Op.move{}, Te.reg.of2(i), Cd.Ref.any{}, d, r))
    case Nt.Exp.load{+x, +i}:
      -t2 = Nat.max(1n+d, Out.top(r))
      +b1 = Te2.is_some.of3(e)
      +b2 = Te2.is_some.of4(x)
      +nx = Bool.pick(Nat, b2, 0n, Exp.top(x, t, t))
      -t1 = Nat.max(Nat.max(1n+d, nx), Out.top(r))
      +o1 = Te.Give.move(e, t, d, r)
      +o2 = Te.put.ref(x, t, i, d, r)
      +o3 = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      +o4 = Cd.Exp.put(x, t, t, o3)
      +h1 : Le(Out.top(o1), t1) =
        max.up(Out.top(o1), 1n+d, Nat.max(1n+d, nx), Out.top(r),
          L.eq.le(Out.top(o1), t2, give.top(Ma.Op.move{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, d, r)),
          A.max.l(1n+d, nx))
      +h2 : Le(Out.top(Bool.pick(Cd.Out, b2, o2, o4)), t1) =
        max.swap_chain(Out.top(Bool.pick(Cd.Out, b2, o2, o4)), nx, Out.top(o3), 1n+d, Out.top(r),
          need.pick.top(b2, o2, o4, Exp.top(x, t, t), o3,
            L.eq.le(Out.top(o2), Out.top(o3), (%Equal.sym(Nat, Out.top(o3), t2, load.put.top(Cd.Ref.local{t}, i, d, r)) : {Out.top(o2) == _ : Nat}; load.put.top(Cd.Exp.ref(x, False{}, t), i, d, r))),
            exp.put.top(x, t, t, o3)),
          L.eq.le(Out.top(o3), t2, load.put.top(Cd.Ref.local{t}, i, d, r)))
      By.bool(b1, b3 => Le(Out.top(Bool.pick(Cd.Out, b3, o1, Bool.pick(Cd.Out, b2, o2, o4))), t1), h1, h2)
    case Nt.Exp.field{+k, +x, +i}:
      +b = Te2.is_some.of4(x)
      +nx = Bool.pick(Nat, b, 0n, Exp.top(x, t, t))
      +o = Te.put.of(k, i, x, t, d, r)
      max.swap_chain(Out.top(Bool.pick(Cd.Out, b, o, Cd.Exp.put(x, t, t, o))), nx, Out.top(o), 1n+d, Out.top(r),
        need.pick.top(b, o, Cd.Exp.put(x, t, t, o), Exp.top(x, t, t), o, K.le.refl(Out.top(o)), exp.put.top(x, t, t, o)),
        field.top(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +bx = Te2.is_some.of3(x)
      +by = Te2.is_some.of2(y, ok)
      +nx = Bool.pick(Nat, bx, 0n, Exp.top(x, t, t))
      +ny = Bool.pick(Nat, by, 0n, Exp.top(y, u, u))
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +p = Bool.pick(Cd.Out, by, o, Cd.Exp.put(y, u, u, o))
      +q = Bool.pick(Cd.Out, bx, p, Cd.Exp.put(x, t, t, p))
      +hp : Le(Out.top(p), Nat.max(ny, Out.top(o))) =
        need.pick.top(by, o, Cd.Exp.put(y, u, u, o), Exp.top(y, u, u), o, K.le.refl(Out.top(o)), exp.put.top(y, u, u, o))
      +hq : Le(Out.top(q), Nat.max(Nat.max(nx, ny), Out.top(o))) =
        max.chain(Out.top(q), nx, Out.top(p), ny, Out.top(o),
          need.pick.top(bx, p, Cd.Exp.put(x, t, t, p), Exp.top(x, t, t), p, K.le.refl(Out.top(p)), exp.put.top(x, t, t, p)), hp)
      max.swap_chain(Out.top(q), Nat.max(nx, ny), Out.top(o), 1n+d, Out.top(r), hq,
        L.eq.le(Out.top(o), Nat.max(1n+d, Out.top(r)), give.top(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)))
    case Nt.Exp.op{+op, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +bx = Te2.is_some.of3(x)
      +by = Te2.is_some.of2(y, ok)
      +nx = Bool.pick(Nat, bx, 0n, Exp.top(x, t, t))
      +ny = Bool.pick(Nat, by, 0n, Exp.top(y, u, u))
      +o = Cd.Calc.put(Te.calc.ref(op, x, t, y, ok, u), d, r)
      +p = Bool.pick(Cd.Out, by, o, Cd.Exp.put(y, u, u, o))
      +q = Bool.pick(Cd.Out, bx, p, Cd.Exp.put(x, t, t, p))
      +hp : Le(Out.top(p), Nat.max(ny, Out.top(o))) =
        need.pick.top(by, o, Cd.Exp.put(y, u, u, o), Exp.top(y, u, u), o, K.le.refl(Out.top(o)), exp.put.top(y, u, u, o))
      +hq : Le(Out.top(q), Nat.max(Nat.max(nx, ny), Out.top(o))) =
        max.chain(Out.top(q), nx, Out.top(p), ny, Out.top(o),
          need.pick.top(bx, p, Cd.Exp.put(x, t, t, p), Exp.top(x, t, t), p, K.le.refl(Out.top(p)), exp.put.top(x, t, t, p)), hp)
      max.swap_chain(Out.top(q), Nat.max(nx, ny), Out.top(o), 1n+d, Out.top(r), hq,
        calc.top(Te.calc.ref(op, x, t, y, ok, u), d, r))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      -t3 = Nat.max(Nat.max(Exp.top(a, d, t), Exp.top(b, d, t)), Out.top(r))
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +bx = Te2.is_some.of3(x)
      +by = Te2.is_some.of2(y, ok)
      +nx = Bool.pick(Nat, bx, 0n, Exp.top(x, t, t))
      +ny = Bool.pick(Nat, by, 0n, Exp.top(y, u, u))
      +m = Cd.Exp.put(b, d, t, r)
      +gm = Cd.Go(Cd.Out.count(r), m)
      +h = Cd.Exp.put(a, d, t, gm)
      +q = Te2.put.steps(op, x, t, y, ok, u, h, m)
      +p = Bool.pick(Cd.Out, by, q, Cd.Exp.put(y, u, u, q))
      +res = Bool.pick(Cd.Out, bx, p, Cd.Exp.put(x, t, t, p))
      +hgm : Le(Out.top(gm), Nat.max(Exp.top(b, d, t), Out.top(r))) =
        (%Equal.sym(Nat, Out.top(gm), Out.top(m), go.top(Cd.Out.count(r), m)) : Le(_, Nat.max(Exp.top(b, d, t), Out.top(r)));
         exp.put.top(b, d, t, r))
      +hh : Le(Out.top(h), t3) =
        max.chain(Out.top(h), Exp.top(a, d, t), Out.top(gm), Exp.top(b, d, t), Out.top(r), exp.put.top(a, d, t, gm), hgm)
      +hq : Le(Out.top(q), t3) =
        (%Equal.sym(Nat, Out.top(q), Out.top(h), steps.top(Te2.steps.ref(op, x, t, y, ok, u), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(_, t3); hh)
      +hp : Le(Out.top(p), Nat.max(ny, Out.top(q))) =
        need.pick.top(by, q, Cd.Exp.put(y, u, u, q), Exp.top(y, u, u), q, K.le.refl(Out.top(q)), exp.put.top(y, u, u, q))
      +hres : Le(Out.top(res), Nat.max(Nat.max(nx, ny), Out.top(q))) =
        max.chain(Out.top(res), nx, Out.top(p), ny, Out.top(q),
          need.pick.top(bx, p, Cd.Exp.put(x, t, t, p), Exp.top(x, t, t), p, K.le.refl(Out.top(p)), exp.put.top(x, t, t, p)), hp)
      max.chain(Out.top(res), Nat.max(nx, ny), Out.top(q), Nat.max(Exp.top(a, d, t), Exp.top(b, d, t)), Out.top(r), hres, hq)

def exp.need.top(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Exp.need(e, ok, t, r)), Nat.max(Exp.need.top(e, ok, t), Out.top(r))):
  need.pick.top(Te2.is_some.of2(e, ok), r, Cd.Exp.put(e, t, t, r), Exp.top(e, t, t), r,
    K.le.refl(Out.top(r)), exp.put.top(e, t, t, r))

def args.one.top(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Args.one(one, x, i, t, r)), Nat.max(Exp.need.top(x, True{}, t), Out.top(r))):
  +o = Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)
  %put.top(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r) : Le(top.need(x, t, o), Nat.max(Exp.need.top(x, True{}, t), _))
  exp.need.top(x, True{}, t, o)

def args.two.top(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Args.two(two, x, y, i, t, r)), Nat.max(Args.two.top(x, y, t), Out.top(r))):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +o = Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  +q = Cd.Exp.need(y, ok, u, o)
  +hq : Le(Out.top(q), Nat.max(Exp.need.top(y, ok, u), Out.top(r))) =
    (%put.top(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r) : Le(Out.top(q), Nat.max(Exp.need.top(y, ok, u), _));
     exp.need.top(y, ok, u, o))
  max.chain(top.need(x, t, q), Exp.need.top(x, True{}, t), Out.top(q), Exp.need.top(y, ok, u), Out.top(r),
    exp.need.top(x, True{}, t, q), hq)

def jump.put.top(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Jump.put(es, f, i, t, r)), Nat.max(Jump.top(es, t), Out.top(r))):
  match es:
    case Nil{}:
      A.max.is.r(0n, Out.top(r), Out.top(Cd.Last(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r)), last.top(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r))
    case Con{+x, Nil{}}:
      +l = Te2.Last.jump_one(x, t, i, f, r)
      %last.top(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r) : Le(Out.top(Cd.Exp.need(x, False{}, t, l)), Nat.max(Exp.need.top(x, False{}, t), _))
      exp.need.top(x, False{}, t, l)
    case Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, t)
      +l = Te2.Last.jump_two(x, t, y, u, i, f, r)
      +q = Cd.Exp.need(y, False{}, u, l)
      +hq : Le(Out.top(q), Nat.max(Exp.need.top(y, False{}, u), Out.top(r))) =
        (%last.top(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r) : Le(Out.top(q), Nat.max(Exp.need.top(y, False{}, u), _));
         exp.need.top(y, False{}, u, l))
      max.chain(Out.top(Cd.Exp.need(x, False{}, t, q)), Exp.need.top(x, False{}, t), Out.top(q), Exp.need.top(y, False{}, u), Out.top(r),
        exp.need.top(x, False{}, t, q), hq)
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +j = Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r)
      max.chain(Out.top(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, j)), Args.two.top(x, y, t), Out.top(j), Jump.top(Con{z, rest}, t), Out.top(r),
        args.two.top(Ma.Op.arg_two{}, x, y, i, t, j), jump.put.top(Con{z, rest}, f, 2n+i, t, r))

def goto.put.top(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Goto.put(es, g, n, i, t, r)), Nat.max(Goto.top(es, g, t), Out.top(r))):
  match es:
    case Nil{}:
      +l = Te2.Last.goto(g, t, n, r)
      %last.top(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r) : Le(Out.top(Cd.Exp.need(g, False{}, t, l)), Nat.max(Exp.need.top(g, False{}, t), _))
      exp.need.top(g, False{}, t, l)
    case Con{+y, Nil{}}:
      +u = Cd.Exp.next(g, False{}, t)
      +l = Te2.Last.goto_one(g, t, y, u, i, n, r)
      +q = Cd.Exp.need(y, False{}, u, l)
      +hq : Le(Out.top(q), Nat.max(Exp.need.top(y, False{}, u), Out.top(r))) =
        (%last.top(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r) : Le(Out.top(q), Nat.max(Exp.need.top(y, False{}, u), _));
         exp.need.top(y, False{}, u, l))
      max.chain(Out.top(Cd.Exp.need(g, False{}, t, q)), Exp.need.top(g, False{}, t), Out.top(q), Exp.need.top(y, False{}, u), Out.top(r),
        exp.need.top(g, False{}, t, q), hq)
    case Con{+x, Con{+y, Nil{}}}:
      +go1 = Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r)
      max.chain(Out.top(Cd.Args.one(Ma.Op.arg{}, x, i, t, go1)), Exp.need.top(x, True{}, t), Out.top(go1), Goto.top(Con{y, Nil{}}, g, t), Out.top(r),
        args.one.top(Ma.Op.arg{}, x, i, t, go1), goto.put.top(Con{y, Nil{}}, g, n, 1n+i, t, r))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +go1 = Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r)
      max.chain(Out.top(Cd.Args.two(Ma.Op.arg_two{}, x, y, i, t, go1)), Args.two.top(x, y, t), Out.top(go1), Goto.top(Con{z, rest}, g, t), Out.top(r),
        args.two.top(Ma.Op.arg_two{}, x, y, i, t, go1), goto.put.top(Con{z, rest}, g, n, 2n+i, t, r))

def call.put.top(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Call.put(es, f, d, i, t, r)), Nat.max(Call.top(es, d, t), Out.top(r))):
  match es:
    case Nil{}:
      +l = Te2.Last.call(f, d, r)
      %Equal.sym(Nat, Out.top(Cd.Out.uses(l, d)), Nat.max(1n+d, Out.top(l)), out.uses.top(l, d)) : Le(_, Nat.max(1n+d, Out.top(r)))
      %Equal.sym(Nat, Out.top(l), Out.top(r), last.top(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)))
      K.le.refl(Nat.max(1n+d, Out.top(r)))
    case Con{+x, Nil{}}:
      +l = Te2.Last.call_one(x, t, f, i, d, r)
      +u = Cd.Out.uses(l, d)
      +hu : Le(Out.top(u), Nat.max(1n+d, Out.top(r))) =
        (%Equal.sym(Nat, Out.top(u), Nat.max(1n+d, Out.top(l)), out.uses.top(l, d)) : Le(_, Nat.max(1n+d, Out.top(r)));
         %Equal.sym(Nat, Out.top(l), Out.top(r), last.top(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)));
         K.le.refl(Nat.max(1n+d, Out.top(r))))
      max.chain(Out.top(Cd.Exp.need(x, False{}, t, u)), Exp.need.top(x, False{}, t), Out.top(u), 1n+d, Out.top(r),
        exp.need.top(x, False{}, t, u), hu)
    case Con{+x, Con{+y, Nil{}}}:
      +c = Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r)
      max.chain(Out.top(Cd.Args.one(Ma.Op.call_arg{}, x, i, t, c)), Exp.need.top(x, True{}, t), Out.top(c), Call.top(Con{y, Nil{}}, d, t), Out.top(r),
        args.one.top(Ma.Op.call_arg{}, x, i, t, c), call.put.top(Con{y, Nil{}}, f, d, 1n+i, t, r))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +c = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      max.chain(Out.top(Cd.Args.two(Ma.Op.call_arg_two{}, x, y, i, t, c)), Args.two.top(x, y, t), Out.top(c), Call.top(Con{z, rest}, d, t), Out.top(r),
        args.two.top(Ma.Op.call_arg_two{}, x, y, i, t, c), call.put.top(Con{z, rest}, f, d, 2n+i, t, r))

def exps.need.top(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Exps.need(es, t, r)), Nat.max(Exps.need.top(es, t), Out.top(r))):
  match es:
    case Nil{}:
      A.max.r(0n, Out.top(r))
    case Con{+e, +rest}:
      +u = Cd.Exp.next(e, False{}, t)
      +q = Cd.Exps.need(rest, u, r)
      max.chain(Out.top(Cd.Exp.need(e, False{}, t, q)), Exp.need.top(e, False{}, t), Out.top(q), Exps.need.top(rest, u), Out.top(r),
        exp.need.top(e, False{}, t, q), exps.need.top(rest, u, r))

def fields.put.top(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out) ->
  {Out.top(Cd.Fields.put(es, i, t, r)) == Out.top(r) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+x, Nil{}}:
      put.top(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r)
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      %fields.put.top(rest, 2n+i, v, r) : {Out.top(Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, Cd.Fields.put(rest, 2n+i, v, r))) == _ : Nat}
      put.top(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, Cd.Fields.put(rest, 2n+i, v, r))

def cell.fields.nil.eq(ty: Nt.Cell, +i: Nat, +r: Cd.Out) -> {Cd.Cell.fields(ty, Nil{}, i, r) == r : Cd.Out}:
  match ty:
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      {==}
    case Nt.Cell.ctor{_, _}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

def cell.fields.one.eq(ty: Nt.Cell, +x: Nt.Exp, +i: Nat, +r: Cd.Out) ->
  {Cd.Cell.fields(ty, Con{x, Nil{}}, i, r) == Cd.Exps.need(Con{x, Nil{}}, i, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r)) : Cd.Out}:
  match ty:
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      {==}
    case Nt.Cell.ctor{_, _}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

def cell.fields.many.eq(ty: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +z: Nt.Exp, +rest: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) ->
  {Cd.Cell.fields(ty, Con{x, Con{y, Con{z, rest}}}, i, r) == Cd.Exps.need(Con{x, Con{y, Con{z, rest}}}, i, Cd.Fields.put(Con{x, Con{y, Con{z, rest}}}, 0n, i, r)) : Cd.Out}:
  match ty:
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      {==}
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      {==}
    case Nt.Cell.ctor{_, _}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

def cell.fields.two.other.top(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out) ->
  Le(Out.top(Te.need.need(x, i, y, r)),
     Nat.max(Nat.max(Exp.need.top(x, True{}, i), Exp.need.top(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i))), Out.top(r))):
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  +o = Te2.Put.cell_two(x, i, y, ok, u, r)
  +q = Cd.Exp.need(y, ok, u, o)
  +hq : Le(Out.top(q), Nat.max(Exp.need.top(y, ok, u), Out.top(r))) =
    (%put.top(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r) : Le(Out.top(q), Nat.max(Exp.need.top(y, ok, u), _));
     exp.need.top(y, ok, u, o))
  max.chain(top.need(x, i, q), Exp.need.top(x, True{}, i), Out.top(q), Exp.need.top(y, ok, u), Out.top(r),
    exp.need.top(x, True{}, i, q), hq)

def cell.fields.top(+ty: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Cell.fields(ty, es, i, r)), Nat.max(Cell.fields.top(ty, es, i), Out.top(r))):
  match es:
    case Nil{}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es, i, r), r, cell.fields.nil.eq(ty, i, r)) : Le(Out.top(_), Nat.max(Cell.fields.top(ty, es, i), Out.top(r)))
      %Equal.sym(Nat, Cell.fields.top(ty, es, i), 0n, {\{Nt.Cell.pair: \{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}}; \{Nt.Cell.ctor: _ => _ => {==}; \{Nt.Cell.con: {==}; \{Nt.Cell.fun: {==}; \{Nt.Cell.exp: {==}; \{Nt.Cell.frame: {==}; \{}}}}}}} : @ty2: Nt.Cell -> {Cell.fields.top(ty2, Nil{}, i) == 0n : Nat}}(ty)) : Le(Out.top(r), Nat.max(_, Out.top(r)))
      A.max.r(0n, Out.top(r))
    case Con{+x, Nil{}}:
      +es0 : List<&2, Nt.Exp> = es
      +fp = Cd.Fields.put(es0, 0n, i, r)
      -t1 = Cd.Exps.need(es0, i, fp)
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, i, r), t1, cell.fields.one.eq(ty, x, i, r)) : Le(Out.top(_), Nat.max(Cell.fields.top(ty, es0, i), Out.top(r)))
      %Equal.sym(Nat, Cell.fields.top(ty, es0, i), Exps.need.top(es0, i), {\{Nt.Cell.pair: \{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}}; \{Nt.Cell.ctor: _ => _ => {==}; \{Nt.Cell.con: {==}; \{Nt.Cell.fun: {==}; \{Nt.Cell.exp: {==}; \{Nt.Cell.frame: {==}; \{}}}}}}} : @ty3: Nt.Cell -> {Cell.fields.top(ty3, Con{x, Nil{}}, i) == Exps.need.top(Con{x, Nil{}}, i) : Nat}}(ty)) : Le(Out.top(t1), Nat.max(_, Out.top(r)))
      %fields.put.top(es0, 0n, i, r) : Le(Out.top(t1), Nat.max(Exps.need.top(es0, i), _))
      exps.need.top(es0, i, fp)
    case Con{+x, Con{+y, Nil{}}}:
      +t2 = cell.fields.two.other.top(x, y, i, r)
      {\{Nt.Cell.pair: \{Bk.Quan.Q0: (+u = Cd.Exp.next(x, False{}, i); +o1 = Te2.Put.store(x, i, r); +o2 = Te2.Put.cell(y, u, o1); +eo2 : {Out.top(o2) == Out.top(r) : Nat} = Equal.trans(Nat, Out.top(o2), Out.top(o1), Out.top(r), put.top(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1), put.top(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)); +q = Cd.Exp.need(y, True{}, u, o2); +hq : Le(Out.top(q), Nat.max(Exp.need.top(y, True{}, u), Out.top(r))) = (%eo2 : Le(Out.top(q), Nat.max(Exp.need.top(y, True{}, u), _)); exp.need.top(y, True{}, u, o2)); max.chain(Out.top(Cd.Exp.need(x, False{}, i, q)), Exp.need.top(x, False{}, i), Out.top(q), Exp.need.top(y, True{}, u), Out.top(r), exp.need.top(x, False{}, i, q), hq)); \{Bk.Quan.Q1: t2; \{Bk.Quan.Q2: t2; \{}}}}; \{Nt.Cell.ctor: _ => _ => t2; \{Nt.Cell.con: t2; \{Nt.Cell.fun: t2; \{Nt.Cell.exp: t2; \{Nt.Cell.frame: t2; \{}}}}}}} : @ty5: Nt.Cell -> Le(Out.top(Cd.Cell.fields(ty5, Con{x, Con{y, Nil{}}}, i, r)), Nat.max(Cell.fields.top(ty5, Con{x, Con{y, Nil{}}}, i), Out.top(r)))}(ty)
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +es0 : List<&2, Nt.Exp> = es
      +fp = Cd.Fields.put(es0, 0n, i, r)
      -t3 = Cd.Exps.need(es0, i, fp)
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, i, r), t3, cell.fields.many.eq(ty, x, y, z, rest, i, r)) : Le(Out.top(_), Nat.max(Cell.fields.top(ty, es0, i), Out.top(r)))
      %Equal.sym(Nat, Cell.fields.top(ty, es0, i), Exps.need.top(es0, i), {\{Nt.Cell.pair: \{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}}; \{Nt.Cell.ctor: _ => _ => {==}; \{Nt.Cell.con: {==}; \{Nt.Cell.fun: {==}; \{Nt.Cell.exp: {==}; \{Nt.Cell.frame: {==}; \{}}}}}}} : @ty4: Nt.Cell -> {Cell.fields.top(ty4, Con{x, Con{y, Con{z, rest}}}, i) == Exps.need.top(Con{x, Con{y, Con{z, rest}}}, i) : Nat}}(ty)) : Le(Out.top(t3), Nat.max(_, Out.top(r)))
      %fields.put.top(es0, 0n, i, r) : Le(Out.top(t3), Nat.max(Exps.need.top(es0, i), _))
      exps.need.top(es0, i, fp)

def ins.code.top(c: Nt.Ins, +n: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Ins.code(c, n, r)), Nat.max(Ins.top(c, n), Out.top(r))):
  match c:
    case Nt.Ins.let{+e, +d}:
      +q = Cd.Ins.code(d, 1n+n, r)
      max.chain(Out.top(Cd.Exp.put(e, n, n, q)), Exp.top(e, n, n), Out.top(q), Ins.top(d, 1n+n), Out.top(r),
        exp.put.top(e, n, n, q), ins.code.top(d, 1n+n, r))
    case Nt.Ins.if{+op, +x, +y, +a, +b}:
      -t1 = Nat.max(Nat.max(Ins.top(a, n), Ins.top(b, n)), Out.top(r))
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +m = Cd.Ins.code(b, n, r)
      +h = Cd.Ins.code(a, n, m)
      +st = Te2.put.steps(op, x, n, y, ok, u, h, m)
      +ny = Cd.Exp.need(y, ok, u, st)
      +hh : Le(Out.top(h), t1) =
        max.chain(Out.top(h), Ins.top(a, n), Out.top(m), Ins.top(b, n), Out.top(r), ins.code.top(a, n, m), ins.code.top(b, n, r))
      +hst : Le(Out.top(st), t1) =
        (%Equal.sym(Nat, Out.top(st), Out.top(h), steps.top(Te2.steps.ref(op, x, n, y, ok, u), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(_, t1); hh)
      +hxy : Le(top.need(x, n, ny), Nat.max(max.top(x, n, y, ok, u), Out.top(st))) =
        max.chain(top.need(x, n, ny), Exp.need.top(x, True{}, n), Out.top(ny), Exp.need.top(y, ok, u), Out.top(st),
          exp.need.top(x, True{}, n, ny), exp.need.top(y, ok, u, st))
      max.chain(top.need(x, n, ny), max.top(x, n, y, ok, u), Out.top(st), Nat.max(Ins.top(a, n), Ins.top(b, n)), Out.top(r), hxy, hst)
    case Nt.Ins.cell{+t, +es, +d}:
      +q = Cd.Ins.code(d, 1n+n, r)
      max.chain(Out.top(Cd.Cell.put(t, es, n, q)), Nat.max(Cell.fields.top(t, es, n), 1n+n), Out.top(q), Ins.top(d, 1n+n), Out.top(r),
        (+g2 = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Te2.k.Low8(es), Te.high.of2(t)}, n, q); max.chain(Out.top(Cd.Cell.fields(t, es, n, g2)), Cell.fields.top(t, es, n), Out.top(g2), 1n+n, Out.top(q), cell.fields.top(t, es, n, g2), L.eq.le(Out.top(g2), Nat.max(1n+n, Out.top(q)), give.top(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Te2.k.Low8(es), Te.high.of2(t)}, n, q)))), ins.code.top(d, 1n+n, r))
    case Nt.Ins.call{+u, +es, +d}:
      +q = Cd.Ins.code(d, 1n+n, r)
      max.chain(Out.top(Cd.Call.put(es, Te.const.fn(u), n, 0n, n, q)), Call.top(es, n, n), Out.top(q), Ins.top(d, 1n+n), Out.top(r),
        call.put.top(es, Te.const.fn(u), n, 0n, n, q), ins.code.top(d, 1n+n, r))
    case Nt.Ins.fix{+op, +x, +y, +a, +f, +es, +d}:
      -t3 = Nat.max(Nat.max(Call.top(es, n, n), Ins.top(d, 1n+n)), Out.top(r))
      -t2 = Nat.max(Nat.max(Exp.top(a, n, n), Nat.max(Call.top(es, n, n), Ins.top(d, 1n+n))), Out.top(r))
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q = Cd.Ins.code(d, 1n+n, r)
      +p = Te.Put.return(q)
      +t0 = Te.Test.eq(n, q, p)
      +m = Cd.Call.put(es, Te.const.fn(f), n, 0n, n, t0)
      +gm = Cd.Go(Cd.Out.count(q), m)
      +h = Cd.Exp.put(a, n, n, gm)
      +st = Te2.put.steps(op, x, n, y, ok, u, h, m)
      +ny = Cd.Exp.need(y, ok, u, st)
      +et0 : {Out.top(t0) == Out.top(q) : Nat} =
        %put.top(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q) : {Out.top(t0) == _ : Nat}
        test.top(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), p)
      +hm : Le(Out.top(m), t3) =
        max.chain(Out.top(m), Call.top(es, n, n), Out.top(t0), Ins.top(d, 1n+n), Out.top(r),
          call.put.top(es, Te.const.fn(f), n, 0n, n, t0),
          (%Equal.sym(Nat, Out.top(t0), Out.top(q), et0) : Le(_, Nat.max(Ins.top(d, 1n+n), Out.top(r))); ins.code.top(d, 1n+n, r)))
      +hgm : Le(Out.top(gm), t3) =
        (%Equal.sym(Nat, Out.top(gm), Out.top(m), go.top(Cd.Out.count(q), m)) : Le(_, t3); hm)
      +hh : Le(Out.top(h), t2) =
        max.chain(Out.top(h), Exp.top(a, n, n), Out.top(gm), Nat.max(Call.top(es, n, n), Ins.top(d, 1n+n)), Out.top(r), exp.put.top(a, n, n, gm), hgm)
      +hst : Le(Out.top(st), t2) =
        (%Equal.sym(Nat, Out.top(st), Out.top(h), steps.top(Te2.steps.ref(op, x, n, y, ok, u), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(_, t2); hh)
      +hxy : Le(top.need(x, n, ny), Nat.max(max.top(x, n, y, ok, u), Out.top(st))) =
        max.chain(top.need(x, n, ny), Exp.need.top(x, True{}, n), Out.top(ny), Exp.need.top(y, ok, u), Out.top(st),
          exp.need.top(x, True{}, n, ny), exp.need.top(y, ok, u, st))
      max.chain(top.need(x, n, ny), max.top(x, n, y, ok, u), Out.top(st),
        Nat.max(Exp.top(a, n, n), Nat.max(Call.top(es, n, n), Ins.top(d, 1n+n))), Out.top(r), hxy, hst)
    case Nt.Ins.store{+a, +i, +e, +d}:
      +u = Cd.Exp.next(a, False{}, n)
      +q = Cd.Ins.code(d, n, r)
      +p = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, q)
      +ne = Cd.Exp.need(e, True{}, u, p)
      +t4 = Te2.need.of2(a, n, ne)
      +hp : Le(Out.top(p), Nat.max(Ins.top(d, n), Out.top(r))) =
        (%Equal.sym(Nat, Out.top(p), Out.top(q), put.top(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, q)) : Le(_, Nat.max(Ins.top(d, n), Out.top(r)));
         ins.code.top(d, n, r))
      +hae : Le(Out.top(t4), Nat.max(Nat.max(Exp.need.top(a, False{}, n), Exp.need.top(e, True{}, u)), Out.top(p))) =
        max.chain(Out.top(t4), Exp.need.top(a, False{}, n), Out.top(ne), Exp.need.top(e, True{}, u), Out.top(p),
          exp.need.top(a, False{}, n, ne), exp.need.top(e, True{}, u, p))
      max.chain(Out.top(t4), Nat.max(Exp.need.top(a, False{}, n), Exp.need.top(e, True{}, u)), Out.top(p), Ins.top(d, n), Out.top(r), hae, hp)
    case Nt.Ins.set{+i, +e, +d}:
      +q = Cd.Ins.code(d, n, r)
      +p = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), q)
      +hp : Le(Out.top(p), Nat.max(Ins.top(d, n), Out.top(r))) =
        (%Equal.sym(Nat, Out.top(p), Out.top(q), reg.put.top(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), q)) : Le(_, Nat.max(Ins.top(d, n), Out.top(r)));
         ins.code.top(d, n, r))
      max.chain(top.need(e, n, p), Exp.need.top(e, True{}, n), Out.top(p), Ins.top(d, n), Out.top(r),
        exp.need.top(e, True{}, n, p), hp)
    case Nt.Ins.put{+a, +x, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +q = Cd.Ins.code(d, n, r)
      +p = Te.Put.put(n, e, q)
      +ne = Cd.Exp.need(e, True{}, 1n+n, p)
      +g = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, ne)
      +nx = Cd.Exp.need(x, ok, u, g)
      +hp : Le(Out.top(p), Nat.max(Ins.top(d, n), Out.top(r))) =
        (%Equal.sym(Nat, Out.top(p), Out.top(q), put.top(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, q)) : Le(_, Nat.max(Ins.top(d, n), Out.top(r)));
         ins.code.top(d, n, r))
      +hne : Le(Out.top(ne), Nat.max(Nat.max(Exp.need.top(e, True{}, 1n+n), Ins.top(d, n)), Out.top(r))) =
        max.chain(Out.top(ne), Exp.need.top(e, True{}, 1n+n), Out.top(p), Ins.top(d, n), Out.top(r), exp.need.top(e, True{}, 1n+n, p), hp)
      +hg : Le(Out.top(g), Nat.max(Nat.max(1n+n, Nat.max(Exp.need.top(e, True{}, 1n+n), Ins.top(d, n))), Out.top(r))) =
        max.chain(Out.top(g), 1n+n, Out.top(ne), Nat.max(Exp.need.top(e, True{}, 1n+n), Ins.top(d, n)), Out.top(r),
          L.eq.le(Out.top(g), Nat.max(1n+n, Out.top(ne)), give.top(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, ne)), hne)
      +hax : Le(top.need(a, n, nx), Nat.max(max.top(a, n, x, ok, u), Out.top(g))) =
        max.chain(top.need(a, n, nx), Exp.need.top(a, True{}, n), Out.top(nx), Exp.need.top(x, ok, u), Out.top(g),
          exp.need.top(a, True{}, n, nx), exp.need.top(x, ok, u, g))
      max.chain(top.need(a, n, nx), max.top(a, n, x, ok, u), Out.top(g),
        Nat.max(1n+n, Nat.max(Exp.need.top(e, True{}, 1n+n), Ins.top(d, n))), Out.top(r), hax, hg)
    case Nt.Ins.grow{+e, +d}:
      +q = Cd.Ins.code(d, 1n+n, r)
      +g = Cd.Grow.put(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, q)
      +h13 : Le(Nat.max(1n+n, 3n+n), 3n+n) =
        A.max.le(1n+n, 3n+n, 3n+n, K.le.succ(1n+n, 2n+n, K.succ.refl(n)), K.le.refl(3n+n))
      +hg0 : Le(Out.top(g), Nat.max(3n+n, Out.top(q))) =
        max.up(Out.top(g), Nat.max(1n+n, 3n+n), 3n+n, Out.top(q), grow.put.top(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, q), h13)
      +hg : Le(Out.top(g), Nat.max(Nat.max(3n+n, Ins.top(d, 1n+n)), Out.top(r))) =
        max.chain(Out.top(g), 3n+n, Out.top(q), Ins.top(d, 1n+n), Out.top(r), hg0, ins.code.top(d, 1n+n, r))
      max.chain(Out.top(Cd.Exp.need(e, False{}, n, g)), Exp.need.top(e, False{}, n), Out.top(g), Nat.max(3n+n, Ins.top(d, 1n+n)), Out.top(r),
        exp.need.top(e, False{}, n, g), hg)
    case Nt.Ins.flat_get{+e, +d}:
      +q = Cd.Ins.code(d, 1n+n, r)
      +g = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, q)
      +hg : Le(Out.top(g), Nat.max(Nat.max(1n+n, Ins.top(d, 1n+n)), Out.top(r))) =
        max.chain(Out.top(g), 1n+n, Out.top(q), Ins.top(d, 1n+n), Out.top(r),
          L.eq.le(Out.top(g), Nat.max(1n+n, Out.top(q)), give.top(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, q)),
          ins.code.top(d, 1n+n, r))
      max.chain(top.need(e, n, g), Exp.need.top(e, True{}, n), Out.top(g), Nat.max(1n+n, Ins.top(d, 1n+n)), Out.top(r),
        exp.need.top(e, True{}, n, g), hg)
    case Nt.Ins.flat_set{+a, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +q = Cd.Ins.code(d, n, r)
      +p = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, q)
      +ne = Cd.Exp.need(e, ok, u, p)
      +hp : Le(Out.top(p), Nat.max(Ins.top(d, n), Out.top(r))) =
        (%Equal.sym(Nat, Out.top(p), Out.top(q), put.top(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, q)) : Le(_, Nat.max(Ins.top(d, n), Out.top(r)));
         ins.code.top(d, n, r))
      +hae : Le(top.need(a, n, ne), Nat.max(max.top(a, n, e, ok, u), Out.top(p))) =
        max.chain(top.need(a, n, ne), Exp.need.top(a, True{}, n), Out.top(ne), Exp.need.top(e, ok, u), Out.top(p),
          exp.need.top(a, True{}, n, ne), exp.need.top(e, ok, u, p))
      max.chain(top.need(a, n, ne), max.top(a, n, e, ok, u), Out.top(p), Ins.top(d, n), Out.top(r), hae, hp)
    case Nt.Ins.flat_grow{+e, +d}:
      +q = Cd.Ins.code(d, 1n+n, r)
      +g = Cd.Grow.put(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, q)
      +h13 : Le(Nat.max(1n+n, 3n+n), 3n+n) =
        A.max.le(1n+n, 3n+n, 3n+n, K.le.succ(1n+n, 2n+n, K.succ.refl(n)), K.le.refl(3n+n))
      +hg0 : Le(Out.top(g), Nat.max(3n+n, Out.top(q))) =
        max.up(Out.top(g), Nat.max(1n+n, 3n+n), 3n+n, Out.top(q), grow.put.top(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, q), h13)
      +hg : Le(Out.top(g), Nat.max(Nat.max(3n+n, Ins.top(d, 1n+n)), Out.top(r))) =
        max.chain(Out.top(g), 3n+n, Out.top(q), Ins.top(d, 1n+n), Out.top(r), hg0, ins.code.top(d, 1n+n, r))
      max.chain(Out.top(Cd.Exp.need(e, False{}, n, g)), Exp.need.top(e, False{}, n), Out.top(g), Nat.max(3n+n, Ins.top(d, 1n+n)), Out.top(r),
        exp.need.top(e, False{}, n, g), hg)
    case Nt.Ins.jump{+f, +es}:
      jump.put.top(es, Cd.Word32.fn{f}, 0n, n, r)
    case Nt.Ins.goto{+e, +es}:
      goto.put.top(es, e, Te2.k.of2(es), 0n, n, r)
    case Nt.Ins.ret{+e}:
      +p = Te2.Put.return(e, n, r)
      %put.top(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r) : Le(top.need(e, n, p), Nat.max(Exp.need.top(e, True{}, n), _))
      exp.need.top(e, True{}, n, p)
    case Nt.Ins.trap{}:
      A.max.is.r(0n, Out.top(r), Out.top(Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)), host.put.top(6, Cd.Ref.any{}, Cd.Ref.any{}, r))

def fun.body.top(f: Nt.Fun) -> Le(Body.top(Cd.Fun.body(f)), Fun.top(f)):
  match f:
    case Nt.Fun{+g, +n, +c}:
      +o = Te.code.Out(c, n)
      %Equal.sym(Nat, Body.top(Cd.Out.body(o, g, n)), Out.top(o), {\{Cd.Out: _ => _ => _ => {==}; \{}} : @o2: Cd.Out -> {Body.top(Cd.Out.body(o2, g, n)) == Out.top(o2) : Nat}}(o)) : Le(_, Nat.max(Ins.top(c, n), n))
      ins.code.top(c, n, Cd.Out{0, n, Nil{}})

def funs.top.le(fs: List<&2, Nt.Fun>, +m1: Nat, +m2: Nat, hm: Le(m1, m2)) ->
  Le(Lk.Bodies.top(Ls.Funs.bodies(fs, Nil{}), m1), Funs.top(fs, m2)):
  match fs:
    case Nil{}:
      hm
    case Con{+f, +rest}:
      +t2 = Cd.Fun.body(f)
      -t1 = Ls.Funs.bodies(rest, Nil{})
      %Equal.sym(Nat, Lk.Bodies.top(Con{t2, t1}, m1),
        Lk.Bodies.top(t1, Nat.max(Body.top(t2), m1)),
        {\{Cd.Body: _ => _ => _ => _ => {==}; \{}} : @b2: Cd.Body -> {Lk.Bodies.top(Con{b2, t1}, m1) == Lk.Bodies.top(t1, Nat.max(Body.top(b2), m1)) : Nat}}(t2)) : Le(_, Funs.top(rest, Nat.max(Fun.top(f), m2)))
      funs.top.le(rest, Nat.max(Body.top(t2), m1), Nat.max(Fun.top(f), m2),
        As.max.two(Body.top(t2), m1, Fun.top(f), m2, fun.body.top(f), hm))

def rt.top.le(+y: Rt.Layout) ->
  K.Yes(Nat.is_le(Lk.Bodies.top(Te2.bodies.of(y), 0n), 328n)):
  K.le.trans(Lk.Bodies.top(Te2.bodies.of(y), 0n), Funs.top(Rt.Runtime.funs.of(y), 0n), 328n,
    funs.top.le(Rt.Runtime.funs.of(y), 0n, 0n, {==}), {==})

# Part 2: Linear runtime function closure (FunsRtOkAt)
# ----------------------------------------------------

def RtFnAt(lim: Nat, f: Nt.Fn) -> Bool:
  match f:
    case Nt.Fn.rt{+u}:
      Bool.or(Nat.is_lt(u, lim), Bool.or(Nat.is_eq(u, 4000n), Nat.is_eq(u, 4001n)))
    case _:
      False{}

def W32RtOkAt(lim: Nat, w: Cd.Word32) -> Bool:
  match w:
    case Cd.Word32.fn{f}:
      RtFnAt(lim, f)
    case _:
      True{}

def WsRtOkAt(+lim: Nat, ws: List<&2, Cd.Word32>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{w, rest}:
      W32RtOkAt(lim, w) && WsRtOkAt(lim, rest)

def BodyRtOkAt(lim: Nat, b: Cd.Body) -> Bool:
  match b:
    case Cd.Body{_, _, _, ws}:
      WsRtOkAt(lim, ws)

def FunsRtOkAt(+lim: Nat, fs: List<&2, Nt.Fun>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{f, rest}:
      BodyRtOkAt(lim, Cd.Fun.body(f)) && FunsRtOkAt(lim, rest)

def RefRtOk(+lim: Nat, r: Cd.Ref) -> Bool:
  match r:
    case Cd.Ref.const{lo, hi}:
      W32RtOkAt(lim, lo) && W32RtOkAt(lim, hi)
    case _:
      True{}

def InstrRtOk(+lim: Nat, i: Cd.Instr) -> Bool:
  match i:
    case Cd.Instr{_, x, y, _, d}:
      RefRtOk(lim, x) && (RefRtOk(lim, y) && W32RtOkAt(lim, d))

def InstrsRtOk(+lim: Nat, xs: List<&2, Cd.Instr>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{i, rest}:
      InstrRtOk(lim, i) && InstrsRtOk(lim, rest)

def OutRtOk(lim: Nat, o: Cd.Out) -> Bool:
  match o:
    case Cd.Out{_, _, xs}:
      InstrsRtOk(lim, xs)

def StepRtOk(+lim: Nat, s: Cd.Step) -> Bool:
  match s:
    case Cd.Step.need{_, x, y}:
      RefRtOk(lim, x) && RefRtOk(lim, y)
    case Cd.Step.hit{_, x, y}:
      RefRtOk(lim, x) && RefRtOk(lim, y)

def StepsRtOk(+lim: Nat, ss: List<&2, Cd.Step>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{s, rest}:
      StepRtOk(lim, s) && StepsRtOk(lim, rest)

def CalcRtOk(+lim: Nat, c: Cd.Calc) -> Bool:
  match c:
    case Cd.Calc{_, x, y}:
      RefRtOk(lim, x) && RefRtOk(lim, y)
    case Cd.Calc.two{_, x, y, _, z}:
      RefRtOk(lim, x) && (RefRtOk(lim, y) && RefRtOk(lim, z))

# Bridge: OutRtOk -> BodyRtOkAt
# -----------------------------

def ws.rt_ok.rev_go(+lim: Nat, xs: List<&2, Cd.Word32>, +acc: List<&2, Cd.Word32>,
  +hx: K.Yes(WsRtOkAt(lim, xs)), hacc: K.Yes(WsRtOkAt(lim, acc))) ->
  K.Yes(WsRtOkAt(lim, Te2.go.of2(xs, acc))):
  match xs:
    case Nil{}:
      hacc
    case Con{+w, +rest}:
      ws.rt_ok.rev_go(lim, rest, Con{w, acc},
        K.and.r(W32RtOkAt(lim, w), WsRtOkAt(lim, rest), hx),
        K.and.i(W32RtOkAt(lim, w), WsRtOkAt(lim, acc), K.and.l(W32RtOkAt(lim, w), WsRtOkAt(lim, rest), hx), hacc))

def ref.mode.words.rt_ok(+lim: Nat, r: Cd.Ref, +at: U32, +tl: List<&2, Cd.Word32>,
  +hr: K.Yes(RefRtOk(lim, r)), htl: K.Yes(WsRtOkAt(lim, tl))) ->
  K.Yes(WsRtOkAt(lim, Cd.Mode.words(Cd.Ref.mode(r, at), tl))):
  match r:
    case Cd.Ref.local{_}:
      htl
    case Cd.Ref.const{+lo, +hi}:
      -t1 = W32RtOkAt(lim, hi)
      K.and.i(W32RtOkAt(lim, lo), t1 && WsRtOkAt(lim, tl),
        K.and.l(W32RtOkAt(lim, lo), t1, hr),
        K.and.i(t1, WsRtOkAt(lim, tl), K.and.r(W32RtOkAt(lim, lo), t1, hr), htl))
    case Cd.Ref.cell{_, _}:
      htl
    case Cd.Ref.reg{_}:
      htl
    case Cd.Ref.any{}:
      htl

def instrs.words.rt_ok(+lim: Nat, xs: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>,
  +hxs: K.Yes(InstrsRtOk(lim, xs)), hks: K.Yes(WsRtOkAt(lim, ks))) ->
  K.Yes(WsRtOkAt(lim, Cd.Instrs.words(xs, at, ks))):
  match xs:
    case Nil{}:
      ws.rt_ok.rev_go(lim, ks, xs, hks, {==})
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest}:
      -t1 = W32RtOkAt(lim, d)
      +mx = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(mx))
      +my = Cd.Ref.mode(y, a2)
      +mw = Te2.words.words(mx, my)
      +ks2 = Te2.go.of2(mw, ks)
      +at2 = Te2.sub.of2(a2, my)
      +hi = K.and.l(InstrRtOk(lim, Cd.Instr{o, x, y, e, d}), InstrsRtOk(lim, rest), hxs)
      +hrest = K.and.r(InstrRtOk(lim, Cd.Instr{o, x, y, e, d}), InstrsRtOk(lim, rest), hxs)
      +hx = K.and.l(RefRtOk(lim, x), RefRtOk(lim, y) && t1, hi)
      +hyd = K.and.r(RefRtOk(lim, x), RefRtOk(lim, y) && t1, hi)
      +hy = K.and.l(RefRtOk(lim, y), t1, hyd)
      +hd = K.and.r(RefRtOk(lim, y), t1, hyd)
      +hmw : K.Yes(WsRtOkAt(lim, mw)) =
        ref.mode.words.rt_ok(lim, x, at, Cd.Mode.words(my, Nil{}), hx, ref.mode.words.rt_ok(lim, y, a2, Nil{}, hy, {==}))
      +hks2 : K.Yes(WsRtOkAt(lim, ks2)) = ws.rt_ok.rev_go(lim, mw, ks, hmw, hks)
      {\{Cd.Mode: _ => _ => _ => _ => \{Cd.Mode: _ => _ => _ => _ => K.and.i(t1, WsRtOkAt(lim, Cd.Instrs.words(rest, at2, ks2)), hd, instrs.words.rt_ok(lim, rest, at2, ks2, hrest, hks2)); \{}}; \{}} : @mx2: Cd.Mode -> @my2: Cd.Mode -> K.Yes(WsRtOkAt(lim, Cd.Modes.instr(mx2, my2, Ma.Op.number(o), e, d, Cd.Instrs.words(rest, at2, ks2))))}(mx, my)

# Out combinator closure lemmas
# -----------------------------

def out.ins.rt_ok(+lim: Nat, o: Cd.Out, +i: Cd.Instr,
  hi: K.Yes(InstrRtOk(lim, i)), ho: K.Yes(OutRtOk(lim, o))) ->
  K.Yes(OutRtOk(lim, Cd.Out.ins(o, i))):
  match o:
    case Cd.Out{_, _, +xs}:
      K.and.i(InstrRtOk(lim, i), InstrsRtOk(lim, xs), hi, ho)

def out.uses.rt_ok(+lim: Nat, o: Cd.Out, +i: Nat, ho: K.Yes(OutRtOk(lim, o))) ->
  K.Yes(OutRtOk(lim, Cd.Out.uses(o, i))):
  match o:
    case Cd.Out{_, _, _}:
      ho

def put.rt_ok(+lim: Nat, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  hx: K.Yes(RefRtOk(lim, x)), hy: K.Yes(RefRtOk(lim, y)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Put(o, x, y, d, r))):
  out.ins.rt_ok(lim, r, Te2.Instr.k(o, x, y, d),
    K.and.i(RefRtOk(lim, x), RefRtOk(lim, y) && True{}, hx, K.and.i(RefRtOk(lim, y), True{}, hy, {==})), hr)

def give.rt_ok(+lim: Nat, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  hx: K.Yes(RefRtOk(lim, x)), hy: K.Yes(RefRtOk(lim, y)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Give(o, x, y, d, r))):
  out.uses.rt_ok(lim, Cd.Put(o, x, y, d, r), d, put.rt_ok(lim, o, x, y, d, r, hx, hy, hr))

def test.rt_ok(+lim: Nat, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out,
  hx: K.Yes(RefRtOk(lim, x)), hy: K.Yes(RefRtOk(lim, y)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Test(o, x, y, k, r))):
  out.ins.rt_ok(lim, r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)},
    K.and.i(RefRtOk(lim, x), RefRtOk(lim, y) && True{}, hx, K.and.i(RefRtOk(lim, y), True{}, hy, {==})), hr)

def go.rt_ok(+lim: Nat, +k: U32, +r: Cd.Out, hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Go(k, r))):
  out.ins.rt_ok(lim, r, Te2.Instr.go(k, r), {==}, hr)

def last.rt_ok(+lim: Nat, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out,
  hx: K.Yes(RefRtOk(lim, x)), hy: K.Yes(RefRtOk(lim, y)), hd: K.Yes(W32RtOkAt(lim, d)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Last(o, x, y, i, d, r))):
  out.ins.rt_ok(lim, r, Cd.Instr{o, x, y, U32.from_nat(i), d},
    K.and.i(RefRtOk(lim, x), RefRtOk(lim, y) && W32RtOkAt(lim, d), hx, K.and.i(RefRtOk(lim, y), W32RtOkAt(lim, d), hy, hd)), hr)

def host.put.rt_ok(+lim: Nat, +s: U32, +x: Cd.Ref, +y: Cd.Ref, +r: Cd.Out,
  hx: K.Yes(RefRtOk(lim, x)), hy: K.Yes(RefRtOk(lim, y)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Host.put(s, x, y, r))):
  out.ins.rt_ok(lim, r, Cd.Instr{Ma.Op.host{}, x, y, 0, Cd.Word32.k{s}},
    K.and.i(RefRtOk(lim, x), RefRtOk(lim, y) && True{}, hx, K.and.i(RefRtOk(lim, y), True{}, hy, {==})), hr)

def reg.put.rt_ok(+lim: Nat, +i: U32, +x: Cd.Ref, +r: Cd.Out,
  hx: K.Yes(RefRtOk(lim, x)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Reg.put(i, x, r))):
  out.ins.rt_ok(lim, r, Cd.Instr{Ma.Op.set{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{i}},
    K.and.i(RefRtOk(lim, x), True{}, hx, {==}), hr)

def steps.put.rt_ok(+lim: Nat, ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out,
  +hss: K.Yes(StepsRtOk(lim, ss)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Steps.put(ss, h, k, r))):
  match ss:
    case Nil{}:
      hr
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      +hs = K.and.l(RefRtOk(lim, x) && RefRtOk(lim, y), StepsRtOk(lim, rest), hss)
      +hrest = K.and.r(RefRtOk(lim, x) && RefRtOk(lim, y), StepsRtOk(lim, rest), hss)
      test.rt_ok(lim, o, x, y, k, Cd.Steps.put(rest, h, k, r),
        K.and.l(RefRtOk(lim, x), RefRtOk(lim, y), hs), K.and.r(RefRtOk(lim, x), RefRtOk(lim, y), hs),
        steps.put.rt_ok(lim, rest, h, k, r, hrest, hr))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      +hs = K.and.l(RefRtOk(lim, x) && RefRtOk(lim, y), StepsRtOk(lim, rest), hss)
      +hrest = K.and.r(RefRtOk(lim, x) && RefRtOk(lim, y), StepsRtOk(lim, rest), hss)
      test.rt_ok(lim, Ma.Op.no{o}, x, y, h, Cd.Steps.put(rest, h, k, r),
        K.and.l(RefRtOk(lim, x), RefRtOk(lim, y), hs), K.and.r(RefRtOk(lim, x), RefRtOk(lim, y), hs),
        steps.put.rt_ok(lim, rest, h, k, r, hrest, hr))

def pick.steps.rt_ok(+lim: Nat, b: Bool, +xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>,
  hx: K.Yes(StepsRtOk(lim, xs)), hy: K.Yes(StepsRtOk(lim, ys))) ->
  K.Yes(StepsRtOk(lim, Bool.pick(List<&2, Cd.Step>, b, xs, ys))):
  match b:
    case True{}:
      hx
    case False{}:
      hy

def steps.join.rt_ok(+lim: Nat, xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>,
  +hx: K.Yes(StepsRtOk(lim, xs)), hy: K.Yes(StepsRtOk(lim, ys))) ->
  K.Yes(StepsRtOk(lim, Cd.Steps.join(xs, ys))):
  match xs:
    case Nil{}:
      hy
    case Con{+s, +rest}:
      K.and.i(StepRtOk(lim, s), StepsRtOk(lim, Cd.Steps.join(rest, ys)),
        K.and.l(StepRtOk(lim, s), StepsRtOk(lim, rest), hx),
        steps.join.rt_ok(lim, rest, ys, K.and.r(StepRtOk(lim, s), StepsRtOk(lim, rest), hx), hy))

def one.step.rt_ok(+lim: Nat, +x: Cd.Ref, +y: Cd.Ref,
  hx: K.Yes(RefRtOk(lim, x)), hy: K.Yes(RefRtOk(lim, y))) ->
  K.Yes((RefRtOk(lim, x) && RefRtOk(lim, y)) && True{}):
  K.and.i(RefRtOk(lim, x) && RefRtOk(lim, y), True{}, K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy), {==})

def ref.t.rt_ok(+lim: Nat, +x: Cd.Ref, hx: K.Yes(RefRtOk(lim, x))) ->
  K.Yes((RefRtOk(lim, x) && True{}) && True{}):
  K.and.i(RefRtOk(lim, x) && True{}, True{}, K.and.i(RefRtOk(lim, x), True{}, hx, {==}), {==})

def special.is.rt_ok(+lim: Nat, s: Nt.Special, +x: Cd.Ref, hx: K.Yes(RefRtOk(lim, x))) ->
  K.Yes(StepsRtOk(lim, Cd.Special.is(s, x))):
  match s:
    case Nt.Special.zero{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Special.succ{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Special.wnil{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Special.wcon{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Special.u32{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Special.none{}:
      {==}

def count.is.rt_ok(+lim: Nat, n: Nat, +x: Cd.Ref, +hx: K.Yes(RefRtOk(lim, x))) ->
  K.Yes(StepsRtOk(lim, Cd.Count.is(n, x))):
  match n:
    case 0n:
      ref.t.rt_ok(lim, x, hx)
    case 1n+(+p):
      pick.steps.rt_ok(lim, Nat.is_lt(p, 15n), [Te.need.Const(x, p)], Cd.Never(x),
        ref.t.rt_ok(lim, x, hx), ref.t.rt_ok(lim, x, hx))

def fields.is.non.rt_ok(+lim: Nat, +s0: Nt.Special, +n: Nat, +x: Cd.Ref, +hx: K.Yes(RefRtOk(lim, x))) ->
  K.Yes(StepsRtOk(lim, Con{Bool.pick(Cd.Step, Te2.is_eq.of2(s0, n), Te2.hit.kind(x), Te2.need.no(x)), Cd.Count.is(n, x)})):
  +t1 = K.and.i(RefRtOk(lim, x), True{}, hx, {==})
  K.and.i(StepRtOk(lim, Bool.pick(Cd.Step, Te2.is_eq.of2(s0, n), Te2.hit.kind(x), Te2.need.no(x))),
    StepsRtOk(lim, Cd.Count.is(n, x)),
    By.bool(Te2.is_eq.of2(s0, n), b => K.Yes(StepRtOk(lim, Bool.pick(Cd.Step, b, Te2.hit.kind(x), Te2.need.no(x)))), t1, t1),
    count.is.rt_ok(lim, n, x, hx))

def test.steps.rt_ok(+lim: Nat, o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref,
  +hx: K.Yes(RefRtOk(lim, x)), +hy: K.Yes(RefRtOk(lim, y))) ->
  K.Yes(StepsRtOk(lim, Cd.Test.steps(o, x, y))):
  match o:
    case Nt.Test.eq{}:
      one.step.rt_ok(lim, x, y, hx, hy)
    case Nt.Test.lt{}:
      one.step.rt_ok(lim, x, y, hx, hy)
    case Nt.Test.is_ctor{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.ctor{+k}:
      steps.join.rt_ok(lim, Te.is.of(k, x), [Te.need.kind(x, k)],
        special.is.rt_ok(lim, Nt.Special.of(k), x, hx), ref.t.rt_ok(lim, x, hx))
    case Nt.Test.count{+k, +n}:
      {\{Nt.Special.none: count.is.rt_ok(lim, n, x, hx); \{Nt.Special.zero: fields.is.non.rt_ok(lim, Nt.Special.zero{}, n, x, hx); \{Nt.Special.succ: fields.is.non.rt_ok(lim, Nt.Special.succ{}, n, x, hx); \{Nt.Special.wnil: fields.is.non.rt_ok(lim, Nt.Special.wnil{}, n, x, hx); \{Nt.Special.wcon: fields.is.non.rt_ok(lim, Nt.Special.wcon{}, n, x, hx); \{Nt.Special.u32: fields.is.non.rt_ok(lim, Nt.Special.u32{}, n, x, hx); \{}}}}}}} : @s2: Nt.Special -> K.Yes(StepsRtOk(lim, Cd.Fields.is(s2, n, x)))}(Nt.Special.of(k))
    case Nt.Test.exact{+k, +n}:
      +t1 = ref.t.rt_ok(lim, x, hx)
      +s = Nt.Special.of(k)
      steps.join.rt_ok(lim, Bool.pick(List<&2, Cd.Step>, Te2.is_eq.of2(s, n), Cd.Special.is(s, x), Nil{}), Cd.Cell.is(n, k, x),
        pick.steps.rt_ok(lim, Te2.is_eq.of2(s, n), Cd.Special.is(s, x), Nil{}, special.is.rt_ok(lim, s, x, hx), {==}),
        By.nat(n, n2 => K.Yes(StepsRtOk(lim, Cd.Cell.is(n2, k, x))), t1, +p => pick.steps.rt_ok(lim, Nat.is_lt(p, 15n), [Te.need.high(x, k, p)], Cd.Never(x), t1, t1)))
    case Nt.Test.is_pair{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.pair{_}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.live{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.fun{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.exp{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.is_lab{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.lab{_}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.same{}:
      one.step.rt_ok(lim, x, y, hx, hy)
    case Nt.Test.rfl{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.nil{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.con{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.none{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.small{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.bits{}:
      K.and.i(RefRtOk(lim, x) && True{}, (RefRtOk(lim, y) && True{}) && True{},
        K.and.i(RefRtOk(lim, x), True{}, hx, {==}), ref.t.rt_ok(lim, y, hy))
    case Nt.Test.num{_}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.rel{r}:
      match r:
        case Nt.Rel.eq{}:
          one.step.rt_ok(lim, x, y, hx, hy)
        case Nt.Rel.lt{}:
          one.step.rt_ok(lim, x, y, hx, hy)
        case Nt.Rel.bit{}:
          ref.t.rt_ok(lim, x, hx)
    case Nt.Test.ptr{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.data{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.fwd{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.arr{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.unique{}:
      ref.t.rt_ok(lim, x, hx)

def op.calc.rt_ok(+lim: Nat, o: Nt.Op, +x: Cd.Ref, +y: Cd.Ref,
  +hx: K.Yes(RefRtOk(lim, x)), +hy: K.Yes(RefRtOk(lim, y))) ->
  K.Yes(CalcRtOk(lim, Cd.Op.calc(o, x, y))):
  match o:
    case Nt.Op.q1{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.succ{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.cons{}:
      K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.snoc{}:
      K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.to_u32{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.label{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.build{}:
      K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.odd{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.data{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.prim{p}:
      match p:
        case Nt.Prim.nat_add{}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
        case Nt.Prim.nat_sub{}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
        case Nt.Prim.nat_mul{}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
        case Nt.Prim.nat_double{}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, x), hx, hx)
        case Nt.Prim.nat_pred{}:
          K.and.i(RefRtOk(lim, x), True{}, hx, {==})
        case Nt.Prim.nat_div{}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
        case Nt.Prim.nat_mod{}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
        case Nt.Prim.u32_add{}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
        case Nt.Prim.u32_sub{}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
        case Nt.Prim.u32_mul{}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
        case Nt.Prim.u32_div{}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
        case Nt.Prim.u32_mod{}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
        case Nt.Prim.u32_and{}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
        case Nt.Prim.u32_or{}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
        case Nt.Prim.u32_xor{}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
        case Nt.Prim.u32_not{}:
          K.and.i(RefRtOk(lim, x), True{}, hx, {==})
        case Nt.Prim.u32_inc{}:
          K.and.i(RefRtOk(lim, x), True{}, hx, {==})
        case Nt.Prim.u32_shl{}:
          K.and.i(RefRtOk(lim, x), True{}, hx, {==})
        case Nt.Prim.u32_shr{}:
          K.and.i(RefRtOk(lim, x), True{}, hx, {==})
        case Nt.Prim.u32_shln{}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
        case Nt.Prim.u32_shrn{}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
        case Nt.Prim.u32_to_nat{}:
          K.and.i(RefRtOk(lim, x), True{}, hx, {==})
        case Nt.Prim.u32_count{_}:
          K.and.i(RefRtOk(lim, x), True{}, hx, {==})
        case Nt.Prim.u32_from_nat{}:
          K.and.i(RefRtOk(lim, x), True{}, hx, {==})
        case Nt.Prim.u32_fit{_}:
          K.and.i(RefRtOk(lim, x), True{}, hx, {==})
        case Nt.Prim.word_u32{_}:
          K.and.i(RefRtOk(lim, x), True{}, hx, {==})
        case Nt.Prim.word_nat{_}:
          K.and.i(RefRtOk(lim, x), True{}, hx, {==})
        case Nt.Prim.u32_word{}:
          K.and.i(RefRtOk(lim, x), True{}, hx, {==})
        case Nt.Prim.word_tail{_}:
          K.and.i(RefRtOk(lim, x), True{}, hx, {==})
        case Nt.Prim.f32{_}:
          K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.move{}:
      K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.adr{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.fwd{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.size{}:
      K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.plus{}:
      K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.minus{}:
      K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.at{}:
      K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.span{}:
      K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.add{}:
      K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.sub{}:
      K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.half{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.words{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.slot{}:
      K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.left{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.right{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.from{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.count{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.arr{}:
      K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.num{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.mul{}:
      K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.u32_of_num{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.share{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Op.keep{}:
      K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.own{}:
      K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy)
    case Nt.Op.fresh{}:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})

def calc.put.rt_ok(+lim: Nat, c: Cd.Calc, +d: Nat, +r: Cd.Out,
  +hc: K.Yes(CalcRtOk(lim, c)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Calc.put(c, d, r))):
  match c:
    case Cd.Calc{+o, +x, +y}:
      give.rt_ok(lim, o, x, y, d, r, K.and.l(RefRtOk(lim, x), RefRtOk(lim, y), hc), K.and.r(RefRtOk(lim, x), RefRtOk(lim, y), hc), hr)
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      +hx = K.and.l(RefRtOk(lim, x), RefRtOk(lim, y) && RefRtOk(lim, z), hc)
      +hyz = K.and.r(RefRtOk(lim, x), RefRtOk(lim, y) && RefRtOk(lim, z), hc)
      +hy = K.and.l(RefRtOk(lim, y), RefRtOk(lim, z), hyz)
      +hz = K.and.r(RefRtOk(lim, y), RefRtOk(lim, z), hyz)
      give.rt_ok(lim, o, x, y, d, Cd.Give(p, Cd.Ref.local{d}, z, d, r), hx, hy, give.rt_ok(lim, p, Cd.Ref.local{d}, z, d, r, {==}, hz, hr))

def load.put.rt_ok(+lim: Nat, +x: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out,
  hx: K.Yes(RefRtOk(lim, x)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Load.put(x, i, d, r))):
  give.rt_ok(lim, Ma.Op.load{}, x, Cd.Num(i), d, r, hx, {==}, hr)

def field.put.non.rt_ok(+lim: Nat, +s0: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out,
  +hx: K.Yes(RefRtOk(lim, x)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)),
    Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r)))))):
  +t1 = K.and.i(RefRtOk(lim, x), True{}, hx, {==})
  +cell = Cd.Load.put(x, i, d, r)
  test.rt_ok(lim, Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell),
    Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), cell)), hx, {==},
    calc.put.rt_ok(lim, Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), cell),
      {\{Nt.Special.succ: _ => t1; \{Nt.Special.wcon: \{Zero: t1; \{Succ: _ => t1; \{}}}; \{Nt.Special.zero: _ => t1; \{Nt.Special.wnil: _ => t1; \{Nt.Special.u32: _ => t1; \{Nt.Special.none: _ => t1; \{}}}}}}} : @s2: Nt.Special -> @i2: Nat -> K.Yes(CalcRtOk(lim, Cd.Special.field(s2, i2, x)))}(s0, i), go.rt_ok(lim, Cd.Out.count(r), cell, load.put.rt_ok(lim, x, i, d, r, hx, hr))))

def field.put.rt_ok(+lim: Nat, s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out,
  +hx: K.Yes(RefRtOk(lim, x)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Field.put(s, i, x, d, r))):
  match s:
    case Nt.Special.none{}:
      load.put.rt_ok(lim, x, i, d, r, hx, hr)
    case Nt.Special.zero{}:
      field.put.non.rt_ok(lim, s, i, x, d, r, hx, hr)
    case Nt.Special.succ{}:
      field.put.non.rt_ok(lim, s, i, x, d, r, hx, hr)
    case Nt.Special.wnil{}:
      field.put.non.rt_ok(lim, s, i, x, d, r, hx, hr)
    case Nt.Special.wcon{}:
      field.put.non.rt_ok(lim, s, i, x, d, r, hx, hr)
    case Nt.Special.u32{}:
      field.put.non.rt_ok(lim, s, i, x, d, r, hx, hr)

def grow.put.rt_ok(+lim: Nat, +b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out,
  +hx: K.Yes(RefRtOk(lim, x)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Grow.put(b, x, d, t, r))):
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = Cd.Give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +t4 = Cd.Go(Cd.Out.count(r), no)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, t4))
  +nn = Cd.Out.count(no)
  +t2 = Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, nn, yes)
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, t2))
  +t5 = Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)
  +t1 = Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), t5)
  +t3 = Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), nn,
      t1)
  +hno = give.rt_ok(lim, Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r, {==}, {==}, hr)
  +hyes = give.rt_ok(lim, Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, t4), {==}, {==},
    reg.put.rt_ok(lim, p, l, t4, {==}, go.rt_ok(lim, Cd.Out.count(r), no, hno)))
  +hask = host.put.rt_ok(lim, Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, t2), {==}, {==},
    reg.put.rt_ok(lim, q, Cd.Ref.reg{2}, t2, {==},
      test.rt_ok(lim, Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, nn, yes, {==}, {==}, hyes)))
  test.rt_ok(lim, Ma.Op.lt{}, x, Cd.Const(65536, 0), nn,
    Cd.Give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, t3), hx, {==},
    give.rt_ok(lim, Ma.Op.add{}, Cd.Ref.reg{p}, x, t, t3, {==}, hx,
      test.rt_ok(lim, Ma.Op.lt{}, l, Cd.Const(65536, 0), nn,
        t1, {==}, {==},
        test.rt_ok(lim, Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), t5, {==}, {==},
          give.rt_ok(lim, Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask, {==}, {==}, hask)))))

# Linear structural runtime-closure predicate on Nt.Exp / Nt.Ins / Nt.Fun
# -----------------------------------------------------------------------

def WdRtOk(lim: Nat, w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.fun{f}:
      RtFnAt(lim, f)
    case Nt.Wd.exp{f}:
      RtFnAt(lim, f)
    case Nt.Wd.hdr{_, f}:
      RtFnAt(lim, f)
    case _:
      True{}

def ExpRtOk(+lim: Nat, e: Nt.Exp) -> Bool:
  match e:
    case Nt.Exp.loc{_}:
      True{}
    case Nt.Exp.imm{w}:
      WdRtOk(lim, w)
    case Nt.Exp.reg{_}:
      True{}
    case Nt.Exp.load{x, _}:
      ExpRtOk(lim, x)
    case Nt.Exp.field{_, x, _}:
      ExpRtOk(lim, x)
    case Nt.Exp.byte{x, y}:
      ExpRtOk(lim, x) && ExpRtOk(lim, y)
    case Nt.Exp.op{_, x, y}:
      ExpRtOk(lim, x) && ExpRtOk(lim, y)
    case Nt.Exp.if{_, x, y, a, b}:
      ExpRtOk(lim, x) && (ExpRtOk(lim, y) && (ExpRtOk(lim, a) && ExpRtOk(lim, b)))

def ExpsRtOk(+lim: Nat, es: List<&2, Nt.Exp>) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{e, rest}:
      ExpRtOk(lim, e) && ExpsRtOk(lim, rest)

def InsRtOk(+lim: Nat, c: Nt.Ins) -> Bool:
  match c:
    case Nt.Ins.let{e, d}:
      ExpRtOk(lim, e) && InsRtOk(lim, d)
    case Nt.Ins.if{_, x, y, a, b}:
      ExpRtOk(lim, x) && (ExpRtOk(lim, y) && (InsRtOk(lim, a) && InsRtOk(lim, b)))
    case Nt.Ins.cell{_, es, d}:
      ExpsRtOk(lim, es) && InsRtOk(lim, d)
    case Nt.Ins.call{u, es, d}:
      RtFnAt(lim, Nt.Fn.rt{u}) && (ExpsRtOk(lim, es) && InsRtOk(lim, d))
    case Nt.Ins.fix{_, x, y, a, f, es, d}:
      ExpRtOk(lim, x) && (ExpRtOk(lim, y) && (ExpRtOk(lim, a) && (RtFnAt(lim, Nt.Fn.rt{f}) && (ExpsRtOk(lim, es) && InsRtOk(lim, d)))))
    case Nt.Ins.store{a, _, e, d}:
      ExpRtOk(lim, a) && (ExpRtOk(lim, e) && InsRtOk(lim, d))
    case Nt.Ins.set{_, e, d}:
      ExpRtOk(lim, e) && InsRtOk(lim, d)
    case Nt.Ins.put{a, x, e, d}:
      ExpRtOk(lim, a) && (ExpRtOk(lim, x) && (ExpRtOk(lim, e) && InsRtOk(lim, d)))
    case Nt.Ins.grow{e, d}:
      ExpRtOk(lim, e) && InsRtOk(lim, d)
    case Nt.Ins.flat_get{e, d}:
      ExpRtOk(lim, e) && InsRtOk(lim, d)
    case Nt.Ins.flat_set{a, e, d}:
      ExpRtOk(lim, a) && (ExpRtOk(lim, e) && InsRtOk(lim, d))
    case Nt.Ins.flat_grow{e, d}:
      ExpRtOk(lim, e) && InsRtOk(lim, d)
    case Nt.Ins.jump{f, es}:
      RtFnAt(lim, f) && ExpsRtOk(lim, es)
    case Nt.Ins.goto{e, es}:
      ExpRtOk(lim, e) && ExpsRtOk(lim, es)
    case Nt.Ins.ret{e}:
      ExpRtOk(lim, e)
    case Nt.Ins.trap{}:
      True{}

def FunRtOk(lim: Nat, f: Nt.Fun) -> Bool:
  match f:
    case Nt.Fun{_, _, c}:
      InsRtOk(lim, c)

def FunsAstRtOk(+lim: Nat, fs: List<&2, Nt.Fun>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{f, rest}:
      FunRtOk(lim, f) && FunsAstRtOk(lim, rest)

# Proofs: structural AST closure -> OutRtOk -> BodyRtOkAt -> FunsRtOkAt
# ---------------------------------------------------------------------

def ptr.high.rt_ok(+lim: Nat, t: Nt.Cell, +d: Bool, +u: Bool) -> K.Yes(W32RtOkAt(lim, Cd.Ptr.high(t, d, u))):
  match t:
    case Nt.Cell.ctor{_, _}:
      {==}
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

def wd.ref.rt_ok(+lim: Nat, w: Nt.Wd, h: K.Yes(WdRtOk(lim, w))) -> K.Yes(RefRtOk(lim, Cd.Wd.ref(w))):
  match w:
    case Nt.Wd.ptr{t, d, _, u}:
      ptr.high.rt_ok(lim, t, d, u)
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{+f}:
      K.and.i(RtFnAt(lim, f), True{}, h, {==})
    case Nt.Wd.exp{+f}:
      K.and.i(RtFnAt(lim, f), True{}, h, {==})
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, +f}:
      K.and.i(RtFnAt(lim, f), True{}, h, {==})
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def exp.ref.rt_ok(+lim: Nat, e: Nt.Exp, +ok: Bool, +t: Nat, h: K.Yes(ExpRtOk(lim, e))) ->
  K.Yes(RefRtOk(lim, Cd.Exp.ref(e, ok, t))):
  match e:
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.imm{w}:
      wd.ref.rt_ok(lim, w, h)
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{x, +i}:
      {\{True: \{Nt.Exp.loc: _ => {==}; \{Nt.Exp.imm: _ => {==}; \{Nt.Exp.reg: _ => {==}; \{Nt.Exp.load: _ => _ => {==}; \{Nt.Exp.field: _ => _ => _ => {==}; \{Nt.Exp.byte: _ => _ => {==}; \{Nt.Exp.op: _ => _ => _ => {==}; \{Nt.Exp.if: _ => _ => _ => _ => _ => {==}; \{}}}}}}}}}; \{False: _ => {==}; \{}}} : @ok2: Bool -> @x2: Nt.Exp -> K.Yes(RefRtOk(lim, Maybe.default(&2, Cd.Ref, Cd.Load.ref(ok2, x2, i), Cd.Ref.local{t})))}(ok && Nat.is_lt(i, 1000n), x)
    case Nt.Exp.field{_, _, _}:
      {==}
    case Nt.Exp.byte{_, _}:
      {==}
    case Nt.Exp.op{_, _, _}:
      {==}
    case Nt.Exp.if{_, _, _, _, _}:
      {==}

def pick.out.rt_ok(+lim: Nat, b: Bool, +o1: Cd.Out, +o2: Cd.Out,
  h1: K.Yes(OutRtOk(lim, o1)), h2: K.Yes(OutRtOk(lim, o2))) ->
  K.Yes(OutRtOk(lim, Bool.pick(Cd.Out, b, o1, o2))):
  match b:
    case True{}:
      h1
    case False{}:
      h2

def exp.put.rt_ok(+lim: Nat, e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
  +he: K.Yes(ExpRtOk(lim, e)), +hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Exp.put(e, d, t, r))):
  match e:
    case Nt.Exp.loc{+i}:
      give.rt_ok(lim, Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r, {==}, {==}, hr)
    case Nt.Exp.imm{+w}:
      give.rt_ok(lim, Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r, wd.ref.rt_ok(lim, w, he), {==}, hr)
    case Nt.Exp.reg{+i}:
      give.rt_ok(lim, Ma.Op.move{}, Te.reg.of2(i), Cd.Ref.any{}, d, r, {==}, {==}, hr)
    case Nt.Exp.load{+x, +i}:
      pick.out.rt_ok(lim, Te2.is_some.of3(e),
        Te.Give.move(e, t, d, r),
        Bool.pick(Cd.Out, Te2.is_some.of4(x), Te.put.ref(x, t, i, d, r),
          Te.put.put(x, t, i, d, r)),
        give.rt_ok(lim, Ma.Op.move{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, d, r,
          exp.ref.rt_ok(lim, e, True{}, t, he), {==}, hr),
        pick.out.rt_ok(lim, Te2.is_some.of4(x),
          Te.put.ref(x, t, i, d, r),
          Te.put.put(x, t, i, d, r),
          load.put.rt_ok(lim, Cd.Exp.ref(x, False{}, t), i, d, r, exp.ref.rt_ok(lim, x, False{}, t, he), hr),
          exp.put.rt_ok(lim, x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r), he, load.put.rt_ok(lim, Cd.Ref.local{t}, i, d, r, {==}, hr))))
    case Nt.Exp.field{+k, +x, +i}:
      +o = Te.put.of(k, i, x, t, d, r)
      +ho = field.put.rt_ok(lim, Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r, exp.ref.rt_ok(lim, x, False{}, t, he), hr)
      pick.out.rt_ok(lim, Te2.is_some.of4(x), o, Cd.Exp.put(x, t, t, o), ho, exp.put.rt_ok(lim, x, t, t, o, he, ho))
    case Nt.Exp.byte{+x, +y}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y), he)
      +hy = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y), he)
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +ho = give.rt_ok(lim, Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r, exp.ref.rt_ok(lim, x, True{}, t, hx), exp.ref.rt_ok(lim, y, ok, u, hy), hr)
      +p = Te2.pick.put(y, ok, o, u)
      +hp = pick.out.rt_ok(lim, Te2.is_some.of2(y, ok), o, Cd.Exp.put(y, u, u, o), ho, exp.put.rt_ok(lim, y, u, u, o, hy, ho))
      pick.out.rt_ok(lim, Te2.is_some.of3(x), p, Cd.Exp.put(x, t, t, p), hp, exp.put.rt_ok(lim, x, t, t, p, hx, hp))
    case Nt.Exp.op{+op, +x, +y}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y), he)
      +hy = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y), he)
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Calc.put(Te.calc.ref(op, x, t, y, ok, u), d, r)
      +ho = calc.put.rt_ok(lim, Te.calc.ref(op, x, t, y, ok, u), d, r,
        op.calc.rt_ok(lim, op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), exp.ref.rt_ok(lim, x, True{}, t, hx), exp.ref.rt_ok(lim, y, ok, u, hy)), hr)
      +p = Te2.pick.put(y, ok, o, u)
      +hp = pick.out.rt_ok(lim, Te2.is_some.of2(y, ok), o, Cd.Exp.put(y, u, u, o), ho, exp.put.rt_ok(lim, y, u, u, o, hy, ho))
      pick.out.rt_ok(lim, Te2.is_some.of3(x), p, Cd.Exp.put(x, t, t, p), hp, exp.put.rt_ok(lim, x, t, t, p, hx, hp))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      -t2 = ExpRtOk(lim, b)
      +t1 = ExpRtOk(lim, a)
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && (t1 && t2), he)
      +hr1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && (t1 && t2), he)
      +hy = K.and.l(ExpRtOk(lim, y), t1 && t2, hr1)
      +hab = K.and.r(ExpRtOk(lim, y), t1 && t2, hr1)
      +ha = K.and.l(t1, t2, hab)
      +hb = K.and.r(t1, t2, hab)
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m = Cd.Exp.put(b, d, t, r)
      +h = Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), m))
      +q = Te2.put.steps(op, x, t, y, ok, u, h, m)
      +hq = steps.put.rt_ok(lim, Te2.steps.ref(op, x, t, y, ok, u), Cd.Out.count(h), Cd.Out.count(m), h,
        test.steps.rt_ok(lim, op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), exp.ref.rt_ok(lim, x, True{}, t, hx), exp.ref.rt_ok(lim, y, ok, u, hy)),
        exp.put.rt_ok(lim, a, d, t, Cd.Go(Cd.Out.count(r), m), ha, go.rt_ok(lim, Cd.Out.count(r), m, exp.put.rt_ok(lim, b, d, t, r, hb, hr))))
      +p = Te2.pick.put(y, ok, q, u)
      +hp = pick.out.rt_ok(lim, Te2.is_some.of2(y, ok), q, Cd.Exp.put(y, u, u, q), hq, exp.put.rt_ok(lim, y, u, u, q, hy, hq))
      pick.out.rt_ok(lim, Te2.is_some.of3(x), p, Cd.Exp.put(x, t, t, p), hp, exp.put.rt_ok(lim, x, t, t, p, hx, hp))

def exp.need.rt_ok(+lim: Nat, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  he: K.Yes(ExpRtOk(lim, e)), +hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Exp.need(e, ok, t, r))):
  pick.out.rt_ok(lim, Te2.is_some.of2(e, ok), r, Cd.Exp.put(e, t, t, r), hr, exp.put.rt_ok(lim, e, t, t, r, he, hr))

def args.one.rt_ok(+lim: Nat, +one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out,
  +hx: K.Yes(ExpRtOk(lim, x)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Args.one(one, x, i, t, r))):
  exp.need.rt_ok(lim, x, True{}, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r), hx,
    put.rt_ok(lim, one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r, exp.ref.rt_ok(lim, x, True{}, t, hx), {==}, hr))

def args.two.rt_ok(+lim: Nat, +two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out,
  +hx: K.Yes(ExpRtOk(lim, x)), +hy: K.Yes(ExpRtOk(lim, y)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Args.two(two, x, y, i, t, r))):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +o = Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  exp.need.rt_ok(lim, x, True{}, t, Cd.Exp.need(y, ok, u, o), hx,
    exp.need.rt_ok(lim, y, ok, u, o, hy, put.rt_ok(lim, two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r,
      exp.ref.rt_ok(lim, x, True{}, t, hx), exp.ref.rt_ok(lim, y, ok, u, hy), hr)))

def jump.put.rt_ok(+lim: Nat, es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: K.Yes(ExpsRtOk(lim, es)), +hf: K.Yes(W32RtOkAt(lim, f)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Jump.put(es, f, i, t, r))):
  match es:
    case Nil{}:
      last.rt_ok(lim, Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r, {==}, {==}, hf, hr)
    case Con{+x, Nil{}}:
      +hx = K.and.l(ExpRtOk(lim, x), True{}, hes)
      exp.need.rt_ok(lim, x, False{}, t, Te2.Last.jump_one(x, t, i, f, r), hx,
        last.rt_ok(lim, Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r, exp.ref.rt_ok(lim, x, False{}, t, hx), {==}, hf, hr))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && True{}, hes)
      +hy = K.and.l(ExpRtOk(lim, y), True{}, K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && True{}, hes))
      +u = Cd.Exp.next(x, False{}, t)
      +o = Te2.Last.jump_two(x, t, y, u, i, f, r)
      exp.need.rt_ok(lim, x, False{}, t, Cd.Exp.need(y, False{}, u, o), hx,
        exp.need.rt_ok(lim, y, False{}, u, o, hy, last.rt_ok(lim, Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r,
          exp.ref.rt_ok(lim, x, False{}, t, hx), exp.ref.rt_ok(lim, y, False{}, u, hy), hf, hr)))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      -t1 = ExpsRtOk(lim, rest)
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, z) && t1), hes)
      +hr1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, z) && t1), hes)
      +hy = K.and.l(ExpRtOk(lim, y), ExpRtOk(lim, z) && t1, hr1)
      +hrest = K.and.r(ExpRtOk(lim, y), ExpRtOk(lim, z) && t1, hr1)
      args.two.rt_ok(lim, Ma.Op.arg_two{}, x, y, i, t, Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r), hx, hy,
        jump.put.rt_ok(lim, Con{z, rest}, f, 2n+i, t, r, hrest, hf, hr))

def goto.put.rt_ok(+lim: Nat, es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: K.Yes(ExpsRtOk(lim, es)), +hg: K.Yes(ExpRtOk(lim, g)), +hn: K.Yes(W32RtOkAt(lim, n)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Goto.put(es, g, n, i, t, r))):
  match es:
    case Nil{}:
      exp.need.rt_ok(lim, g, False{}, t, Te2.Last.goto(g, t, n, r), hg,
        last.rt_ok(lim, Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r, exp.ref.rt_ok(lim, g, False{}, t, hg), {==}, hn, hr))
    case Con{+y, Nil{}}:
      +hy = K.and.l(ExpRtOk(lim, y), True{}, hes)
      +u = Cd.Exp.next(g, False{}, t)
      +o = Te2.Last.goto_one(g, t, y, u, i, n, r)
      exp.need.rt_ok(lim, g, False{}, t, Cd.Exp.need(y, False{}, u, o), hg,
        exp.need.rt_ok(lim, y, False{}, u, o, hy, last.rt_ok(lim, Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r,
          exp.ref.rt_ok(lim, g, False{}, t, hg), exp.ref.rt_ok(lim, y, False{}, u, hy), hn, hr)))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && True{}, hes)
      +hy = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && True{}, hes)
      args.one.rt_ok(lim, Ma.Op.arg{}, x, i, t, Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r), hx,
        goto.put.rt_ok(lim, Con{y, Nil{}}, g, n, 1n+i, t, r, hy, hg, hn, hr))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      -t1 = ExpsRtOk(lim, rest)
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, z) && t1), hes)
      +hr1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, z) && t1), hes)
      +hy = K.and.l(ExpRtOk(lim, y), ExpRtOk(lim, z) && t1, hr1)
      +hrest = K.and.r(ExpRtOk(lim, y), ExpRtOk(lim, z) && t1, hr1)
      args.two.rt_ok(lim, Ma.Op.arg_two{}, x, y, i, t, Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r), hx, hy,
        goto.put.rt_ok(lim, Con{z, rest}, g, n, 2n+i, t, r, hrest, hg, hn, hr))

def call.put.rt_ok(+lim: Nat, es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: K.Yes(ExpsRtOk(lim, es)), +hf: K.Yes(RefRtOk(lim, f)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Call.put(es, f, d, i, t, r))):
  match es:
    case Nil{}:
      out.uses.rt_ok(lim, Te2.Last.call(f, d, r), d,
        last.rt_ok(lim, Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r, {==}, hf, {==}, hr))
    case Con{+x, Nil{}}:
      +hx = K.and.l(ExpRtOk(lim, x), True{}, hes)
      +o = Cd.Out.uses(Te2.Last.call_one(x, t, f, i, d, r), d)
      exp.need.rt_ok(lim, x, False{}, t, o, hx,
        out.uses.rt_ok(lim, Te2.Last.call_one(x, t, f, i, d, r), d,
          last.rt_ok(lim, Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r,
            exp.ref.rt_ok(lim, x, False{}, t, hx), hf, {==}, hr)))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && True{}, hes)
      +hy = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && True{}, hes)
      args.one.rt_ok(lim, Ma.Op.call_arg{}, x, i, t, Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r), hx,
        call.put.rt_ok(lim, Con{y, Nil{}}, f, d, 1n+i, t, r, hy, hf, hr))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      -t1 = ExpsRtOk(lim, rest)
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, z) && t1), hes)
      +hr1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, z) && t1), hes)
      +hy = K.and.l(ExpRtOk(lim, y), ExpRtOk(lim, z) && t1, hr1)
      +hrest = K.and.r(ExpRtOk(lim, y), ExpRtOk(lim, z) && t1, hr1)
      args.two.rt_ok(lim, Ma.Op.call_arg_two{}, x, y, i, t, Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r), hx, hy,
        call.put.rt_ok(lim, Con{z, rest}, f, d, 2n+i, t, r, hrest, hf, hr))

def exps.need.rt_ok(+lim: Nat, es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out,
  +hes: K.Yes(ExpsRtOk(lim, es)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Exps.need(es, t, r))):
  match es:
    case Nil{}:
      hr
    case Con{+e, +rest}:
      exp.need.rt_ok(lim, e, False{}, t, Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r),
        K.and.l(ExpRtOk(lim, e), ExpsRtOk(lim, rest), hes),
        exps.need.rt_ok(lim, rest, Cd.Exp.next(e, False{}, t), r, K.and.r(ExpRtOk(lim, e), ExpsRtOk(lim, rest), hes), hr))

def fields.put.rt_ok(+lim: Nat, es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: K.Yes(ExpsRtOk(lim, es)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Fields.put(es, i, t, r))):
  match es:
    case Nil{}:
      hr
    case Con{+x, Nil{}}:
      put.rt_ok(lim, Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r,
        exp.ref.rt_ok(lim, x, False{}, t, K.and.l(ExpRtOk(lim, x), True{}, hes)), {==}, hr)
    case Con{+x, Con{+y, +rest}}:
      -t1 = ExpsRtOk(lim, rest)
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && t1, hes)
      +hr1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && t1, hes)
      +hy = K.and.l(ExpRtOk(lim, y), t1, hr1)
      +hrest = K.and.r(ExpRtOk(lim, y), t1, hr1)
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      put.rt_ok(lim, Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, Cd.Fields.put(rest, 2n+i, v, r),
        exp.ref.rt_ok(lim, x, False{}, t, hx), exp.ref.rt_ok(lim, y, False{}, u, hy), fields.put.rt_ok(lim, rest, 2n+i, v, r, hrest, hr))

def cell.fields.two.other.rt_ok(+lim: Nat, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out,
  +hx: K.Yes(ExpRtOk(lim, x)), +hy: K.Yes(ExpRtOk(lim, y)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Te.need.need(x, i, y, r))):
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  +o = Te2.Put.cell_two(x, i, y, ok, u, r)
  exp.need.rt_ok(lim, x, True{}, i, Cd.Exp.need(y, ok, u, o), hx,
    exp.need.rt_ok(lim, y, ok, u, o, hy, put.rt_ok(lim, Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r,
      exp.ref.rt_ok(lim, x, True{}, i, hx), exp.ref.rt_ok(lim, y, ok, u, hy), hr)))

def cell.fields.rt_ok(+lim: Nat, +ty: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out,
  +hes: K.Yes(ExpsRtOk(lim, es)), hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Cell.fields(ty, es, i, r))):
  match es:
    case Nil{}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es, i, r), r, cell.fields.nil.eq(ty, i, r)) : K.Yes(OutRtOk(lim, _))
      hr
    case Con{+x, Nil{}}:
      +es0 : List<&2, Nt.Exp> = es
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, i, r), Te2.need.put(es0, i, r), cell.fields.one.eq(ty, x, i, r)) : K.Yes(OutRtOk(lim, _))
      exps.need.rt_ok(lim, es0, i, Cd.Fields.put(es0, 0n, i, r), hes, fields.put.rt_ok(lim, es0, 0n, i, r, hes, hr))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && True{}, hes)
      +hy = K.and.l(ExpRtOk(lim, y), True{}, K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && True{}, hes))
      {\{Nt.Cell.pair: \{Bk.Quan.Q0: (+u = Cd.Exp.next(x, False{}, i); +o1 = Te2.Put.store(x, i, r); +o2 = Te2.Put.cell(y, u, o1); exp.need.rt_ok(lim, x, False{}, i, Cd.Exp.need(y, True{}, u, o2), hx, exp.need.rt_ok(lim, y, True{}, u, o2, hy, put.rt_ok(lim, Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1, exp.ref.rt_ok(lim, y, True{}, u, hy), {==}, put.rt_ok(lim, Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r, {==}, exp.ref.rt_ok(lim, x, False{}, i, hx), hr))))); \{Bk.Quan.Q1: cell.fields.two.other.rt_ok(lim, x, y, i, r, hx, hy, hr); \{Bk.Quan.Q2: cell.fields.two.other.rt_ok(lim, x, y, i, r, hx, hy, hr); \{}}}}; \{Nt.Cell.ctor: _ => _ => cell.fields.two.other.rt_ok(lim, x, y, i, r, hx, hy, hr); \{Nt.Cell.con: cell.fields.two.other.rt_ok(lim, x, y, i, r, hx, hy, hr); \{Nt.Cell.fun: cell.fields.two.other.rt_ok(lim, x, y, i, r, hx, hy, hr); \{Nt.Cell.exp: cell.fields.two.other.rt_ok(lim, x, y, i, r, hx, hy, hr); \{Nt.Cell.frame: cell.fields.two.other.rt_ok(lim, x, y, i, r, hx, hy, hr); \{}}}}}}} : @ty2: Nt.Cell -> K.Yes(OutRtOk(lim, Cd.Cell.fields(ty2, Con{x, Con{y, Nil{}}}, i, r)))}(ty)
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +es0 : List<&2, Nt.Exp> = es
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, i, r), Te2.need.put(es0, i, r), cell.fields.many.eq(ty, x, y, z, rest, i, r)) : K.Yes(OutRtOk(lim, _))
      exps.need.rt_ok(lim, es0, i, Cd.Fields.put(es0, 0n, i, r), hes, fields.put.rt_ok(lim, es0, 0n, i, r, hes, hr))

def ins.code.rt_ok(+lim: Nat, c: Nt.Ins, +n: Nat, +r: Cd.Out,
  +hc: K.Yes(InsRtOk(lim, c)), +hr: K.Yes(OutRtOk(lim, r))) ->
  K.Yes(OutRtOk(lim, Cd.Ins.code(c, n, r))):
  match c:
    case Nt.Ins.let{+e, +d}:
      exp.put.rt_ok(lim, e, n, n, Cd.Ins.code(d, 1n+n, r),
        K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), hc),
        ins.code.rt_ok(lim, d, 1n+n, r, K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), hc), hr))
    case Nt.Ins.if{+op, +x, +y, +a, +b}:
      -t2 = InsRtOk(lim, b)
      +t1 = InsRtOk(lim, a)
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && (t1 && t2), hc)
      +hr1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && (t1 && t2), hc)
      +hy = K.and.l(ExpRtOk(lim, y), t1 && t2, hr1)
      +hab = K.and.r(ExpRtOk(lim, y), t1 && t2, hr1)
      +ha = K.and.l(t1, t2, hab)
      +hb = K.and.r(t1, t2, hab)
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +m = Cd.Ins.code(b, n, r)
      +h = Cd.Ins.code(a, n, m)
      +st = Te2.put.steps(op, x, n, y, ok, u, h, m)
      exp.need.rt_ok(lim, x, True{}, n, Cd.Exp.need(y, ok, u, st), hx,
        exp.need.rt_ok(lim, y, ok, u, st, hy,
          steps.put.rt_ok(lim, Te2.steps.ref(op, x, n, y, ok, u), Cd.Out.count(h), Cd.Out.count(m), h,
            test.steps.rt_ok(lim, op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), exp.ref.rt_ok(lim, x, True{}, n, hx), exp.ref.rt_ok(lim, y, ok, u, hy)),
            ins.code.rt_ok(lim, a, n, m, ha, ins.code.rt_ok(lim, b, n, r, hb, hr)))))
    case Nt.Ins.cell{+t, +es, +d}:
      +ref_hi : Cd.Ref = Cd.Ref.const{Te2.k.Low8(es), Te.high.of2(t)}
      cell.fields.rt_ok(lim, t, es, n, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), ref_hi, n, Cd.Ins.code(d, 1n+n, r)), K.and.l(ExpsRtOk(lim, es), InsRtOk(lim, d), hc), give.rt_ok(lim, Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), ref_hi, n, Cd.Ins.code(d, 1n+n, r), {==}, ptr.high.rt_ok(lim, t, False{}, True{}), ins.code.rt_ok(lim, d, 1n+n, r, K.and.r(ExpsRtOk(lim, es), InsRtOk(lim, d), hc), hr)))
    case Nt.Ins.call{+u, +es, +d}:
      +t4 = RtFnAt(lim, Nt.Fn.rt{u})
      +t3 = ExpsRtOk(lim, es)
      +hu = K.and.l(t4, t3 && InsRtOk(lim, d), hc)
      +hr1 = K.and.r(t4, t3 && InsRtOk(lim, d), hc)
      +hes = K.and.l(t3, InsRtOk(lim, d), hr1)
      +hd = K.and.r(t3, InsRtOk(lim, d), hr1)
      call.put.rt_ok(lim, es, Te.const.fn(u), n, 0n, n, Cd.Ins.code(d, 1n+n, r),
        hes, K.and.i(t4, True{}, hu, {==}), ins.code.rt_ok(lim, d, 1n+n, r, hd, hr))
    case Nt.Ins.fix{+op, +x, +y, +a, +f, +es, +d}:
      +t8 = ExpRtOk(lim, a)
      -t7 = InsRtOk(lim, d)
      +t6 = ExpsRtOk(lim, es)
      +t5 = RtFnAt(lim, Nt.Fn.rt{f})
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && (t8 && (t5 && (t6 && t7))), hc)
      +hr1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && (t8 && (t5 && (t6 && t7))), hc)
      +hy = K.and.l(ExpRtOk(lim, y), t8 && (t5 && (t6 && t7)), hr1)
      +hr2 = K.and.r(ExpRtOk(lim, y), t8 && (t5 && (t6 && t7)), hr1)
      +ha = K.and.l(t8, t5 && (t6 && t7), hr2)
      +hr3 = K.and.r(t8, t5 && (t6 && t7), hr2)
      +hf = K.and.l(t5, t6 && t7, hr3)
      +hr4 = K.and.r(t5, t6 && t7, hr3)
      +hes = K.and.l(t6, t7, hr4)
      +hd = K.and.r(t6, t7, hr4)
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q = Cd.Ins.code(d, 1n+n, r)
      +t9 = Cd.Out.count(q)
      +p = Te.Put.return(q)
      +t0 = Te.Test.eq(n, q, p)
      +m = Cd.Call.put(es, Te.const.fn(f), n, 0n, n, t0)
      +h = Cd.Exp.put(a, n, n, Cd.Go(t9, m))
      +st = Te2.put.steps(op, x, n, y, ok, u, h, m)
      +hq = ins.code.rt_ok(lim, d, 1n+n, r, hd, hr)
      +hm = call.put.rt_ok(lim, es, Te.const.fn(f), n, 0n, n, t0,
        hes, K.and.i(t5, True{}, hf, {==}),
        test.rt_ok(lim, Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), t9, p, {==}, {==},
          put.rt_ok(lim, Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q, {==}, {==}, hq)))
      exp.need.rt_ok(lim, x, True{}, n, Cd.Exp.need(y, ok, u, st), hx,
        exp.need.rt_ok(lim, y, ok, u, st, hy,
          steps.put.rt_ok(lim, Te2.steps.ref(op, x, n, y, ok, u), Cd.Out.count(h), Cd.Out.count(m), h,
            test.steps.rt_ok(lim, op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), exp.ref.rt_ok(lim, x, True{}, n, hx), exp.ref.rt_ok(lim, y, ok, u, hy)),
            exp.put.rt_ok(lim, a, n, n, Cd.Go(t9, m), ha, go.rt_ok(lim, t9, m, hm)))))
    case Nt.Ins.store{+a, +i, +e, +d}:
      +ha = K.and.l(ExpRtOk(lim, a), ExpRtOk(lim, e) && InsRtOk(lim, d), hc)
      +hr1 = K.and.r(ExpRtOk(lim, a), ExpRtOk(lim, e) && InsRtOk(lim, d), hc)
      +he = K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), hr1)
      +hd = K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), hr1)
      +u = Cd.Exp.next(a, False{}, n)
      +p = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, Cd.Ins.code(d, n, r))
      exp.need.rt_ok(lim, a, False{}, n, Cd.Exp.need(e, True{}, u, p), ha,
        exp.need.rt_ok(lim, e, True{}, u, p, he, put.rt_ok(lim, Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, Cd.Ins.code(d, n, r),
          exp.ref.rt_ok(lim, a, False{}, n, ha), exp.ref.rt_ok(lim, e, True{}, u, he), ins.code.rt_ok(lim, d, n, r, hd, hr))))
    case Nt.Ins.set{+i, +e, +d}:
      +he = K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), hc)
      +hd = K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), hc)
      exp.need.rt_ok(lim, e, True{}, n, Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), Cd.Ins.code(d, n, r)), he,
        reg.put.rt_ok(lim, U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), Cd.Ins.code(d, n, r),
          exp.ref.rt_ok(lim, e, True{}, n, he), ins.code.rt_ok(lim, d, n, r, hd, hr)))
    case Nt.Ins.put{+a, +x, +e, +d}:
      -t11 = InsRtOk(lim, d)
      +t10 = ExpRtOk(lim, e)
      +ha = K.and.l(ExpRtOk(lim, a), ExpRtOk(lim, x) && (t10 && t11), hc)
      +hr1 = K.and.r(ExpRtOk(lim, a), ExpRtOk(lim, x) && (t10 && t11), hc)
      +hx = K.and.l(ExpRtOk(lim, x), t10 && t11, hr1)
      +hr2 = K.and.r(ExpRtOk(lim, x), t10 && t11, hr1)
      +he = K.and.l(t10, t11, hr2)
      +hd = K.and.r(t10, t11, hr2)
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +p = Cd.Put(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, Cd.Ins.code(d, n, r))
      +g = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, Cd.Exp.need(e, True{}, 1n+n, p))
      exp.need.rt_ok(lim, a, True{}, n, Cd.Exp.need(x, ok, u, g), ha,
        exp.need.rt_ok(lim, x, ok, u, g, hx,
          give.rt_ok(lim, Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, Cd.Exp.need(e, True{}, 1n+n, p),
            exp.ref.rt_ok(lim, a, True{}, n, ha), exp.ref.rt_ok(lim, x, ok, u, hx),
            exp.need.rt_ok(lim, e, True{}, 1n+n, p, he,
              put.rt_ok(lim, Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, Cd.Ins.code(d, n, r), {==},
                exp.ref.rt_ok(lim, e, True{}, 1n+n, he), ins.code.rt_ok(lim, d, n, r, hd, hr))))))
    case Nt.Ins.grow{+e, +d}:
      +he = K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), hc)
      +hd = K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), hc)
      exp.need.rt_ok(lim, e, False{}, n, Cd.Grow.put(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r)), he,
        grow.put.rt_ok(lim, 1, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r),
          exp.ref.rt_ok(lim, e, False{}, n, he), ins.code.rt_ok(lim, d, 1n+n, r, hd, hr)))
    case Nt.Ins.flat_get{+e, +d}:
      +he = K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), hc)
      +hd = K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), hc)
      exp.need.rt_ok(lim, e, True{}, n, Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, Cd.Ins.code(d, 1n+n, r)), he,
        give.rt_ok(lim, Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, Cd.Ins.code(d, 1n+n, r),
          exp.ref.rt_ok(lim, e, True{}, n, he), {==}, ins.code.rt_ok(lim, d, 1n+n, r, hd, hr)))
    case Nt.Ins.flat_set{+a, +e, +d}:
      +ha = K.and.l(ExpRtOk(lim, a), ExpRtOk(lim, e) && InsRtOk(lim, d), hc)
      +hr1 = K.and.r(ExpRtOk(lim, a), ExpRtOk(lim, e) && InsRtOk(lim, d), hc)
      +he = K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), hr1)
      +hd = K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), hr1)
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +p = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, Cd.Ins.code(d, n, r))
      exp.need.rt_ok(lim, a, True{}, n, Cd.Exp.need(e, ok, u, p), ha,
        exp.need.rt_ok(lim, e, ok, u, p, he, put.rt_ok(lim, Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, Cd.Ins.code(d, n, r),
          exp.ref.rt_ok(lim, a, True{}, n, ha), exp.ref.rt_ok(lim, e, ok, u, he), ins.code.rt_ok(lim, d, n, r, hd, hr))))
    case Nt.Ins.flat_grow{+e, +d}:
      +he = K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), hc)
      +hd = K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), hc)
      exp.need.rt_ok(lim, e, False{}, n, Cd.Grow.put(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r)), he,
        grow.put.rt_ok(lim, 2, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r),
          exp.ref.rt_ok(lim, e, False{}, n, he), ins.code.rt_ok(lim, d, 1n+n, r, hd, hr)))
    case Nt.Ins.jump{+f, +es}:
      jump.put.rt_ok(lim, es, Cd.Word32.fn{f}, 0n, n, r,
        K.and.r(RtFnAt(lim, f), ExpsRtOk(lim, es), hc), K.and.l(RtFnAt(lim, f), ExpsRtOk(lim, es), hc), hr)
    case Nt.Ins.goto{+e, +es}:
      goto.put.rt_ok(lim, es, e, Te2.k.of2(es), 0n, n, r,
        K.and.r(ExpRtOk(lim, e), ExpsRtOk(lim, es), hc), K.and.l(ExpRtOk(lim, e), ExpsRtOk(lim, es), hc), {==}, hr)
    case Nt.Ins.ret{+e}:
      exp.need.rt_ok(lim, e, True{}, n, Te2.Put.return(e, n, r), hc,
        put.rt_ok(lim, Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r, exp.ref.rt_ok(lim, e, True{}, n, hc), {==}, hr))
    case Nt.Ins.trap{}:
      host.put.rt_ok(lim, 6, Cd.Ref.any{}, Cd.Ref.any{}, r, {==}, {==}, hr)

def funs.rt_ok.from(+lim: Nat, fs: List<&2, Nt.Fun>, +h: K.Yes(FunsAstRtOk(lim, fs))) ->
  K.Yes(FunsRtOkAt(lim, fs)):
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      K.and.i(BodyRtOkAt(lim, Cd.Fun.body(f)), FunsRtOkAt(lim, rest),
        {\{Nt.Fun: g => +n => +c => h2 => {\{Cd.Out: n2 => _ => xs => ho2 => instrs.words.rt_ok(lim, xs, U32.shln(n2, 2n), Nil{}, ho2, {==}); \{}} : @o2: Cd.Out -> @ho2: K.Yes(OutRtOk(lim, o2)) -> K.Yes(BodyRtOkAt(lim, Cd.Out.body(o2, g, n)))}(Te.code.Out(c, n), ins.code.rt_ok(lim, c, n, Cd.Out{0, n, Nil{}}, h2, {==})); \{}} : @f2: Nt.Fun -> @h2: K.Yes(FunRtOk(lim, f2)) -> K.Yes(BodyRtOkAt(lim, Cd.Fun.body(f2)))}(f, K.and.l(FunRtOk(lim, f), FunsAstRtOk(lim, rest), h)),
        funs.rt_ok.from(lim, rest, K.and.r(FunRtOk(lim, f), FunsAstRtOk(lim, rest), h)))

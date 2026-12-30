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
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flat/proofs/asks.bend as As
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls

# Small helpers
# -------------

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def le.eq(+a: Nat, +b: Nat, e: {a == b : Nat}) -> Le(a, b):
  %Equal.sym(Nat, a, b, e) : Le(_, b)
  K.le.refl(b)

def max.chain(+x: Nat, +a: Nat, +y: Nat, +b: Nat, +r: Nat,
  hx: Le(x, Nat.max(a, y)), hy: Le(y, Nat.max(b, r))) ->
  Le(x, Nat.max(Nat.max(a, b), r)):
  K.le.trans(x, Nat.max(a, y), Nat.max(Nat.max(a, b), r), hx,
    As.max.le(a, y, Nat.max(Nat.max(a, b), r),
      K.le.trans(a, Nat.max(a, b), Nat.max(Nat.max(a, b), r), As.max.l(a, b), As.max.l(Nat.max(a, b), r)),
      K.le.trans(y, Nat.max(b, r), Nat.max(Nat.max(a, b), r), hy,
        As.max.two(b, r, Nat.max(a, b), r, As.max.r(a, b), K.le.refl(r)))))

def max.swap_chain(+x: Nat, +a: Nat, +y: Nat, +b: Nat, +r: Nat,
  hx: Le(x, Nat.max(a, y)), hy: Le(y, Nat.max(b, r))) ->
  Le(x, Nat.max(Nat.max(b, a), r)):
  K.le.trans(x, Nat.max(a, y), Nat.max(Nat.max(b, a), r), hx,
    As.max.le(a, y, Nat.max(Nat.max(b, a), r),
      K.le.trans(a, Nat.max(b, a), Nat.max(Nat.max(b, a), r), As.max.r(b, a), As.max.l(Nat.max(b, a), r)),
      K.le.trans(y, Nat.max(b, r), Nat.max(Nat.max(b, a), r), hy,
        As.max.two(b, r, Nat.max(b, a), r, As.max.l(b, a), K.le.refl(r)))))

def max.up(+x: Nat, +a: Nat, +b: Nat, +r: Nat,
  hx: Le(x, Nat.max(a, r)), hab: Le(a, b)) -> Le(x, Nat.max(b, r)):
  K.le.trans(x, Nat.max(a, r), Nat.max(b, r), hx, As.max.two(a, r, b, r, hab, K.le.refl(r)))

def max.eq_r(+x: Nat, +r: Nat, +a: Nat, e: {x == r : Nat}) -> Le(x, Nat.max(a, r)):
  %Equal.sym(Nat, x, r, e) : Le(_, Nat.max(a, r))
  As.max.r(a, r)

# Part 1: Linear local-frame top bound
# ------------------------------------

def Out.top(o: Cd.Out) -> Nat:
  match o:
    case Cd.Out{_, top, _}:
      top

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
  out.ins.top(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}})

def give.top(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> {Out.top(Cd.Give(o, x, y, d, r)) == Nat.max(1n+d, Out.top(r)) : Nat}:
  Equal.trans(Nat, Out.top(Cd.Give(o, x, y, d, r)), Nat.max(1n+d, Out.top(Cd.Put(o, x, y, d, r))), Nat.max(1n+d, Out.top(r)),
    out.uses.top(Cd.Put(o, x, y, d, r), d),
    Equal.cong(Nat, Nat, m => Nat.max(1n+d, m), Out.top(Cd.Put(o, x, y, d, r)), Out.top(r), put.top(o, x, y, d, r)))

def test.top(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out) -> {Out.top(Cd.Test(o, x, y, k, r)) == Out.top(r) : Nat}:
  out.ins.top(r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)})

def go.top(+k: U32, +r: Cd.Out) -> {Out.top(Cd.Go(k, r)) == Out.top(r) : Nat}:
  out.ins.top(r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k, r)})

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
      Equal.trans(Nat, Out.top(Cd.Test(o, x, y, k, Cd.Steps.put(rest, h, k, r))), Out.top(Cd.Steps.put(rest, h, k, r)), Out.top(r),
        test.top(o, x, y, k, Cd.Steps.put(rest, h, k, r)), steps.top(rest, h, k, r))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      Equal.trans(Nat, Out.top(Cd.Test(Ma.Op.no{o}, x, y, h, Cd.Steps.put(rest, h, k, r))), Out.top(Cd.Steps.put(rest, h, k, r)), Out.top(r),
        test.top(Ma.Op.no{o}, x, y, h, Cd.Steps.put(rest, h, k, r)), steps.top(rest, h, k, r))

def load.put.top(+x: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out) -> {Out.top(Cd.Load.put(x, i, d, r)) == Nat.max(1n+d, Out.top(r)) : Nat}:
  give.top(Ma.Op.load{}, x, Cd.Num(i), d, r)

def calc.top(c: Cd.Calc, +d: Nat, +r: Cd.Out) -> Le(Out.top(Cd.Calc.put(c, d, r)), Nat.max(1n+d, Out.top(r))):
  match c:
    case Cd.Calc{+o, +x, +y}:
      le.eq(Out.top(Cd.Give(o, x, y, d, r)), Nat.max(1n+d, Out.top(r)), give.top(o, x, y, d, r))
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      +o1 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      %Equal.sym(Nat, Out.top(Cd.Give(o, x, y, d, o1)), Nat.max(1n+d, Out.top(o1)), give.top(o, x, y, d, o1)) : Le(_, Nat.max(1n+d, Out.top(r)))
      %Equal.sym(Nat, Out.top(o1), Nat.max(1n+d, Out.top(r)), give.top(p, Cd.Ref.local{d}, z, d, r)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)))
      As.max.le(1n+d, Nat.max(1n+d, Out.top(r)), Nat.max(1n+d, Out.top(r)), As.max.l(1n+d, Out.top(r)), K.le.refl(Nat.max(1n+d, Out.top(r))))

def field.top.non(+s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)), Cd.Calc.put(Cd.Special.field(s, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r))))), Nat.max(1n+d, Out.top(r))):
  +cell = Cd.Load.put(x, i, d, r)
  +g = Cd.Go(Cd.Out.count(r), cell)
  +ca = Cd.Calc.put(Cd.Special.field(s, i, x), d, g)
  %Equal.sym(Nat, Out.top(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), ca)), Out.top(ca), test.top(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), ca)) : Le(_, Nat.max(1n+d, Out.top(r)))
  K.le.trans(Out.top(ca), Nat.max(1n+d, Out.top(g)), Nat.max(1n+d, Out.top(r)),
    calc.top(Cd.Special.field(s, i, x), d, g),
    (%Equal.sym(Nat, Out.top(g), Out.top(cell), go.top(Cd.Out.count(r), cell)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)));
     %Equal.sym(Nat, Out.top(cell), Nat.max(1n+d, Out.top(r)), load.put.top(x, i, d, r)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)));
     As.max.le(1n+d, Nat.max(1n+d, Out.top(r)), Nat.max(1n+d, Out.top(r)), As.max.l(1n+d, Out.top(r)), K.le.refl(Nat.max(1n+d, Out.top(r))))))

def field.top(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) -> Le(Out.top(Cd.Field.put(s, i, x, d, r)), Nat.max(1n+d, Out.top(r))):
  match s:
    case Nt.Special.none{}:
      le.eq(Out.top(Cd.Load.put(x, i, d, r)), Nat.max(1n+d, Out.top(r)), load.put.top(x, i, d, r))
    case Nt.Special.zero{}:
      field.top.non(Nt.Special.zero{}, i, x, d, r)
    case Nt.Special.succ{}:
      field.top.non(Nt.Special.succ{}, i, x, d, r)
    case Nt.Special.wnil{}:
      field.top.non(Nt.Special.wnil{}, i, x, d, r)
    case Nt.Special.wcon{}:
      field.top.non(Nt.Special.wcon{}, i, x, d, r)
    case Nt.Special.u32{}:
      field.top.non(Nt.Special.u32{}, i, x, d, r)

def grow.put.top(+b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Grow.put(b, x, d, t, r)), Nat.max(Nat.max(1n+d, 2n+t), Out.top(r))):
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
  +t3 = Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), nn, t2)
  +g2 = Cd.Give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, t3)
  +m = Nat.max(1n+d, 2n+t)
  +eno : {Out.top(no) == Nat.max(1n+d, Out.top(r)) : Nat} = give.top(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +ereg_no : {Out.top(reg_no) == Out.top(no) : Nat} =
    Equal.trans(Nat, Out.top(reg_no), Out.top(go_no), Out.top(no), reg.put.top(p, l, go_no), go.top(Cd.Out.count(r), no))
  +hyes : Le(Out.top(yes), Nat.max(1n+d, Out.top(r))) =
    (%Equal.sym(Nat, Out.top(yes), Nat.max(1n+d, Out.top(reg_no)), give.top(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, reg_no)) : Le(_, Nat.max(1n+d, Out.top(r)));
     %Equal.sym(Nat, Out.top(reg_no), Out.top(no), ereg_no) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)));
     %Equal.sym(Nat, Out.top(no), Nat.max(1n+d, Out.top(r)), eno) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)));
     As.max.le(1n+d, Nat.max(1n+d, Out.top(r)), Nat.max(1n+d, Out.top(r)), As.max.l(1n+d, Out.top(r)), K.le.refl(Nat.max(1n+d, Out.top(r)))))
  +eask : {Out.top(ask) == Out.top(yes) : Nat} =
    Equal.trans(Nat, Out.top(ask), Out.top(r_yes), Out.top(yes),
      host.put.top(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, r_yes),
      Equal.trans(Nat, Out.top(r_yes), Out.top(t_yes), Out.top(yes),
        reg.put.top(q, Cd.Ref.reg{2}, t_yes), test.top(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, nn, yes)))
  +hask : Le(Out.top(ask), Nat.max(1n+d, Out.top(r))) =
    (%Equal.sym(Nat, Out.top(ask), Out.top(yes), eask) : Le(_, Nat.max(1n+d, Out.top(r))); hyes)
  +hg1 : Le(Out.top(g1), Nat.max(m, Out.top(r))) =
    max.swap_chain(Out.top(g1), 2n+t, Out.top(ask), 1n+d, Out.top(r),
      le.eq(Out.top(g1), Nat.max(2n+t, Out.top(ask)), give.top(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)), hask)
  +et3 : {Out.top(t3) == Out.top(g1) : Nat} =
    Equal.trans(Nat, Out.top(t3), Out.top(t2), Out.top(g1),
      test.top(Ma.Op.lt{}, l, Cd.Const(65536, 0), nn, t2),
      test.top(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), g1))
  +hg2 : Le(Out.top(g2), Nat.max(m, Out.top(r))) =
    (%Equal.sym(Nat, Out.top(g2), Nat.max(1n+t, Out.top(t3)), give.top(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, t3)) : Le(_, Nat.max(m, Out.top(r)));
     %Equal.sym(Nat, Out.top(t3), Out.top(g1), et3) : Le(Nat.max(1n+t, _), Nat.max(m, Out.top(r)));
     As.max.le(1n+t, Out.top(g1), Nat.max(m, Out.top(r)),
       K.le.trans(1n+t, m, Nat.max(m, Out.top(r)),
         K.le.trans(1n+t, 2n+t, m, K.le.succ(1n+t, 1n+t, K.le.refl(1n+t)), As.max.r(1n+d, 2n+t)),
         As.max.l(m, Out.top(r))),
       hg1))
  %Equal.sym(Nat, Out.top(Cd.Test(Ma.Op.lt{}, x, Cd.Const(65536, 0), nn, g2)), Out.top(g2), test.top(Ma.Op.lt{}, x, Cd.Const(65536, 0), nn, g2)) : Le(_, Nat.max(m, Out.top(r)))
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
      Nat.max(1n+d, Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), 0n, Exp.top(x, t, t)))
    case Nt.Exp.field{_, +x, _}:
      Nat.max(1n+d, Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), 0n, Exp.top(x, t, t)))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      Nat.max(1n+d, Nat.max(
        Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), 0n, Exp.top(x, t, t)),
        Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), 0n, Exp.top(y, u, u))))
    case Nt.Exp.op{_, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      Nat.max(1n+d, Nat.max(
        Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), 0n, Exp.top(x, t, t)),
        Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), 0n, Exp.top(y, u, u))))
    case Nt.Exp.if{_, +x, +y, a, b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      Nat.max(
        Nat.max(
          Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), 0n, Exp.top(x, t, t)),
          Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), 0n, Exp.top(y, u, u))),
        Nat.max(Exp.top(a, d, t), Exp.top(b, d, t)))

def Exp.need.top(+e: Nt.Exp, ok: Bool, +t: Nat) -> Nat:
  Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), 0n, Exp.top(e, t, t))

def Args.two.top(+x: Nt.Exp, +y: Nt.Exp, +t: Nat) -> Nat:
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  Nat.max(Exp.need.top(x, True{}, t), Exp.need.top(y, ok, u))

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
      Nat.max(Nat.max(Exp.need.top(x, True{}, n), Exp.need.top(y, ok, u)), Nat.max(Ins.top(a, n), Ins.top(b, n)))
    case Nt.Ins.cell{t, es, d}:
      Nat.max(Nat.max(Cell.fields.top(t, es, n), 1n+n), Ins.top(d, 1n+n))
    case Nt.Ins.call{_, es, d}:
      Nat.max(Call.top(es, n, n), Ins.top(d, 1n+n))
    case Nt.Ins.fix{_, +x, y, a, _, es, d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      Nat.max(Nat.max(Exp.need.top(x, True{}, n), Exp.need.top(y, ok, u)),
        Nat.max(Exp.top(a, n, n), Nat.max(Call.top(es, n, n), Ins.top(d, 1n+n))))
    case Nt.Ins.store{+a, _, e, d}:
      +u = Cd.Exp.next(a, False{}, n)
      Nat.max(Nat.max(Exp.need.top(a, False{}, n), Exp.need.top(e, True{}, u)), Ins.top(d, n))
    case Nt.Ins.set{_, e, d}:
      Nat.max(Exp.need.top(e, True{}, n), Ins.top(d, n))
    case Nt.Ins.put{+a, x, e, d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      Nat.max(Nat.max(Exp.need.top(a, True{}, n), Exp.need.top(x, ok, u)),
        Nat.max(1n+n, Nat.max(Exp.need.top(e, True{}, 1n+n), Ins.top(d, n))))
    case Nt.Ins.grow{e, d}:
      Nat.max(Exp.need.top(e, False{}, n), Nat.max(3n+n, Ins.top(d, 1n+n)))
    case Nt.Ins.flat_get{e, d}:
      Nat.max(Exp.need.top(e, True{}, n), Nat.max(1n+n, Ins.top(d, 1n+n)))
    case Nt.Ins.flat_set{+a, e, d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      Nat.max(Nat.max(Exp.need.top(a, True{}, n), Exp.need.top(e, ok, u)), Ins.top(d, n))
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

# Proofs of structural top bounds
# -------------------------------

def pick.out.top(b: Bool, +o1: Cd.Out, +o2: Cd.Out, +m: Nat,
  h1: Le(Out.top(o1), m), h2: Le(Out.top(o2), m)) ->
  Le(Out.top(Bool.pick(Cd.Out, b, o1, o2)), m):
  match b:
    case True{}:
      h1
    case False{}:
      h2

def need.pick.top(b: Bool, +o1: Cd.Out, +o2: Cd.Out, +k: Nat, +r: Cd.Out,
  h1: Le(Out.top(o1), Out.top(r)),
  h2: Le(Out.top(o2), Nat.max(k, Out.top(r)))) ->
  Le(Out.top(Bool.pick(Cd.Out, b, o1, o2)), Nat.max(Bool.pick(Nat, b, 0n, k), Out.top(r))):
  match b:
    case True{}:
      K.le.trans(Out.top(o1), Out.top(r), Nat.max(0n, Out.top(r)), h1, As.max.r(0n, Out.top(r)))
    case False{}:
      h2

def exp.put.top(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Exp.put(e, d, t, r)), Nat.max(Exp.top(e, d, t), Out.top(r))):
  match e:
    case Nt.Exp.loc{+i}:
      le.eq(Out.top(Cd.Give(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r)), Nat.max(1n+d, Out.top(r)),
        give.top(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r))
    case Nt.Exp.imm{+w}:
      le.eq(Out.top(Cd.Give(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r)), Nat.max(1n+d, Out.top(r)),
        give.top(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r))
    case Nt.Exp.reg{+i}:
      le.eq(Out.top(Cd.Give(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r)), Nat.max(1n+d, Out.top(r)),
        give.top(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r))
    case Nt.Exp.load{+x, +i}:
      +b1 = Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{}))
      +b2 = Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{}))
      +nx = Bool.pick(Nat, b2, 0n, Exp.top(x, t, t))
      +o1 = Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r)
      +o2 = Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)
      +o3 = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      +o4 = Cd.Exp.put(x, t, t, o3)
      +h1 : Le(Out.top(o1), Nat.max(Nat.max(1n+d, nx), Out.top(r))) =
        max.up(Out.top(o1), 1n+d, Nat.max(1n+d, nx), Out.top(r),
          le.eq(Out.top(o1), Nat.max(1n+d, Out.top(r)), give.top(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r)),
          As.max.l(1n+d, nx))
      +h2 : Le(Out.top(Bool.pick(Cd.Out, b2, o2, o4)), Nat.max(Nat.max(1n+d, nx), Out.top(r))) =
        max.swap_chain(Out.top(Bool.pick(Cd.Out, b2, o2, o4)), nx, Out.top(o3), 1n+d, Out.top(r),
          need.pick.top(b2, o2, o4, Exp.top(x, t, t), o3,
            le.eq(Out.top(o2), Out.top(o3),
              Equal.trans(Nat, Out.top(o2), Nat.max(1n+d, Out.top(r)), Out.top(o3),
                load.put.top(Cd.Exp.ref(x, False{}, t), i, d, r),
                Equal.sym(Nat, Out.top(o3), Nat.max(1n+d, Out.top(r)), load.put.top(Cd.Ref.local{t}, i, d, r)))),
            exp.put.top(x, t, t, o3)),
          le.eq(Out.top(o3), Nat.max(1n+d, Out.top(r)), load.put.top(Cd.Ref.local{t}, i, d, r)))
      pick.out.top(b1, o1, Bool.pick(Cd.Out, b2, o2, o4), Nat.max(Nat.max(1n+d, nx), Out.top(r)), h1, h2)
    case Nt.Exp.field{+k, +x, +i}:
      +b = Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{}))
      +nx = Bool.pick(Nat, b, 0n, Exp.top(x, t, t))
      +o = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      max.swap_chain(Out.top(Bool.pick(Cd.Out, b, o, Cd.Exp.put(x, t, t, o))), nx, Out.top(o), 1n+d, Out.top(r),
        need.pick.top(b, o, Cd.Exp.put(x, t, t, o), Exp.top(x, t, t), o, K.le.refl(Out.top(o)), exp.put.top(x, t, t, o)),
        field.top(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +bx = Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{}))
      +by = Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok))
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
        le.eq(Out.top(o), Nat.max(1n+d, Out.top(r)), give.top(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)))
    case Nt.Exp.op{+op, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +bx = Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{}))
      +by = Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok))
      +nx = Bool.pick(Nat, bx, 0n, Exp.top(x, t, t))
      +ny = Bool.pick(Nat, by, 0n, Exp.top(y, u, u))
      +o = Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)
      +p = Bool.pick(Cd.Out, by, o, Cd.Exp.put(y, u, u, o))
      +q = Bool.pick(Cd.Out, bx, p, Cd.Exp.put(x, t, t, p))
      +hp : Le(Out.top(p), Nat.max(ny, Out.top(o))) =
        need.pick.top(by, o, Cd.Exp.put(y, u, u, o), Exp.top(y, u, u), o, K.le.refl(Out.top(o)), exp.put.top(y, u, u, o))
      +hq : Le(Out.top(q), Nat.max(Nat.max(nx, ny), Out.top(o))) =
        max.chain(Out.top(q), nx, Out.top(p), ny, Out.top(o),
          need.pick.top(bx, p, Cd.Exp.put(x, t, t, p), Exp.top(x, t, t), p, K.le.refl(Out.top(p)), exp.put.top(x, t, t, p)), hp)
      max.swap_chain(Out.top(q), Nat.max(nx, ny), Out.top(o), 1n+d, Out.top(r), hq,
        calc.top(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +bx = Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{}))
      +by = Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok))
      +nx = Bool.pick(Nat, bx, 0n, Exp.top(x, t, t))
      +ny = Bool.pick(Nat, by, 0n, Exp.top(y, u, u))
      +m = Cd.Exp.put(b, d, t, r)
      +gm = Cd.Go(Cd.Out.count(r), m)
      +h = Cd.Exp.put(a, d, t, gm)
      +q = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +p = Bool.pick(Cd.Out, by, q, Cd.Exp.put(y, u, u, q))
      +res = Bool.pick(Cd.Out, bx, p, Cd.Exp.put(x, t, t, p))
      +hgm : Le(Out.top(gm), Nat.max(Exp.top(b, d, t), Out.top(r))) =
        (%Equal.sym(Nat, Out.top(gm), Out.top(m), go.top(Cd.Out.count(r), m)) : Le(_, Nat.max(Exp.top(b, d, t), Out.top(r)));
         exp.put.top(b, d, t, r))
      +hh : Le(Out.top(h), Nat.max(Nat.max(Exp.top(a, d, t), Exp.top(b, d, t)), Out.top(r))) =
        max.chain(Out.top(h), Exp.top(a, d, t), Out.top(gm), Exp.top(b, d, t), Out.top(r), exp.put.top(a, d, t, gm), hgm)
      +hq : Le(Out.top(q), Nat.max(Nat.max(Exp.top(a, d, t), Exp.top(b, d, t)), Out.top(r))) =
        (%Equal.sym(Nat, Out.top(q), Out.top(h), steps.top(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(_, Nat.max(Nat.max(Exp.top(a, d, t), Exp.top(b, d, t)), Out.top(r))); hh)
      +hp : Le(Out.top(p), Nat.max(ny, Out.top(q))) =
        need.pick.top(by, q, Cd.Exp.put(y, u, u, q), Exp.top(y, u, u), q, K.le.refl(Out.top(q)), exp.put.top(y, u, u, q))
      +hres : Le(Out.top(res), Nat.max(Nat.max(nx, ny), Out.top(q))) =
        max.chain(Out.top(res), nx, Out.top(p), ny, Out.top(q),
          need.pick.top(bx, p, Cd.Exp.put(x, t, t, p), Exp.top(x, t, t), p, K.le.refl(Out.top(p)), exp.put.top(x, t, t, p)), hp)
      max.chain(Out.top(res), Nat.max(nx, ny), Out.top(q), Nat.max(Exp.top(a, d, t), Exp.top(b, d, t)), Out.top(r), hres, hq)

def exp.need.top(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Exp.need(e, ok, t, r)), Nat.max(Exp.need.top(e, ok, t), Out.top(r))):
  need.pick.top(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, Cd.Exp.put(e, t, t, r), Exp.top(e, t, t), r,
    K.le.refl(Out.top(r)), exp.put.top(e, t, t, r))

def args.one.top(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Args.one(one, x, i, t, r)), Nat.max(Exp.need.top(x, True{}, t), Out.top(r))):
  +o = Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)
  %put.top(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r) : Le(Out.top(Cd.Exp.need(x, True{}, t, o)), Nat.max(Exp.need.top(x, True{}, t), _))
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
  max.chain(Out.top(Cd.Exp.need(x, True{}, t, q)), Exp.need.top(x, True{}, t), Out.top(q), Exp.need.top(y, ok, u), Out.top(r),
    exp.need.top(x, True{}, t, q), hq)

def jump.put.top(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Jump.put(es, f, i, t, r)), Nat.max(Jump.top(es, t), Out.top(r))):
  match es:
    case Nil{}:
      max.eq_r(Out.top(Cd.Last(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r)), Out.top(r), 0n,
        last.top(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r))
    case Con{+x, Nil{}}:
      +l = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r)
      %last.top(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r) : Le(Out.top(Cd.Exp.need(x, False{}, t, l)), Nat.max(Exp.need.top(x, False{}, t), _))
      exp.need.top(x, False{}, t, l)
    case Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, t)
      +l = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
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
      +l = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r)
      %last.top(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r) : Le(Out.top(Cd.Exp.need(g, False{}, t, l)), Nat.max(Exp.need.top(g, False{}, t), _))
      exp.need.top(g, False{}, t, l)
    case Con{+y, Nil{}}:
      +u = Cd.Exp.next(g, False{}, t)
      +l = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)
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
      +l = Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)
      %Equal.sym(Nat, Out.top(Cd.Out.uses(l, d)), Nat.max(1n+d, Out.top(l)), out.uses.top(l, d)) : Le(_, Nat.max(1n+d, Out.top(r)))
      %Equal.sym(Nat, Out.top(l), Out.top(r), last.top(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)) : Le(Nat.max(1n+d, _), Nat.max(1n+d, Out.top(r)))
      K.le.refl(Nat.max(1n+d, Out.top(r)))
    case Con{+x, Nil{}}:
      +l = Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)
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
      As.max.r(0n, Out.top(r))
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
      Equal.trans(Nat, Out.top(Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, Cd.Fields.put(rest, 2n+i, v, r))),
        Out.top(Cd.Fields.put(rest, 2n+i, v, r)), Out.top(r),
        put.top(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, Cd.Fields.put(rest, 2n+i, v, r)),
        fields.put.top(rest, 2n+i, v, r))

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

def cell.fields.top.nil.eq(ty: Nt.Cell, +i: Nat) -> {Cell.fields.top(ty, Nil{}, i) == 0n : Nat}:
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

def cell.fields.top.one.eq(ty: Nt.Cell, +x: Nt.Exp, +i: Nat) -> {Cell.fields.top(ty, Con{x, Nil{}}, i) == Exps.need.top(Con{x, Nil{}}, i) : Nat}:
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

def cell.fields.top.many.eq(ty: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +z: Nt.Exp, +rest: List<&2, Nt.Exp>, +i: Nat) ->
  {Cell.fields.top(ty, Con{x, Con{y, Con{z, rest}}}, i) == Exps.need.top(Con{x, Con{y, Con{z, rest}}}, i) : Nat}:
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
  Le(Out.top(Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i), Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i)), 0n, r)))),
     Nat.max(Nat.max(Exp.need.top(x, True{}, i), Exp.need.top(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i))), Out.top(r))):
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  +o = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)
  +q = Cd.Exp.need(y, ok, u, o)
  +hq : Le(Out.top(q), Nat.max(Exp.need.top(y, ok, u), Out.top(r))) =
    (%put.top(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r) : Le(Out.top(q), Nat.max(Exp.need.top(y, ok, u), _));
     exp.need.top(y, ok, u, o))
  max.chain(Out.top(Cd.Exp.need(x, True{}, i, q)), Exp.need.top(x, True{}, i), Out.top(q), Exp.need.top(y, ok, u), Out.top(r),
    exp.need.top(x, True{}, i, q), hq)

def cell.fields.two.top(ty: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Cell.fields(ty, Con{x, Con{y, Nil{}}}, i, r)), Nat.max(Cell.fields.top(ty, Con{x, Con{y, Nil{}}}, i), Out.top(r))):
  match ty:
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      +u = Cd.Exp.next(x, False{}, i)
      +o1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
      +o2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1)
      +eo2 : {Out.top(o2) == Out.top(r) : Nat} =
        Equal.trans(Nat, Out.top(o2), Out.top(o1), Out.top(r),
          put.top(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1),
          put.top(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r))
      +q = Cd.Exp.need(y, True{}, u, o2)
      +hq : Le(Out.top(q), Nat.max(Exp.need.top(y, True{}, u), Out.top(r))) =
        (%eo2 : Le(Out.top(q), Nat.max(Exp.need.top(y, True{}, u), _));
         exp.need.top(y, True{}, u, o2))
      max.chain(Out.top(Cd.Exp.need(x, False{}, i, q)), Exp.need.top(x, False{}, i), Out.top(q), Exp.need.top(y, True{}, u), Out.top(r),
        exp.need.top(x, False{}, i, q), hq)
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      cell.fields.two.other.top(x, y, i, r)
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      cell.fields.two.other.top(x, y, i, r)
    case Nt.Cell.ctor{_, _}:
      cell.fields.two.other.top(x, y, i, r)
    case Nt.Cell.con{}:
      cell.fields.two.other.top(x, y, i, r)
    case Nt.Cell.fun{}:
      cell.fields.two.other.top(x, y, i, r)
    case Nt.Cell.exp{}:
      cell.fields.two.other.top(x, y, i, r)
    case Nt.Cell.frame{}:
      cell.fields.two.other.top(x, y, i, r)

def cell.fields.top(+ty: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Cell.fields(ty, es, i, r)), Nat.max(Cell.fields.top(ty, es, i), Out.top(r))):
  match es:
    case Nil{}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, Nil{}, i, r), r, cell.fields.nil.eq(ty, i, r)) : Le(Out.top(_), Nat.max(Cell.fields.top(ty, Nil{}, i), Out.top(r)))
      %Equal.sym(Nat, Cell.fields.top(ty, Nil{}, i), 0n, cell.fields.top.nil.eq(ty, i)) : Le(Out.top(r), Nat.max(_, Out.top(r)))
      As.max.r(0n, Out.top(r))
    case Con{+x, Nil{}}:
      +es0 : List<&2, Nt.Exp> = Con{x, Nil{}}
      +fp = Cd.Fields.put(es0, 0n, i, r)
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, i, r), Cd.Exps.need(es0, i, fp), cell.fields.one.eq(ty, x, i, r)) : Le(Out.top(_), Nat.max(Cell.fields.top(ty, es0, i), Out.top(r)))
      %Equal.sym(Nat, Cell.fields.top(ty, es0, i), Exps.need.top(es0, i), cell.fields.top.one.eq(ty, x, i)) : Le(Out.top(Cd.Exps.need(es0, i, fp)), Nat.max(_, Out.top(r)))
      %fields.put.top(es0, 0n, i, r) : Le(Out.top(Cd.Exps.need(es0, i, fp)), Nat.max(Exps.need.top(es0, i), _))
      exps.need.top(es0, i, fp)
    case Con{+x, Con{+y, Nil{}}}:
      cell.fields.two.top(ty, x, y, i, r)
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      +fp = Cd.Fields.put(es0, 0n, i, r)
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, i, r), Cd.Exps.need(es0, i, fp), cell.fields.many.eq(ty, x, y, z, rest, i, r)) : Le(Out.top(_), Nat.max(Cell.fields.top(ty, es0, i), Out.top(r)))
      %Equal.sym(Nat, Cell.fields.top(ty, es0, i), Exps.need.top(es0, i), cell.fields.top.many.eq(ty, x, y, z, rest, i)) : Le(Out.top(Cd.Exps.need(es0, i, fp)), Nat.max(_, Out.top(r)))
      %fields.put.top(es0, 0n, i, r) : Le(Out.top(Cd.Exps.need(es0, i, fp)), Nat.max(Exps.need.top(es0, i), _))
      exps.need.top(es0, i, fp)

def cell.put.top(+ty: Nt.Cell, +es: List<&2, Nt.Exp>, +n: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Cell.put(ty, es, n, r)), Nat.max(Nat.max(Cell.fields.top(ty, es, n), 1n+n), Out.top(r))):
  +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ty, False{}, True{})}, n, r)
  max.chain(Out.top(Cd.Cell.fields(ty, es, n, g)), Cell.fields.top(ty, es, n), Out.top(g), 1n+n, Out.top(r),
    cell.fields.top(ty, es, n, g),
    le.eq(Out.top(g), Nat.max(1n+n, Out.top(r)),
      give.top(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ty, False{}, True{})}, n, r)))

def ins.code.top(c: Nt.Ins, +n: Nat, +r: Cd.Out) ->
  Le(Out.top(Cd.Ins.code(c, n, r)), Nat.max(Ins.top(c, n), Out.top(r))):
  match c:
    case Nt.Ins.let{+e, +d}:
      +q = Cd.Ins.code(d, 1n+n, r)
      max.chain(Out.top(Cd.Exp.put(e, n, n, q)), Exp.top(e, n, n), Out.top(q), Ins.top(d, 1n+n), Out.top(r),
        exp.put.top(e, n, n, q), ins.code.top(d, 1n+n, r))
    case Nt.Ins.if{+op, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +m = Cd.Ins.code(b, n, r)
      +h = Cd.Ins.code(a, n, m)
      +st = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +ny = Cd.Exp.need(y, ok, u, st)
      +hh : Le(Out.top(h), Nat.max(Nat.max(Ins.top(a, n), Ins.top(b, n)), Out.top(r))) =
        max.chain(Out.top(h), Ins.top(a, n), Out.top(m), Ins.top(b, n), Out.top(r), ins.code.top(a, n, m), ins.code.top(b, n, r))
      +hst : Le(Out.top(st), Nat.max(Nat.max(Ins.top(a, n), Ins.top(b, n)), Out.top(r))) =
        (%Equal.sym(Nat, Out.top(st), Out.top(h), steps.top(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(_, Nat.max(Nat.max(Ins.top(a, n), Ins.top(b, n)), Out.top(r))); hh)
      +hxy : Le(Out.top(Cd.Exp.need(x, True{}, n, ny)), Nat.max(Nat.max(Exp.need.top(x, True{}, n), Exp.need.top(y, ok, u)), Out.top(st))) =
        max.chain(Out.top(Cd.Exp.need(x, True{}, n, ny)), Exp.need.top(x, True{}, n), Out.top(ny), Exp.need.top(y, ok, u), Out.top(st),
          exp.need.top(x, True{}, n, ny), exp.need.top(y, ok, u, st))
      max.chain(Out.top(Cd.Exp.need(x, True{}, n, ny)), Nat.max(Exp.need.top(x, True{}, n), Exp.need.top(y, ok, u)), Out.top(st), Nat.max(Ins.top(a, n), Ins.top(b, n)), Out.top(r), hxy, hst)
    case Nt.Ins.cell{+t, +es, +d}:
      +q = Cd.Ins.code(d, 1n+n, r)
      max.chain(Out.top(Cd.Cell.put(t, es, n, q)), Nat.max(Cell.fields.top(t, es, n), 1n+n), Out.top(q), Ins.top(d, 1n+n), Out.top(r),
        cell.put.top(t, es, n, q), ins.code.top(d, 1n+n, r))
    case Nt.Ins.call{+u, +es, +d}:
      +q = Cd.Ins.code(d, 1n+n, r)
      max.chain(Out.top(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, n, 0n, n, q)), Call.top(es, n, n), Out.top(q), Ins.top(d, 1n+n), Out.top(r),
        call.put.top(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, n, 0n, n, q), ins.code.top(d, 1n+n, r))
    case Nt.Ins.fix{+op, +x, +y, +a, +f, +es, +d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q = Cd.Ins.code(d, 1n+n, r)
      +p = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q)
      +t0 = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), p)
      +m = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, t0)
      +gm = Cd.Go(Cd.Out.count(q), m)
      +h = Cd.Exp.put(a, n, n, gm)
      +st = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +ny = Cd.Exp.need(y, ok, u, st)
      +et0 : {Out.top(t0) == Out.top(q) : Nat} =
        Equal.trans(Nat, Out.top(t0), Out.top(p), Out.top(q),
          test.top(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), p),
          put.top(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q))
      +hm : Le(Out.top(m), Nat.max(Nat.max(Call.top(es, n, n), Ins.top(d, 1n+n)), Out.top(r))) =
        max.chain(Out.top(m), Call.top(es, n, n), Out.top(t0), Ins.top(d, 1n+n), Out.top(r),
          call.put.top(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, t0),
          (%Equal.sym(Nat, Out.top(t0), Out.top(q), et0) : Le(_, Nat.max(Ins.top(d, 1n+n), Out.top(r))); ins.code.top(d, 1n+n, r)))
      +hgm : Le(Out.top(gm), Nat.max(Nat.max(Call.top(es, n, n), Ins.top(d, 1n+n)), Out.top(r))) =
        (%Equal.sym(Nat, Out.top(gm), Out.top(m), go.top(Cd.Out.count(q), m)) : Le(_, Nat.max(Nat.max(Call.top(es, n, n), Ins.top(d, 1n+n)), Out.top(r))); hm)
      +hh : Le(Out.top(h), Nat.max(Nat.max(Exp.top(a, n, n), Nat.max(Call.top(es, n, n), Ins.top(d, 1n+n))), Out.top(r))) =
        max.chain(Out.top(h), Exp.top(a, n, n), Out.top(gm), Nat.max(Call.top(es, n, n), Ins.top(d, 1n+n)), Out.top(r), exp.put.top(a, n, n, gm), hgm)
      +hst : Le(Out.top(st), Nat.max(Nat.max(Exp.top(a, n, n), Nat.max(Call.top(es, n, n), Ins.top(d, 1n+n))), Out.top(r))) =
        (%Equal.sym(Nat, Out.top(st), Out.top(h), steps.top(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)) : Le(_, Nat.max(Nat.max(Exp.top(a, n, n), Nat.max(Call.top(es, n, n), Ins.top(d, 1n+n))), Out.top(r))); hh)
      +hxy : Le(Out.top(Cd.Exp.need(x, True{}, n, ny)), Nat.max(Nat.max(Exp.need.top(x, True{}, n), Exp.need.top(y, ok, u)), Out.top(st))) =
        max.chain(Out.top(Cd.Exp.need(x, True{}, n, ny)), Exp.need.top(x, True{}, n), Out.top(ny), Exp.need.top(y, ok, u), Out.top(st),
          exp.need.top(x, True{}, n, ny), exp.need.top(y, ok, u, st))
      max.chain(Out.top(Cd.Exp.need(x, True{}, n, ny)), Nat.max(Exp.need.top(x, True{}, n), Exp.need.top(y, ok, u)), Out.top(st),
        Nat.max(Exp.top(a, n, n), Nat.max(Call.top(es, n, n), Ins.top(d, 1n+n))), Out.top(r), hxy, hst)
    case Nt.Ins.store{+a, +i, +e, +d}:
      +u = Cd.Exp.next(a, False{}, n)
      +q = Cd.Ins.code(d, n, r)
      +p = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, q)
      +ne = Cd.Exp.need(e, True{}, u, p)
      +hp : Le(Out.top(p), Nat.max(Ins.top(d, n), Out.top(r))) =
        (%Equal.sym(Nat, Out.top(p), Out.top(q), put.top(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, q)) : Le(_, Nat.max(Ins.top(d, n), Out.top(r)));
         ins.code.top(d, n, r))
      +hae : Le(Out.top(Cd.Exp.need(a, False{}, n, ne)), Nat.max(Nat.max(Exp.need.top(a, False{}, n), Exp.need.top(e, True{}, u)), Out.top(p))) =
        max.chain(Out.top(Cd.Exp.need(a, False{}, n, ne)), Exp.need.top(a, False{}, n), Out.top(ne), Exp.need.top(e, True{}, u), Out.top(p),
          exp.need.top(a, False{}, n, ne), exp.need.top(e, True{}, u, p))
      max.chain(Out.top(Cd.Exp.need(a, False{}, n, ne)), Nat.max(Exp.need.top(a, False{}, n), Exp.need.top(e, True{}, u)), Out.top(p), Ins.top(d, n), Out.top(r), hae, hp)
    case Nt.Ins.set{+i, +e, +d}:
      +q = Cd.Ins.code(d, n, r)
      +p = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), q)
      +hp : Le(Out.top(p), Nat.max(Ins.top(d, n), Out.top(r))) =
        (%Equal.sym(Nat, Out.top(p), Out.top(q), reg.put.top(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), q)) : Le(_, Nat.max(Ins.top(d, n), Out.top(r)));
         ins.code.top(d, n, r))
      max.chain(Out.top(Cd.Exp.need(e, True{}, n, p)), Exp.need.top(e, True{}, n), Out.top(p), Ins.top(d, n), Out.top(r),
        exp.need.top(e, True{}, n, p), hp)
    case Nt.Ins.put{+a, +x, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +q = Cd.Ins.code(d, n, r)
      +p = Cd.Put(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, q)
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
          le.eq(Out.top(g), Nat.max(1n+n, Out.top(ne)), give.top(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, ne)), hne)
      +hax : Le(Out.top(Cd.Exp.need(a, True{}, n, nx)), Nat.max(Nat.max(Exp.need.top(a, True{}, n), Exp.need.top(x, ok, u)), Out.top(g))) =
        max.chain(Out.top(Cd.Exp.need(a, True{}, n, nx)), Exp.need.top(a, True{}, n), Out.top(nx), Exp.need.top(x, ok, u), Out.top(g),
          exp.need.top(a, True{}, n, nx), exp.need.top(x, ok, u, g))
      max.chain(Out.top(Cd.Exp.need(a, True{}, n, nx)), Nat.max(Exp.need.top(a, True{}, n), Exp.need.top(x, ok, u)), Out.top(g),
        Nat.max(1n+n, Nat.max(Exp.need.top(e, True{}, 1n+n), Ins.top(d, n))), Out.top(r), hax, hg)
    case Nt.Ins.grow{+e, +d}:
      +q = Cd.Ins.code(d, 1n+n, r)
      +g = Cd.Grow.put(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, q)
      +h13 : Le(Nat.max(1n+n, 3n+n), 3n+n) =
        As.max.le(1n+n, 3n+n, 3n+n, K.le.succ(1n+n, 2n+n, K.le.succ(1n+n, 1n+n, K.le.refl(1n+n))), K.le.refl(3n+n))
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
          le.eq(Out.top(g), Nat.max(1n+n, Out.top(q)), give.top(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, q)),
          ins.code.top(d, 1n+n, r))
      max.chain(Out.top(Cd.Exp.need(e, True{}, n, g)), Exp.need.top(e, True{}, n), Out.top(g), Nat.max(1n+n, Ins.top(d, 1n+n)), Out.top(r),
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
      +hae : Le(Out.top(Cd.Exp.need(a, True{}, n, ne)), Nat.max(Nat.max(Exp.need.top(a, True{}, n), Exp.need.top(e, ok, u)), Out.top(p))) =
        max.chain(Out.top(Cd.Exp.need(a, True{}, n, ne)), Exp.need.top(a, True{}, n), Out.top(ne), Exp.need.top(e, ok, u), Out.top(p),
          exp.need.top(a, True{}, n, ne), exp.need.top(e, ok, u, p))
      max.chain(Out.top(Cd.Exp.need(a, True{}, n, ne)), Nat.max(Exp.need.top(a, True{}, n), Exp.need.top(e, ok, u)), Out.top(p), Ins.top(d, n), Out.top(r), hae, hp)
    case Nt.Ins.flat_grow{+e, +d}:
      +q = Cd.Ins.code(d, 1n+n, r)
      +g = Cd.Grow.put(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, q)
      +h13 : Le(Nat.max(1n+n, 3n+n), 3n+n) =
        As.max.le(1n+n, 3n+n, 3n+n, K.le.succ(1n+n, 2n+n, K.le.succ(1n+n, 1n+n, K.le.refl(1n+n))), K.le.refl(3n+n))
      +hg0 : Le(Out.top(g), Nat.max(3n+n, Out.top(q))) =
        max.up(Out.top(g), Nat.max(1n+n, 3n+n), 3n+n, Out.top(q), grow.put.top(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, q), h13)
      +hg : Le(Out.top(g), Nat.max(Nat.max(3n+n, Ins.top(d, 1n+n)), Out.top(r))) =
        max.chain(Out.top(g), 3n+n, Out.top(q), Ins.top(d, 1n+n), Out.top(r), hg0, ins.code.top(d, 1n+n, r))
      max.chain(Out.top(Cd.Exp.need(e, False{}, n, g)), Exp.need.top(e, False{}, n), Out.top(g), Nat.max(3n+n, Ins.top(d, 1n+n)), Out.top(r),
        exp.need.top(e, False{}, n, g), hg)
    case Nt.Ins.jump{+f, +es}:
      jump.put.top(es, Cd.Word32.fn{f}, 0n, n, r)
    case Nt.Ins.goto{+e, +es}:
      goto.put.top(es, e, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r)
    case Nt.Ins.ret{+e}:
      +p = Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r)
      %put.top(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r) : Le(Out.top(Cd.Exp.need(e, True{}, n, p)), Nat.max(Exp.need.top(e, True{}, n), _))
      exp.need.top(e, True{}, n, p)
    case Nt.Ins.trap{}:
      max.eq_r(Out.top(Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)), Out.top(r), 0n,
        host.put.top(6, Cd.Ref.any{}, Cd.Ref.any{}, r))

def out.body.top(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> {Body.top(Cd.Out.body(o, f, k)) == Out.top(o) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def fun.body.top(f: Nt.Fun) -> Le(Body.top(Cd.Fun.body(f)), Fun.top(f)):
  match f:
    case Nt.Fun{+g, +n, +c}:
      +o = Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})
      %Equal.sym(Nat, Body.top(Cd.Out.body(o, g, n)), Out.top(o), out.body.top(o, g, n)) : Le(_, Nat.max(Ins.top(c, n), n))
      ins.code.top(c, n, Cd.Out{0, n, Nil{}})

def bodies.top.con(b: Cd.Body, +rest: List<&2, Cd.Body>, +m: Nat) ->
  {Lk.Bodies.top(Con{b, rest}, m) == Lk.Bodies.top(rest, Nat.max(Body.top(b), m)) : Nat}:
  match b:
    case Cd.Body{_, _, _, _}:
      {==}

def funs.top.le(fs: List<&2, Nt.Fun>, +m1: Nat, +m2: Nat, hm: Le(m1, m2)) ->
  Le(Lk.Bodies.top(Ls.Funs.bodies(fs, Nil{}), m1), Funs.top(fs, m2)):
  match fs:
    case Nil{}:
      hm
    case Con{+f, +rest}:
      %Equal.sym(Nat, Lk.Bodies.top(Con{Cd.Fun.body(f), Ls.Funs.bodies(rest, Nil{})}, m1),
        Lk.Bodies.top(Ls.Funs.bodies(rest, Nil{}), Nat.max(Body.top(Cd.Fun.body(f)), m1)),
        bodies.top.con(Cd.Fun.body(f), Ls.Funs.bodies(rest, Nil{}), m1)) : Le(_, Funs.top(rest, Nat.max(Fun.top(f), m2)))
      funs.top.le(rest, Nat.max(Body.top(Cd.Fun.body(f)), m1), Nat.max(Fun.top(f), m2),
        As.max.two(Body.top(Cd.Fun.body(f)), m1, Fun.top(f), m2, fun.body.top(f), hm))

def rt.top.ast(+y: Rt.Layout) -> {Nat.is_le(Funs.top(Rt.Runtime.funs.of(y), 0n), 328n) == True{} : Bool}:
  {==}

def rt.top.le(+y: Rt.Layout) ->
  {Nat.is_le(Lk.Bodies.top(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{}), 0n), 328n) == True{} : Bool}:
  K.le.trans(Lk.Bodies.top(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{}), 0n), Funs.top(Rt.Runtime.funs.of(y), 0n), 328n,
    funs.top.le(Rt.Runtime.funs.of(y), 0n, 0n, {==}), rt.top.ast(y))

# Part 2: Parametric Word32 predicate preservation (AllW32 -> AllIns -> AllBody)
# ------------------------------------------------------------------------------

def AllW32(w: Cd.Word32, PF: Nt.Fn -> Data, PL: List<&2, Word(8n)> -> Data) -> Data:
  match w:
    case Cd.Word32.k{_}:
      Unit
    case Cd.Word32.fn{f}:
      PF(f)
    case Cd.Word32.label{k}:
      PL(k)
    case Cd.Word32.high{k, _}:
      PL(k)

def AllWs(ws: List<&2, Cd.Word32>, PF: Nt.Fn -> Data, PL: List<&2, Word(8n)> -> Data) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{w, rest}:
      K.P2(AllW32(w, PF, PL), AllWs(rest, PF, PL))

def AllRef(r: Cd.Ref, PF: Nt.Fn -> Data, PL: List<&2, Word(8n)> -> Data) -> Data:
  match r:
    case Cd.Ref.const{lo, hi}:
      K.P2(AllW32(lo, PF, PL), AllW32(hi, PF, PL))
    case _:
      Unit

def AllMode(m: Cd.Mode, PF: Nt.Fn -> Data, PL: List<&2, Word(8n)> -> Data) -> Data:
  match m:
    case Cd.Mode{_, _, _, ks}:
      AllWs(ks, PF, PL)

def AllInstr(i: Cd.Instr, PF: Nt.Fn -> Data, PL: List<&2, Word(8n)> -> Data) -> Data:
  match i:
    case Cd.Instr{_, x, y, _, d}:
      K.P2(AllRef(x, PF, PL), K.P2(AllRef(y, PF, PL), AllW32(d, PF, PL)))

def AllInstrs(xs: List<&2, Cd.Instr>, PF: Nt.Fn -> Data, PL: List<&2, Word(8n)> -> Data) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{i, rest}:
      K.P2(AllInstr(i, PF, PL), AllInstrs(rest, PF, PL))

def AllOut(o: Cd.Out, PF: Nt.Fn -> Data, PL: List<&2, Word(8n)> -> Data) -> Data:
  match o:
    case Cd.Out{_, _, xs}:
      AllInstrs(xs, PF, PL)

def ws_all.app(xs: List<&2, Cd.Word32>, +ys: List<&2, Cd.Word32>, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hx: AllWs(xs, PF, PL), hy: AllWs(ys, PF, PL)) -> AllWs(List.append(&2, Cd.Word32, xs, ys), PF, PL):
  match xs hx:
    case Nil{} _:
      hy
    case Con{_, +rest} Tuple{hw, hr}:
      (hw, ws_all.app(rest, ys, PF, PL, hr, hy))

def ws_all.rev_go(xs: List<&2, Cd.Word32>, +acc: List<&2, Cd.Word32>, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hx: AllWs(xs, PF, PL), ha: AllWs(acc, PF, PL)) -> AllWs(List.reverse.go(&2, Cd.Word32, xs, acc), PF, PL):
  match xs hx:
    case Nil{} _:
      ha
    case Con{+w, +rest} Tuple{hw, hr}:
      ws_all.rev_go(rest, Con{w, acc}, PF, PL, hr, (hw, ha))

def ref_mode.all(r: Cd.Ref, +at: U32, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, h: AllRef(r, PF, PL)) -> AllMode(Cd.Ref.mode(r, at), PF, PL):
  match r h:
    case Cd.Ref.const{_, _} Tuple{hlo, hhi}:
      (hlo, (hhi, Unit{}))
    case Cd.Ref.local{_} _:
      Unit{}
    case Cd.Ref.cell{_, _} _:
      Unit{}
    case Cd.Ref.reg{_} _:
      Unit{}
    case Cd.Ref.any{} _:
      Unit{}

def mode_words.all(m: Cd.Mode, +r: List<&2, Cd.Word32>, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hm: AllMode(m, PF, PL), hr: AllWs(r, PF, PL)) -> AllWs(Cd.Mode.words(m, r), PF, PL):
  match m hm:
    case Cd.Mode{_, _, _, +ks} hks:
      ws_all.app(ks, r, PF, PL, hks, hr)

def modes_instr.all(x: Cd.Mode, y: Cd.Mode, +o: U32, +e: U32, +d: Cd.Word32, +r: List<&2, Cd.Word32>, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hd: AllW32(d, PF, PL), hr: AllWs(r, PF, PL)) -> AllWs(Cd.Modes.instr(x, y, o, e, d, r), PF, PL):
  match x y:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _}:
      (Unit{}, (Unit{}, (Unit{}, (hd, hr))))

def instrs_words.all(xs: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hx: AllInstrs(xs, PF, PL), hk: AllWs(ks, PF, PL)) -> AllWs(Cd.Instrs.words(xs, at, ks), PF, PL):
  match xs hx:
    case Nil{} _:
      ws_all.rev_go(ks, Nil{}, PF, PL, hk, Unit{})
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest} Tuple{Tuple{hrx, Tuple{hry, hd}}, hrest}:
      +m = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(m))
      +l = Cd.Ref.mode(y, a2)
      +mw = Cd.Mode.words(m, Cd.Mode.words(l, Nil{}))
      +ks2 = List.reverse.go(&2, Cd.Word32, mw, ks)
      +hmw : AllWs(mw, PF, PL) = mode_words.all(m, Cd.Mode.words(l, Nil{}), PF, PL, ref_mode.all(x, at, PF, PL, hrx), mode_words.all(l, Nil{}, PF, PL, ref_mode.all(y, a2, PF, PL, hry), Unit{}))
      modes_instr.all(m, l, Ma.Op.number(o), e, d, Cd.Instrs.words(rest, U32.sub(U32.add(a2, Cd.Mode.size(l)), 4), ks2), PF, PL, hd,
        instrs_words.all(rest, U32.sub(U32.add(a2, Cd.Mode.size(l)), 4), ks2, PF, PL, hrest, ws_all.rev_go(mw, ks, PF, PL, hmw, hk)))

def AllCell(t: Nt.Cell, PL: List<&2, Word(8n)> -> Data) -> Data:
  match t:
    case Nt.Cell.ctor{k, _}:
      PL(k)
    case _:
      Unit

def AllWd(w: Nt.Wd, PF: Nt.Fn -> Data, PL: List<&2, Word(8n)> -> Data) -> Data:
  match w:
    case Nt.Wd.ptr{t, _, _, _}:
      AllCell(t, PL)
    case Nt.Wd.ctor{k}:
      PL(k)
    case Nt.Wd.odd{k}:
      PL(k)
    case Nt.Wd.lab{k}:
      PL(k)
    case Nt.Wd.fun{f}:
      PF(f)
    case Nt.Wd.exp{f}:
      PF(f)
    case Nt.Wd.hdr{_, f}:
      PF(f)
    case _:
      Unit

def AllTest(o: Nt.Test, PL: List<&2, Word(8n)> -> Data) -> Data:
  match o:
    case Nt.Test.ctor{k}:
      PL(k)
    case Nt.Test.exact{k, _}:
      PL(k)
    case Nt.Test.lab{k}:
      PL(k)
    case _:
      Unit

def AllExp(e: Nt.Exp, PF: Nt.Fn -> Data, PL: List<&2, Word(8n)> -> Data) -> Data:
  match e:
    case Nt.Exp.imm{w}:
      AllWd(w, PF, PL)
    case Nt.Exp.load{x, _}:
      AllExp(x, PF, PL)
    case Nt.Exp.field{_, x, _}:
      AllExp(x, PF, PL)
    case Nt.Exp.byte{x, y}:
      K.P2(AllExp(x, PF, PL), AllExp(y, PF, PL))
    case Nt.Exp.op{_, x, y}:
      K.P2(AllExp(x, PF, PL), AllExp(y, PF, PL))
    case Nt.Exp.if{o, x, y, a, b}:
      K.P2(AllTest(o, PL), K.P2(AllExp(x, PF, PL), K.P2(AllExp(y, PF, PL), K.P2(AllExp(a, PF, PL), AllExp(b, PF, PL)))))
    case _:
      Unit

def AllExps(es: List<&2, Nt.Exp>, PF: Nt.Fn -> Data, PL: List<&2, Word(8n)> -> Data) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{e, rest}:
      K.P2(AllExp(e, PF, PL), AllExps(rest, PF, PL))

def AllIns(c: Nt.Ins, PF: Nt.Fn -> Data, PL: List<&2, Word(8n)> -> Data) -> Data:
  match c:
    case Nt.Ins.let{e, d}:
      K.P2(AllExp(e, PF, PL), AllIns(d, PF, PL))
    case Nt.Ins.if{o, x, y, a, b}:
      K.P2(AllTest(o, PL), K.P2(AllExp(x, PF, PL), K.P2(AllExp(y, PF, PL), K.P2(AllIns(a, PF, PL), AllIns(b, PF, PL)))))
    case Nt.Ins.cell{t, es, d}:
      K.P2(AllCell(t, PL), K.P2(AllExps(es, PF, PL), AllIns(d, PF, PL)))
    case Nt.Ins.call{u, es, d}:
      K.P2(PF(Nt.Fn.rt{u}), K.P2(AllExps(es, PF, PL), AllIns(d, PF, PL)))
    case Nt.Ins.fix{o, x, y, a, f, es, d}:
      K.P2(AllTest(o, PL), K.P2(AllExp(x, PF, PL), K.P2(AllExp(y, PF, PL), K.P2(AllExp(a, PF, PL), K.P2(PF(Nt.Fn.rt{f}), K.P2(AllExps(es, PF, PL), AllIns(d, PF, PL)))))))
    case Nt.Ins.store{a, _, e, d}:
      K.P2(AllExp(a, PF, PL), K.P2(AllExp(e, PF, PL), AllIns(d, PF, PL)))
    case Nt.Ins.set{_, e, d}:
      K.P2(AllExp(e, PF, PL), AllIns(d, PF, PL))
    case Nt.Ins.put{a, x, e, d}:
      K.P2(AllExp(a, PF, PL), K.P2(AllExp(x, PF, PL), K.P2(AllExp(e, PF, PL), AllIns(d, PF, PL))))
    case Nt.Ins.grow{e, d}:
      K.P2(AllExp(e, PF, PL), AllIns(d, PF, PL))
    case Nt.Ins.flat_get{e, d}:
      K.P2(AllExp(e, PF, PL), AllIns(d, PF, PL))
    case Nt.Ins.flat_set{a, e, d}:
      K.P2(AllExp(a, PF, PL), K.P2(AllExp(e, PF, PL), AllIns(d, PF, PL)))
    case Nt.Ins.flat_grow{e, d}:
      K.P2(AllExp(e, PF, PL), AllIns(d, PF, PL))
    case Nt.Ins.jump{f, es}:
      K.P2(PF(f), AllExps(es, PF, PL))
    case Nt.Ins.goto{e, es}:
      K.P2(AllExp(e, PF, PL), AllExps(es, PF, PL))
    case Nt.Ins.ret{e}:
      AllExp(e, PF, PL)
    case Nt.Ins.trap{}:
      Unit

def AllFun(f: Nt.Fun, PF: Nt.Fn -> Data, PL: List<&2, Word(8n)> -> Data) -> Data:
  match f:
    case Nt.Fun{_, _, c}:
      AllIns(c, PF, PL)

def AllBody(b: Cd.Body, PF: Nt.Fn -> Data, PL: List<&2, Word(8n)> -> Data) -> Data:
  match b:
    case Cd.Body{_, _, _, ws}:
      AllWs(ws, PF, PL)

def out.ins.all(o: Cd.Out, +i: Cd.Instr, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, hi: AllInstr(i, PF, PL), ho: AllOut(o, PF, PL)) ->
  AllOut(Cd.Out.ins(o, i), PF, PL):
  match o ho:
    case Cd.Out{_, _, _} hxs:
      (hi, hxs)

def out.uses.all(o: Cd.Out, +d: Nat, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, ho: AllOut(o, PF, PL)) -> AllOut(Cd.Out.uses(o, d), PF, PL):
  match o ho:
    case Cd.Out{_, _, _} hxs:
      hxs

def put.all(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hx: AllRef(x, PF, PL), hy: AllRef(y, PF, PL), hr: AllOut(r, PF, PL)) -> AllOut(Cd.Put(o, x, y, d, r), PF, PL):
  out.ins.all(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}, PF, PL, (hx, (hy, Unit{})), hr)

def give.all(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hx: AllRef(x, PF, PL), hy: AllRef(y, PF, PL), hr: AllOut(r, PF, PL)) -> AllOut(Cd.Give(o, x, y, d, r), PF, PL):
  out.uses.all(Cd.Put(o, x, y, d, r), d, PF, PL, put.all(o, x, y, d, r, PF, PL, hx, hy, hr))

def test.all(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hx: AllRef(x, PF, PL), hy: AllRef(y, PF, PL), hr: AllOut(r, PF, PL)) -> AllOut(Cd.Test(o, x, y, k, r), PF, PL):
  out.ins.all(r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)}, PF, PL, (hx, (hy, Unit{})), hr)

def go.all(+k: U32, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, hr: AllOut(r, PF, PL)) -> AllOut(Cd.Go(k, r), PF, PL):
  out.ins.all(r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k, r)}, PF, PL, (Unit{}, (Unit{}, Unit{})), hr)

def last.all(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hx: AllRef(x, PF, PL), hy: AllRef(y, PF, PL), hd: AllW32(d, PF, PL), hr: AllOut(r, PF, PL)) -> AllOut(Cd.Last(o, x, y, i, d, r), PF, PL):
  out.ins.all(r, Cd.Instr{o, x, y, U32.from_nat(i), d}, PF, PL, (hx, (hy, hd)), hr)

def host.all(+s: U32, +x: Cd.Ref, +y: Cd.Ref, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hx: AllRef(x, PF, PL), hy: AllRef(y, PF, PL), hr: AllOut(r, PF, PL)) -> AllOut(Cd.Host.put(s, x, y, r), PF, PL):
  out.ins.all(r, Cd.Instr{Ma.Op.host{}, x, y, 0, Cd.Word32.k{s}}, PF, PL, (hx, (hy, Unit{})), hr)

def reg.all(+i: U32, +x: Cd.Ref, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hx: AllRef(x, PF, PL), hr: AllOut(r, PF, PL)) -> AllOut(Cd.Reg.put(i, x, r), PF, PL):
  out.ins.all(r, Cd.Instr{Ma.Op.set{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{i}}, PF, PL, (hx, (Unit{}, Unit{})), hr)

def ptr.high.all(t: Nt.Cell, +d: Bool, +u: Bool, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  ht: AllCell(t, PL)) -> AllW32(Cd.Ptr.high(t, d, u), PF, PL):
  match t ht:
    case Nt.Cell.ctor{_, _} hk:
      hk
    case Nt.Cell.pair{_} _:
      Unit{}
    case Nt.Cell.con{} _:
      Unit{}
    case Nt.Cell.fun{} _:
      Unit{}
    case Nt.Cell.exp{} _:
      Unit{}
    case Nt.Cell.frame{} _:
      Unit{}

def wd.ref.all(w: Nt.Wd, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hw: AllWd(w, PF, PL)) -> AllRef(Cd.Wd.ref(w), PF, PL):
  match w hw:
    case Nt.Wd.ptr{+t, +d, _, +u} ht:
      (Unit{}, ptr.high.all(t, d, u, PF, PL, ht))
    case Nt.Wd.ctor{_} hk:
      (Unit{}, hk)
    case Nt.Wd.odd{_} hk:
      (Unit{}, hk)
    case Nt.Wd.lab{_} hk:
      (hk, Unit{})
    case Nt.Wd.rfl{} _:
      (Unit{}, Unit{})
    case Nt.Wd.opq{} _:
      (Unit{}, Unit{})
    case Nt.Wd.nil{} _:
      (Unit{}, Unit{})
    case Nt.Wd.nat{_} _:
      (Unit{}, Unit{})
    case Nt.Wd.word{_, _} _:
      (Unit{}, Unit{})
    case Nt.Wd.u32{_} _:
      (Unit{}, Unit{})
    case Nt.Wd.fun{_} hf:
      (hf, Unit{})
    case Nt.Wd.exp{_} hf:
      (hf, Unit{})
    case Nt.Wd.none{} _:
      (Unit{}, Unit{})
    case Nt.Wd.hdr{_, _} hf:
      (hf, Unit{})
    case Nt.Wd.fwd{_} _:
      (Unit{}, Unit{})
    case Nt.Wd.adr{_} _:
      (Unit{}, Unit{})
    case Nt.Wd.num{_} _:
      (Unit{}, Unit{})
    case Nt.Wd.slot{_, _} _:
      (Unit{}, Unit{})
    case Nt.Wd.arr{_, _, _, _} _:
      (Unit{}, Unit{})
    case Nt.Wd.flat{_, _} _:
      (Unit{}, Unit{})
    case Nt.Wd.raw{_} _:
      (Unit{}, Unit{})

def AllStep(s: Cd.Step, PF: Nt.Fn -> Data, PL: List<&2, Word(8n)> -> Data) -> Data:
  match s:
    case Cd.Step.need{_, x, y}:
      K.P2(AllRef(x, PF, PL), AllRef(y, PF, PL))
    case Cd.Step.hit{_, x, y}:
      K.P2(AllRef(x, PF, PL), AllRef(y, PF, PL))

def AllSteps(ss: List<&2, Cd.Step>, PF: Nt.Fn -> Data, PL: List<&2, Word(8n)> -> Data) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{s, rest}:
      K.P2(AllStep(s, PF, PL), AllSteps(rest, PF, PL))

def steps.app.all(xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hx: AllSteps(xs, PF, PL), hy: AllSteps(ys, PF, PL)) -> AllSteps(List.append(&2, Cd.Step, xs, ys), PF, PL):
  match xs hx:
    case Nil{} _:
      hy
    case Con{_, +rest} Tuple{hs, hr}:
      (hs, steps.app.all(rest, ys, PF, PL, hr, hy))

def special.is.all(s: Nt.Special, +x: Cd.Ref, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, hx: AllRef(x, PF, PL)) -> AllSteps(Cd.Special.is(s, x), PF, PL):
  match s:
    case Nt.Special.zero{}:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Special.succ{}:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Special.wnil{}:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Special.wcon{}:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Special.u32{}:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Special.none{}:
      Unit{}

def pick.steps.all(b: Bool, +xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hx: AllSteps(xs, PF, PL), hy: AllSteps(ys, PF, PL)) -> AllSteps(Bool.pick(List<&2, Cd.Step>, b, xs, ys), PF, PL):
  match b:
    case True{}:
      hx
    case False{}:
      hy

def pick.step.all(b: Bool, +x: Cd.Step, +y: Cd.Step, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hx: AllStep(x, PF, PL), hy: AllStep(y, PF, PL)) -> AllStep(Bool.pick(Cd.Step, b, x, y), PF, PL):
  match b:
    case True{}:
      hx
    case False{}:
      hy

def count.is.all(n: Nat, +x: Cd.Ref, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, +hx: AllRef(x, PF, PL)) -> AllSteps(Cd.Count.is(n, x), PF, PL):
  match n:
    case 0n:
      ((hx, (Unit{}, Unit{})), Unit{})
    case 1n+(+p):
      pick.steps.all(Nat.is_lt(p, 15n), [Cd.Step.need{Ma.Op.high{}, x, Cd.Const(47, U32.or(32, U32.from_nat(1n+p)))}], Cd.Never(x), PF, PL,
        ((hx, (Unit{}, Unit{})), Unit{}), ((hx, (Unit{}, Unit{})), Unit{}))

def fields.is.non.all(+s0: Nt.Special, +n: Nat, +x: Cd.Ref, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, +hx: AllRef(x, PF, PL)) ->
  AllSteps(Con{Bool.pick(Cd.Step, Nat.is_eq(Cd.Special.count(s0), n), Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()}), Cd.Count.is(n, x)}, PF, PL):
  (pick.step.all(Nat.is_eq(Cd.Special.count(s0), n), Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()}, PF, PL,
     (hx, (Unit{}, Unit{})), (hx, (Unit{}, Unit{}))), count.is.all(n, x, PF, PL, hx))

def fields.is.all(s: Nt.Special, +n: Nat, +x: Cd.Ref, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, +hx: AllRef(x, PF, PL)) -> AllSteps(Cd.Fields.is(s, n, x), PF, PL):
  match s:
    case Nt.Special.none{}:
      count.is.all(n, x, PF, PL, hx)
    case Nt.Special.zero{}:
      fields.is.non.all(Nt.Special.zero{}, n, x, PF, PL, hx)
    case Nt.Special.succ{}:
      fields.is.non.all(Nt.Special.succ{}, n, x, PF, PL, hx)
    case Nt.Special.wnil{}:
      fields.is.non.all(Nt.Special.wnil{}, n, x, PF, PL, hx)
    case Nt.Special.wcon{}:
      fields.is.non.all(Nt.Special.wcon{}, n, x, PF, PL, hx)
    case Nt.Special.u32{}:
      fields.is.non.all(Nt.Special.u32{}, n, x, PF, PL, hx)

def rel.steps.all(r: Nt.Rel, +x: Cd.Ref, +y: Cd.Ref, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, hx: AllRef(x, PF, PL), hy: AllRef(y, PF, PL)) -> AllSteps(Cd.Rel.steps(r, x, y), PF, PL):
  match r:
    case Nt.Rel.eq{}:
      ((hx, hy), Unit{})
    case Nt.Rel.lt{}:
      ((hx, hy), Unit{})
    case Nt.Rel.bit{}:
      ((hx, (Unit{}, Unit{})), Unit{})

def cell.is.all(n: Nat, +k: List<&2, Word(8n)>, +x: Cd.Ref, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hk: PL(k), +hx: AllRef(x, PF, PL)) -> AllSteps(Cd.Cell.is(n, k, x), PF, PL):
  match n:
    case 0n:
      ((hx, (Unit{}, hk)), Unit{})
    case 1n+(+p):
      pick.steps.all(Nat.is_lt(p, 15n), [Cd.Step.need{Ma.Op.high{}, x, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}}], Cd.Never(x), PF, PL,
        ((hx, (Unit{}, hk)), Unit{}), ((hx, (Unit{}, Unit{})), Unit{}))

def test.steps.all(o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  ho: AllTest(o, PL), +hx: AllRef(x, PF, PL), +hy: AllRef(y, PF, PL)) -> AllSteps(Cd.Test.steps(o, x, y), PF, PL):
  match o ho:
    case Nt.Test.eq{} _:
      ((hx, hy), Unit{})
    case Nt.Test.lt{} _:
      ((hx, hy), Unit{})
    case Nt.Test.is_ctor{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.ctor{+k} hk:
      steps.app.all(Cd.Special.is(Nt.Special.of(k), x), [Cd.Step.need{Ma.Op.kind{}, x, Cd.Label(k)}], PF, PL,
        special.is.all(Nt.Special.of(k), x, PF, PL, hx), ((hx, (hk, Unit{})), Unit{}))
    case Nt.Test.count{+k, +n} _:
      fields.is.all(Nt.Special.of(k), n, x, PF, PL, hx)
    case Nt.Test.exact{+k, +n} hk:
      +s = Nt.Special.of(k)
      steps.app.all(Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(s), n), Cd.Special.is(s, x), Nil{}), Cd.Cell.is(n, k, x), PF, PL,
        pick.steps.all(Nat.is_eq(Cd.Special.count(s), n), Cd.Special.is(s, x), Nil{}, PF, PL, special.is.all(s, x, PF, PL, hx), Unit{}),
        cell.is.all(n, k, x, PF, PL, hk, hx))
    case Nt.Test.is_pair{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.pair{_} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.live{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.fun{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.exp{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.is_lab{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.lab{_} hk:
      ((hx, (hk, Unit{})), Unit{})
    case Nt.Test.same{} _:
      ((hx, hy), Unit{})
    case Nt.Test.rfl{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.nil{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.con{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.none{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.small{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.bits{} _:
      ((hx, (Unit{}, Unit{})), ((hy, (Unit{}, Unit{})), Unit{}))
    case Nt.Test.num{_} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.rel{+r} _:
      rel.steps.all(r, x, y, PF, PL, hx, hy)
    case Nt.Test.ptr{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.data{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.fwd{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.arr{} _:
      ((hx, (Unit{}, Unit{})), Unit{})
    case Nt.Test.unique{} _:
      ((hx, (Unit{}, Unit{})), Unit{})

def steps.put.all(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hs: AllSteps(ss, PF, PL), hr: AllOut(r, PF, PL)) -> AllOut(Cd.Steps.put(ss, h, k, r), PF, PL):
  match ss hs:
    case Nil{} _:
      hr
    case Con{Cd.Step.need{+o, +x, +y}, +rest} Tuple{Tuple{hx, hy}, hrest}:
      test.all(o, x, y, k, Cd.Steps.put(rest, h, k, r), PF, PL, hx, hy, steps.put.all(rest, h, k, r, PF, PL, hrest, hr))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest} Tuple{Tuple{hx, hy}, hrest}:
      test.all(Ma.Op.no{o}, x, y, h, Cd.Steps.put(rest, h, k, r), PF, PL, hx, hy, steps.put.all(rest, h, k, r, PF, PL, hrest, hr))

def AllCalc(c: Cd.Calc, PF: Nt.Fn -> Data, PL: List<&2, Word(8n)> -> Data) -> Data:
  match c:
    case Cd.Calc{_, x, y}:
      K.P2(AllRef(x, PF, PL), AllRef(y, PF, PL))
    case Cd.Calc.two{_, x, y, _, z}:
      K.P2(AllRef(x, PF, PL), K.P2(AllRef(y, PF, PL), AllRef(z, PF, PL)))

def prim.calc.all(p: Nt.Prim, +x: Cd.Ref, +y: Cd.Ref, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, +hx: AllRef(x, PF, PL), +hy: AllRef(y, PF, PL)) -> AllCalc(Cd.Prim.calc(p, x, y), PF, PL):
  match p:
    case Nt.Prim.nat_add{}:
      (hx, hy)
    case Nt.Prim.nat_sub{}:
      (hx, hy)
    case Nt.Prim.nat_mul{}:
      (hx, hy)
    case Nt.Prim.nat_double{}:
      (hx, hx)
    case Nt.Prim.nat_pred{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.nat_div{}:
      (hx, hy)
    case Nt.Prim.nat_mod{}:
      (hx, hy)
    case Nt.Prim.u32_add{}:
      (hx, hy)
    case Nt.Prim.u32_sub{}:
      (hx, hy)
    case Nt.Prim.u32_mul{}:
      (hx, hy)
    case Nt.Prim.u32_div{}:
      (hx, hy)
    case Nt.Prim.u32_mod{}:
      (hx, hy)
    case Nt.Prim.u32_and{}:
      (hx, hy)
    case Nt.Prim.u32_or{}:
      (hx, hy)
    case Nt.Prim.u32_xor{}:
      (hx, hy)
    case Nt.Prim.u32_not{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.u32_inc{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.u32_shl{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.u32_shr{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.u32_shln{}:
      (hx, hy)
    case Nt.Prim.u32_shrn{}:
      (hx, hy)
    case Nt.Prim.u32_to_nat{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.u32_count{_}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.u32_from_nat{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.u32_fit{_}:
      (hx, ((Unit{}, Unit{}), (Unit{}, Unit{})))
    case Nt.Prim.word_u32{_}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.word_nat{_}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.u32_word{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.word_tail{_}:
      (hx, (Unit{}, Unit{}))
    case Nt.Prim.f32{_}:
      (hx, hy)

def op.calc.all(o: Nt.Op, +x: Cd.Ref, +y: Cd.Ref, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, +hx: AllRef(x, PF, PL), +hy: AllRef(y, PF, PL)) -> AllCalc(Cd.Op.calc(o, x, y), PF, PL):
  match o:
    case Nt.Op.q1{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.succ{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.cons{}:
      (hx, hy)
    case Nt.Op.snoc{}:
      (hx, hy)
    case Nt.Op.to_u32{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.label{}:
      (hx, Unit{})
    case Nt.Op.build{}:
      (hx, hy)
    case Nt.Op.odd{}:
      (hx, Unit{})
    case Nt.Op.data{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.prim{+p}:
      prim.calc.all(p, x, y, PF, PL, hx, hy)
    case Nt.Op.move{}:
      (hx, hy)
    case Nt.Op.adr{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.fwd{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.size{}:
      (hx, hy)
    case Nt.Op.plus{}:
      (hx, hy)
    case Nt.Op.minus{}:
      (hx, hy)
    case Nt.Op.at{}:
      (hx, hy)
    case Nt.Op.span{}:
      (hx, hy)
    case Nt.Op.add{}:
      (hx, hy)
    case Nt.Op.sub{}:
      (hx, hy)
    case Nt.Op.half{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.words{}:
      (hx, Unit{})
    case Nt.Op.slot{}:
      (hx, hy)
    case Nt.Op.left{}:
      (hx, Unit{})
    case Nt.Op.right{}:
      (hx, Unit{})
    case Nt.Op.from{}:
      (hx, Unit{})
    case Nt.Op.count{}:
      (hx, Unit{})
    case Nt.Op.arr{}:
      (hx, hy)
    case Nt.Op.num{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.mul{}:
      (hx, hy)
    case Nt.Op.u32_of_num{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.share{}:
      (hx, (Unit{}, Unit{}))
    case Nt.Op.keep{}:
      (hx, hy)
    case Nt.Op.own{}:
      (hx, hy)
    case Nt.Op.fresh{}:
      (hx, (Unit{}, Unit{}))

def calc.put.all(c: Cd.Calc, +d: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, hc: AllCalc(c, PF, PL), hr: AllOut(r, PF, PL)) -> AllOut(Cd.Calc.put(c, d, r), PF, PL):
  match c hc:
    case Cd.Calc{+o, +x, +y} Tuple{hx, hy}:
      give.all(o, x, y, d, r, PF, PL, hx, hy, hr)
    case Cd.Calc.two{+o, +x, +y, +p, +z} Tuple{hx, Tuple{hy, hz}}:
      give.all(o, x, y, d, Cd.Give(p, Cd.Ref.local{d}, z, d, r), PF, PL, hx, hy, give.all(p, Cd.Ref.local{d}, z, d, r, PF, PL, Unit{}, hz, hr))

def special.field.all(s: Nt.Special, i: Nat, +x: Cd.Ref, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, hx: AllRef(x, PF, PL)) -> AllCalc(Cd.Special.field(s, i, x), PF, PL):
  match s i:
    case Nt.Special.succ{} _:
      (hx, (Unit{}, Unit{}))
    case Nt.Special.wcon{} 0n:
      (hx, Unit{})
    case Nt.Special.wcon{} 1n+_:
      (hx, (Unit{}, Unit{}))
    case Nt.Special.zero{} _:
      (hx, (Unit{}, Unit{}))
    case Nt.Special.wnil{} _:
      (hx, (Unit{}, Unit{}))
    case Nt.Special.u32{} _:
      (hx, (Unit{}, Unit{}))
    case Nt.Special.none{} _:
      (hx, (Unit{}, Unit{}))

def field.put.non.all(+s0: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, +hx: AllRef(x, PF, PL), hr: AllOut(r, PF, PL)) ->
  AllOut(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)),
    Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r)))), PF, PL):
  +cell = Cd.Load.put(x, i, d, r)
  test.all(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), cell)), PF, PL,
    hx, (Unit{}, Unit{}), calc.put.all(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), cell), PF, PL,
      special.field.all(s0, i, x, PF, PL, hx), go.all(Cd.Out.count(r), cell, PF, PL, give.all(Ma.Op.load{}, x, Cd.Num(i), d, r, PF, PL, hx, (Unit{}, Unit{}), hr))))

def field.put.all(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, +hx: AllRef(x, PF, PL), hr: AllOut(r, PF, PL)) ->
  AllOut(Cd.Field.put(s, i, x, d, r), PF, PL):
  match s:
    case Nt.Special.none{}:
      give.all(Ma.Op.load{}, x, Cd.Num(i), d, r, PF, PL, hx, (Unit{}, Unit{}), hr)
    case Nt.Special.zero{}:
      field.put.non.all(Nt.Special.zero{}, i, x, d, r, PF, PL, hx, hr)
    case Nt.Special.succ{}:
      field.put.non.all(Nt.Special.succ{}, i, x, d, r, PF, PL, hx, hr)
    case Nt.Special.wnil{}:
      field.put.non.all(Nt.Special.wnil{}, i, x, d, r, PF, PL, hx, hr)
    case Nt.Special.wcon{}:
      field.put.non.all(Nt.Special.wcon{}, i, x, d, r, PF, PL, hx, hr)
    case Nt.Special.u32{}:
      field.put.non.all(Nt.Special.u32{}, i, x, d, r, PF, PL, hx, hr)

def load.ref.all(ok: Bool, e: Nt.Exp, +i: Nat, +t: Nat, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data) ->
  AllRef(Maybe.default(&2, Cd.Ref, Cd.Load.ref(ok, e, i), Cd.Ref.local{t}), PF, PL):
  match ok e:
    case True{} Nt.Exp.loc{_}:
      Unit{}
    case True{} Nt.Exp.imm{_}:
      Unit{}
    case True{} Nt.Exp.reg{_}:
      Unit{}
    case True{} Nt.Exp.load{_, _}:
      Unit{}
    case True{} Nt.Exp.field{_, _, _}:
      Unit{}
    case True{} Nt.Exp.byte{_, _}:
      Unit{}
    case True{} Nt.Exp.op{_, _, _}:
      Unit{}
    case True{} Nt.Exp.if{_, _, _, _, _}:
      Unit{}
    case False{} _:
      Unit{}

def exp.ref.all(e: Nt.Exp, +ok: Bool, +t: Nat, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, he: AllExp(e, PF, PL)) -> AllRef(Cd.Exp.ref(e, ok, t), PF, PL):
  match e he:
    case Nt.Exp.loc{_} _:
      Unit{}
    case Nt.Exp.imm{+w} hw:
      wd.ref.all(w, PF, PL, hw)
    case Nt.Exp.reg{_} _:
      Unit{}
    case Nt.Exp.load{+x, +i} _:
      load.ref.all(ok && Nat.is_lt(i, 1000n), x, i, t, PF, PL)
    case Nt.Exp.field{_, _, _} _:
      Unit{}
    case Nt.Exp.byte{_, _} _:
      Unit{}
    case Nt.Exp.op{_, _, _} _:
      Unit{}
    case Nt.Exp.if{_, _, _, _, _} _:
      Unit{}

def pick.out.all(b: Bool, +a: Cd.Out, +c: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, ha: AllOut(a, PF, PL), hc: AllOut(c, PF, PL)) ->
  AllOut(Bool.pick(Cd.Out, b, a, c), PF, PL):
  match b:
    case True{}:
      ha
    case False{}:
      hc

def exp.put.all(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, +he: AllExp(e, PF, PL), +hr: AllOut(r, PF, PL)) ->
  AllOut(Cd.Exp.put(e, d, t, r), PF, PL):
  match e he:
    case Nt.Exp.loc{+i} _:
      give.all(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r, PF, PL, Unit{}, Unit{}, hr)
    case Nt.Exp.imm{+w} hw:
      give.all(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r, PF, PL, wd.ref.all(w, PF, PL, hw), Unit{}, hr)
    case Nt.Exp.reg{+i} _:
      give.all(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r, PF, PL, Unit{}, Unit{}, hr)
    case Nt.Exp.load{+x, +i} +hx:
      +o1 = Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)
      +o2 = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      pick.out.all(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})),
        Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
        Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o1, Cd.Exp.put(x, t, t, o2)), PF, PL,
        give.all(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r, PF, PL, exp.ref.all(Nt.Exp.load{x, i}, True{}, t, PF, PL, hx), Unit{}, hr),
        pick.out.all(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o1, Cd.Exp.put(x, t, t, o2), PF, PL,
          give.all(Ma.Op.load{}, Cd.Exp.ref(x, False{}, t), Cd.Num(i), d, r, PF, PL, exp.ref.all(x, False{}, t, PF, PL, hx), (Unit{}, Unit{}), hr),
          exp.put.all(x, t, t, o2, PF, PL, hx, give.all(Ma.Op.load{}, Cd.Ref.local{t}, Cd.Num(i), d, r, PF, PL, Unit{}, (Unit{}, Unit{}), hr))))
    case Nt.Exp.field{+f, +x, +i} +hx:
      +o = Cd.Field.put(Nt.Special.of(f), i, Cd.Exp.ref(x, False{}, t), d, r)
      +ho = field.put.all(Nt.Special.of(f), i, Cd.Exp.ref(x, False{}, t), d, r, PF, PL, exp.ref.all(x, False{}, t, PF, PL, hx), hr)
      pick.out.all(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o, Cd.Exp.put(x, t, t, o), PF, PL, ho, exp.put.all(x, t, t, o, PF, PL, hx, ho))
    case Nt.Exp.byte{+x, +y} Tuple{+hx, +hy}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +ho = give.all(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r, PF, PL, exp.ref.all(x, True{}, t, PF, PL, hx), exp.ref.all(y, ok, u, PF, PL, hy), hr)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o))
      +hp = pick.out.all(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o), PF, PL, ho, exp.put.all(y, u, u, o, PF, PL, hy, ho))
      pick.out.all(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), PF, PL, hp, exp.put.all(x, t, t, p, PF, PL, hx, hp))
    case Nt.Exp.op{+op, +x, +y} Tuple{+hx, +hy}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)
      +hq = calc.put.all(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r, PF, PL,
        op.calc.all(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), PF, PL, exp.ref.all(x, True{}, t, PF, PL, hx), exp.ref.all(y, ok, u, PF, PL, hy)), hr)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hp = pick.out.all(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), PF, PL, hq, exp.put.all(y, u, u, q, PF, PL, hy, hq))
      pick.out.all(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), PF, PL, hp, exp.put.all(x, t, t, p, PF, PL, hx, hp))
    case Nt.Exp.if{+op, +x, +y, +a, +b} Tuple{ho, Tuple{+hx, Tuple{+hy, Tuple{+ha, +hb}}}}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m = Cd.Exp.put(b, d, t, r)
      +hm = exp.put.all(b, d, t, r, PF, PL, hb, hr)
      +h = Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), m))
      +hh = exp.put.all(a, d, t, Cd.Go(Cd.Out.count(r), m), PF, PL, ha, go.all(Cd.Out.count(r), m, PF, PL, hm))
      +q = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +hq = steps.put.all(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h, PF, PL,
        test.steps.all(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), PF, PL, ho, exp.ref.all(x, True{}, t, PF, PL, hx), exp.ref.all(y, ok, u, PF, PL, hy)), hh)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hp = pick.out.all(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), PF, PL, hq, exp.put.all(y, u, u, q, PF, PL, hy, hq))
      pick.out.all(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), PF, PL, hp, exp.put.all(x, t, t, p, PF, PL, hx, hp))

def exp.need.all(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, +he: AllExp(e, PF, PL), +hr: AllOut(r, PF, PL)) ->
  AllOut(Cd.Exp.need(e, ok, t, r), PF, PL):
  pick.out.all(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, Cd.Exp.put(e, t, t, r), PF, PL, hr, exp.put.all(e, t, t, r, PF, PL, he, hr))

def exps.need.all(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, hes: AllExps(es, PF, PL), hr: AllOut(r, PF, PL)) ->
  AllOut(Cd.Exps.need(es, t, r), PF, PL):
  match es hes:
    case Nil{} _:
      hr
    case Con{+e, +rest} Tuple{he, hrest}:
      exp.need.all(e, False{}, t, Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r), PF, PL, he,
        exps.need.all(rest, Cd.Exp.next(e, False{}, t), r, PF, PL, hrest, hr))

def fields.put.all(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, hes: AllExps(es, PF, PL), hr: AllOut(r, PF, PL)) ->
  AllOut(Cd.Fields.put(es, i, t, r), PF, PL):
  match es hes:
    case Nil{} _:
      hr
    case Con{+x, Nil{}} Tuple{hx, _}:
      put.all(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r, PF, PL, exp.ref.all(x, False{}, t, PF, PL, hx), Unit{}, hr)
    case Con{+x, Con{+y, +rest}} Tuple{hx, Tuple{hy, hrest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      put.all(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, Cd.Fields.put(rest, 2n+i, v, r), PF, PL,
        exp.ref.all(x, False{}, t, PF, PL, hx), exp.ref.all(y, False{}, u, PF, PL, hy), fields.put.all(rest, 2n+i, v, r, PF, PL, hrest, hr))

def cell.fields.two.other.all(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, +hx: AllExp(x, PF, PL), +hy: AllExp(y, PF, PL), hr: AllOut(r, PF, PL)) ->
  AllOut(Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i), Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i)), 0n, r))), PF, PL):
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  +o = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)
  exp.need.all(x, True{}, i, Cd.Exp.need(y, ok, u, o), PF, PL, hx,
    exp.need.all(y, ok, u, o, PF, PL, hy, put.all(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r, PF, PL, exp.ref.all(x, True{}, i, PF, PL, hx), exp.ref.all(y, ok, u, PF, PL, hy), hr)))

def cell.fields.two.all(ty: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, +hx: AllExp(x, PF, PL), +hy: AllExp(y, PF, PL), hr: AllOut(r, PF, PL)) ->
  AllOut(Cd.Cell.fields(ty, Con{x, Con{y, Nil{}}}, i, r), PF, PL):
  match ty:
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      +u = Cd.Exp.next(x, False{}, i)
      +o1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
      +o2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1)
      exp.need.all(x, False{}, i, Cd.Exp.need(y, True{}, u, o2), PF, PL, hx,
        exp.need.all(y, True{}, u, o2, PF, PL, hy,
          put.all(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1, PF, PL, exp.ref.all(y, True{}, u, PF, PL, hy), Unit{},
            put.all(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r, PF, PL, Unit{}, exp.ref.all(x, False{}, i, PF, PL, hx), hr))))
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      cell.fields.two.other.all(x, y, i, r, PF, PL, hx, hy, hr)
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      cell.fields.two.other.all(x, y, i, r, PF, PL, hx, hy, hr)
    case Nt.Cell.ctor{_, _}:
      cell.fields.two.other.all(x, y, i, r, PF, PL, hx, hy, hr)
    case Nt.Cell.con{}:
      cell.fields.two.other.all(x, y, i, r, PF, PL, hx, hy, hr)
    case Nt.Cell.fun{}:
      cell.fields.two.other.all(x, y, i, r, PF, PL, hx, hy, hr)
    case Nt.Cell.exp{}:
      cell.fields.two.other.all(x, y, i, r, PF, PL, hx, hy, hr)
    case Nt.Cell.frame{}:
      cell.fields.two.other.all(x, y, i, r, PF, PL, hx, hy, hr)

def cell.fields.all(+ty: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, +hes: AllExps(es, PF, PL), hr: AllOut(r, PF, PL)) ->
  AllOut(Cd.Cell.fields(ty, es, i, r), PF, PL):
  match es hes:
    case Nil{} _:
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, Nil{}, i, r), r, cell.fields.nil.eq(ty, i, r)) : AllOut(_, PF, PL)
      hr
    case Con{+x, Nil{}} +h0:
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, Con{x, Nil{}}, i, r), Cd.Exps.need(Con{x, Nil{}}, i, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r)), cell.fields.one.eq(ty, x, i, r)) : AllOut(_, PF, PL)
      exps.need.all(Con{x, Nil{}}, i, Cd.Fields.put(Con{x, Nil{}}, 0n, i, r), PF, PL, h0, fields.put.all(Con{x, Nil{}}, 0n, i, r, PF, PL, h0, hr))
    case Con{+x, Con{+y, Nil{}}} Tuple{hx, Tuple{hy, _}}:
      cell.fields.two.all(ty, x, y, i, r, PF, PL, hx, hy, hr)
    case Con{+x, Con{+y, Con{+z, +rest}}} +h0:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, i, r), Cd.Exps.need(es0, i, Cd.Fields.put(es0, 0n, i, r)), cell.fields.many.eq(ty, x, y, z, rest, i, r)) : AllOut(_, PF, PL)
      exps.need.all(es0, i, Cd.Fields.put(es0, 0n, i, r), PF, PL, h0, fields.put.all(es0, 0n, i, r, PF, PL, h0, hr))

def cell.put.all(+ty: Nt.Cell, +es: List<&2, Nt.Exp>, +n: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hty: AllCell(ty, PL), hes: AllExps(es, PF, PL), hr: AllOut(r, PF, PL)) ->
  AllOut(Cd.Cell.put(ty, es, n, r), PF, PL):
  cell.fields.all(ty, es, n, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ty, False{}, True{})}, n, r), PF, PL, hes,
    give.all(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ty, False{}, True{})}, n, r, PF, PL, (Unit{}, Unit{}), (Unit{}, ptr.high.all(ty, False{}, True{}, PF, PL, hty)), hr))

def out.body.all(o: Cd.Out, +f: Nt.Fn, +n: Nat, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  ho: AllOut(o, PF, PL)) -> AllBody(Cd.Out.body(o, f, n), PF, PL):
  match o ho:
    case Cd.Out{+cnt, _, +xs} hxs:
      (Unit{}, instrs_words.all(xs, U32.shln(cnt, 2n), Nil{}, PF, PL, hxs, Unit{}))

def args.one.all(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, +hx: AllExp(x, PF, PL), hr: AllOut(r, PF, PL)) ->
  AllOut(Cd.Args.one(one, x, i, t, r), PF, PL):
  exp.need.all(x, True{}, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r), PF, PL, hx,
    put.all(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r, PF, PL, exp.ref.all(x, True{}, t, PF, PL, hx), Unit{}, hr))

def args.two.all(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, +hx: AllExp(x, PF, PL), +hy: AllExp(y, PF, PL), hr: AllOut(r, PF, PL)) ->
  AllOut(Cd.Args.two(two, x, y, i, t, r), PF, PL):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +o = Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  exp.need.all(x, True{}, t, Cd.Exp.need(y, ok, u, o), PF, PL, hx,
    exp.need.all(y, ok, u, o, PF, PL, hy, put.all(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r, PF, PL, exp.ref.all(x, True{}, t, PF, PL, hx), exp.ref.all(y, ok, u, PF, PL, hy), hr)))

def call.put.all(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hes: AllExps(es, PF, PL), +hf: AllRef(f, PF, PL), hr: AllOut(r, PF, PL)) -> AllOut(Cd.Call.put(es, f, d, i, t, r), PF, PL):
  match es hes:
    case Nil{} _:
      out.uses.all(Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r), d, PF, PL,
        last.all(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r, PF, PL, Unit{}, hf, Unit{}, hr))
    case Con{+x, Nil{}} Tuple{+hx, _}:
      +o = Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r), d)
      exp.need.all(x, False{}, t, o, PF, PL, hx,
        out.uses.all(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r), d, PF, PL,
          last.all(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r, PF, PL, exp.ref.all(x, False{}, t, PF, PL, hx), hf, Unit{}, hr)))
    case Con{+x, Con{+y, Nil{}}} Tuple{hx, Tuple{hy, _}}:
      args.one.all(Ma.Op.call_arg{}, x, i, t, Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r), PF, PL, hx,
        call.put.all(Con{y, Nil{}}, f, d, 1n+i, t, r, PF, PL, (hy, Unit{}), hf, hr))
    case Con{+x, Con{+y, Con{+z, +rest}}} Tuple{hx, Tuple{hy, hrest}}:
      args.two.all(Ma.Op.call_arg_two{}, x, y, i, t, Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r), PF, PL, hx, hy,
        call.put.all(Con{z, rest}, f, d, 2n+i, t, r, PF, PL, hrest, hf, hr))

def jump.put.all(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hes: AllExps(es, PF, PL), +hf: AllW32(f, PF, PL), hr: AllOut(r, PF, PL)) -> AllOut(Cd.Jump.put(es, f, i, t, r), PF, PL):
  match es hes:
    case Nil{} _:
      last.all(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r, PF, PL, Unit{}, Unit{}, hf, hr)
    case Con{+x, Nil{}} Tuple{+hx, _}:
      exp.need.all(x, False{}, t, Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r), PF, PL, hx,
        last.all(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r, PF, PL, exp.ref.all(x, False{}, t, PF, PL, hx), Unit{}, hf, hr))
    case Con{+x, Con{+y, Nil{}}} Tuple{+hx, Tuple{+hy, _}}:
      +u = Cd.Exp.next(x, False{}, t)
      +o = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      exp.need.all(x, False{}, t, Cd.Exp.need(y, False{}, u, o), PF, PL, hx,
        exp.need.all(y, False{}, u, o, PF, PL, hy, last.all(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r, PF, PL, exp.ref.all(x, False{}, t, PF, PL, hx), exp.ref.all(y, False{}, u, PF, PL, hy), hf, hr)))
    case Con{+x, Con{+y, Con{+z, +rest}}} Tuple{hx, Tuple{hy, hrest}}:
      args.two.all(Ma.Op.arg_two{}, x, y, i, t, Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r), PF, PL, hx, hy,
        jump.put.all(Con{z, rest}, f, 2n+i, t, r, PF, PL, hrest, hf, hr))

def goto.put.all(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hes: AllExps(es, PF, PL), +hg: AllExp(g, PF, PL), +hn: AllW32(n, PF, PL), hr: AllOut(r, PF, PL)) -> AllOut(Cd.Goto.put(es, g, n, i, t, r), PF, PL):
  match es hes:
    case Nil{} _:
      exp.need.all(g, False{}, t, Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r), PF, PL, hg,
        last.all(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r, PF, PL, exp.ref.all(g, False{}, t, PF, PL, hg), Unit{}, hn, hr))
    case Con{+y, Nil{}} Tuple{+hy, _}:
      +u = Cd.Exp.next(g, False{}, t)
      +o = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)
      exp.need.all(g, False{}, t, Cd.Exp.need(y, False{}, u, o), PF, PL, hg,
        exp.need.all(y, False{}, u, o, PF, PL, hy, last.all(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r, PF, PL, exp.ref.all(g, False{}, t, PF, PL, hg), exp.ref.all(y, False{}, u, PF, PL, hy), hn, hr)))
    case Con{+x, Con{+y, Nil{}}} Tuple{hx, Tuple{hy, _}}:
      args.one.all(Ma.Op.arg{}, x, i, t, Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r), PF, PL, hx,
        goto.put.all(Con{y, Nil{}}, g, n, 1n+i, t, r, PF, PL, (hy, Unit{}), hg, hn, hr))
    case Con{+x, Con{+y, Con{+z, +rest}}} Tuple{hx, Tuple{hy, hrest}}:
      args.two.all(Ma.Op.arg_two{}, x, y, i, t, Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r), PF, PL, hx, hy,
        goto.put.all(Con{z, rest}, g, n, 2n+i, t, r, PF, PL, hrest, hg, hn, hr))

def grow.put.all(+b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, +hx: AllRef(x, PF, PL), hr: AllOut(r, PF, PL)) ->
  AllOut(Cd.Grow.put(b, x, d, t, r), PF, PL):
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = Cd.Give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no)))
  +nn = Cd.Out.count(no)
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, nn, yes)))
  +hno = give.all(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r, PF, PL, (Unit{}, Unit{}), Unit{}, hr)
  +hyes = give.all(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no)), PF, PL, Unit{}, Unit{},
    reg.all(p, l, Cd.Go(Cd.Out.count(r), no), PF, PL, Unit{}, go.all(Cd.Out.count(r), no, PF, PL, hno)))
  +hask = host.all(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, nn, yes)), PF, PL, (Unit{}, Unit{}), Unit{},
    reg.all(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, nn, yes), PF, PL, Unit{},
      test.all(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, nn, yes, PF, PL, Unit{}, Unit{}, hyes)))
  test.all(Ma.Op.lt{}, x, Cd.Const(65536, 0), nn,
    Cd.Give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), nn,
      Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)))), PF, PL, hx, (Unit{}, Unit{}),
    give.all(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), nn,
      Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask))), PF, PL, Unit{}, hx,
      test.all(Ma.Op.lt{}, l, Cd.Const(65536, 0), nn,
        Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)), PF, PL, Unit{}, (Unit{}, Unit{}),
        test.all(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask), PF, PL, Unit{}, Unit{},
          give.all(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask, PF, PL, Unit{}, Unit{}, hask)))))

def ins.code.all(c: Nt.Ins, +n: Nat, +r: Cd.Out, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data, hc: AllIns(c, PF, PL), hr: AllOut(r, PF, PL)) ->
  AllOut(Cd.Ins.code(c, n, r), PF, PL):
  match c hc:
    case Nt.Ins.let{+e, +d} Tuple{he, hd}:
      exp.put.all(e, n, n, Cd.Ins.code(d, 1n+n, r), PF, PL, he, ins.code.all(d, 1n+n, r, PF, PL, hd, hr))
    case Nt.Ins.if{+op, +x, +y, +a, +b} Tuple{ho, Tuple{+hx, Tuple{+hy, Tuple{ha, hb}}}}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +m = Cd.Ins.code(b, n, r)
      +h = Cd.Ins.code(a, n, m)
      +st = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      exp.need.all(x, True{}, n, Cd.Exp.need(y, ok, u, st), PF, PL, hx,
        exp.need.all(y, ok, u, st, PF, PL, hy,
          steps.put.all(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h, PF, PL,
            test.steps.all(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), PF, PL, ho, exp.ref.all(x, True{}, n, PF, PL, hx), exp.ref.all(y, ok, u, PF, PL, hy)),
            ins.code.all(a, n, m, PF, PL, ha, ins.code.all(b, n, r, PF, PL, hb, hr)))))
    case Nt.Ins.cell{+ty, +es, +d} Tuple{hty, Tuple{hes, hd}}:
      cell.put.all(ty, es, n, Cd.Ins.code(d, 1n+n, r), PF, PL, hty, hes, ins.code.all(d, 1n+n, r, PF, PL, hd, hr))
    case Nt.Ins.call{+u, +es, +d} Tuple{hu, Tuple{hes, hd}}:
      call.put.all(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, n, 0n, n, Cd.Ins.code(d, 1n+n, r), PF, PL,
        hes, (hu, Unit{}), ins.code.all(d, 1n+n, r, PF, PL, hd, hr))
    case Nt.Ins.fix{+op, +x, +y, +a, +f, +es, +d} Tuple{ho, Tuple{+hx, Tuple{+hy, Tuple{ha, Tuple{hf, Tuple{hes, hd}}}}}}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q = Cd.Ins.code(d, 1n+n, r)
      +m0 = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q))
      +m = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, m0)
      +h = Cd.Exp.put(a, n, n, Cd.Go(Cd.Out.count(q), m))
      +st = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +hm = call.put.all(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, m0, PF, PL, hes, (hf, Unit{}),
        test.all(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q), PF, PL,
          Unit{}, (Unit{}, Unit{}), put.all(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q, PF, PL, (Unit{}, Unit{}), Unit{}, ins.code.all(d, 1n+n, r, PF, PL, hd, hr))))
      exp.need.all(x, True{}, n, Cd.Exp.need(y, ok, u, st), PF, PL, hx,
        exp.need.all(y, ok, u, st, PF, PL, hy,
          steps.put.all(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h, PF, PL,
            test.steps.all(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), PF, PL, ho, exp.ref.all(x, True{}, n, PF, PL, hx), exp.ref.all(y, ok, u, PF, PL, hy)),
            exp.put.all(a, n, n, Cd.Go(Cd.Out.count(q), m), PF, PL, ha, go.all(Cd.Out.count(q), m, PF, PL, hm)))))
    case Nt.Ins.store{+a, +i, +e, +d} Tuple{+ha, Tuple{+he, hd}}:
      +u = Cd.Exp.next(a, False{}, n)
      +o = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, Cd.Ins.code(d, n, r))
      exp.need.all(a, False{}, n, Cd.Exp.need(e, True{}, u, o), PF, PL, ha,
        exp.need.all(e, True{}, u, o, PF, PL, he, put.all(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, Cd.Ins.code(d, n, r), PF, PL,
          exp.ref.all(a, False{}, n, PF, PL, ha), exp.ref.all(e, True{}, u, PF, PL, he), ins.code.all(d, n, r, PF, PL, hd, hr))))
    case Nt.Ins.set{+i, +e, +d} Tuple{+he, hd}:
      +o = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), Cd.Ins.code(d, n, r))
      exp.need.all(e, True{}, n, o, PF, PL, he, reg.all(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), Cd.Ins.code(d, n, r), PF, PL,
        exp.ref.all(e, True{}, n, PF, PL, he), ins.code.all(d, n, r, PF, PL, hd, hr)))
    case Nt.Ins.put{+a, +x, +e, +d} Tuple{+ha, Tuple{+hx, Tuple{+he, hd}}}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +o1 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, Cd.Ins.code(d, n, r))
      +o2 = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, Cd.Exp.need(e, True{}, 1n+n, o1))
      exp.need.all(a, True{}, n, Cd.Exp.need(x, ok, u, o2), PF, PL, ha,
        exp.need.all(x, ok, u, o2, PF, PL, hx,
          give.all(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, Cd.Exp.need(e, True{}, 1n+n, o1), PF, PL,
            exp.ref.all(a, True{}, n, PF, PL, ha), exp.ref.all(x, ok, u, PF, PL, hx),
            exp.need.all(e, True{}, 1n+n, o1, PF, PL, he,
              put.all(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, Cd.Ins.code(d, n, r), PF, PL, Unit{}, exp.ref.all(e, True{}, 1n+n, PF, PL, he), ins.code.all(d, n, r, PF, PL, hd, hr))))))
    case Nt.Ins.grow{+e, +d} Tuple{+he, hd}:
      exp.need.all(e, False{}, n, Cd.Grow.put(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r)), PF, PL, he,
        grow.put.all(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r), PF, PL, exp.ref.all(e, False{}, n, PF, PL, he), ins.code.all(d, 1n+n, r, PF, PL, hd, hr)))
    case Nt.Ins.flat_get{+e, +d} Tuple{+he, hd}:
      exp.need.all(e, True{}, n, Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, Cd.Ins.code(d, 1n+n, r)), PF, PL, he,
        give.all(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, Cd.Ins.code(d, 1n+n, r), PF, PL, exp.ref.all(e, True{}, n, PF, PL, he), Unit{}, ins.code.all(d, 1n+n, r, PF, PL, hd, hr)))
    case Nt.Ins.flat_set{+a, +e, +d} Tuple{+ha, Tuple{+he, hd}}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +o = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, Cd.Ins.code(d, n, r))
      exp.need.all(a, True{}, n, Cd.Exp.need(e, ok, u, o), PF, PL, ha,
        exp.need.all(e, ok, u, o, PF, PL, he, put.all(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, Cd.Ins.code(d, n, r), PF, PL,
          exp.ref.all(a, True{}, n, PF, PL, ha), exp.ref.all(e, ok, u, PF, PL, he), ins.code.all(d, n, r, PF, PL, hd, hr))))
    case Nt.Ins.flat_grow{+e, +d} Tuple{+he, hd}:
      exp.need.all(e, False{}, n, Cd.Grow.put(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r)), PF, PL, he,
        grow.put.all(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r), PF, PL, exp.ref.all(e, False{}, n, PF, PL, he), ins.code.all(d, 1n+n, r, PF, PL, hd, hr)))
    case Nt.Ins.jump{+f, +es} Tuple{hf, hes}:
      jump.put.all(es, Cd.Word32.fn{f}, 0n, n, r, PF, PL, hes, hf, hr)
    case Nt.Ins.goto{+e, +es} Tuple{he, hes}:
      goto.put.all(es, e, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r, PF, PL, hes, he, Unit{}, hr)
    case Nt.Ins.ret{+e} +he:
      exp.need.all(e, True{}, n, Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r), PF, PL, he,
        put.all(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r, PF, PL, exp.ref.all(e, True{}, n, PF, PL, he), Unit{}, hr))
    case Nt.Ins.trap{} _:
      host.all(6, Cd.Ref.any{}, Cd.Ref.any{}, r, PF, PL, Unit{}, Unit{}, hr)

def fun.body.all(f: Nt.Fun, -PF: Nt.Fn -> Data, -PL: List<&2, Word(8n)> -> Data,
  hf: AllFun(f, PF, PL)) -> AllBody(Cd.Fun.body(f), PF, PL):
  match f hf:
    case Nt.Fun{+g, +n, +c} hc:
      out.body.all(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), g, n, PF, PL, ins.code.all(c, n, Cd.Out{0, n, Nil{}}, PF, PL, hc, Unit{}))

# Part 2b: Runtime function closure (FunsRtOkAt) via AllFun / fun.body.all
# ------------------------------------------------------------------------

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

def w32.rt_ok.of(+lim: Nat, w: Cd.Word32, h: AllW32(w, (f => {RtFnAt(lim, f) == True{} : Bool}), (_ => Unit))) -> {W32RtOkAt(lim, w) == True{} : Bool}:
  match w h:
    case Cd.Word32.k{_} _:
      {==}
    case Cd.Word32.fn{_} hf:
      hf
    case Cd.Word32.label{_} _:
      {==}
    case Cd.Word32.high{_, _} _:
      {==}

def w32.rt_ok.to(+lim: Nat, w: Cd.Word32, h: {W32RtOkAt(lim, w) == True{} : Bool}) -> AllW32(w, (f => {RtFnAt(lim, f) == True{} : Bool}), (_ => Unit)):
  match w h:
    case Cd.Word32.k{_} _:
      Unit{}
    case Cd.Word32.fn{_} hf:
      hf
    case Cd.Word32.label{_} _:
      Unit{}
    case Cd.Word32.high{_, _} _:
      Unit{}

def ws.rt_ok.of(+lim: Nat, ws: List<&2, Cd.Word32>, h: AllWs(ws, (f => {RtFnAt(lim, f) == True{} : Bool}), (_ => Unit))) -> {WsRtOkAt(lim, ws) == True{} : Bool}:
  match ws h:
    case Nil{} _:
      {==}
    case Con{+w, +rest} Tuple{hw, hr}:
      K.and.i(W32RtOkAt(lim, w), WsRtOkAt(lim, rest), w32.rt_ok.of(lim, w, hw), ws.rt_ok.of(lim, rest, hr))

def ref.rt_ok.to(+lim: Nat, r: Cd.Ref, h: {RefRtOk(lim, r) == True{} : Bool}) -> AllRef(r, (f => {RtFnAt(lim, f) == True{} : Bool}), (_ => Unit)):
  match r h:
    case Cd.Ref.const{+lo, +hi} +hr:
      (w32.rt_ok.to(lim, lo, K.and.l(W32RtOkAt(lim, lo), W32RtOkAt(lim, hi), hr)),
       w32.rt_ok.to(lim, hi, K.and.r(W32RtOkAt(lim, lo), W32RtOkAt(lim, hi), hr)))
    case Cd.Ref.local{_} _:
      Unit{}
    case Cd.Ref.cell{_, _} _:
      Unit{}
    case Cd.Ref.reg{_} _:
      Unit{}
    case Cd.Ref.any{} _:
      Unit{}

def instrs.rt_ok.to(+lim: Nat, xs: List<&2, Cd.Instr>, h: {InstrsRtOk(lim, xs) == True{} : Bool}) -> AllInstrs(xs, (f => {RtFnAt(lim, f) == True{} : Bool}), (_ => Unit)):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Cd.Instr{_, +x, +y, _, +d}, +rest} +h0:
      +hi = K.and.l(InstrRtOk(lim, Cd.Instr{Ma.Op.go{}, x, y, 0, d}), InstrsRtOk(lim, rest), h0)
      +hr = K.and.r(InstrRtOk(lim, Cd.Instr{Ma.Op.go{}, x, y, 0, d}), InstrsRtOk(lim, rest), h0)
      +hx = K.and.l(RefRtOk(lim, x), RefRtOk(lim, y) && W32RtOkAt(lim, d), hi)
      +hyd = K.and.r(RefRtOk(lim, x), RefRtOk(lim, y) && W32RtOkAt(lim, d), hi)
      ((ref.rt_ok.to(lim, x, hx), (ref.rt_ok.to(lim, y, K.and.l(RefRtOk(lim, y), W32RtOkAt(lim, d), hyd)), w32.rt_ok.to(lim, d, K.and.r(RefRtOk(lim, y), W32RtOkAt(lim, d), hyd)))),
       instrs.rt_ok.to(lim, rest, hr))

def out.rt_ok.to(+lim: Nat, o: Cd.Out, h: {OutRtOk(lim, o) == True{} : Bool}) -> AllOut(o, (f => {RtFnAt(lim, f) == True{} : Bool}), (_ => Unit)):
  match o h:
    case Cd.Out{_, _, +xs} hxs:
      instrs.rt_ok.to(lim, xs, hxs)

def body.rt_ok.of(+lim: Nat, b: Cd.Body, h: AllBody(b, (f => {RtFnAt(lim, f) == True{} : Bool}), (_ => Unit))) -> {BodyRtOkAt(lim, b) == True{} : Bool}:
  match b h:
    case Cd.Body{_, _, _, +ws} hws:
      ws.rt_ok.of(lim, ws, hws)

def out.body.rt_ok(+lim: Nat, +o: Cd.Out, +f: Nt.Fn, +k: Nat, ho: {OutRtOk(lim, o) == True{} : Bool}) ->
  {BodyRtOkAt(lim, Cd.Out.body(o, f, k)) == True{} : Bool}:
  body.rt_ok.of(lim, Cd.Out.body(o, f, k), out.body.all(o, f, k, (fn => {RtFnAt(lim, fn) == True{} : Bool}), (_ => Unit), out.rt_ok.to(lim, o, ho)))

def out.ins.rt_ok(+lim: Nat, o: Cd.Out, +i: Cd.Instr, hi: {InstrRtOk(lim, i) == True{} : Bool}, ho: {OutRtOk(lim, o) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Out.ins(o, i)) == True{} : Bool}:
  match o:
    case Cd.Out{_, _, +xs}:
      K.and.i(InstrRtOk(lim, i), InstrsRtOk(lim, xs), hi, ho)

def test.rt_ok(+lim: Nat, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out,
  hx: {RefRtOk(lim, x) == True{} : Bool}, hy: {RefRtOk(lim, y) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Test(o, x, y, k, r)) == True{} : Bool}:
  out.ins.rt_ok(lim, r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)},
    K.and.i(RefRtOk(lim, x), RefRtOk(lim, y) && True{}, hx, K.and.i(RefRtOk(lim, y), True{}, hy, {==})), hr)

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
    case Nt.Exp.imm{w}:
      WdRtOk(lim, w)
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
    case _:
      True{}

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

def cell.unit(t: Nt.Cell) -> AllCell(t, (_ => Unit)):
  match t:
    case Nt.Cell.ctor{_, _}:
      Unit{}
    case Nt.Cell.pair{_}:
      Unit{}
    case Nt.Cell.con{}:
      Unit{}
    case Nt.Cell.fun{}:
      Unit{}
    case Nt.Cell.exp{}:
      Unit{}
    case Nt.Cell.frame{}:
      Unit{}

def test.unit(o: Nt.Test) -> AllTest(o, (_ => Unit)):
  match o:
    case Nt.Test.ctor{_}:
      Unit{}
    case Nt.Test.exact{_, _}:
      Unit{}
    case Nt.Test.lab{_}:
      Unit{}
    case Nt.Test.eq{}: Unit{}
    case Nt.Test.lt{}: Unit{}
    case Nt.Test.is_ctor{}: Unit{}
    case Nt.Test.count{_, _}: Unit{}
    case Nt.Test.is_pair{}: Unit{}
    case Nt.Test.pair{_}: Unit{}
    case Nt.Test.live{}: Unit{}
    case Nt.Test.fun{}: Unit{}
    case Nt.Test.exp{}: Unit{}
    case Nt.Test.is_lab{}: Unit{}
    case Nt.Test.same{}: Unit{}
    case Nt.Test.rfl{}: Unit{}
    case Nt.Test.nil{}: Unit{}
    case Nt.Test.con{}: Unit{}
    case Nt.Test.none{}: Unit{}
    case Nt.Test.small{}: Unit{}
    case Nt.Test.bits{}: Unit{}
    case Nt.Test.num{_}: Unit{}
    case Nt.Test.rel{_}: Unit{}
    case Nt.Test.ptr{}: Unit{}
    case Nt.Test.data{}: Unit{}
    case Nt.Test.fwd{}: Unit{}
    case Nt.Test.arr{}: Unit{}
    case Nt.Test.unique{}: Unit{}

def wd.rt_ok.to_all(+lim: Nat, w: Nt.Wd, h: {WdRtOk(lim, w) == True{} : Bool}) -> AllWd(w, (f => {RtFnAt(lim, f) == True{} : Bool}), (_ => Unit)):
  match w h:
    case Nt.Wd.ptr{+t, _, _, _} _:
      cell.unit(t)
    case Nt.Wd.fun{_} hf:
      hf
    case Nt.Wd.exp{_} hf:
      hf
    case Nt.Wd.hdr{_, _} hf:
      hf
    case Nt.Wd.ctor{_} _: Unit{}
    case Nt.Wd.odd{_} _: Unit{}
    case Nt.Wd.lab{_} _: Unit{}
    case Nt.Wd.rfl{} _: Unit{}
    case Nt.Wd.opq{} _: Unit{}
    case Nt.Wd.nil{} _: Unit{}
    case Nt.Wd.nat{_} _: Unit{}
    case Nt.Wd.word{_, _} _: Unit{}
    case Nt.Wd.u32{_} _: Unit{}
    case Nt.Wd.none{} _: Unit{}
    case Nt.Wd.fwd{_} _: Unit{}
    case Nt.Wd.adr{_} _: Unit{}
    case Nt.Wd.num{_} _: Unit{}
    case Nt.Wd.slot{_, _} _: Unit{}
    case Nt.Wd.arr{_, _, _, _} _: Unit{}
    case Nt.Wd.flat{_, _} _: Unit{}
    case Nt.Wd.raw{_} _: Unit{}

def exp.rt_ok.to_all(+lim: Nat, e: Nt.Exp, +h: {ExpRtOk(lim, e) == True{} : Bool}) -> AllExp(e, (f => {RtFnAt(lim, f) == True{} : Bool}), (_ => Unit)):
  match e:
    case Nt.Exp.imm{+w}:
      wd.rt_ok.to_all(lim, w, h)
    case Nt.Exp.load{+x, _}:
      exp.rt_ok.to_all(lim, x, h)
    case Nt.Exp.field{_, +x, _}:
      exp.rt_ok.to_all(lim, x, h)
    case Nt.Exp.byte{+x, +y}:
      (exp.rt_ok.to_all(lim, x, K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y), h)),
       exp.rt_ok.to_all(lim, y, K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y), h)))
    case Nt.Exp.op{_, +x, +y}:
      (exp.rt_ok.to_all(lim, x, K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y), h)),
       exp.rt_ok.to_all(lim, y, K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y), h)))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      +h1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, a) && ExpRtOk(lim, b)), h)
      +h2 = K.and.r(ExpRtOk(lim, y), ExpRtOk(lim, a) && ExpRtOk(lim, b), h1)
      (test.unit(o), (exp.rt_ok.to_all(lim, x, K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, a) && ExpRtOk(lim, b)), h)),
        (exp.rt_ok.to_all(lim, y, K.and.l(ExpRtOk(lim, y), ExpRtOk(lim, a) && ExpRtOk(lim, b), h1)),
         (exp.rt_ok.to_all(lim, a, K.and.l(ExpRtOk(lim, a), ExpRtOk(lim, b), h2)),
          exp.rt_ok.to_all(lim, b, K.and.r(ExpRtOk(lim, a), ExpRtOk(lim, b), h2))))))
    case Nt.Exp.loc{_}: Unit{}
    case Nt.Exp.reg{_}: Unit{}

def exps.rt_ok.to_all(+lim: Nat, es: List<&2, Nt.Exp>, +h: {ExpsRtOk(lim, es) == True{} : Bool}) -> AllExps(es, (f => {RtFnAt(lim, f) == True{} : Bool}), (_ => Unit)):
  match es:
    case Nil{}:
      Unit{}
    case Con{+e, +rest}:
      (exp.rt_ok.to_all(lim, e, K.and.l(ExpRtOk(lim, e), ExpsRtOk(lim, rest), h)),
       exps.rt_ok.to_all(lim, rest, K.and.r(ExpRtOk(lim, e), ExpsRtOk(lim, rest), h)))

def ins.rt_ok.to_all(+lim: Nat, c: Nt.Ins, +h: {InsRtOk(lim, c) == True{} : Bool}) -> AllIns(c, (f => {RtFnAt(lim, f) == True{} : Bool}), (_ => Unit)):
  match c:
    case Nt.Ins.let{+e, +d}:
      (exp.rt_ok.to_all(lim, e, K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), h)),
       ins.rt_ok.to_all(lim, d, K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), h)))
    case Nt.Ins.if{+o, +x, +y, +a, +b}:
      +h1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && (InsRtOk(lim, a) && InsRtOk(lim, b)), h)
      +h2 = K.and.r(ExpRtOk(lim, y), InsRtOk(lim, a) && InsRtOk(lim, b), h1)
      (test.unit(o), (exp.rt_ok.to_all(lim, x, K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && (InsRtOk(lim, a) && InsRtOk(lim, b)), h)),
        (exp.rt_ok.to_all(lim, y, K.and.l(ExpRtOk(lim, y), InsRtOk(lim, a) && InsRtOk(lim, b), h1)),
         (ins.rt_ok.to_all(lim, a, K.and.l(InsRtOk(lim, a), InsRtOk(lim, b), h2)),
          ins.rt_ok.to_all(lim, b, K.and.r(InsRtOk(lim, a), InsRtOk(lim, b), h2))))))
    case Nt.Ins.cell{+t, +es, +d}:
      (cell.unit(t), (exps.rt_ok.to_all(lim, es, K.and.l(ExpsRtOk(lim, es), InsRtOk(lim, d), h)),
        ins.rt_ok.to_all(lim, d, K.and.r(ExpsRtOk(lim, es), InsRtOk(lim, d), h))))
    case Nt.Ins.call{+u, +es, +d}:
      +h1 = K.and.r(RtFnAt(lim, Nt.Fn.rt{u}), ExpsRtOk(lim, es) && InsRtOk(lim, d), h)
      (K.and.l(RtFnAt(lim, Nt.Fn.rt{u}), ExpsRtOk(lim, es) && InsRtOk(lim, d), h),
       (exps.rt_ok.to_all(lim, es, K.and.l(ExpsRtOk(lim, es), InsRtOk(lim, d), h1)),
        ins.rt_ok.to_all(lim, d, K.and.r(ExpsRtOk(lim, es), InsRtOk(lim, d), h1))))
    case Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      +h1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, a) && (RtFnAt(lim, Nt.Fn.rt{f}) && (ExpsRtOk(lim, es) && InsRtOk(lim, d)))), h)
      +h2 = K.and.r(ExpRtOk(lim, y), ExpRtOk(lim, a) && (RtFnAt(lim, Nt.Fn.rt{f}) && (ExpsRtOk(lim, es) && InsRtOk(lim, d))), h1)
      +h3 = K.and.r(ExpRtOk(lim, a), RtFnAt(lim, Nt.Fn.rt{f}) && (ExpsRtOk(lim, es) && InsRtOk(lim, d)), h2)
      +h4 = K.and.r(RtFnAt(lim, Nt.Fn.rt{f}), ExpsRtOk(lim, es) && InsRtOk(lim, d), h3)
      (test.unit(o), (exp.rt_ok.to_all(lim, x, K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, a) && (RtFnAt(lim, Nt.Fn.rt{f}) && (ExpsRtOk(lim, es) && InsRtOk(lim, d)))), h)),
        (exp.rt_ok.to_all(lim, y, K.and.l(ExpRtOk(lim, y), ExpRtOk(lim, a) && (RtFnAt(lim, Nt.Fn.rt{f}) && (ExpsRtOk(lim, es) && InsRtOk(lim, d))), h1)),
         (exp.rt_ok.to_all(lim, a, K.and.l(ExpRtOk(lim, a), RtFnAt(lim, Nt.Fn.rt{f}) && (ExpsRtOk(lim, es) && InsRtOk(lim, d)), h2)),
          (K.and.l(RtFnAt(lim, Nt.Fn.rt{f}), ExpsRtOk(lim, es) && InsRtOk(lim, d), h3),
           (exps.rt_ok.to_all(lim, es, K.and.l(ExpsRtOk(lim, es), InsRtOk(lim, d), h4)),
            ins.rt_ok.to_all(lim, d, K.and.r(ExpsRtOk(lim, es), InsRtOk(lim, d), h4))))))))
    case Nt.Ins.store{+a, _, +e, +d}:
      +h1 = K.and.r(ExpRtOk(lim, a), ExpRtOk(lim, e) && InsRtOk(lim, d), h)
      (exp.rt_ok.to_all(lim, a, K.and.l(ExpRtOk(lim, a), ExpRtOk(lim, e) && InsRtOk(lim, d), h)),
       (exp.rt_ok.to_all(lim, e, K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), h1)),
        ins.rt_ok.to_all(lim, d, K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), h1))))
    case Nt.Ins.set{_, +e, +d}:
      (exp.rt_ok.to_all(lim, e, K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), h)),
       ins.rt_ok.to_all(lim, d, K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), h)))
    case Nt.Ins.put{+a, +x, +e, +d}:
      +h1 = K.and.r(ExpRtOk(lim, a), ExpRtOk(lim, x) && (ExpRtOk(lim, e) && InsRtOk(lim, d)), h)
      +h2 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, e) && InsRtOk(lim, d), h1)
      (exp.rt_ok.to_all(lim, a, K.and.l(ExpRtOk(lim, a), ExpRtOk(lim, x) && (ExpRtOk(lim, e) && InsRtOk(lim, d)), h)),
       (exp.rt_ok.to_all(lim, x, K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, e) && InsRtOk(lim, d), h1)),
        (exp.rt_ok.to_all(lim, e, K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), h2)),
         ins.rt_ok.to_all(lim, d, K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), h2)))))
    case Nt.Ins.grow{+e, +d}:
      (exp.rt_ok.to_all(lim, e, K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), h)),
       ins.rt_ok.to_all(lim, d, K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), h)))
    case Nt.Ins.flat_get{+e, +d}:
      (exp.rt_ok.to_all(lim, e, K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), h)),
       ins.rt_ok.to_all(lim, d, K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), h)))
    case Nt.Ins.flat_set{+a, +e, +d}:
      +h1 = K.and.r(ExpRtOk(lim, a), ExpRtOk(lim, e) && InsRtOk(lim, d), h)
      (exp.rt_ok.to_all(lim, a, K.and.l(ExpRtOk(lim, a), ExpRtOk(lim, e) && InsRtOk(lim, d), h)),
       (exp.rt_ok.to_all(lim, e, K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), h1)),
        ins.rt_ok.to_all(lim, d, K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), h1))))
    case Nt.Ins.flat_grow{+e, +d}:
      (exp.rt_ok.to_all(lim, e, K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), h)),
       ins.rt_ok.to_all(lim, d, K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), h)))
    case Nt.Ins.jump{+f, +es}:
      (K.and.l(RtFnAt(lim, f), ExpsRtOk(lim, es), h),
       exps.rt_ok.to_all(lim, es, K.and.r(RtFnAt(lim, f), ExpsRtOk(lim, es), h)))
    case Nt.Ins.goto{+e, +es}:
      (exp.rt_ok.to_all(lim, e, K.and.l(ExpRtOk(lim, e), ExpsRtOk(lim, es), h)),
       exps.rt_ok.to_all(lim, es, K.and.r(ExpRtOk(lim, e), ExpsRtOk(lim, es), h)))
    case Nt.Ins.ret{+e}:
      exp.rt_ok.to_all(lim, e, h)
    case Nt.Ins.trap{}:
      Unit{}

def fun.body.rt_ok(+lim: Nat, f: Nt.Fun, h: {FunRtOk(lim, f) == True{} : Bool}) ->
  {BodyRtOkAt(lim, Cd.Fun.body(f)) == True{} : Bool}:
  match f h:
    case Nt.Fun{+g, +n, +c} hc:
      body.rt_ok.of(lim, Cd.Fun.body(Nt.Fun{g, n, c}),
        fun.body.all(Nt.Fun{g, n, c}, (fn => {RtFnAt(lim, fn) == True{} : Bool}), (_ => Unit), ins.rt_ok.to_all(lim, c, hc)))

def funs.rt_ok.from(+lim: Nat, fs: List<&2, Nt.Fun>, +h: {FunsAstRtOk(lim, fs) == True{} : Bool}) ->
  {FunsRtOkAt(lim, fs) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      K.and.i(BodyRtOkAt(lim, Cd.Fun.body(f)), FunsRtOkAt(lim, rest),
        fun.body.rt_ok(lim, f, K.and.l(FunRtOk(lim, f), FunsAstRtOk(lim, rest), h)),
        funs.rt_ok.from(lim, rest, K.and.r(FunRtOk(lim, f), FunsAstRtOk(lim, rest), h)))

def rt.ok.status.ast(+y: Rt.Layout) -> {FunsAstRtOk(128n, Rt.Runtime.funs.of(y)) == True{} : Bool}:
  {==}

def rt.ok.status(+y: Rt.Layout) -> {FunsRtOkAt(128n, Rt.Runtime.funs.of(y)) == True{} : Bool}:
  funs.rt_ok.from(128n, Rt.Runtime.funs.of(y), rt.ok.status.ast(y))

def rt.ok.full.ast(+y: Rt.Layout) -> {FunsAstRtOk(129n, Rt.Runtime.funs.of(y)) == True{} : Bool}:
  {==}

def rt.ok.full(+y: Rt.Layout) -> {FunsRtOkAt(129n, Rt.Runtime.funs.of(y)) == True{} : Bool}:
  funs.rt_ok.from(129n, Rt.Runtime.funs.of(y), rt.ok.full.ast(y))

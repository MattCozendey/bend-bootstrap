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
  +hx: {WsRtOkAt(lim, xs) == True{} : Bool}, hacc: {WsRtOkAt(lim, acc) == True{} : Bool}) ->
  {WsRtOkAt(lim, List.reverse.go(&2, Cd.Word32, xs, acc)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hacc
    case Con{+w, +rest}:
      ws.rt_ok.rev_go(lim, rest, Con{w, acc},
        K.and.r(W32RtOkAt(lim, w), WsRtOkAt(lim, rest), hx),
        K.and.i(W32RtOkAt(lim, w), WsRtOkAt(lim, acc), K.and.l(W32RtOkAt(lim, w), WsRtOkAt(lim, rest), hx), hacc))

def ref.mode.words.rt_ok(+lim: Nat, r: Cd.Ref, +at: U32, +tl: List<&2, Cd.Word32>,
  +hr: {RefRtOk(lim, r) == True{} : Bool}, htl: {WsRtOkAt(lim, tl) == True{} : Bool}) ->
  {WsRtOkAt(lim, Cd.Mode.words(Cd.Ref.mode(r, at), tl)) == True{} : Bool}:
  match r:
    case Cd.Ref.local{_}:
      htl
    case Cd.Ref.const{+lo, +hi}:
      K.and.i(W32RtOkAt(lim, lo), W32RtOkAt(lim, hi) && WsRtOkAt(lim, tl),
        K.and.l(W32RtOkAt(lim, lo), W32RtOkAt(lim, hi), hr),
        K.and.i(W32RtOkAt(lim, hi), WsRtOkAt(lim, tl), K.and.r(W32RtOkAt(lim, lo), W32RtOkAt(lim, hi), hr), htl))
    case Cd.Ref.cell{_, _}:
      htl
    case Cd.Ref.reg{_}:
      htl
    case Cd.Ref.any{}:
      htl

def modes.instr.rt_ok(+lim: Nat, mx: Cd.Mode, my: Cd.Mode, +o: U32, +e: U32, +d: Cd.Word32, +r: List<&2, Cd.Word32>,
  hd: {W32RtOkAt(lim, d) == True{} : Bool}, hr: {WsRtOkAt(lim, r) == True{} : Bool}) ->
  {WsRtOkAt(lim, Cd.Modes.instr(mx, my, o, e, d, r)) == True{} : Bool}:
  match mx my:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _}:
      K.and.i(W32RtOkAt(lim, d), WsRtOkAt(lim, r), hd, hr)

def instrs.words.rt_ok(+lim: Nat, xs: List<&2, Cd.Instr>, +at: U32, +ks: List<&2, Cd.Word32>,
  +hxs: {InstrsRtOk(lim, xs) == True{} : Bool}, hks: {WsRtOkAt(lim, ks) == True{} : Bool}) ->
  {WsRtOkAt(lim, Cd.Instrs.words(xs, at, ks)) == True{} : Bool}:
  match xs:
    case Nil{}:
      ws.rt_ok.rev_go(lim, ks, Nil{}, hks, {==})
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest}:
      +mx = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(mx))
      +my = Cd.Ref.mode(y, a2)
      +mw = Cd.Mode.words(mx, Cd.Mode.words(my, Nil{}))
      +ks2 = List.reverse.go(&2, Cd.Word32, mw, ks)
      +at2 = U32.sub(U32.add(a2, Cd.Mode.size(my)), 4)
      +hi = K.and.l(InstrRtOk(lim, Cd.Instr{o, x, y, e, d}), InstrsRtOk(lim, rest), hxs)
      +hrest = K.and.r(InstrRtOk(lim, Cd.Instr{o, x, y, e, d}), InstrsRtOk(lim, rest), hxs)
      +hx = K.and.l(RefRtOk(lim, x), RefRtOk(lim, y) && W32RtOkAt(lim, d), hi)
      +hyd = K.and.r(RefRtOk(lim, x), RefRtOk(lim, y) && W32RtOkAt(lim, d), hi)
      +hy = K.and.l(RefRtOk(lim, y), W32RtOkAt(lim, d), hyd)
      +hd = K.and.r(RefRtOk(lim, y), W32RtOkAt(lim, d), hyd)
      +hmw : {WsRtOkAt(lim, mw) == True{} : Bool} =
        ref.mode.words.rt_ok(lim, x, at, Cd.Mode.words(my, Nil{}), hx, ref.mode.words.rt_ok(lim, y, a2, Nil{}, hy, {==}))
      +hks2 : {WsRtOkAt(lim, ks2) == True{} : Bool} = ws.rt_ok.rev_go(lim, mw, ks, hmw, hks)
      modes.instr.rt_ok(lim, mx, my, Ma.Op.number(o), e, d, Cd.Instrs.words(rest, at2, ks2), hd,
        instrs.words.rt_ok(lim, rest, at2, ks2, hrest, hks2))

def out.body.rt_ok(+lim: Nat, o: Cd.Out, +f: Nt.Fn, +k: Nat, ho: {OutRtOk(lim, o) == True{} : Bool}) ->
  {BodyRtOkAt(lim, Cd.Out.body(o, f, k)) == True{} : Bool}:
  match o:
    case Cd.Out{+n, _, +xs}:
      instrs.words.rt_ok(lim, xs, U32.shln(n, 2n), Nil{}, ho, {==})

# Out combinator closure lemmas
# -----------------------------

def out.ins.rt_ok(+lim: Nat, o: Cd.Out, +i: Cd.Instr,
  hi: {InstrRtOk(lim, i) == True{} : Bool}, ho: {OutRtOk(lim, o) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Out.ins(o, i)) == True{} : Bool}:
  match o:
    case Cd.Out{_, _, +xs}:
      K.and.i(InstrRtOk(lim, i), InstrsRtOk(lim, xs), hi, ho)

def out.uses.rt_ok(+lim: Nat, o: Cd.Out, +i: Nat, ho: {OutRtOk(lim, o) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Out.uses(o, i)) == True{} : Bool}:
  match o:
    case Cd.Out{_, _, _}:
      ho

def put.rt_ok(+lim: Nat, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  hx: {RefRtOk(lim, x) == True{} : Bool}, hy: {RefRtOk(lim, y) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Put(o, x, y, d, r)) == True{} : Bool}:
  out.ins.rt_ok(lim, r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}},
    K.and.i(RefRtOk(lim, x), RefRtOk(lim, y) && True{}, hx, K.and.i(RefRtOk(lim, y), True{}, hy, {==})), hr)

def give.rt_ok(+lim: Nat, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  hx: {RefRtOk(lim, x) == True{} : Bool}, hy: {RefRtOk(lim, y) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Give(o, x, y, d, r)) == True{} : Bool}:
  out.uses.rt_ok(lim, Cd.Put(o, x, y, d, r), d, put.rt_ok(lim, o, x, y, d, r, hx, hy, hr))

def test.rt_ok(+lim: Nat, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out,
  hx: {RefRtOk(lim, x) == True{} : Bool}, hy: {RefRtOk(lim, y) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Test(o, x, y, k, r)) == True{} : Bool}:
  out.ins.rt_ok(lim, r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)},
    K.and.i(RefRtOk(lim, x), RefRtOk(lim, y) && True{}, hx, K.and.i(RefRtOk(lim, y), True{}, hy, {==})), hr)

def go.rt_ok(+lim: Nat, +k: U32, +r: Cd.Out, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Go(k, r)) == True{} : Bool}:
  out.ins.rt_ok(lim, r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k, r)}, {==}, hr)

def last.rt_ok(+lim: Nat, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out,
  hx: {RefRtOk(lim, x) == True{} : Bool}, hy: {RefRtOk(lim, y) == True{} : Bool}, hd: {W32RtOkAt(lim, d) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Last(o, x, y, i, d, r)) == True{} : Bool}:
  out.ins.rt_ok(lim, r, Cd.Instr{o, x, y, U32.from_nat(i), d},
    K.and.i(RefRtOk(lim, x), RefRtOk(lim, y) && W32RtOkAt(lim, d), hx, K.and.i(RefRtOk(lim, y), W32RtOkAt(lim, d), hy, hd)), hr)

def host.put.rt_ok(+lim: Nat, +s: U32, +x: Cd.Ref, +y: Cd.Ref, +r: Cd.Out,
  hx: {RefRtOk(lim, x) == True{} : Bool}, hy: {RefRtOk(lim, y) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Host.put(s, x, y, r)) == True{} : Bool}:
  out.ins.rt_ok(lim, r, Cd.Instr{Ma.Op.host{}, x, y, 0, Cd.Word32.k{s}},
    K.and.i(RefRtOk(lim, x), RefRtOk(lim, y) && True{}, hx, K.and.i(RefRtOk(lim, y), True{}, hy, {==})), hr)

def reg.put.rt_ok(+lim: Nat, +i: U32, +x: Cd.Ref, +r: Cd.Out,
  hx: {RefRtOk(lim, x) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Reg.put(i, x, r)) == True{} : Bool}:
  out.ins.rt_ok(lim, r, Cd.Instr{Ma.Op.set{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{i}},
    K.and.i(RefRtOk(lim, x), True{}, hx, {==}), hr)

def steps.put.rt_ok(+lim: Nat, ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out,
  +hss: {StepsRtOk(lim, ss) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Steps.put(ss, h, k, r)) == True{} : Bool}:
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
  hx: {StepsRtOk(lim, xs) == True{} : Bool}, hy: {StepsRtOk(lim, ys) == True{} : Bool}) ->
  {StepsRtOk(lim, Bool.pick(List<&2, Cd.Step>, b, xs, ys)) == True{} : Bool}:
  match b:
    case True{}:
      hx
    case False{}:
      hy

def pick.step.rt_ok(+lim: Nat, b: Bool, +x: Cd.Step, +y: Cd.Step,
  hx: {StepRtOk(lim, x) == True{} : Bool}, hy: {StepRtOk(lim, y) == True{} : Bool}) ->
  {StepRtOk(lim, Bool.pick(Cd.Step, b, x, y)) == True{} : Bool}:
  match b:
    case True{}:
      hx
    case False{}:
      hy

def steps.join.rt_ok(+lim: Nat, xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>,
  +hx: {StepsRtOk(lim, xs) == True{} : Bool}, hy: {StepsRtOk(lim, ys) == True{} : Bool}) ->
  {StepsRtOk(lim, Cd.Steps.join(xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+s, +rest}:
      K.and.i(StepRtOk(lim, s), StepsRtOk(lim, Cd.Steps.join(rest, ys)),
        K.and.l(StepRtOk(lim, s), StepsRtOk(lim, rest), hx),
        steps.join.rt_ok(lim, rest, ys, K.and.r(StepRtOk(lim, s), StepsRtOk(lim, rest), hx), hy))

def one.step.rt_ok(+lim: Nat, +x: Cd.Ref, +y: Cd.Ref,
  hx: {RefRtOk(lim, x) == True{} : Bool}, hy: {RefRtOk(lim, y) == True{} : Bool}) ->
  {(RefRtOk(lim, x) && RefRtOk(lim, y)) && True{} == True{} : Bool}:
  K.and.i(RefRtOk(lim, x) && RefRtOk(lim, y), True{}, K.and.i(RefRtOk(lim, x), RefRtOk(lim, y), hx, hy), {==})

def ref.t.rt_ok(+lim: Nat, +x: Cd.Ref, hx: {RefRtOk(lim, x) == True{} : Bool}) ->
  {(RefRtOk(lim, x) && True{}) && True{} == True{} : Bool}:
  K.and.i(RefRtOk(lim, x) && True{}, True{}, K.and.i(RefRtOk(lim, x), True{}, hx, {==}), {==})

def special.is.rt_ok(+lim: Nat, s: Nt.Special, +x: Cd.Ref, hx: {RefRtOk(lim, x) == True{} : Bool}) ->
  {StepsRtOk(lim, Cd.Special.is(s, x)) == True{} : Bool}:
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

def count.is.rt_ok(+lim: Nat, n: Nat, +x: Cd.Ref, +hx: {RefRtOk(lim, x) == True{} : Bool}) ->
  {StepsRtOk(lim, Cd.Count.is(n, x)) == True{} : Bool}:
  match n:
    case 0n:
      ref.t.rt_ok(lim, x, hx)
    case 1n+(+p):
      pick.steps.rt_ok(lim, Nat.is_lt(p, 15n), [Cd.Step.need{Ma.Op.high{}, x, Cd.Const(47, U32.or(32, U32.from_nat(1n+p)))}], Cd.Never(x),
        ref.t.rt_ok(lim, x, hx), ref.t.rt_ok(lim, x, hx))

def fields.is.non.rt_ok(+lim: Nat, +s0: Nt.Special, +n: Nat, +x: Cd.Ref, +hx: {RefRtOk(lim, x) == True{} : Bool}) ->
  {StepsRtOk(lim, Con{Bool.pick(Cd.Step, Nat.is_eq(Cd.Special.count(s0), n), Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()}), Cd.Count.is(n, x)}) == True{} : Bool}:
  K.and.i(StepRtOk(lim, Bool.pick(Cd.Step, Nat.is_eq(Cd.Special.count(s0), n), Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()})),
    StepsRtOk(lim, Cd.Count.is(n, x)),
    pick.step.rt_ok(lim, Nat.is_eq(Cd.Special.count(s0), n), Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()},
      K.and.i(RefRtOk(lim, x), True{}, hx, {==}), K.and.i(RefRtOk(lim, x), True{}, hx, {==})),
    count.is.rt_ok(lim, n, x, hx))

def fields.is.rt_ok(+lim: Nat, s: Nt.Special, +n: Nat, +x: Cd.Ref, +hx: {RefRtOk(lim, x) == True{} : Bool}) ->
  {StepsRtOk(lim, Cd.Fields.is(s, n, x)) == True{} : Bool}:
  match s:
    case Nt.Special.none{}:
      count.is.rt_ok(lim, n, x, hx)
    case Nt.Special.zero{}:
      fields.is.non.rt_ok(lim, Nt.Special.zero{}, n, x, hx)
    case Nt.Special.succ{}:
      fields.is.non.rt_ok(lim, Nt.Special.succ{}, n, x, hx)
    case Nt.Special.wnil{}:
      fields.is.non.rt_ok(lim, Nt.Special.wnil{}, n, x, hx)
    case Nt.Special.wcon{}:
      fields.is.non.rt_ok(lim, Nt.Special.wcon{}, n, x, hx)
    case Nt.Special.u32{}:
      fields.is.non.rt_ok(lim, Nt.Special.u32{}, n, x, hx)

def cell.is.rt_ok(+lim: Nat, n: Nat, +k: List<&2, Word(8n)>, +x: Cd.Ref, +hx: {RefRtOk(lim, x) == True{} : Bool}) ->
  {StepsRtOk(lim, Cd.Cell.is(n, k, x)) == True{} : Bool}:
  match n:
    case 0n:
      ref.t.rt_ok(lim, x, hx)
    case 1n+(+p):
      pick.steps.rt_ok(lim, Nat.is_lt(p, 15n), [Cd.Step.need{Ma.Op.high{}, x, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}}], Cd.Never(x),
        ref.t.rt_ok(lim, x, hx), ref.t.rt_ok(lim, x, hx))

def rel.steps.rt_ok(+lim: Nat, r: Nt.Rel, +x: Cd.Ref, +y: Cd.Ref,
  hx: {RefRtOk(lim, x) == True{} : Bool}, hy: {RefRtOk(lim, y) == True{} : Bool}) ->
  {StepsRtOk(lim, Cd.Rel.steps(r, x, y)) == True{} : Bool}:
  match r:
    case Nt.Rel.eq{}:
      one.step.rt_ok(lim, x, y, hx, hy)
    case Nt.Rel.lt{}:
      one.step.rt_ok(lim, x, y, hx, hy)
    case Nt.Rel.bit{}:
      ref.t.rt_ok(lim, x, hx)

def test.steps.rt_ok(+lim: Nat, o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref,
  +hx: {RefRtOk(lim, x) == True{} : Bool}, +hy: {RefRtOk(lim, y) == True{} : Bool}) ->
  {StepsRtOk(lim, Cd.Test.steps(o, x, y)) == True{} : Bool}:
  match o:
    case Nt.Test.eq{}:
      one.step.rt_ok(lim, x, y, hx, hy)
    case Nt.Test.lt{}:
      one.step.rt_ok(lim, x, y, hx, hy)
    case Nt.Test.is_ctor{}:
      ref.t.rt_ok(lim, x, hx)
    case Nt.Test.ctor{+k}:
      steps.join.rt_ok(lim, Cd.Special.is(Nt.Special.of(k), x), [Cd.Step.need{Ma.Op.kind{}, x, Cd.Label(k)}],
        special.is.rt_ok(lim, Nt.Special.of(k), x, hx), ref.t.rt_ok(lim, x, hx))
    case Nt.Test.count{+k, +n}:
      fields.is.rt_ok(lim, Nt.Special.of(k), n, x, hx)
    case Nt.Test.exact{+k, +n}:
      +s = Nt.Special.of(k)
      steps.join.rt_ok(lim, Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(s), n), Cd.Special.is(s, x), Nil{}), Cd.Cell.is(n, k, x),
        pick.steps.rt_ok(lim, Nat.is_eq(Cd.Special.count(s), n), Cd.Special.is(s, x), Nil{}, special.is.rt_ok(lim, s, x, hx), {==}),
        cell.is.rt_ok(lim, n, k, x, hx))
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
      rel.steps.rt_ok(lim, r, x, y, hx, hy)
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

def prim.calc.rt_ok(+lim: Nat, p: Nt.Prim, +x: Cd.Ref, +y: Cd.Ref,
  +hx: {RefRtOk(lim, x) == True{} : Bool}, +hy: {RefRtOk(lim, y) == True{} : Bool}) ->
  {CalcRtOk(lim, Cd.Prim.calc(p, x, y)) == True{} : Bool}:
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

def op.calc.rt_ok(+lim: Nat, o: Nt.Op, +x: Cd.Ref, +y: Cd.Ref,
  +hx: {RefRtOk(lim, x) == True{} : Bool}, +hy: {RefRtOk(lim, y) == True{} : Bool}) ->
  {CalcRtOk(lim, Cd.Op.calc(o, x, y)) == True{} : Bool}:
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
      prim.calc.rt_ok(lim, p, x, y, hx, hy)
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

def special.field.rt_ok(+lim: Nat, s: Nt.Special, i: Nat, +x: Cd.Ref,
  hx: {RefRtOk(lim, x) == True{} : Bool}) ->
  {CalcRtOk(lim, Cd.Special.field(s, i, x)) == True{} : Bool}:
  match s i:
    case Nt.Special.succ{} _:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Special.wcon{} 0n:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Special.wcon{} 1n+_:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Special.zero{} _:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Special.wnil{} _:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Special.u32{} _:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})
    case Nt.Special.none{} _:
      K.and.i(RefRtOk(lim, x), True{}, hx, {==})

def calc.put.rt_ok(+lim: Nat, c: Cd.Calc, +d: Nat, +r: Cd.Out,
  +hc: {CalcRtOk(lim, c) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Calc.put(c, d, r)) == True{} : Bool}:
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
  hx: {RefRtOk(lim, x) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Load.put(x, i, d, r)) == True{} : Bool}:
  give.rt_ok(lim, Ma.Op.load{}, x, Cd.Num(i), d, r, hx, {==}, hr)

def field.put.non.rt_ok(+lim: Nat, +s0: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out,
  +hx: {RefRtOk(lim, x) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)),
    Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r))))) == True{} : Bool}:
  +cell = Cd.Load.put(x, i, d, r)
  test.rt_ok(lim, Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell),
    Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), cell)), hx, {==},
    calc.put.rt_ok(lim, Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), cell),
      special.field.rt_ok(lim, s0, i, x, hx), go.rt_ok(lim, Cd.Out.count(r), cell, load.put.rt_ok(lim, x, i, d, r, hx, hr))))

def field.put.rt_ok(+lim: Nat, s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out,
  +hx: {RefRtOk(lim, x) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Field.put(s, i, x, d, r)) == True{} : Bool}:
  match s:
    case Nt.Special.none{}:
      load.put.rt_ok(lim, x, i, d, r, hx, hr)
    case Nt.Special.zero{}:
      field.put.non.rt_ok(lim, Nt.Special.zero{}, i, x, d, r, hx, hr)
    case Nt.Special.succ{}:
      field.put.non.rt_ok(lim, Nt.Special.succ{}, i, x, d, r, hx, hr)
    case Nt.Special.wnil{}:
      field.put.non.rt_ok(lim, Nt.Special.wnil{}, i, x, d, r, hx, hr)
    case Nt.Special.wcon{}:
      field.put.non.rt_ok(lim, Nt.Special.wcon{}, i, x, d, r, hx, hr)
    case Nt.Special.u32{}:
      field.put.non.rt_ok(lim, Nt.Special.u32{}, i, x, d, r, hx, hr)

def grow.put.rt_ok(+lim: Nat, +b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out,
  +hx: {RefRtOk(lim, x) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Grow.put(b, x, d, t, r)) == True{} : Bool}:
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = Cd.Give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no)))
  +nn = Cd.Out.count(no)
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, nn, yes)))
  +hno = give.rt_ok(lim, Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r, {==}, {==}, hr)
  +hyes = give.rt_ok(lim, Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no)), {==}, {==},
    reg.put.rt_ok(lim, p, l, Cd.Go(Cd.Out.count(r), no), {==}, go.rt_ok(lim, Cd.Out.count(r), no, hno)))
  +hask = host.put.rt_ok(lim, Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, nn, yes)), {==}, {==},
    reg.put.rt_ok(lim, q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, nn, yes), {==},
      test.rt_ok(lim, Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, nn, yes, {==}, {==}, hyes)))
  test.rt_ok(lim, Ma.Op.lt{}, x, Cd.Const(65536, 0), nn,
    Cd.Give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), nn,
      Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)))), hx, {==},
    give.rt_ok(lim, Ma.Op.add{}, Cd.Ref.reg{p}, x, t, Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), nn,
      Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask))), {==}, hx,
      test.rt_ok(lim, Ma.Op.lt{}, l, Cd.Const(65536, 0), nn,
        Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)), {==}, {==},
        test.rt_ok(lim, Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask), {==}, {==},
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

def ptr.high.rt_ok(+lim: Nat, t: Nt.Cell, +d: Bool, +u: Bool) -> {W32RtOkAt(lim, Cd.Ptr.high(t, d, u)) == True{} : Bool}:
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

def wd.ref.rt_ok(+lim: Nat, w: Nt.Wd, h: {WdRtOk(lim, w) == True{} : Bool}) -> {RefRtOk(lim, Cd.Wd.ref(w)) == True{} : Bool}:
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

def load.ref.rt_ok(+lim: Nat, ok: Bool, x: Nt.Exp, +i: Nat, +t: Nat) ->
  {RefRtOk(lim, Maybe.default(&2, Cd.Ref, Cd.Load.ref(ok, x, i), Cd.Ref.local{t})) == True{} : Bool}:
  match ok x:
    case True{} Nt.Exp.loc{_}:
      {==}
    case True{} Nt.Exp.imm{_}:
      {==}
    case True{} Nt.Exp.reg{_}:
      {==}
    case True{} Nt.Exp.load{_, _}:
      {==}
    case True{} Nt.Exp.field{_, _, _}:
      {==}
    case True{} Nt.Exp.byte{_, _}:
      {==}
    case True{} Nt.Exp.op{_, _, _}:
      {==}
    case True{} Nt.Exp.if{_, _, _, _, _}:
      {==}
    case False{} _:
      {==}

def exp.ref.rt_ok(+lim: Nat, e: Nt.Exp, +ok: Bool, +t: Nat, h: {ExpRtOk(lim, e) == True{} : Bool}) ->
  {RefRtOk(lim, Cd.Exp.ref(e, ok, t)) == True{} : Bool}:
  match e:
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.imm{w}:
      wd.ref.rt_ok(lim, w, h)
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{x, +i}:
      load.ref.rt_ok(lim, ok && Nat.is_lt(i, 1000n), x, i, t)
    case Nt.Exp.field{_, _, _}:
      {==}
    case Nt.Exp.byte{_, _}:
      {==}
    case Nt.Exp.op{_, _, _}:
      {==}
    case Nt.Exp.if{_, _, _, _, _}:
      {==}

def pick.out.rt_ok(+lim: Nat, b: Bool, +o1: Cd.Out, +o2: Cd.Out,
  h1: {OutRtOk(lim, o1) == True{} : Bool}, h2: {OutRtOk(lim, o2) == True{} : Bool}) ->
  {OutRtOk(lim, Bool.pick(Cd.Out, b, o1, o2)) == True{} : Bool}:
  match b:
    case True{}:
      h1
    case False{}:
      h2

def exp.put.rt_ok(+lim: Nat, e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
  +he: {ExpRtOk(lim, e) == True{} : Bool}, +hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Exp.put(e, d, t, r)) == True{} : Bool}:
  match e:
    case Nt.Exp.loc{+i}:
      give.rt_ok(lim, Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r, {==}, {==}, hr)
    case Nt.Exp.imm{+w}:
      give.rt_ok(lim, Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r, wd.ref.rt_ok(lim, w, he), {==}, hr)
    case Nt.Exp.reg{+i}:
      give.rt_ok(lim, Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r, {==}, {==}, hr)
    case Nt.Exp.load{+x, +i}:
      pick.out.rt_ok(lim, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})),
        Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
        Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r),
          Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))),
        give.rt_ok(lim, Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r,
          exp.ref.rt_ok(lim, Nt.Exp.load{x, i}, True{}, t, he), {==}, hr),
        pick.out.rt_ok(lim, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})),
          Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r),
          Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)),
          load.put.rt_ok(lim, Cd.Exp.ref(x, False{}, t), i, d, r, exp.ref.rt_ok(lim, x, False{}, t, he), hr),
          exp.put.rt_ok(lim, x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r), he, load.put.rt_ok(lim, Cd.Ref.local{t}, i, d, r, {==}, hr))))
    case Nt.Exp.field{+k, +x, +i}:
      +o = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      +ho = field.put.rt_ok(lim, Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r, exp.ref.rt_ok(lim, x, False{}, t, he), hr)
      pick.out.rt_ok(lim, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o, Cd.Exp.put(x, t, t, o), ho, exp.put.rt_ok(lim, x, t, t, o, he, ho))
    case Nt.Exp.byte{+x, +y}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y), he)
      +hy = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y), he)
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +ho = give.rt_ok(lim, Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r, exp.ref.rt_ok(lim, x, True{}, t, hx), exp.ref.rt_ok(lim, y, ok, u, hy), hr)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o))
      +hp = pick.out.rt_ok(lim, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o), ho, exp.put.rt_ok(lim, y, u, u, o, hy, ho))
      pick.out.rt_ok(lim, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), hp, exp.put.rt_ok(lim, x, t, t, p, hx, hp))
    case Nt.Exp.op{+op, +x, +y}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y), he)
      +hy = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y), he)
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)
      +ho = calc.put.rt_ok(lim, Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r,
        op.calc.rt_ok(lim, op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), exp.ref.rt_ok(lim, x, True{}, t, hx), exp.ref.rt_ok(lim, y, ok, u, hy)), hr)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o))
      +hp = pick.out.rt_ok(lim, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o), ho, exp.put.rt_ok(lim, y, u, u, o, hy, ho))
      pick.out.rt_ok(lim, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), hp, exp.put.rt_ok(lim, x, t, t, p, hx, hp))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, a) && ExpRtOk(lim, b)), he)
      +hr1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, a) && ExpRtOk(lim, b)), he)
      +hy = K.and.l(ExpRtOk(lim, y), ExpRtOk(lim, a) && ExpRtOk(lim, b), hr1)
      +hab = K.and.r(ExpRtOk(lim, y), ExpRtOk(lim, a) && ExpRtOk(lim, b), hr1)
      +ha = K.and.l(ExpRtOk(lim, a), ExpRtOk(lim, b), hab)
      +hb = K.and.r(ExpRtOk(lim, a), ExpRtOk(lim, b), hab)
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m = Cd.Exp.put(b, d, t, r)
      +h = Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), m))
      +q = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +hq = steps.put.rt_ok(lim, Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h,
        test.steps.rt_ok(lim, op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), exp.ref.rt_ok(lim, x, True{}, t, hx), exp.ref.rt_ok(lim, y, ok, u, hy)),
        exp.put.rt_ok(lim, a, d, t, Cd.Go(Cd.Out.count(r), m), ha, go.rt_ok(lim, Cd.Out.count(r), m, exp.put.rt_ok(lim, b, d, t, r, hb, hr))))
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hp = pick.out.rt_ok(lim, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), hq, exp.put.rt_ok(lim, y, u, u, q, hy, hq))
      pick.out.rt_ok(lim, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), hp, exp.put.rt_ok(lim, x, t, t, p, hx, hp))

def exp.need.rt_ok(+lim: Nat, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  he: {ExpRtOk(lim, e) == True{} : Bool}, +hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Exp.need(e, ok, t, r)) == True{} : Bool}:
  pick.out.rt_ok(lim, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, Cd.Exp.put(e, t, t, r), hr, exp.put.rt_ok(lim, e, t, t, r, he, hr))

def args.one.rt_ok(+lim: Nat, +one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out,
  +hx: {ExpRtOk(lim, x) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Args.one(one, x, i, t, r)) == True{} : Bool}:
  exp.need.rt_ok(lim, x, True{}, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r), hx,
    put.rt_ok(lim, one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r, exp.ref.rt_ok(lim, x, True{}, t, hx), {==}, hr))

def args.two.rt_ok(+lim: Nat, +two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out,
  +hx: {ExpRtOk(lim, x) == True{} : Bool}, +hy: {ExpRtOk(lim, y) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Args.two(two, x, y, i, t, r)) == True{} : Bool}:
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +o = Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  exp.need.rt_ok(lim, x, True{}, t, Cd.Exp.need(y, ok, u, o), hx,
    exp.need.rt_ok(lim, y, ok, u, o, hy, put.rt_ok(lim, two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r,
      exp.ref.rt_ok(lim, x, True{}, t, hx), exp.ref.rt_ok(lim, y, ok, u, hy), hr)))

def jump.put.rt_ok(+lim: Nat, es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: {ExpsRtOk(lim, es) == True{} : Bool}, +hf: {W32RtOkAt(lim, f) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Jump.put(es, f, i, t, r)) == True{} : Bool}:
  match es:
    case Nil{}:
      last.rt_ok(lim, Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r, {==}, {==}, hf, hr)
    case Con{+x, Nil{}}:
      +hx = K.and.l(ExpRtOk(lim, x), True{}, hes)
      exp.need.rt_ok(lim, x, False{}, t, Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r), hx,
        last.rt_ok(lim, Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r, exp.ref.rt_ok(lim, x, False{}, t, hx), {==}, hf, hr))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && True{}, hes)
      +hy = K.and.l(ExpRtOk(lim, y), True{}, K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && True{}, hes))
      +u = Cd.Exp.next(x, False{}, t)
      +o = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      exp.need.rt_ok(lim, x, False{}, t, Cd.Exp.need(y, False{}, u, o), hx,
        exp.need.rt_ok(lim, y, False{}, u, o, hy, last.rt_ok(lim, Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r,
          exp.ref.rt_ok(lim, x, False{}, t, hx), exp.ref.rt_ok(lim, y, False{}, u, hy), hf, hr)))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, z) && ExpsRtOk(lim, rest)), hes)
      +hr1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, z) && ExpsRtOk(lim, rest)), hes)
      +hy = K.and.l(ExpRtOk(lim, y), ExpRtOk(lim, z) && ExpsRtOk(lim, rest), hr1)
      +hrest = K.and.r(ExpRtOk(lim, y), ExpRtOk(lim, z) && ExpsRtOk(lim, rest), hr1)
      args.two.rt_ok(lim, Ma.Op.arg_two{}, x, y, i, t, Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r), hx, hy,
        jump.put.rt_ok(lim, Con{z, rest}, f, 2n+i, t, r, hrest, hf, hr))

def goto.put.rt_ok(+lim: Nat, es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: {ExpsRtOk(lim, es) == True{} : Bool}, +hg: {ExpRtOk(lim, g) == True{} : Bool}, +hn: {W32RtOkAt(lim, n) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Goto.put(es, g, n, i, t, r)) == True{} : Bool}:
  match es:
    case Nil{}:
      exp.need.rt_ok(lim, g, False{}, t, Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r), hg,
        last.rt_ok(lim, Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r, exp.ref.rt_ok(lim, g, False{}, t, hg), {==}, hn, hr))
    case Con{+y, Nil{}}:
      +hy = K.and.l(ExpRtOk(lim, y), True{}, hes)
      +u = Cd.Exp.next(g, False{}, t)
      +o = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)
      exp.need.rt_ok(lim, g, False{}, t, Cd.Exp.need(y, False{}, u, o), hg,
        exp.need.rt_ok(lim, y, False{}, u, o, hy, last.rt_ok(lim, Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r,
          exp.ref.rt_ok(lim, g, False{}, t, hg), exp.ref.rt_ok(lim, y, False{}, u, hy), hn, hr)))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && True{}, hes)
      +hy = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && True{}, hes)
      args.one.rt_ok(lim, Ma.Op.arg{}, x, i, t, Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r), hx,
        goto.put.rt_ok(lim, Con{y, Nil{}}, g, n, 1n+i, t, r, hy, hg, hn, hr))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, z) && ExpsRtOk(lim, rest)), hes)
      +hr1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, z) && ExpsRtOk(lim, rest)), hes)
      +hy = K.and.l(ExpRtOk(lim, y), ExpRtOk(lim, z) && ExpsRtOk(lim, rest), hr1)
      +hrest = K.and.r(ExpRtOk(lim, y), ExpRtOk(lim, z) && ExpsRtOk(lim, rest), hr1)
      args.two.rt_ok(lim, Ma.Op.arg_two{}, x, y, i, t, Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r), hx, hy,
        goto.put.rt_ok(lim, Con{z, rest}, g, n, 2n+i, t, r, hrest, hg, hn, hr))

def call.put.rt_ok(+lim: Nat, es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: {ExpsRtOk(lim, es) == True{} : Bool}, +hf: {RefRtOk(lim, f) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Call.put(es, f, d, i, t, r)) == True{} : Bool}:
  match es:
    case Nil{}:
      out.uses.rt_ok(lim, Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r), d,
        last.rt_ok(lim, Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r, {==}, hf, {==}, hr))
    case Con{+x, Nil{}}:
      +hx = K.and.l(ExpRtOk(lim, x), True{}, hes)
      +o = Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r), d)
      exp.need.rt_ok(lim, x, False{}, t, o, hx,
        out.uses.rt_ok(lim, Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r), d,
          last.rt_ok(lim, Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r,
            exp.ref.rt_ok(lim, x, False{}, t, hx), hf, {==}, hr)))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && True{}, hes)
      +hy = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && True{}, hes)
      args.one.rt_ok(lim, Ma.Op.call_arg{}, x, i, t, Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r), hx,
        call.put.rt_ok(lim, Con{y, Nil{}}, f, d, 1n+i, t, r, hy, hf, hr))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, z) && ExpsRtOk(lim, rest)), hes)
      +hr1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, z) && ExpsRtOk(lim, rest)), hes)
      +hy = K.and.l(ExpRtOk(lim, y), ExpRtOk(lim, z) && ExpsRtOk(lim, rest), hr1)
      +hrest = K.and.r(ExpRtOk(lim, y), ExpRtOk(lim, z) && ExpsRtOk(lim, rest), hr1)
      args.two.rt_ok(lim, Ma.Op.call_arg_two{}, x, y, i, t, Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r), hx, hy,
        call.put.rt_ok(lim, Con{z, rest}, f, d, 2n+i, t, r, hrest, hf, hr))

def exps.need.rt_ok(+lim: Nat, es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out,
  +hes: {ExpsRtOk(lim, es) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Exps.need(es, t, r)) == True{} : Bool}:
  match es:
    case Nil{}:
      hr
    case Con{+e, +rest}:
      exp.need.rt_ok(lim, e, False{}, t, Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r),
        K.and.l(ExpRtOk(lim, e), ExpsRtOk(lim, rest), hes),
        exps.need.rt_ok(lim, rest, Cd.Exp.next(e, False{}, t), r, K.and.r(ExpRtOk(lim, e), ExpsRtOk(lim, rest), hes), hr))

def fields.put.rt_ok(+lim: Nat, es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out,
  +hes: {ExpsRtOk(lim, es) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Fields.put(es, i, t, r)) == True{} : Bool}:
  match es:
    case Nil{}:
      hr
    case Con{+x, Nil{}}:
      put.rt_ok(lim, Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r,
        exp.ref.rt_ok(lim, x, False{}, t, K.and.l(ExpRtOk(lim, x), True{}, hes)), {==}, hr)
    case Con{+x, Con{+y, +rest}}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && ExpsRtOk(lim, rest), hes)
      +hr1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && ExpsRtOk(lim, rest), hes)
      +hy = K.and.l(ExpRtOk(lim, y), ExpsRtOk(lim, rest), hr1)
      +hrest = K.and.r(ExpRtOk(lim, y), ExpsRtOk(lim, rest), hr1)
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      put.rt_ok(lim, Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, Cd.Fields.put(rest, 2n+i, v, r),
        exp.ref.rt_ok(lim, x, False{}, t, hx), exp.ref.rt_ok(lim, y, False{}, u, hy), fields.put.rt_ok(lim, rest, 2n+i, v, r, hrest, hr))

def cell.fields.two.other.rt_ok(+lim: Nat, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out,
  +hx: {ExpRtOk(lim, x) == True{} : Bool}, +hy: {ExpRtOk(lim, y) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i), Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, i), Cd.Exp.next(x, True{}, i)), 0n, r)))) == True{} : Bool}:
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  +o = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)
  exp.need.rt_ok(lim, x, True{}, i, Cd.Exp.need(y, ok, u, o), hx,
    exp.need.rt_ok(lim, y, ok, u, o, hy, put.rt_ok(lim, Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r,
      exp.ref.rt_ok(lim, x, True{}, i, hx), exp.ref.rt_ok(lim, y, ok, u, hy), hr)))

def cell.fields.two.rt_ok(+lim: Nat, ty: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out,
  +hx: {ExpRtOk(lim, x) == True{} : Bool}, +hy: {ExpRtOk(lim, y) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Cell.fields(ty, Con{x, Con{y, Nil{}}}, i, r)) == True{} : Bool}:
  match ty:
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      +u = Cd.Exp.next(x, False{}, i)
      +o1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
      +o2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1)
      exp.need.rt_ok(lim, x, False{}, i, Cd.Exp.need(y, True{}, u, o2), hx,
        exp.need.rt_ok(lim, y, True{}, u, o2, hy,
          put.rt_ok(lim, Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, o1, exp.ref.rt_ok(lim, y, True{}, u, hy), {==},
            put.rt_ok(lim, Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r, {==}, exp.ref.rt_ok(lim, x, False{}, i, hx), hr))))
    case Nt.Cell.pair{Bk.Quan.Q1{}}:
      cell.fields.two.other.rt_ok(lim, x, y, i, r, hx, hy, hr)
    case Nt.Cell.pair{Bk.Quan.Q2{}}:
      cell.fields.two.other.rt_ok(lim, x, y, i, r, hx, hy, hr)
    case Nt.Cell.ctor{_, _}:
      cell.fields.two.other.rt_ok(lim, x, y, i, r, hx, hy, hr)
    case Nt.Cell.con{}:
      cell.fields.two.other.rt_ok(lim, x, y, i, r, hx, hy, hr)
    case Nt.Cell.fun{}:
      cell.fields.two.other.rt_ok(lim, x, y, i, r, hx, hy, hr)
    case Nt.Cell.exp{}:
      cell.fields.two.other.rt_ok(lim, x, y, i, r, hx, hy, hr)
    case Nt.Cell.frame{}:
      cell.fields.two.other.rt_ok(lim, x, y, i, r, hx, hy, hr)

def cell.fields.rt_ok(+lim: Nat, +ty: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out,
  +hes: {ExpsRtOk(lim, es) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Cell.fields(ty, es, i, r)) == True{} : Bool}:
  match es:
    case Nil{}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, Nil{}, i, r), r, cell.fields.nil.eq(ty, i, r)) : {OutRtOk(lim, _) == True{} : Bool}
      hr
    case Con{+x, Nil{}}:
      +es0 : List<&2, Nt.Exp> = Con{x, Nil{}}
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, i, r), Cd.Exps.need(es0, i, Cd.Fields.put(es0, 0n, i, r)), cell.fields.one.eq(ty, x, i, r)) : {OutRtOk(lim, _) == True{} : Bool}
      exps.need.rt_ok(lim, es0, i, Cd.Fields.put(es0, 0n, i, r), hes, fields.put.rt_ok(lim, es0, 0n, i, r, hes, hr))
    case Con{+x, Con{+y, Nil{}}}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && True{}, hes)
      +hy = K.and.l(ExpRtOk(lim, y), True{}, K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && True{}, hes))
      cell.fields.two.rt_ok(lim, ty, x, y, i, r, hx, hy, hr)
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +es0 : List<&2, Nt.Exp> = Con{x, Con{y, Con{z, rest}}}
      %Equal.sym(Cd.Out, Cd.Cell.fields(ty, es0, i, r), Cd.Exps.need(es0, i, Cd.Fields.put(es0, 0n, i, r)), cell.fields.many.eq(ty, x, y, z, rest, i, r)) : {OutRtOk(lim, _) == True{} : Bool}
      exps.need.rt_ok(lim, es0, i, Cd.Fields.put(es0, 0n, i, r), hes, fields.put.rt_ok(lim, es0, 0n, i, r, hes, hr))

def cell.put.rt_ok(+lim: Nat, +ty: Nt.Cell, +es: List<&2, Nt.Exp>, +n: Nat, +r: Cd.Out,
  hes: {ExpsRtOk(lim, es) == True{} : Bool}, hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Cell.put(ty, es, n, r)) == True{} : Bool}:
  +ref_hi : Cd.Ref = Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(ty, False{}, True{})}
  cell.fields.rt_ok(lim, ty, es, n, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), ref_hi, n, r), hes,
    give.rt_ok(lim, Ma.Op.new{}, Cd.Const(Cd.Cell.asks(ty), 0), ref_hi, n, r, {==}, ptr.high.rt_ok(lim, ty, False{}, True{}), hr))

def ins.code.rt_ok(+lim: Nat, c: Nt.Ins, +n: Nat, +r: Cd.Out,
  +hc: {InsRtOk(lim, c) == True{} : Bool}, +hr: {OutRtOk(lim, r) == True{} : Bool}) ->
  {OutRtOk(lim, Cd.Ins.code(c, n, r)) == True{} : Bool}:
  match c:
    case Nt.Ins.let{+e, +d}:
      exp.put.rt_ok(lim, e, n, n, Cd.Ins.code(d, 1n+n, r),
        K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), hc),
        ins.code.rt_ok(lim, d, 1n+n, r, K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), hc), hr))
    case Nt.Ins.if{+op, +x, +y, +a, +b}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && (InsRtOk(lim, a) && InsRtOk(lim, b)), hc)
      +hr1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && (InsRtOk(lim, a) && InsRtOk(lim, b)), hc)
      +hy = K.and.l(ExpRtOk(lim, y), InsRtOk(lim, a) && InsRtOk(lim, b), hr1)
      +hab = K.and.r(ExpRtOk(lim, y), InsRtOk(lim, a) && InsRtOk(lim, b), hr1)
      +ha = K.and.l(InsRtOk(lim, a), InsRtOk(lim, b), hab)
      +hb = K.and.r(InsRtOk(lim, a), InsRtOk(lim, b), hab)
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +m = Cd.Ins.code(b, n, r)
      +h = Cd.Ins.code(a, n, m)
      +st = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      exp.need.rt_ok(lim, x, True{}, n, Cd.Exp.need(y, ok, u, st), hx,
        exp.need.rt_ok(lim, y, ok, u, st, hy,
          steps.put.rt_ok(lim, Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h,
            test.steps.rt_ok(lim, op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), exp.ref.rt_ok(lim, x, True{}, n, hx), exp.ref.rt_ok(lim, y, ok, u, hy)),
            ins.code.rt_ok(lim, a, n, m, ha, ins.code.rt_ok(lim, b, n, r, hb, hr)))))
    case Nt.Ins.cell{+t, +es, +d}:
      cell.put.rt_ok(lim, t, es, n, Cd.Ins.code(d, 1n+n, r),
        K.and.l(ExpsRtOk(lim, es), InsRtOk(lim, d), hc),
        ins.code.rt_ok(lim, d, 1n+n, r, K.and.r(ExpsRtOk(lim, es), InsRtOk(lim, d), hc), hr))
    case Nt.Ins.call{+u, +es, +d}:
      +hu = K.and.l(RtFnAt(lim, Nt.Fn.rt{u}), ExpsRtOk(lim, es) && InsRtOk(lim, d), hc)
      +hr1 = K.and.r(RtFnAt(lim, Nt.Fn.rt{u}), ExpsRtOk(lim, es) && InsRtOk(lim, d), hc)
      +hes = K.and.l(ExpsRtOk(lim, es), InsRtOk(lim, d), hr1)
      +hd = K.and.r(ExpsRtOk(lim, es), InsRtOk(lim, d), hr1)
      call.put.rt_ok(lim, es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, n, 0n, n, Cd.Ins.code(d, 1n+n, r),
        hes, K.and.i(RtFnAt(lim, Nt.Fn.rt{u}), True{}, hu, {==}), ins.code.rt_ok(lim, d, 1n+n, r, hd, hr))
    case Nt.Ins.fix{+op, +x, +y, +a, +f, +es, +d}:
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, a) && (RtFnAt(lim, Nt.Fn.rt{f}) && (ExpsRtOk(lim, es) && InsRtOk(lim, d)))), hc)
      +hr1 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, y) && (ExpRtOk(lim, a) && (RtFnAt(lim, Nt.Fn.rt{f}) && (ExpsRtOk(lim, es) && InsRtOk(lim, d)))), hc)
      +hy = K.and.l(ExpRtOk(lim, y), ExpRtOk(lim, a) && (RtFnAt(lim, Nt.Fn.rt{f}) && (ExpsRtOk(lim, es) && InsRtOk(lim, d))), hr1)
      +hr2 = K.and.r(ExpRtOk(lim, y), ExpRtOk(lim, a) && (RtFnAt(lim, Nt.Fn.rt{f}) && (ExpsRtOk(lim, es) && InsRtOk(lim, d))), hr1)
      +ha = K.and.l(ExpRtOk(lim, a), RtFnAt(lim, Nt.Fn.rt{f}) && (ExpsRtOk(lim, es) && InsRtOk(lim, d)), hr2)
      +hr3 = K.and.r(ExpRtOk(lim, a), RtFnAt(lim, Nt.Fn.rt{f}) && (ExpsRtOk(lim, es) && InsRtOk(lim, d)), hr2)
      +hf = K.and.l(RtFnAt(lim, Nt.Fn.rt{f}), ExpsRtOk(lim, es) && InsRtOk(lim, d), hr3)
      +hr4 = K.and.r(RtFnAt(lim, Nt.Fn.rt{f}), ExpsRtOk(lim, es) && InsRtOk(lim, d), hr3)
      +hes = K.and.l(ExpsRtOk(lim, es), InsRtOk(lim, d), hr4)
      +hd = K.and.r(ExpsRtOk(lim, es), InsRtOk(lim, d), hr4)
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q = Cd.Ins.code(d, 1n+n, r)
      +p = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q)
      +t0 = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), p)
      +m = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, t0)
      +h = Cd.Exp.put(a, n, n, Cd.Go(Cd.Out.count(q), m))
      +st = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +hq = ins.code.rt_ok(lim, d, 1n+n, r, hd, hr)
      +hm = call.put.rt_ok(lim, es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, t0,
        hes, K.and.i(RtFnAt(lim, Nt.Fn.rt{f}), True{}, hf, {==}),
        test.rt_ok(lim, Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), p, {==}, {==},
          put.rt_ok(lim, Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q, {==}, {==}, hq)))
      exp.need.rt_ok(lim, x, True{}, n, Cd.Exp.need(y, ok, u, st), hx,
        exp.need.rt_ok(lim, y, ok, u, st, hy,
          steps.put.rt_ok(lim, Cd.Test.steps(op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h,
            test.steps.rt_ok(lim, op, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), exp.ref.rt_ok(lim, x, True{}, n, hx), exp.ref.rt_ok(lim, y, ok, u, hy)),
            exp.put.rt_ok(lim, a, n, n, Cd.Go(Cd.Out.count(q), m), ha, go.rt_ok(lim, Cd.Out.count(q), m, hm)))))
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
      +ha = K.and.l(ExpRtOk(lim, a), ExpRtOk(lim, x) && (ExpRtOk(lim, e) && InsRtOk(lim, d)), hc)
      +hr1 = K.and.r(ExpRtOk(lim, a), ExpRtOk(lim, x) && (ExpRtOk(lim, e) && InsRtOk(lim, d)), hc)
      +hx = K.and.l(ExpRtOk(lim, x), ExpRtOk(lim, e) && InsRtOk(lim, d), hr1)
      +hr2 = K.and.r(ExpRtOk(lim, x), ExpRtOk(lim, e) && InsRtOk(lim, d), hr1)
      +he = K.and.l(ExpRtOk(lim, e), InsRtOk(lim, d), hr2)
      +hd = K.and.r(ExpRtOk(lim, e), InsRtOk(lim, d), hr2)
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
      goto.put.rt_ok(lim, es, e, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r,
        K.and.r(ExpRtOk(lim, e), ExpsRtOk(lim, es), hc), K.and.l(ExpRtOk(lim, e), ExpsRtOk(lim, es), hc), {==}, hr)
    case Nt.Ins.ret{+e}:
      exp.need.rt_ok(lim, e, True{}, n, Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r), hc,
        put.rt_ok(lim, Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r, exp.ref.rt_ok(lim, e, True{}, n, hc), {==}, hr))
    case Nt.Ins.trap{}:
      host.put.rt_ok(lim, 6, Cd.Ref.any{}, Cd.Ref.any{}, r, {==}, {==}, hr)

def fun.body.rt_ok(+lim: Nat, f: Nt.Fun, h: {FunRtOk(lim, f) == True{} : Bool}) ->
  {BodyRtOkAt(lim, Cd.Fun.body(f)) == True{} : Bool}:
  match f:
    case Nt.Fun{+g, +n, +c}:
      out.body.rt_ok(lim, Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), g, n, ins.code.rt_ok(lim, c, n, Cd.Out{0, n, Nil{}}, h, {==}))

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

# What the code generator puts in front
# ====================================
#
# Each part of it gives its rest r with instructions in front, and raises the count of
# the locals. Made is that list, which one walk over the generator finds (ins_code); a
# fact that stays when an instruction comes in front follows by a fold over it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../Native/impl.bend as Nt
import ../../Machine/impl.bend as Ma
import ../impl.bend as Cd
import ../../Link/proofs/terms.bend as Te
import ../../Build/proofs/terms.bend as Te2

type Mark is Data:
  Mark.ins{i: Cd.Instr}
  Mark.uses{d: Nat}

# r with the marks ms in front
def Marks.on(ms: List<&2, Mark>, +r: Cd.Out) -> Cd.Out:
  match ms:
    case Nil{}:
      r
    case Con{Mark.ins{i}, rest}:
      Cd.Out.ins(Marks.on(rest, r), i)
    case Con{Mark.uses{d}, rest}:
      Cd.Out.uses(Marks.on(rest, r), d)

# o is z with marks in front
def Made(+z: Cd.Out, +o: Cd.Out) -> Data:
  Sigma<&2, &2, List<&2, Mark>, ms => {Marks.on(ms, z) == o : Cd.Out}>

def refl(+z: Cd.Out) -> Made(z, z):
  (Nil{}, {==})

def ins(+z: Cd.Out, +r: Cd.Out, +i: Cd.Instr, h: Made(z, r)) -> Made(z, Cd.Out.ins(r, i)):
  match h:
    case Tuple{+ms, +e}:
      (Con{Mark.ins{i}, ms}, Equal.cong(Cd.Out, Cd.Out, x => Cd.Out.ins(x, i), Marks.on(ms, z), r, e))

def uses(+z: Cd.Out, +r: Cd.Out, +d: Nat, h: Made(z, r)) -> Made(z, Cd.Out.uses(r, d)):
  match h:
    case Tuple{+ms, +e}:
      (Con{Mark.uses{d}, ms}, Equal.cong(Cd.Out, Cd.Out, x => Cd.Out.uses(x, d), Marks.on(ms, z), r, e))

def CellFieldsQ0(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out) -> Cd.Out:
  +u = Cd.Exp.next(x, False{}, i)
  Cd.Exp.need(x, False{}, i, Cd.Exp.need(y, True{}, u, Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, Te2.Put.store(x, i, r))))

def CellFieldsTwo(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out) -> Cd.Out:
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, ok, u, Te2.Put.cell_two(x, i, y, ok, u, r)))

def CellFieldsGen(+es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) -> Cd.Out:
  Te2.need.put(es, i, r)

def cell_fields.eq.nil(t: Nt.Cell, +i: Nat, +r: Cd.Out) -> {Cd.Cell.fields(t, Nil{}, i, r) == CellFieldsGen(Nil{}, i, r) : Cd.Out}:
  match t:
    case Nt.Cell.ctor{_, _}: {==}
    case Nt.Cell.pair{q}:
      match q:
        case Bk.Quan.Q0{}: {==}
        case Bk.Quan.Q1{}: {==}
        case Bk.Quan.Q2{}: {==}
    case Nt.Cell.con{}: {==}
    case Nt.Cell.fun{}: {==}
    case Nt.Cell.exp{}: {==}
    case Nt.Cell.frame{}: {==}

def cell_fields.eq.one(t: Nt.Cell, +x: Nt.Exp, +i: Nat, +r: Cd.Out) -> {Cd.Cell.fields(t, Con{x, Nil{}}, i, r) == CellFieldsGen(Con{x, Nil{}}, i, r) : Cd.Out}:
  match t:
    case Nt.Cell.ctor{_, _}: {==}
    case Nt.Cell.pair{q}:
      match q:
        case Bk.Quan.Q0{}: {==}
        case Bk.Quan.Q1{}: {==}
        case Bk.Quan.Q2{}: {==}
    case Nt.Cell.con{}: {==}
    case Nt.Cell.fun{}: {==}
    case Nt.Cell.exp{}: {==}
    case Nt.Cell.frame{}: {==}

def cell_fields.eq.many(t: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +z: Nt.Exp, +rest: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) ->
  {Cd.Cell.fields(t, Con{x, Con{y, Con{z, rest}}}, i, r) == CellFieldsGen(Con{x, Con{y, Con{z, rest}}}, i, r) : Cd.Out}:
  match t:
    case Nt.Cell.ctor{_, _}: {==}
    case Nt.Cell.pair{q}:
      match q:
        case Bk.Quan.Q0{}: {==}
        case Bk.Quan.Q1{}: {==}
        case Bk.Quan.Q2{}: {==}
    case Nt.Cell.con{}: {==}
    case Nt.Cell.fun{}: {==}
    case Nt.Cell.exp{}: {==}
    case Nt.Cell.frame{}: {==}

def put(+z: Cd.Out, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Put(o, x, y, d, r)):
  ins(z, r, Te2.Instr.k(o, x, y, d), hr)

def give(+z: Cd.Out, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Give(o, x, y, d, r)):
  uses(z, Cd.Put(o, x, y, d, r), d, put(z, o, x, y, d, r, hr))

def test(+z: Cd.Out, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Test(o, x, y, k, r)):
  ins(z, r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)}, hr)

def go(+z: Cd.Out, +k: U32, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Go(k, r)):
  ins(z, r, Te2.Instr.go(k, r), hr)

def last(+z: Cd.Out, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Last(o, x, y, i, d, r)):
  ins(z, r, Cd.Instr{o, x, y, U32.from_nat(i), d}, hr)

def pick(+z: Cd.Out, b: Bool, +a: Cd.Out, +c: Cd.Out, ha: Made(z, a), hc: Made(z, c)) -> Made(z, Bool.pick(Cd.Out, b, a, c)):
  match b:
    case True{}: ha
    case False{}: hc

def steps(+z: Cd.Out, ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Steps.put(ss, h, k, r)):
  match ss:
    case Nil{}: hr
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      test(z, o, x, y, k, Cd.Steps.put(rest, h, k, r), steps(z, rest, h, k, r, hr))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      test(z, Ma.Op.no{o}, x, y, h, Cd.Steps.put(rest, h, k, r), steps(z, rest, h, k, r, hr))

def calc(+z: Cd.Out, c: Cd.Calc, +d: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Calc.put(c, d, r)):
  match c:
    case Cd.Calc{+o, +x, +y}:
      give(z, o, x, y, d, r, hr)
    case Cd.Calc.two{+o, +x, +y, +p, +w}:
      give(z, o, x, y, d, Cd.Give(p, Cd.Ref.local{d}, w, d, r), give(z, p, Cd.Ref.local{d}, w, d, r, hr))

def field.sp(+z: Cd.Out, +s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Te.Test.kind(x, i, d, r, s)):
  +c = Cd.Load.put(x, i, d, r)
  +g = Cd.Go(Cd.Out.count(r), c)
  +a = Cd.Special.field(s, i, x)
  test(z, Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(c), Cd.Calc.put(a, d, g), calc(z, a, d, g, go(z, Cd.Out.count(r), c, give(z, Ma.Op.load{}, x, Cd.Num(i), d, r, hr))))

def field(+z: Cd.Out, s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Field.put(s, i, x, d, r)):
  match s:
    case Nt.Special.none{}:
      give(z, Ma.Op.load{}, x, Cd.Num(i), d, r, hr)
    case Nt.Special.zero{}:
      field.sp(z, s, i, x, d, r, hr)
    case Nt.Special.succ{}:
      field.sp(z, s, i, x, d, r, hr)
    case Nt.Special.wnil{}:
      field.sp(z, s, i, x, d, r, hr)
    case Nt.Special.wcon{}:
      field.sp(z, s, i, x, d, r, hr)
    case Nt.Special.u32{}:
      field.sp(z, s, i, x, d, r, hr)

def exp(+z: Cd.Out, e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +hr: Made(z, r)) -> Made(z, Cd.Exp.put(e, d, t, r)):
  match e:
    case Nt.Exp.loc{i}: give(z, Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r, hr)
    case Nt.Exp.imm{w}: give(z, Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r, hr)
    case Nt.Exp.reg{i}: give(z, Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r, hr)
    case Nt.Exp.load{+x, +i}:
      pick(z, Te2.is_some.of3(e),
        Te.Give.move(e, t, d, r),
        Bool.pick(Cd.Out, Te2.is_some.of4(x), Te.put.ref(x, t, i, d, r),
          Te.put.put(x, t, i, d, r)),
        give(z, Ma.Op.move{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, d, r, hr),
        pick(z, Te2.is_some.of4(x),
          Te.put.ref(x, t, i, d, r),
          Te.put.put(x, t, i, d, r),
          give(z, Ma.Op.load{}, Cd.Exp.ref(x, False{}, t), Cd.Num(i), d, r, hr),
          exp(z, x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r), give(z, Ma.Op.load{}, Cd.Ref.local{t}, Cd.Num(i), d, r, hr))))
    case Nt.Exp.field{+k, +x, +i}:
      +o = Te.put.of(k, i, x, t, d, r)
      +ho = field(z, Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r, hr)
      pick(z, Te2.is_some.of4(x), o, Cd.Exp.put(x, t, t, o), ho, exp(z, x, t, t, o, ho))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +ho = give(z, Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r, hr)
      +p = Te2.pick.put(y, ok, o, u)
      +hp = pick(z, Te2.is_some.of2(y, ok), o, Cd.Exp.put(y, u, u, o), ho, exp(z, y, u, u, o, ho))
      pick(z, Te2.is_some.of3(x), p, Cd.Exp.put(x, t, t, p), hp, exp(z, x, t, t, p, hp))
    case Nt.Exp.op{+op, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Te.calc.ref(op, x, t, y, ok, u), d, r)
      +hq = calc(z, Te.calc.ref(op, x, t, y, ok, u), d, r, hr)
      +p = Te2.pick.put(y, ok, q, u)
      +hp = pick(z, Te2.is_some.of2(y, ok), q, Cd.Exp.put(y, u, u, q), hq, exp(z, y, u, u, q, hq))
      pick(z, Te2.is_some.of3(x), p, Cd.Exp.put(x, t, t, p), hp, exp(z, x, t, t, p, hp))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m0 = Cd.Exp.put(b, d, t, r)
      +hm0 = exp(z, b, d, t, r, hr)
      +h0 = Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), m0))
      +hh0 = exp(z, a, d, t, Cd.Go(Cd.Out.count(r), m0), go(z, Cd.Out.count(r), m0, hm0))
      +q = Te2.put.steps(op, x, t, y, ok, u, h0, m0)
      +hq = steps(z, Te2.steps.ref(op, x, t, y, ok, u), Cd.Out.count(h0), Cd.Out.count(m0), h0, hh0)
      +p = Te2.pick.put(y, ok, q, u)
      +hp = pick(z, Te2.is_some.of2(y, ok), q, Cd.Exp.put(y, u, u, q), hq, exp(z, y, u, u, q, hq))
      pick(z, Te2.is_some.of3(x), p, Cd.Exp.put(x, t, t, p), hp, exp(z, x, t, t, p, hp))

def need(+z: Cd.Out, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +hr: Made(z, r)) -> Made(z, Cd.Exp.need(e, ok, t, r)):
  pick(z, Te2.is_some.of2(e, ok), r, Cd.Exp.put(e, t, t, r), hr, exp(z, e, t, t, r, hr))

def exps_need(+z: Cd.Out, es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Exps.need(es, t, r)):
  match es:
    case Nil{}: hr
    case Con{+e, +rest}:
      need(z, e, False{}, t, Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r),
        exps_need(z, rest, Cd.Exp.next(e, False{}, t), r, hr))

def fields_put(+z: Cd.Out, es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Fields.put(es, i, t, r)):
  match es:
    case Nil{}: hr
    case Con{+x, Nil{}}: put(z, Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r, hr)
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      put(z, Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, Cd.Fields.put(rest, 2n+i, v, r),
        fields_put(z, rest, 2n+i, v, r, hr))

def cell_fields(+z: Cd.Out, +t: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Cell.fields(t, es, i, r)):
  match es:
    case Nil{}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(t, es, i, r), CellFieldsGen(es, i, r), cell_fields.eq.nil(t, i, r)) : Made(z, _)
      exps_need(z, es, i, Cd.Fields.put(es, 0n, i, r), fields_put(z, es, 0n, i, r, hr))
    case Con{+x, Nil{}}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(t, es, i, r), CellFieldsGen(es, i, r), cell_fields.eq.one(t, x, i, r)) : Made(z, _)
      exps_need(z, es, i, Cd.Fields.put(es, 0n, i, r), fields_put(z, es, 0n, i, r, hr))
    case Con{+x, Con{+y, Nil{}}}:
      -t5 = CellFieldsQ0(x, y, i, r)
      -t4 = CellFieldsTwo(x, y, i, r)
      -t1 = Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r)
      {\{Inl: \{Tuple: _ => eq => (%Equal.sym(Cd.Out, t1, t5, eq) : Made(z, _); +u = Cd.Exp.next(x, False{}, i); +t3 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, Te2.Put.store(x, i, r)); need(z, x, False{}, i, Cd.Exp.need(y, True{}, u, t3), need(z, y, True{}, u, t3, put(z, Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, Te2.Put.store(x, i, r), put(z, Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r, hr))))); \{}}; \{Inr: eq => (%Equal.sym(Cd.Out, t1, t4, eq) : Made(z, _); +u = Cd.Exp.next(x, True{}, i); +ok = Cd.Exp.ok2(x, True{}, i); need(z, x, True{}, i, Cd.Exp.need(y, ok, u, Te2.Put.cell_two(x, i, y, ok, u, r)), need(z, y, ok, u, Te2.Put.cell_two(x, i, y, ok, u, r), put(z, Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r, hr)))); \{}}} : @hs2: Either<&2, &1, K.P2({t == Nt.Cell.pair{Bk.Quan.Q0{}} : Nt.Cell}, {t1 == t5 : Cd.Out}), {t1 == t4 : Cd.Out}> -> Made(z, t1)}({\{Nt.Cell.ctor: _ => _ => Inr{{==}}; \{Nt.Cell.pair: \{Bk.Quan.Q0: Inl{({==}, {==})}; \{Bk.Quan.Q1: Inr{{==}}; \{Bk.Quan.Q2: Inr{{==}}; \{}}}}; \{Nt.Cell.con: Inr{{==}}; \{Nt.Cell.fun: Inr{{==}}; \{Nt.Cell.exp: Inr{{==}}; \{Nt.Cell.frame: Inr{{==}}; \{}}}}}}} : @t2: Nt.Cell -> Either<&2, &1, K.P2({t2 == Nt.Cell.pair{Bk.Quan.Q0{}} : Nt.Cell}, {Cd.Cell.fields(t2, Con{x, Con{y, Nil{}}}, i, r) == t5 : Cd.Out}), {Cd.Cell.fields(t2, Con{x, Con{y, Nil{}}}, i, r) == t4 : Cd.Out}>}(t))
    case Con{+x, Con{+y, Con{+w, +rest}}}:
      +es0 : List<&2, Nt.Exp> = es
      %Equal.sym(Cd.Out, Cd.Cell.fields(t, es0, i, r), CellFieldsGen(es0, i, r), cell_fields.eq.many(t, x, y, w, rest, i, r)) : Made(z, _)
      exps_need(z, es0, i, Cd.Fields.put(es0, 0n, i, r), fields_put(z, es0, 0n, i, r, hr))

def grow(+z: Cd.Out, +b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Grow.put(b, x, d, t, r)):
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = Cd.Give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +t4 = Cd.Go(Cd.Out.count(r), no)
  +hno = give(z, Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r, hr)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, t4))
  +hyes = give(z, Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, t4),
    ins(z, t4, Cd.Instr{Ma.Op.set{}, l, Cd.Ref.any{}, 0, Cd.Word32.k{p}},
      go(z, Cd.Out.count(r), no, hno)))
  +n0 = Cd.Out.count(no)
  +t2 = Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n0, yes)
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, t2))
  +t5 = Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)
  +t1 = Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), t5)
  +t3 = Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), n0,
      t1)
  +hask = ins(z, Cd.Reg.put(q, Cd.Ref.reg{2}, t2),
    Cd.Instr{Ma.Op.host{}, Cd.Const(b, 0), Cd.Ref.local{1n+t}, 0, Cd.Word32.k{Cd.Status.pages()}},
    ins(z, t2,
      Cd.Instr{Ma.Op.set{}, Cd.Ref.reg{2}, Cd.Ref.any{}, 0, Cd.Word32.k{q}},
      test(z, Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n0, yes, hyes)))
  test(z, Ma.Op.lt{}, x, Cd.Const(65536, 0), n0,
    Cd.Give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, t3),
    give(z, Ma.Op.add{}, Cd.Ref.reg{p}, x, t, t3,
      test(z, Ma.Op.lt{}, l, Cd.Const(65536, 0), n0,
        t1,
        test(z, Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), t5,
          give(z, Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask, hask)))))

def args_one(+z: Cd.Out, +op: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Args.one(op, x, i, t, r)):
  need(z, x, True{}, t, Cd.Put(op, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r),
    put(z, op, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r, hr))

def args_two(+z: Cd.Out, +op: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Args.two(op, x, y, i, t, r)):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +t1 = Cd.Put(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  need(z, x, True{}, t, Cd.Exp.need(y, ok, u, t1),
    need(z, y, ok, u, t1,
      put(z, op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r, hr)))

def jump(+z: Cd.Out, es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Jump.put(es, f, i, t, r)):
  match es:
    case Nil{}: last(z, Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r, hr)
    case Con{+x, Nil{}}:
      need(z, x, False{}, t, Te2.Last.jump_one(x, t, i, f, r),
        last(z, Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r, hr))
    case Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, t)
      need(z, x, False{}, t, Cd.Exp.need(y, False{}, u, Te2.Last.jump_two(x, t, y, u, i, f, r)),
        need(z, y, False{}, u, Te2.Last.jump_two(x, t, y, u, i, f, r),
          last(z, Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r, hr)))
    case Con{+x, Con{+y, Con{+w, +rest}}}:
      args_two(z, Ma.Op.arg_two{}, x, y, i, t, Cd.Jump.put(Con{w, rest}, f, 2n+i, t, r),
        jump(z, Con{w, rest}, f, 2n+i, t, r, hr))

def goto(+z: Cd.Out, es: List<&2, Nt.Exp>, +g: Nt.Exp, +n0: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Goto.put(es, g, n0, i, t, r)):
  match es:
    case Nil{}:
      need(z, g, False{}, t, Te2.Last.goto(g, t, n0, r),
        last(z, Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n0, r, hr))
    case Con{+y, Nil{}}:
      +u = Cd.Exp.next(g, False{}, t)
      need(z, g, False{}, t, Cd.Exp.need(y, False{}, u, Te2.Last.goto_one(g, t, y, u, i, n0, r)),
        need(z, y, False{}, u, Te2.Last.goto_one(g, t, y, u, i, n0, r),
          last(z, Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n0, r, hr)))
    case Con{+x, Con{+y, Nil{}}}:
      args_one(z, Ma.Op.arg{}, x, i, t, Cd.Goto.put(Con{y, Nil{}}, g, n0, 1n+i, t, r),
        goto(z, Con{y, Nil{}}, g, n0, 1n+i, t, r, hr))
    case Con{+x, Con{+y, Con{+w, +rest}}}:
      args_two(z, Ma.Op.arg_two{}, x, y, i, t, Cd.Goto.put(Con{w, rest}, g, n0, 2n+i, t, r),
        goto(z, Con{w, rest}, g, n0, 2n+i, t, r, hr))

def call(+z: Cd.Out, es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Call.put(es, f, d, i, t, r)):
  match es:
    case Nil{}:
      uses(z, Te2.Last.call(f, d, r), d,
        last(z, Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r, hr))
    case Con{+x, Nil{}}:
      need(z, x, False{}, t, Cd.Out.uses(Te2.Last.call_one(x, t, f, i, d, r), d),
        uses(z, Te2.Last.call_one(x, t, f, i, d, r), d,
          last(z, Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r, hr)))
    case Con{+x, Con{+y, Nil{}}}:
      args_one(z, Ma.Op.call_arg{}, x, i, t, Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r),
        call(z, Con{y, Nil{}}, f, d, 1n+i, t, r, hr))
    case Con{+x, Con{+y, Con{+w, +rest}}}:
      args_two(z, Ma.Op.call_arg_two{}, x, y, i, t, Cd.Call.put(Con{w, rest}, f, d, 2n+i, t, r),
        call(z, Con{w, rest}, f, d, 2n+i, t, r, hr))

def ins_code(+z: Cd.Out, c: Nt.Ins, +n: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Ins.code(c, n, r)):
  match c:
    case Nt.Ins.let{+e, +d}:
      exp(z, e, n, n, Cd.Ins.code(d, 1n+n, r), ins_code(z, d, 1n+n, r, hr))
    case Nt.Ins.if{+o, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +m0 = Cd.Ins.code(b, n, r)
      +h0 = Cd.Ins.code(a, n, m0)
      +hm0 = ins_code(z, b, n, r, hr)
      +hh0 = ins_code(z, a, n, m0, hm0)
      +st = Te2.put.steps(o, x, n, y, ok, u, h0, m0)
      need(z, x, True{}, n, Cd.Exp.need(y, ok, u, st),
        need(z, y, ok, u, st, steps(z, Te2.steps.ref(o, x, n, y, ok, u), Cd.Out.count(h0), Cd.Out.count(m0), h0, hh0)))
    case Nt.Ins.cell{+t, +es, +d}:
      cell_fields(z, t, es, n, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Te2.k.Low8(es), Te.high.of2(t)}, n, Cd.Ins.code(d, 1n+n, r)),
        give(z, Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Te2.k.Low8(es), Te.high.of2(t)}, n, Cd.Ins.code(d, 1n+n, r),
          ins_code(z, d, 1n+n, r, hr)))
    case Nt.Ins.call{+u, +es, +d}:
      call(z, es, Te.const.fn(u), n, 0n, n, Cd.Ins.code(d, 1n+n, r),
        ins_code(z, d, 1n+n, r, hr))
    case Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q0 = Cd.Ins.code(d, 1n+n, r)
      +t1 = Cd.Out.count(q0)
      +hq0 = ins_code(z, d, 1n+n, r, hr)
      +tr = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), t1, Te.Put.return(q0))
      +htr = test(z, Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), t1, Te.Put.return(q0),
        put(z, Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0, hq0))
      +m0 = Cd.Call.put(es, Te.const.fn(f), n, 0n, n, tr)
      +hm0 = call(z, es, Te.const.fn(f), n, 0n, n, tr, htr)
      +h0 = Cd.Exp.put(a, n, n, Cd.Go(t1, m0))
      +hh0 = exp(z, a, n, n, Cd.Go(t1, m0), go(z, t1, m0, hm0))
      +st = Te2.put.steps(o, x, n, y, ok, u, h0, m0)
      need(z, x, True{}, n, Cd.Exp.need(y, ok, u, st),
        need(z, y, ok, u, st, steps(z, Te2.steps.ref(o, x, n, y, ok, u), Cd.Out.count(h0), Cd.Out.count(m0), h0, hh0)))
    case Nt.Ins.store{+a, +i, +e, +d}:
      +u = Cd.Exp.next(a, False{}, n)
      +t2 = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, Cd.Ins.code(d, n, r))
      need(z, a, False{}, n, Cd.Exp.need(e, True{}, u, t2),
        need(z, e, True{}, u, t2,
          put(z, Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, Cd.Ins.code(d, n, r), ins_code(z, d, n, r, hr))))
    case Nt.Ins.set{+i, +e, +d}:
      need(z, e, True{}, n, Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), Cd.Ins.code(d, n, r)),
        ins(z, Cd.Ins.code(d, n, r), Cd.Instr{Ma.Op.set{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}}, ins_code(z, d, n, r, hr)))
    case Nt.Ins.put{+a, +x, +e, +d}:
      +t3 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, Cd.Ins.code(d, n, r))
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +o1 = Cd.Exp.need(e, True{}, 1n+n, t3)
      +t4 = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, o1)
      +ho1 = need(z, e, True{}, 1n+n, t3,
        put(z, Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, Cd.Ins.code(d, n, r), ins_code(z, d, n, r, hr)))
      need(z, a, True{}, n, Cd.Exp.need(x, ok, u, t4),
        need(z, x, ok, u, t4,
          give(z, Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, o1, ho1)))
    case Nt.Ins.grow{+e, +d}:
      need(z, e, False{}, n, Cd.Grow.put(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r)),
        grow(z, 1, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r), ins_code(z, d, 1n+n, r, hr)))
    case Nt.Ins.flat_get{+e, +d}:
      need(z, e, True{}, n, Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, Cd.Ins.code(d, 1n+n, r)),
        give(z, Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, Cd.Ins.code(d, 1n+n, r), ins_code(z, d, 1n+n, r, hr)))
    case Nt.Ins.flat_set{+a, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +t5 = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, Cd.Ins.code(d, n, r))
      need(z, a, True{}, n, Cd.Exp.need(e, ok, u, t5),
        need(z, e, ok, u, t5,
          put(z, Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, Cd.Ins.code(d, n, r), ins_code(z, d, n, r, hr))))
    case Nt.Ins.flat_grow{+e, +d}:
      need(z, e, False{}, n, Cd.Grow.put(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r)),
        grow(z, 2, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r), ins_code(z, d, 1n+n, r, hr)))
    case Nt.Ins.jump{+f, +es}:
      jump(z, es, Cd.Word32.fn{f}, 0n, n, r, hr)
    case Nt.Ins.goto{+e, +es}:
      goto(z, es, e, Te2.k.of2(es), 0n, n, r, hr)
    case Nt.Ins.ret{+e}:
      need(z, e, True{}, n, Te2.Put.return(e, n, r),
        put(z, Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r, hr))
    case Nt.Ins.trap{}:
      ins(z, r, Te.Instr.host(), hr)

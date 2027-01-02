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
  Cd.Exp.need(x, False{}, i, Cd.Exp.need(y, True{}, u, Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r))))

def CellFieldsTwo(+x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out) -> Cd.Out:
  +u = Cd.Exp.next(x, True{}, i)
  +ok = Cd.Exp.ok2(x, True{}, i)
  Cd.Exp.need(x, True{}, i, Cd.Exp.need(y, ok, u, Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)))

def CellFieldsGen(+es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) -> Cd.Out:
  Cd.Exps.need(es, i, Cd.Fields.put(es, 0n, i, r))

def cell_fields.eq.two(t: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out) ->
  Either<&2, &1,
    K.P2({t == Nt.Cell.pair{Bk.Quan.Q0{}} : Nt.Cell}, {Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r) == CellFieldsQ0(x, y, i, r) : Cd.Out}),
    {Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r) == CellFieldsTwo(x, y, i, r) : Cd.Out}>:
  match t:
    case Nt.Cell.ctor{_, _}: Inr{{==}}
    case Nt.Cell.pair{q}:
      match q:
        case Bk.Quan.Q0{}: Inl{({==}, {==})}
        case Bk.Quan.Q1{}: Inr{{==}}
        case Bk.Quan.Q2{}: Inr{{==}}
    case Nt.Cell.con{}: Inr{{==}}
    case Nt.Cell.fun{}: Inr{{==}}
    case Nt.Cell.exp{}: Inr{{==}}
    case Nt.Cell.frame{}: Inr{{==}}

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
  ins(z, r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}, hr)

def give(+z: Cd.Out, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Give(o, x, y, d, r)):
  uses(z, Cd.Put(o, x, y, d, r), d, put(z, o, x, y, d, r, hr))

def test(+z: Cd.Out, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Test(o, x, y, k, r)):
  ins(z, r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)}, hr)

def go(+z: Cd.Out, +k: U32, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Go(k, r)):
  ins(z, r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k, r)}, hr)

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

def field.sp(+z: Cd.Out, +s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)), Cd.Calc.put(Cd.Special.field(s, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r))))):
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
      pick(z, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, True{})),
        Cd.Give(Ma.Op.move{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, d, r),
        Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r),
          Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))),
        give(z, Ma.Op.move{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, d, r, hr),
        pick(z, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})),
          Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r),
          Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)),
          give(z, Ma.Op.load{}, Cd.Exp.ref(x, False{}, t), Cd.Num(i), d, r, hr),
          exp(z, x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r), give(z, Ma.Op.load{}, Cd.Ref.local{t}, Cd.Num(i), d, r, hr))))
    case Nt.Exp.field{+k, +x, +i}:
      +o = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      +ho = field(z, Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r, hr)
      pick(z, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o, Cd.Exp.put(x, t, t, o), ho, exp(z, x, t, t, o, ho))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +ho = give(z, Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r, hr)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o))
      +hp = pick(z, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o), ho, exp(z, y, u, u, o, ho))
      pick(z, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), hp, exp(z, x, t, t, p, hp))
    case Nt.Exp.op{+op, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)
      +hq = calc(z, Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r, hr)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hp = pick(z, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), hq, exp(z, y, u, u, q, hq))
      pick(z, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), hp, exp(z, x, t, t, p, hp))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m0 = Cd.Exp.put(b, d, t, r)
      +hm0 = exp(z, b, d, t, r, hr)
      +h0 = Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), m0))
      +hh0 = exp(z, a, d, t, Cd.Go(Cd.Out.count(r), m0), go(z, Cd.Out.count(r), m0, hm0))
      +q = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +hq = steps(z, Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0, hh0)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hp = pick(z, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), hq, exp(z, y, u, u, q, hq))
      pick(z, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), hp, exp(z, x, t, t, p, hp))

def need(+z: Cd.Out, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +hr: Made(z, r)) -> Made(z, Cd.Exp.need(e, ok, t, r)):
  pick(z, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, Cd.Exp.put(e, t, t, r), hr, exp(z, e, t, t, r, hr))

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

def cell_fields.two.of(+z: Cd.Out, +t: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out, hr: Made(z, r),
  hs: Either<&2, &1,
    K.P2({t == Nt.Cell.pair{Bk.Quan.Q0{}} : Nt.Cell}, {Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r) == CellFieldsQ0(x, y, i, r) : Cd.Out}),
    {Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r) == CellFieldsTwo(x, y, i, r) : Cd.Out}>) ->
  Made(z, Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r)):
  match hs:
    case Inl{Tuple{_, eq}}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r), CellFieldsQ0(x, y, i, r), eq) : Made(z, _)
      +u = Cd.Exp.next(x, False{}, i)
      need(z, x, False{}, i, Cd.Exp.need(y, True{}, u, Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r))),
        need(z, y, True{}, u, Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)),
          put(z, Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r),
            put(z, Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r, hr))))
    case Inr{eq}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r), CellFieldsTwo(x, y, i, r), eq) : Made(z, _)
      +u = Cd.Exp.next(x, True{}, i)
      +ok = Cd.Exp.ok2(x, True{}, i)
      need(z, x, True{}, i, Cd.Exp.need(y, ok, u, Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)),
        need(z, y, ok, u, Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r),
          put(z, Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r, hr)))

def cell_fields(+z: Cd.Out, +t: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Cell.fields(t, es, i, r)):
  match es:
    case Nil{}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(t, es, i, r), CellFieldsGen(es, i, r), cell_fields.eq.nil(t, i, r)) : Made(z, _)
      exps_need(z, es, i, Cd.Fields.put(es, 0n, i, r), fields_put(z, es, 0n, i, r, hr))
    case Con{+x, Nil{}}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(t, es, i, r), CellFieldsGen(es, i, r), cell_fields.eq.one(t, x, i, r)) : Made(z, _)
      exps_need(z, es, i, Cd.Fields.put(es, 0n, i, r), fields_put(z, es, 0n, i, r, hr))
    case Con{+x, Con{+y, Nil{}}}:
      cell_fields.two.of(z, t, x, y, i, r, hr, cell_fields.eq.two(t, x, y, i, r))
    case Con{+x, Con{+y, Con{+w, +rest}}}:
      +es0 : List<&2, Nt.Exp> = es
      %Equal.sym(Cd.Out, Cd.Cell.fields(t, es0, i, r), CellFieldsGen(es0, i, r), cell_fields.eq.many(t, x, y, w, rest, i, r)) : Made(z, _)
      exps_need(z, es0, i, Cd.Fields.put(es0, 0n, i, r), fields_put(z, es0, 0n, i, r, hr))

def grow(+z: Cd.Out, +b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Grow.put(b, x, d, t, r)):
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = Cd.Give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)
  +hno = give(z, Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r, hr)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no)))
  +hyes = give(z, Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no)),
    ins(z, Cd.Go(Cd.Out.count(r), no), Cd.Instr{Ma.Op.set{}, l, Cd.Ref.any{}, 0, Cd.Word32.k{p}},
      go(z, Cd.Out.count(r), no, hno)))
  +n0 = Cd.Out.count(no)
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n0, yes)))
  +hask = ins(z, Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n0, yes)),
    Cd.Instr{Ma.Op.host{}, Cd.Const(b, 0), Cd.Ref.local{1n+t}, 0, Cd.Word32.k{Cd.Status.pages()}},
    ins(z, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n0, yes),
      Cd.Instr{Ma.Op.set{}, Cd.Ref.reg{2}, Cd.Ref.any{}, 0, Cd.Word32.k{q}},
      test(z, Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n0, yes, hyes)))
  test(z, Ma.Op.lt{}, x, Cd.Const(65536, 0), n0,
    Cd.Give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), n0,
      Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)))),
    give(z, Ma.Op.add{}, Cd.Ref.reg{p}, x, t, Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), n0,
      Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask))),
      test(z, Ma.Op.lt{}, l, Cd.Const(65536, 0), n0,
        Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)),
        test(z, Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask),
          give(z, Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask, hask)))))

def args_one(+z: Cd.Out, +op: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Args.one(op, x, i, t, r)):
  need(z, x, True{}, t, Cd.Put(op, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r),
    put(z, op, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r, hr))

def args_two(+z: Cd.Out, +op: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Args.two(op, x, y, i, t, r)):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  need(z, x, True{}, t, Cd.Exp.need(y, ok, u, Cd.Put(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)),
    need(z, y, ok, u, Cd.Put(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r),
      put(z, op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r, hr)))

def jump(+z: Cd.Out, es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Jump.put(es, f, i, t, r)):
  match es:
    case Nil{}: last(z, Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r, hr)
    case Con{+x, Nil{}}:
      need(z, x, False{}, t, Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r),
        last(z, Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r, hr))
    case Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, t)
      need(z, x, False{}, t, Cd.Exp.need(y, False{}, u, Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)),
        need(z, y, False{}, u, Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r),
          last(z, Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r, hr)))
    case Con{+x, Con{+y, Con{+w, +rest}}}:
      args_two(z, Ma.Op.arg_two{}, x, y, i, t, Cd.Jump.put(Con{w, rest}, f, 2n+i, t, r),
        jump(z, Con{w, rest}, f, 2n+i, t, r, hr))

def goto(+z: Cd.Out, es: List<&2, Nt.Exp>, +g: Nt.Exp, +n0: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Goto.put(es, g, n0, i, t, r)):
  match es:
    case Nil{}:
      need(z, g, False{}, t, Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n0, r),
        last(z, Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n0, r, hr))
    case Con{+y, Nil{}}:
      +u = Cd.Exp.next(g, False{}, t)
      need(z, g, False{}, t, Cd.Exp.need(y, False{}, u, Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n0, r)),
        need(z, y, False{}, u, Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n0, r),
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
      uses(z, Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r), d,
        last(z, Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r, hr))
    case Con{+x, Nil{}}:
      need(z, x, False{}, t, Cd.Out.uses(Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r), d),
        uses(z, Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r), d,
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
      +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
      need(z, x, True{}, n, Cd.Exp.need(y, ok, u, st),
        need(z, y, ok, u, st, steps(z, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0, hh0)))
    case Nt.Ins.cell{+t, +es, +d}:
      cell_fields(z, t, es, n, Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(t, False{}, True{})}, n, Cd.Ins.code(d, 1n+n, r)),
        give(z, Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(t, False{}, True{})}, n, Cd.Ins.code(d, 1n+n, r),
          ins_code(z, d, 1n+n, r, hr)))
    case Nt.Ins.call{+u, +es, +d}:
      call(z, es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, n, 0n, n, Cd.Ins.code(d, 1n+n, r),
        ins_code(z, d, 1n+n, r, hr))
    case Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q0 = Cd.Ins.code(d, 1n+n, r)
      +hq0 = ins_code(z, d, 1n+n, r, hr)
      +tr = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q0), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0))
      +htr = test(z, Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q0), Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0),
        put(z, Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0, hq0))
      +m0 = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, tr)
      +hm0 = call(z, es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, tr, htr)
      +h0 = Cd.Exp.put(a, n, n, Cd.Go(Cd.Out.count(q0), m0))
      +hh0 = exp(z, a, n, n, Cd.Go(Cd.Out.count(q0), m0), go(z, Cd.Out.count(q0), m0, hm0))
      +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
      need(z, x, True{}, n, Cd.Exp.need(y, ok, u, st),
        need(z, y, ok, u, st, steps(z, Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0, hh0)))
    case Nt.Ins.store{+a, +i, +e, +d}:
      +u = Cd.Exp.next(a, False{}, n)
      need(z, a, False{}, n, Cd.Exp.need(e, True{}, u, Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, Cd.Ins.code(d, n, r))),
        need(z, e, True{}, u, Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, Cd.Ins.code(d, n, r)),
          put(z, Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, Cd.Ins.code(d, n, r), ins_code(z, d, n, r, hr))))
    case Nt.Ins.set{+i, +e, +d}:
      need(z, e, True{}, n, Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), Cd.Ins.code(d, n, r)),
        ins(z, Cd.Ins.code(d, n, r), Cd.Instr{Ma.Op.set{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}}, ins_code(z, d, n, r, hr)))
    case Nt.Ins.put{+a, +x, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +o1 = Cd.Exp.need(e, True{}, 1n+n, Cd.Put(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, Cd.Ins.code(d, n, r)))
      +ho1 = need(z, e, True{}, 1n+n, Cd.Put(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, Cd.Ins.code(d, n, r)),
        put(z, Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, Cd.Ins.code(d, n, r), ins_code(z, d, n, r, hr)))
      need(z, a, True{}, n, Cd.Exp.need(x, ok, u, Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, o1)),
        need(z, x, ok, u, Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, o1),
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
      need(z, a, True{}, n, Cd.Exp.need(e, ok, u, Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, Cd.Ins.code(d, n, r))),
        need(z, e, ok, u, Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, Cd.Ins.code(d, n, r)),
          put(z, Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, Cd.Ins.code(d, n, r), ins_code(z, d, n, r, hr))))
    case Nt.Ins.flat_grow{+e, +d}:
      need(z, e, False{}, n, Cd.Grow.put(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r)),
        grow(z, 2, Cd.Exp.ref(e, False{}, n), n, 1n+n, Cd.Ins.code(d, 1n+n, r), ins_code(z, d, 1n+n, r, hr)))
    case Nt.Ins.jump{+f, +es}:
      jump(z, es, Cd.Word32.fn{f}, 0n, n, r, hr)
    case Nt.Ins.goto{+e, +es}:
      goto(z, es, e, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r, hr)
    case Nt.Ins.ret{+e}:
      need(z, e, True{}, n, Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r),
        put(z, Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r, hr))
    case Nt.Ins.trap{}:
      ins(z, r, Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, hr)

def cell(+z: Cd.Out, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +n: Nat, +r: Cd.Out, hr: Made(z, r)) -> Made(z, Cd.Cell.put(t, es, n, r)):
  +a = Cd.Const(Cd.Cell.asks(t), 0)
  +b = {Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(t, False{}, True{})} : Cd.Ref}
  cell_fields(z, t, es, n, Cd.Give(Ma.Op.new{}, a, b, n, r), give(z, Ma.Op.new{}, a, b, n, r, hr))

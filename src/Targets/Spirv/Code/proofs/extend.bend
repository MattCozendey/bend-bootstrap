import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Machine/impl.bend as Ma
import ../impl.bend as Cd

# Every code builder extends its continuation by inserting instructions and
# reserving locals. Replay these steps to transport a property of the tail.
type Prefix<-o: Cd.Out, -r: Cd.Out> is Data:
  Prefix.refl{s: Cd.Out, start: {s == r : Cd.Out}, end: {s == o : Cd.Out}}
  Prefix.ins{s: Cd.Out, start: {s == r : Cd.Out}, i: Cd.Instr, end: {Cd.Out.ins(s, i) == o : Cd.Out}}
  Prefix.uses{s: Cd.Out, start: {s == r : Cd.Out}, d: Nat, end: {Cd.Out.uses(s, d) == o : Cd.Out}}
  Prefix.trans{s: Cd.Out, start: {s == r : Cd.Out}, a: Cd.Out, b: Cd.Out, left: Prefix<a, b>, right: Prefix<b, s>, end: {a == o : Cd.Out}}

def Ext(-o: Cd.Out, -r: Cd.Out) -> Data:
  Prefix<o, r>

def prefix.fold(~P: Cd.Out -> Cd.Out -> Type,
  ~refl: @+r: Cd.Out -> P(r, r),
  ~ins: @+r: Cd.Out -> @+i: Cd.Instr -> P(Cd.Out.ins(r, i), r),
  ~uses: @+r: Cd.Out -> @+d: Nat -> P(Cd.Out.uses(r, d), r),
  ~trans: @+a: Cd.Out -> @+b: Cd.Out -> @+r: Cd.Out -> P(a, b) -> P(b, r) -> P(a, r),
  -o: Cd.Out, -tail: Cd.Out, h: Ext(o, tail)) -> P(o, tail):
  match h:
    case Prefix.refl{+r, e, eq}:
      %e : P(o, _)
      %eq : P(_, r)
      refl(r)
    case Prefix.ins{+r, e, +i, eq}:
      %e : P(o, _)
      %eq : P(_, r)
      ins(r, i)
    case Prefix.uses{+r, e, +d, eq}:
      %e : P(o, _)
      %eq : P(_, r)
      uses(r, d)
    case Prefix.trans{+r, e, +a, +b, x, y, eq}:
      %e : P(o, _)
      %eq : P(_, r)
      trans(a, b, r, prefix.fold(~P, ~refl, ~ins, ~uses, ~trans, a, b, x),
        prefix.fold(~P, ~refl, ~ins, ~uses, ~trans, b, r, y))

def oe.refl(+r: Cd.Out) -> Ext(r, r):
  Prefix.refl{r, {==}, {==}}

def oe.trans(+a: Cd.Out, +b: Cd.Out, +c: Cd.Out, hab: Ext(a, b), hbc: Ext(b, c)) -> Ext(a, c):
  Prefix.trans{c, {==}, a, b, hab, hbc, {==}}

def oe.ins(+r: Cd.Out, +i: Cd.Instr) -> Ext(Cd.Out.ins(r, i), r):
  Prefix.ins{r, {==}, i, {==}}

def oe.uses(+r: Cd.Out, +d: Nat) -> Ext(Cd.Out.uses(r, d), r):
  Prefix.uses{r, {==}, d, {==}}

def oe.put(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> Ext(Cd.Put(o, x, y, d, r), r):
  oe.ins(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}})

def oe.give(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> Ext(Cd.Give(o, x, y, d, r), r):
  oe.trans(Cd.Give(o, x, y, d, r), Cd.Put(o, x, y, d, r), r, oe.uses(Cd.Put(o, x, y, d, r), d), oe.put(o, x, y, d, r))

def oe.test(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out) -> Ext(Cd.Test(o, x, y, k, r), r):
  oe.ins(r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)})

def oe.go(+k: U32, +r: Cd.Out) -> Ext(Cd.Go(k, r), r):
  oe.ins(r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k, r)})

def oe.last(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +i: Nat, +d: Cd.Word32, +r: Cd.Out) -> Ext(Cd.Last(o, x, y, i, d, r), r):
  oe.ins(r, Cd.Instr{o, x, y, U32.from_nat(i), d})

def oe.pick(b: Bool, +a: Cd.Out, +c: Cd.Out, +r: Cd.Out, ha: Ext(a, r), hc: Ext(c, r)) -> Ext(Bool.pick(Cd.Out, b, a, c), r):
  match b:
    case True{}: ha
    case False{}: hc

def oe.steps(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out) -> Ext(Cd.Steps.put(ss, h, k, r), r):
  match ss:
    case Nil{}: oe.refl(r)
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      +r1 = Cd.Steps.put(rest, h, k, r)
      oe.trans(Cd.Test(o, x, y, k, r1), r1, r, oe.test(o, x, y, k, r1), oe.steps(rest, h, k, r))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      +r1 = Cd.Steps.put(rest, h, k, r)
      oe.trans(Cd.Test(Ma.Op.no{o}, x, y, h, r1), r1, r, oe.test(Ma.Op.no{o}, x, y, h, r1), oe.steps(rest, h, k, r))

def oe.calc(c: Cd.Calc, +d: Nat, +r: Cd.Out) -> Ext(Cd.Calc.put(c, d, r), r):
  match c:
    case Cd.Calc{+o, +x, +y}: oe.give(o, x, y, d, r)
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      +r1 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      oe.trans(Cd.Give(o, x, y, d, r1), r1, r, oe.give(o, x, y, d, r1), oe.give(p, Cd.Ref.local{d}, z, d, r))

def oe.field.sp(+s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  Ext(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)), Cd.Calc.put(Cd.Special.field(s, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r)))), r):
  +cell = Cd.Load.put(x, i, d, r)
  +g0 = Cd.Go(Cd.Out.count(r), cell)
  +c0 = Cd.Calc.put(Cd.Special.field(s, i, x), d, g0)
  oe.trans(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), c0), c0, r,
    oe.test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), c0),
    oe.trans(c0, g0, r, oe.calc(Cd.Special.field(s, i, x), d, g0),
      oe.trans(g0, cell, r, oe.go(Cd.Out.count(r), cell), oe.give(Ma.Op.load{}, x, Cd.Num(i), d, r))))

def oe.field(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) -> Ext(Cd.Field.put(s, i, x, d, r), r):
  match s:
    case Nt.Special.none{}: oe.give(Ma.Op.load{}, x, Cd.Num(i), d, r)
    case Nt.Special.zero{}: oe.field.sp(Nt.Special.zero{}, i, x, d, r)
    case Nt.Special.succ{}: oe.field.sp(Nt.Special.succ{}, i, x, d, r)
    case Nt.Special.wnil{}: oe.field.sp(Nt.Special.wnil{}, i, x, d, r)
    case Nt.Special.wcon{}: oe.field.sp(Nt.Special.wcon{}, i, x, d, r)
    case Nt.Special.u32{}: oe.field.sp(Nt.Special.u32{}, i, x, d, r)

def oe.exp(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out) -> Ext(Cd.Exp.put(e, d, t, r), r):
  match e:
    case Nt.Exp.loc{i}: oe.give(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r)
    case Nt.Exp.imm{w}: oe.give(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r)
    case Nt.Exp.reg{i}: oe.give(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r)
    case Nt.Exp.load{+x, +i}:
      +ld1 = Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)
      +ld2 = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})),
        Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
        Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), ld1, Cd.Exp.put(x, t, t, ld2)), r,
        oe.give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
        oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), ld1, Cd.Exp.put(x, t, t, ld2), r,
          oe.give(Ma.Op.load{}, Cd.Exp.ref(x, False{}, t), Cd.Num(i), d, r),
          oe.trans(Cd.Exp.put(x, t, t, ld2), ld2, r, oe.exp(x, t, t, ld2), oe.give(Ma.Op.load{}, Cd.Ref.local{t}, Cd.Num(i), d, r))))
    case Nt.Exp.field{+k, +x, +i}:
      +o = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      oe.trans(Cd.Exp.need(x, False{}, t, o), o, r,
        oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o, Cd.Exp.put(x, t, t, o), o, oe.refl(o), oe.exp(x, t, t, o)),
        oe.field(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +p = Cd.Exp.need(y, ok, u, o)
      oe.trans(Cd.Exp.need(x, True{}, t, p), p, r,
        oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), p, oe.refl(p), oe.exp(x, t, t, p)),
        oe.trans(p, o, r,
          oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o), o, oe.refl(o), oe.exp(y, u, u, o)),
          oe.give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)))
    case Nt.Exp.op{+op, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)
      +p = Cd.Exp.need(y, ok, u, q)
      oe.trans(Cd.Exp.need(x, True{}, t, p), p, r,
        oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), p, oe.refl(p), oe.exp(x, t, t, p)),
        oe.trans(p, q, r,
          oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), q, oe.refl(q), oe.exp(y, u, u, q)),
          oe.calc(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m0 = Cd.Exp.put(b, d, t, r)
      +g0 = Cd.Go(Cd.Out.count(r), m0)
      +h0 = Cd.Exp.put(a, d, t, g0)
      +q = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +p = Cd.Exp.need(y, ok, u, q)
      oe.trans(Cd.Exp.need(x, True{}, t, p), p, r,
        oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), p, oe.refl(p), oe.exp(x, t, t, p)),
        oe.trans(p, q, r,
          oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), q, oe.refl(q), oe.exp(y, u, u, q)),
          oe.trans(q, h0, r, oe.steps(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0),
            oe.trans(h0, g0, r, oe.exp(a, d, t, g0), oe.trans(g0, m0, r, oe.go(Cd.Out.count(r), m0), oe.exp(b, d, t, r))))))

def oe.need(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out) -> Ext(Cd.Exp.need(e, ok, t, r), r):
  oe.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, Cd.Exp.put(e, t, t, r), r, oe.refl(r), oe.exp(e, t, t, r))

def oe.need2(+a: Nt.Exp, +oka: Bool, +b: Nt.Exp, +okb: Bool, +t: Nat, +u: Nat, +r: Cd.Out) ->
  Ext(Cd.Exp.need(a, oka, t, Cd.Exp.need(b, okb, u, r)), r):
  +nb = Cd.Exp.need(b, okb, u, r)
  oe.trans(Cd.Exp.need(a, oka, t, nb), nb, r, oe.need(a, oka, t, nb), oe.need(b, okb, u, r))

def oe.exps_need(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out) -> Ext(Cd.Exps.need(es, t, r), r):
  match es:
    case Nil{}: oe.refl(r)
    case Con{+e, +rest}:
      +r1 = Cd.Exps.need(rest, Cd.Exp.next(e, False{}, t), r)
      oe.trans(Cd.Exps.need(Con{e, rest}, t, r), r1, r, oe.need(e, False{}, t, r1), oe.exps_need(rest, Cd.Exp.next(e, False{}, t), r))

def oe.fields_put(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out) -> Ext(Cd.Fields.put(es, i, t, r), r):
  match es:
    case Nil{}: oe.refl(r)
    case Con{+x, Nil{}}: oe.put(Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, r)
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      +r1 = Cd.Fields.put(rest, 2n+i, v, r)
      oe.trans(Cd.Fields.put(Con{x, Con{y, rest}}, i, t, r), r1, r,
        oe.put(Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, r1),
        oe.fields_put(rest, 2n+i, v, r))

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

def cell_fields.eq.gen(t: Nt.Cell, +es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out,
  h0: {Cd.Cell.fields(Nt.Cell.pair{Bk.Quan.Q0{}}, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out},
  h1: {Cd.Cell.fields(Nt.Cell.pair{Bk.Quan.Q1{}}, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out},
  h2: {Cd.Cell.fields(Nt.Cell.pair{Bk.Quan.Q2{}}, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out},
  hc: @+k: List<&2, Word(8n)> -> @+m: Nat -> {Cd.Cell.fields(Nt.Cell.ctor{k, m}, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out},
  hcon: {Cd.Cell.fields(Nt.Cell.con{}, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out},
  hfun: {Cd.Cell.fields(Nt.Cell.fun{}, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out},
  hexp: {Cd.Cell.fields(Nt.Cell.exp{}, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out},
  hfr: {Cd.Cell.fields(Nt.Cell.frame{}, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out}) ->
  {Cd.Cell.fields(t, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out}:
  match t:
    case Nt.Cell.ctor{+k, +m}: hc(k, m)
    case Nt.Cell.pair{q}:
      match q:
        case Bk.Quan.Q0{}: h0
        case Bk.Quan.Q1{}: h1
        case Bk.Quan.Q2{}: h2
    case Nt.Cell.con{}: hcon
    case Nt.Cell.fun{}: hfun
    case Nt.Cell.exp{}: hexp
    case Nt.Cell.frame{}: hfr

def cell_fields.eq.nil(t: Nt.Cell, +i: Nat, +r: Cd.Out) -> {Cd.Cell.fields(t, Nil{}, i, r) == CellFieldsGen(Nil{}, i, r) : Cd.Out}:
  cell_fields.eq.gen(t, Nil{}, i, r, {==}, {==}, {==}, +k => +m => {==}, {==}, {==}, {==}, {==})

def cell_fields.eq.one(t: Nt.Cell, +x: Nt.Exp, +i: Nat, +r: Cd.Out) -> {Cd.Cell.fields(t, Con{x, Nil{}}, i, r) == CellFieldsGen(Con{x, Nil{}}, i, r) : Cd.Out}:
  cell_fields.eq.gen(t, Con{x, Nil{}}, i, r, {==}, {==}, {==}, +k => +m => {==}, {==}, {==}, {==}, {==})

def cell_fields.eq.many(t: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +z: Nt.Exp, +rest: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) ->
  {Cd.Cell.fields(t, Con{x, Con{y, Con{z, rest}}}, i, r) == CellFieldsGen(Con{x, Con{y, Con{z, rest}}}, i, r) : Cd.Out}:
  cell_fields.eq.gen(t, Con{x, Con{y, Con{z, rest}}}, i, r, {==}, {==}, {==}, +k => +m => {==}, {==}, {==}, {==}, {==})

def oe.cell_fields.two.of(+t: Nt.Cell, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +r: Cd.Out,
  hs: Either<&2, &1,
    K.P2({t == Nt.Cell.pair{Bk.Quan.Q0{}} : Nt.Cell}, {Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r) == CellFieldsQ0(x, y, i, r) : Cd.Out}),
    {Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r) == CellFieldsTwo(x, y, i, r) : Cd.Out}>) ->
  Ext(Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r), r):
  match hs:
    case Inl{Tuple{_, eq}}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r), CellFieldsQ0(x, y, i, r), eq) : Ext(_, r)
      +u = Cd.Exp.next(x, False{}, i)
      +p1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)
      +p2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, p1)
      oe.trans(CellFieldsQ0(x, y, i, r), p2, r, oe.need2(x, False{}, y, True{}, i, u, p2),
        oe.trans(p2, p1, r, oe.put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, p1),
          oe.put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0n, r)))
    case Inr{eq}:
      %Equal.sym(Cd.Out, Cd.Cell.fields(t, Con{x, Con{y, Nil{}}}, i, r), CellFieldsTwo(x, y, i, r), eq) : Ext(_, r)
      +u = Cd.Exp.next(x, True{}, i)
      +ok = Cd.Exp.ok2(x, True{}, i)
      +p1 = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r)
      oe.trans(CellFieldsTwo(x, y, i, r), p1, r, oe.need2(x, True{}, y, ok, i, u, p1),
        oe.put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, i), Cd.Exp.ref(y, ok, u), 0n, r))

def oe.cell_fields.gen(+t: Nt.Cell, +es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out,
  eq: {Cd.Cell.fields(t, es, i, r) == CellFieldsGen(es, i, r) : Cd.Out}) -> Ext(Cd.Cell.fields(t, es, i, r), r):
  %Equal.sym(Cd.Out, Cd.Cell.fields(t, es, i, r), CellFieldsGen(es, i, r), eq) : Ext(_, r)
  +fp = Cd.Fields.put(es, 0n, i, r)
  oe.trans(CellFieldsGen(es, i, r), fp, r, oe.exps_need(es, i, fp), oe.fields_put(es, 0n, i, r))

def oe.cell_fields(+t: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out) -> Ext(Cd.Cell.fields(t, es, i, r), r):
  match es:
    case Nil{}: oe.cell_fields.gen(t, Nil{}, i, r, cell_fields.eq.nil(t, i, r))
    case Con{+x, Nil{}}: oe.cell_fields.gen(t, Con{x, Nil{}}, i, r, cell_fields.eq.one(t, x, i, r))
    case Con{+x, Con{+y, Nil{}}}: oe.cell_fields.two.of(t, x, y, i, r, cell_fields.eq.two(t, x, y, i, r))
    case Con{+x, Con{+y, Con{+z, +rest}}}: oe.cell_fields.gen(t, Con{x, Con{y, Con{z, rest}}}, i, r, cell_fields.eq.many(t, x, y, z, rest, i, r))

def GrowNo(+d: Nat, +r: Cd.Out) -> Cd.Out:
  Cd.Give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)

def GrowSub(+b: U32, +d: Nat, +t: Nat, +r: Cd.Out) -> Cd.Out:
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = GrowNo(d, r)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no)))
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, Cd.Reg.put(q, Cd.Ref.reg{2}, Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, Cd.Out.count(no), yes)))
  Cd.Give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask)

def oe.grow.hi(+b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out) -> Ext(Cd.Grow.put(b, x, d, t, r), GrowSub(b, d, t, r)):
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = GrowNo(d, r)
  +n0 = Cd.Out.count(no)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, Cd.Reg.put(p, l, Cd.Go(Cd.Out.count(r), no)))
  +sub1 = GrowSub(b, d, t, r)
  +t2 = Cd.Test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), sub1)
  +t3 = Cd.Test(Ma.Op.lt{}, l, Cd.Const(65536, 0), n0, t2)
  +add1 = Cd.Give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, t3)
  oe.trans(Cd.Grow.put(b, x, d, t, r), add1, sub1, oe.test(Ma.Op.lt{}, x, Cd.Const(65536, 0), n0, add1),
    oe.trans(add1, t3, sub1, oe.give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, t3),
      oe.trans(t3, t2, sub1, oe.test(Ma.Op.lt{}, l, Cd.Const(65536, 0), n0, t2),
        oe.test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, Cd.Out.count(yes), sub1))))

def oe.grow.lo(+b: U32, +d: Nat, +t: Nat, +r: Cd.Out) -> Ext(GrowSub(b, d, t, r), GrowNo(d, r)):
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = GrowNo(d, r)
  +n0 = Cd.Out.count(no)
  +g0 = Cd.Go(Cd.Out.count(r), no)
  +r0 = Cd.Reg.put(p, l, g0)
  +yes = Cd.Give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, r0)
  +t1 = Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n0, yes)
  +r2 = Cd.Reg.put(q, Cd.Ref.reg{2}, t1)
  +ask = Cd.Host.put(Cd.Status.pages(), Cd.Const(b, 0), Cd.Ref.local{1n+t}, r2)
  +sub1 = GrowSub(b, d, t, r)
  oe.trans(sub1, ask, no, oe.give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, ask),
    oe.trans(ask, r2, no, oe.ins(r2, Cd.Instr{Ma.Op.host{}, Cd.Const(b, 0), Cd.Ref.local{1n+t}, 0, Cd.Word32.k{Cd.Status.pages()}}),
      oe.trans(r2, t1, no, oe.ins(t1, Cd.Instr{Ma.Op.set{}, Cd.Ref.reg{2}, Cd.Ref.any{}, 0, Cd.Word32.k{q}}),
        oe.trans(t1, yes, no, oe.test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, n0, yes),
          oe.trans(yes, r0, no, oe.give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, r0),
            oe.trans(r0, g0, no, oe.ins(g0, Cd.Instr{Ma.Op.set{}, l, Cd.Ref.any{}, 0, Cd.Word32.k{p}}), oe.go(Cd.Out.count(r), no)))))))

def oe.grow(+b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out) -> Ext(Cd.Grow.put(b, x, d, t, r), r):
  oe.trans(Cd.Grow.put(b, x, d, t, r), GrowSub(b, d, t, r), r, oe.grow.hi(b, x, d, t, r),
    oe.trans(GrowSub(b, d, t, r), GrowNo(d, r), r, oe.grow.lo(b, d, t, r), oe.give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r)))

def oe.args_one(+op: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) -> Ext(Cd.Args.one(op, x, i, t, r), r):
  +p = Cd.Put(op, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r)
  oe.trans(Cd.Args.one(op, x, i, t, r), p, r, oe.need(x, True{}, t, p), oe.put(op, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r))

def oe.args_two(+op: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out) -> Ext(Cd.Args.two(op, x, y, i, t, r), r):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +p = Cd.Put(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)
  oe.trans(Cd.Args.two(op, x, y, i, t, r), p, r, oe.need2(x, True{}, y, ok, t, u, p), oe.put(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r))

def oe.jump(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out) -> Ext(Cd.Jump.put(es, f, i, t, r), r):
  match es:
    case Nil{}: oe.last(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0n, f, r)
    case Con{+x, Nil{}}:
      +l = Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r)
      oe.trans(Cd.Jump.put(Con{x, Nil{}}, f, i, t, r), l, r, oe.need(x, False{}, t, l), oe.last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r))
    case Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, t)
      +l = Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)
      oe.trans(Cd.Jump.put(Con{x, Con{y, Nil{}}}, f, i, t, r), l, r, oe.need2(x, False{}, y, False{}, t, u, l), oe.last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +r2 = Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r)
      oe.trans(Cd.Jump.put(Con{x, Con{y, Con{z, rest}}}, f, i, t, r), r2, r, oe.args_two(Ma.Op.arg_two{}, x, y, i, t, r2), oe.jump(Con{z, rest}, f, 2n+i, t, r))

def oe.goto(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n0: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out) -> Ext(Cd.Goto.put(es, g, n0, i, t, r), r):
  match es:
    case Nil{}:
      +l = Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n0, r)
      oe.trans(Cd.Goto.put(Nil{}, g, n0, i, t, r), l, r, oe.need(g, False{}, t, l), oe.last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n0, r))
    case Con{+y, Nil{}}:
      +u = Cd.Exp.next(g, False{}, t)
      +l = Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n0, r)
      oe.trans(Cd.Goto.put(Con{y, Nil{}}, g, n0, i, t, r), l, r, oe.need2(g, False{}, y, False{}, t, u, l), oe.last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n0, r))
    case Con{+x, Con{+y, Nil{}}}:
      +r2 = Cd.Goto.put(Con{y, Nil{}}, g, n0, 1n+i, t, r)
      oe.trans(Cd.Goto.put(Con{x, Con{y, Nil{}}}, g, n0, i, t, r), r2, r, oe.args_one(Ma.Op.arg{}, x, i, t, r2), oe.goto(Con{y, Nil{}}, g, n0, 1n+i, t, r))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +r2 = Cd.Goto.put(Con{z, rest}, g, n0, 2n+i, t, r)
      oe.trans(Cd.Goto.put(Con{x, Con{y, Con{z, rest}}}, g, n0, i, t, r), r2, r, oe.args_two(Ma.Op.arg_two{}, x, y, i, t, r2), oe.goto(Con{z, rest}, g, n0, 2n+i, t, r))

def oe.call(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out) -> Ext(Cd.Call.put(es, f, d, i, t, r), r):
  match es:
    case Nil{}:
      +l = Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)
      oe.trans(Cd.Out.uses(l, d), l, r, oe.uses(l, d), oe.last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r))
    case Con{+x, Nil{}}:
      +l = Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)
      +u0 = Cd.Out.uses(l, d)
      oe.trans(Cd.Call.put(Con{x, Nil{}}, f, d, i, t, r), u0, r, oe.need(x, False{}, t, u0),
        oe.trans(u0, l, r, oe.uses(l, d), oe.last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)))
    case Con{+x, Con{+y, Nil{}}}:
      +r2 = Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r)
      oe.trans(Cd.Call.put(Con{x, Con{y, Nil{}}}, f, d, i, t, r), r2, r, oe.args_one(Ma.Op.call_arg{}, x, i, t, r2), oe.call(Con{y, Nil{}}, f, d, 1n+i, t, r))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      +r2 = Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r)
      oe.trans(Cd.Call.put(Con{x, Con{y, Con{z, rest}}}, f, d, i, t, r), r2, r, oe.args_two(Ma.Op.call_arg_two{}, x, y, i, t, r2), oe.call(Con{z, rest}, f, d, 2n+i, t, r))

def oe.ins_code(c: Nt.Ins, +n: Nat, +r: Cd.Out) -> Ext(Cd.Ins.code(c, n, r), r):
  match c:
    case Nt.Ins.let{+e, +d}:
      +d0 = Cd.Ins.code(d, 1n+n, r)
      oe.trans(Cd.Exp.put(e, n, n, d0), d0, r, oe.exp(e, n, n, d0), oe.ins_code(d, 1n+n, r))
    case Nt.Ins.if{+o, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +m0 = Cd.Ins.code(b, n, r)
      +h0 = Cd.Ins.code(a, n, m0)
      +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
      oe.trans(Cd.Exp.need(x, True{}, n, Cd.Exp.need(y, ok, u, st)), st, r, oe.need2(x, True{}, y, ok, n, u, st),
        oe.trans(st, h0, r, oe.steps(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0),
          oe.trans(h0, m0, r, oe.ins_code(a, n, m0), oe.ins_code(b, n, r))))
    case Nt.Ins.cell{+t, +es, +d}:
      +d0 = Cd.Ins.code(d, 1n+n, r)
      +g0 = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(t, False{}, True{})}, n, d0)
      oe.trans(Cd.Cell.put(t, es, n, d0), g0, r, oe.cell_fields(t, es, n, g0),
        oe.trans(g0, d0, r, oe.give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(t, False{}, True{})}, n, d0),
          oe.ins_code(d, 1n+n, r)))
    case Nt.Ins.call{+u, +es, +d}:
      +d0 = Cd.Ins.code(d, 1n+n, r)
      oe.trans(Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, n, 0n, n, d0), d0, r,
        oe.call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, n, 0n, n, d0), oe.ins_code(d, 1n+n, r))
    case Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q0 = Cd.Ins.code(d, 1n+n, r)
      +p1 = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0)
      +tr = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q0), p1)
      +m0 = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, tr)
      +gm = Cd.Go(Cd.Out.count(q0), m0)
      +h0 = Cd.Exp.put(a, n, n, gm)
      +st = Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
      oe.trans(Cd.Exp.need(x, True{}, n, Cd.Exp.need(y, ok, u, st)), st, r, oe.need2(x, True{}, y, ok, n, u, st),
        oe.trans(st, h0, r, oe.steps(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0),
          oe.trans(h0, gm, r, oe.exp(a, n, n, gm),
            oe.trans(gm, m0, r, oe.go(Cd.Out.count(q0), m0),
              oe.trans(m0, tr, r, oe.call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, tr),
                oe.trans(tr, p1, r, oe.test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q0), p1),
                  oe.trans(p1, q0, r, oe.put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q0), oe.ins_code(d, 1n+n, r))))))))
    case Nt.Ins.store{+a, +i, +e, +d}:
      +u = Cd.Exp.next(a, False{}, n)
      +d0 = Cd.Ins.code(d, n, r)
      +p1 = Cd.Put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, d0)
      oe.trans(Cd.Exp.need(a, False{}, n, Cd.Exp.need(e, True{}, u, p1)), p1, r, oe.need2(a, False{}, e, True{}, n, u, p1),
        oe.trans(p1, d0, r, oe.put(Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), i, d0), oe.ins_code(d, n, r)))
    case Nt.Ins.set{+i, +e, +d}:
      +d0 = Cd.Ins.code(d, n, r)
      +p1 = Cd.Reg.put(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), d0)
      oe.trans(Cd.Exp.need(e, True{}, n, p1), p1, r, oe.need(e, True{}, n, p1),
        oe.trans(p1, d0, r, oe.ins(d0, Cd.Instr{Ma.Op.set{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0, Cd.Word32.k{U32.add(8, U32.from_nat(i))}}), oe.ins_code(d, n, r)))
    case Nt.Ins.put{+a, +x, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +d0 = Cd.Ins.code(d, n, r)
      +p2 = Cd.Put(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, d0)
      +n2 = Cd.Exp.need(e, True{}, 1n+n, p2)
      +g1 = Cd.Give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, n2)
      oe.trans(Cd.Exp.need(a, True{}, n, Cd.Exp.need(x, ok, u, g1)), g1, r, oe.need2(a, True{}, x, ok, n, u, g1),
        oe.trans(g1, n2, r, oe.give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, n2),
          oe.trans(n2, p2, r, oe.need(e, True{}, 1n+n, p2),
            oe.trans(p2, d0, r, oe.put(Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0n, d0), oe.ins_code(d, n, r)))))
    case Nt.Ins.grow{+e, +d}:
      +d0 = Cd.Ins.code(d, 1n+n, r)
      +g0 = Cd.Grow.put(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, d0)
      oe.trans(Cd.Exp.need(e, False{}, n, g0), g0, r, oe.need(e, False{}, n, g0), oe.trans(g0, d0, r, oe.grow(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, d0), oe.ins_code(d, 1n+n, r)))
    case Nt.Ins.flat_get{+e, +d}:
      +d0 = Cd.Ins.code(d, 1n+n, r)
      +g0 = Cd.Give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, d0)
      oe.trans(Cd.Exp.need(e, True{}, n, g0), g0, r, oe.need(e, True{}, n, g0), oe.trans(g0, d0, r, oe.give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, d0), oe.ins_code(d, 1n+n, r)))
    case Nt.Ins.flat_set{+a, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      +d0 = Cd.Ins.code(d, n, r)
      +p1 = Cd.Put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, d0)
      oe.trans(Cd.Exp.need(a, True{}, n, Cd.Exp.need(e, ok, u, p1)), p1, r, oe.need2(a, True{}, e, ok, n, u, p1),
        oe.trans(p1, d0, r, oe.put(Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0n, d0), oe.ins_code(d, n, r)))
    case Nt.Ins.flat_grow{+e, +d}:
      +d0 = Cd.Ins.code(d, 1n+n, r)
      +g0 = Cd.Grow.put(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, d0)
      oe.trans(Cd.Exp.need(e, False{}, n, g0), g0, r, oe.need(e, False{}, n, g0), oe.trans(g0, d0, r, oe.grow(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, d0), oe.ins_code(d, 1n+n, r)))
    case Nt.Ins.jump{+f, +es}: oe.jump(es, Cd.Word32.fn{f}, 0n, n, r)
    case Nt.Ins.goto{+e, +es}: oe.goto(es, e, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r)
    case Nt.Ins.ret{+e}:
      +p1 = Cd.Put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r)
      oe.trans(Cd.Exp.need(e, True{}, n, p1), p1, r, oe.need(e, True{}, n, p1), oe.put(Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0n, r))
    case Nt.Ins.trap{}: oe.ins(r, Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}})

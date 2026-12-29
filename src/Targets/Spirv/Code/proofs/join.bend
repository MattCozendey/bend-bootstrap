import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Naive/proofs/kit.bend as Nk
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Book/impl.bend as Bk
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/floats/group.bend as Gr
import ../impl.bend as Cd

# Code that is made in parts
# ==========================
#
# What puts code before r looks at how many instructions r has, and only to say how far to go. So code before a join is a
# join too: parts can be made apart, in any order, and joined later.

def J(o: Cd.Out, r: Cd.Out) -> Cd.Out:
  Cd.Out.join(o, r)

# no code
def End() -> Cd.Out:
  Cd.Out{0, 0n, Nil{}}

# o is p, then r
type Cut<-r: Cd.Out> is Data:
  Cut{o: Cd.Out, p: Cd.Out, e: {o == J(p, r) : Cd.Out}}

def L(-r: Cd.Out, c: Cut<r>) -> Cd.Out:
  match c:
    case Cut{o, _, _}:
      o

def P(-r: Cd.Out, c: Cut<r>) -> Cd.Out:
  match c:
    case Cut{_, p, _}:
      p

def E(-r: Cd.Out, c: Cut<r>) -> {L(r, c) == J(P(r, c), r) : Cd.Out}:
  match c:
    case Cut{_, _, e}:
      e

# k is where the count l is, once r comes after it
def At(-k: U32, -l: U32, -r: Cd.Out) -> Data:
  {k == U32.add(l, Cd.Out.count(r)) : U32}

# Numbers
# -------

def inc.add(+n: U32, +m: U32) -> {U32.inc(U32.add(n, m)) == U32.add(U32.inc(n), m) : U32}:
  %Oi.u32.inc_eq(U32.add(n, m)) : {_ == U32.add(U32.inc(n), m) : U32}
  %Oi.u32.inc_eq(n) : {U32.add(U32.add(n, m), 1) == U32.add(_, m) : U32}
  Gr.eq(Nil{}, [n, m, 1], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.v{2n}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{2n}}, Gr.G.v{1n}}, {==})

# how far it is does not change with what comes after both ends
def far.add(+n: U32, +k: U32, +m: U32) -> {U32.sub(U32.inc(U32.add(n, m)), U32.add(k, m)) == U32.sub(U32.inc(n), k) : U32}:
  %Equal.sym(U32, U32.inc(U32.add(n, m)), U32.add(U32.inc(n), m), inc.add(n, m)) : {U32.sub(_, U32.add(k, m)) == U32.sub(U32.inc(n), k) : U32}
  Gr.eq(Nil{}, [U32.inc(n), k, m], Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.v{2n}}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}}, Gr.G.s{Gr.G.v{0n}, Gr.G.v{1n}}, {==})

def count.join(o: Cd.Out, r: Cd.Out) -> {Cd.Out.count(J(o, r)) == U32.add(Cd.Out.count(o), Cd.Out.count(r)) : U32}:
  match o r:
    case Cd.Out{_, _, _} Cd.Out{_, _, _}:
      {==}

# Joins
# -----

def join.assoc(a: Cd.Out, b: Cd.Out, c: Cd.Out) -> {J(J(a, b), c) == J(a, J(b, c)) : Cd.Out}:
  match a b c:
    case Cd.Out{+n, +i, +xs} Cd.Out{+m, +j, +ys} Cd.Out{+l, +k, +zs}:
      %Equal.sym(U32, U32.add(U32.add(n, m), l), U32.add(n, U32.add(m, l)), Gr.eq(Nil{}, [n, m, l], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.v{2n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}}, {==})) :
        {Cd.Out{_, Nat.max(Nat.max(i, j), k), List.append(&2, Cd.Instr, List.append(&2, Cd.Instr, xs, ys), zs)} == J(Cd.Out{n, i, xs}, J(Cd.Out{m, j, ys}, Cd.Out{l, k, zs})) : Cd.Out}
      %Equal.sym(Nat, Nat.max(Nat.max(i, j), k), Nat.max(i, Nat.max(j, k)), Nk.max.assoc(i, j, k)) :
        {Cd.Out{U32.add(n, U32.add(m, l)), _, List.append(&2, Cd.Instr, List.append(&2, Cd.Instr, xs, ys), zs)} == J(Cd.Out{n, i, xs}, J(Cd.Out{m, j, ys}, Cd.Out{l, k, zs})) : Cd.Out}
      Equal.cong(List<&2, Cd.Instr>, Cd.Out, w => Cd.Out{U32.add(n, U32.add(m, l)), Nat.max(i, Nat.max(j, k)), w}, List.append(&2, Cd.Instr, List.append(&2, Cd.Instr, xs, ys), zs),
        List.append(&2, Cd.Instr, xs, List.append(&2, Cd.Instr, ys, zs)), K.app.assoc(Cd.Instr, xs, ys, zs))

def join.end(r: Cd.Out) -> {J(End(), r) == r : Cd.Out}:
  match r:
    case Cd.Out{+n, +i, +xs}:
      Equal.cong(U32, Cd.Out, m => Cd.Out{m, i, xs}, U32.add(0, n), n, Gr.zero.l(n))

# one instruction is a join where the first part is it, and so is a local that code uses
def ins.join(o: Cd.Out, +i: Cd.Instr) -> {Cd.Out.ins(o, i) == J(Cd.Out{1, 0n, [i]}, o) : Cd.Out}:
  match o:
    case Cd.Out{+n, +j, +xs}:
      %Oi.u32.inc_eq(n) : {Cd.Out{_, j, Con{i, xs}} == J(Cd.Out{1, 0n, [i]}, Cd.Out{n, j, xs}) : Cd.Out}
      Equal.cong(U32, Cd.Out, m => Cd.Out{m, j, Con{i, xs}}, U32.add(n, 1), U32.add(1, n), Gr.comm(n, 1))

def uses.join(o: Cd.Out, +i: Nat) -> {Cd.Out.uses(o, i) == J(Cd.Out{0, 1n+i, Nil{}}, o) : Cd.Out}:
  match o:
    case Cd.Out{+n, +j, +xs}:
      Equal.cong(U32, Cd.Out, m => Cd.Out{m, Nat.max(1n+i, j), xs}, n, U32.add(0, n), Equal.sym(U32, U32.add(0, n), n, Gr.zero.l(n)))

# One instruction
# ---------------

def ins.of(p: Cd.Out, r: Cd.Out, +i: Cd.Instr) -> {Cd.Out.ins(J(p, r), i) == J(Cd.Out.ins(p, i), r) : Cd.Out}:
  match p r:
    case Cd.Out{+n, +a, +xs} Cd.Out{+m, +b, +ys}:
      Equal.cong(U32, Cd.Out, k => Cd.Out{k, Nat.max(a, b), Con{i, List.append(&2, Cd.Instr, xs, ys)}}, U32.inc(U32.add(n, m)), U32.add(U32.inc(n), m), inc.add(n, m))

def ins.law(+i: Cd.Instr, +r: Cd.Out, +c: Cut<r>) -> {Cd.Out.ins(L(r, c), i) == J(Cd.Out.ins(P(r, c), i), r) : Cd.Out}:
  %Equal.sym(Cd.Out, L(r, c), J(P(r, c), r), E(r, c)) : {Cd.Out.ins(_, i) == J(Cd.Out.ins(P(r, c), i), r) : Cd.Out}
  ins.of(P(r, c), r, i)

def ins(+i: Cd.Instr, +r: Cd.Out, +c: Cut<r>) -> Cut<r>:
  Cut{Cd.Out.ins(L(r, c), i), Cd.Out.ins(P(r, c), i), ins.law(i, r, c)}

def uses.of(p: Cd.Out, r: Cd.Out, +i: Nat) -> {Cd.Out.uses(J(p, r), i) == J(Cd.Out.uses(p, i), r) : Cd.Out}:
  match p r:
    case Cd.Out{+n, +a, +xs} Cd.Out{+m, +b, +ys}:
      Equal.cong(Nat, Cd.Out, k => Cd.Out{U32.add(n, m), k, List.append(&2, Cd.Instr, xs, ys)}, Nat.max(1n+i, Nat.max(a, b)), Nat.max(Nat.max(1n+i, a), b),
        Equal.sym(Nat, Nat.max(Nat.max(1n+i, a), b), Nat.max(1n+i, Nat.max(a, b)), Nk.max.assoc(1n+i, a, b)))

def uses.law(+i: Nat, +r: Cd.Out, +c: Cut<r>) -> {Cd.Out.uses(L(r, c), i) == J(Cd.Out.uses(P(r, c), i), r) : Cd.Out}:
  %Equal.sym(Cd.Out, L(r, c), J(P(r, c), r), E(r, c)) : {Cd.Out.uses(_, i) == J(Cd.Out.uses(P(r, c), i), r) : Cd.Out}
  uses.of(P(r, c), r, i)

def uses(+i: Nat, +r: Cd.Out, +c: Cut<r>) -> Cut<r>:
  Cut{Cd.Out.uses(L(r, c), i), Cd.Out.uses(P(r, c), i), uses.law(i, r, c)}

def give.law(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +c: Cut<r>) -> {Cd.Give(o, x, y, d, L(r, c)) == J(Cd.Give(o, x, y, d, P(r, c)), r) : Cd.Out}:
  E(r, uses(d, r, ins(Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}, r, c)))

def give(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +c: Cut<r>) -> Cut<r>:
  Cut{Cd.Give(o, x, y, d, L(r, c)), Cd.Give(o, x, y, d, P(r, c)), give.law(o, x, y, d, r, c)}

# Where to go
# -----------

# k is l, once r comes after it
type Mark<-r: Cd.Out> is Data:
  Mark{k: U32, l: U32, e: {k == U32.add(l, Cd.Out.count(r)) : U32}}

def KL(-r: Cd.Out, m: Mark<r>) -> U32:
  match m:
    case Mark{k, _, _}:
      k

def KP(-r: Cd.Out, m: Mark<r>) -> U32:
  match m:
    case Mark{_, l, _}:
      l

def KE(-r: Cd.Out, m: Mark<r>) -> {KL(r, m) == U32.add(KP(r, m), Cd.Out.count(r)) : U32}:
  match m:
    case Mark{_, _, e}:
      e

# where c begins
def here.law(+r: Cd.Out, +c: Cut<r>) -> {Cd.Out.count(L(r, c)) == U32.add(Cd.Out.count(P(r, c)), Cd.Out.count(r)) : U32}:
  %Equal.sym(Cd.Out, L(r, c), J(P(r, c), r), E(r, c)) : {Cd.Out.count(_) == U32.add(Cd.Out.count(P(r, c)), Cd.Out.count(r)) : U32}
  count.join(P(r, c), r)

def here(+r: Cd.Out, +c: Cut<r>) -> Mark<r>:
  Mark{Cd.Out.count(L(r, c)), Cd.Out.count(P(r, c)), here.law(r, c)}

def far.law(+r: Cd.Out, +m: Mark<r>, +c: Cut<r>) -> {Cd.Far(KL(r, m), L(r, c)) == Cd.Far(KP(r, m), P(r, c)) : Cd.Word32}:
  %Equal.sym(U32, Cd.Out.count(L(r, c)), U32.add(Cd.Out.count(P(r, c)), Cd.Out.count(r)), here.law(r, c)) :
    {Cd.Word32.k{U32.shln(U32.sub(U32.inc(_), KL(r, m)), 2n)} == Cd.Far(KP(r, m), P(r, c)) : Cd.Word32}
  %Equal.sym(U32, KL(r, m), U32.add(KP(r, m), Cd.Out.count(r)), KE(r, m)) :
    {Cd.Word32.k{U32.shln(U32.sub(U32.inc(U32.add(Cd.Out.count(P(r, c)), Cd.Out.count(r))), _), 2n)} == Cd.Far(KP(r, m), P(r, c)) : Cd.Word32}
  Equal.cong(U32, Cd.Word32, n => Cd.Word32.k{U32.shln(n, 2n)}, U32.sub(U32.inc(U32.add(Cd.Out.count(P(r, c)), Cd.Out.count(r))), U32.add(KP(r, m), Cd.Out.count(r))),
    U32.sub(U32.inc(Cd.Out.count(P(r, c))), KP(r, m)), far.add(Cd.Out.count(P(r, c)), KP(r, m), Cd.Out.count(r)))

def test.law(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +r: Cd.Out, +m: Mark<r>, +c: Cut<r>) -> {Cd.Test(o, x, y, KL(r, m), L(r, c)) == J(Cd.Test(o, x, y, KP(r, m), P(r, c)), r) : Cd.Out}:
  %Equal.sym(Cd.Word32, Cd.Far(KL(r, m), L(r, c)), Cd.Far(KP(r, m), P(r, c)), far.law(r, m, c)) :
    {Cd.Out.ins(L(r, c), Cd.Instr{o, x, y, 0, _}) == J(Cd.Test(o, x, y, KP(r, m), P(r, c)), r) : Cd.Out}
  ins.law(Cd.Instr{o, x, y, 0, Cd.Far(KP(r, m), P(r, c))}, r, c)

def test(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +r: Cd.Out, +m: Mark<r>, +c: Cut<r>) -> Cut<r>:
  Cut{Cd.Test(o, x, y, KL(r, m), L(r, c)), Cd.Test(o, x, y, KP(r, m), P(r, c)), test.law(o, x, y, r, m, c)}

def go.law(+r: Cd.Out, +m: Mark<r>, +c: Cut<r>) -> {Cd.Go(KL(r, m), L(r, c)) == J(Cd.Go(KP(r, m), P(r, c)), r) : Cd.Out}:
  test.law(Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, r, m, c)

def go(+r: Cd.Out, +m: Mark<r>, +c: Cut<r>) -> Cut<r>:
  Cut{Cd.Go(KL(r, m), L(r, c)), Cd.Go(KP(r, m), P(r, c)), go.law(r, m, c)}

def steps.law(ss: List<&2, Cd.Step>, +r: Cd.Out, +h: Mark<r>, +m: Mark<r>, +c: Cut<r>) -> {Cd.Steps.put(ss, KL(r, h), KL(r, m), L(r, c)) == J(Cd.Steps.put(ss, KP(r, h), KP(r, m), P(r, c)), r) : Cd.Out}:
  match ss:
    case Nil{}:
      E(r, c)
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      E(r, test(o, x, y, r, m, Cut{Cd.Steps.put(rest, KL(r, h), KL(r, m), L(r, c)), Cd.Steps.put(rest, KP(r, h), KP(r, m), P(r, c)), steps.law(rest, r, h, m, c)}))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      E(r, test(Ma.Op.no{o}, x, y, r, h, Cut{Cd.Steps.put(rest, KL(r, h), KL(r, m), L(r, c)), Cd.Steps.put(rest, KP(r, h), KP(r, m), P(r, c)), steps.law(rest, r, h, m, c)}))

def steps(+ss: List<&2, Cd.Step>, +r: Cd.Out, +h: Mark<r>, +m: Mark<r>, +c: Cut<r>) -> Cut<r>:
  Cut{Cd.Steps.put(ss, KL(r, h), KL(r, m), L(r, c)), Cd.Steps.put(ss, KP(r, h), KP(r, m), P(r, c)), steps.law(ss, r, h, m, c)}

# Expressions
# -----------

def pick.law(b: Bool, +r: Cd.Out, +c: Cut<r>, +d: Cut<r>) -> {Bool.pick(Cd.Out, b, L(r, c), L(r, d)) == J(Bool.pick(Cd.Out, b, P(r, c), P(r, d)), r) : Cd.Out}:
  match b:
    case True{}:
      E(r, c)
    case False{}:
      E(r, d)

def pick(+b: Bool, +r: Cd.Out, +c: Cut<r>, +d: Cut<r>) -> Cut<r>:
  Cut{Bool.pick(Cd.Out, b, L(r, c), L(r, d)), Bool.pick(Cd.Out, b, P(r, c), P(r, d)), pick.law(b, r, c, d)}

def calc.law(k: Cd.Calc, +d: Nat, +r: Cd.Out, +c: Cut<r>) -> {Cd.Calc.put(k, d, L(r, c)) == J(Cd.Calc.put(k, d, P(r, c)), r) : Cd.Out}:
  match k:
    case Cd.Calc{+o, +x, +y}:
      give.law(o, x, y, d, r, c)
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      E(r, give(o, x, y, d, r, give(p, Cd.Ref.local{d}, z, d, r, c)))

def calc(+k: Cd.Calc, +d: Nat, +r: Cd.Out, +c: Cut<r>) -> Cut<r>:
  Cut{Cd.Calc.put(k, d, L(r, c)), Cd.Calc.put(k, d, P(r, c)), calc.law(k, d, r, c)}

def load.law(+x: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out, +c: Cut<r>) -> {Cd.Load.put(x, i, d, L(r, c)) == J(Cd.Load.put(x, i, d, P(r, c)), r) : Cd.Out}:
  give.law(Ma.Op.load{}, x, Cd.Num(i), d, r, c)

def load(+x: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out, +c: Cut<r>) -> Cut<r>:
  Cut{Cd.Load.put(x, i, d, L(r, c)), Cd.Load.put(x, i, d, P(r, c)), load.law(x, i, d, r, c)}

def field.some(+s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out, +c: Cut<r>) ->
  {Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, L(r, c))), Cd.Calc.put(Cd.Special.field(s, i, x), d, Cd.Go(Cd.Out.count(L(r, c)), Cd.Load.put(x, i, d, L(r, c))))) ==
    J(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, P(r, c))), Cd.Calc.put(Cd.Special.field(s, i, x), d, Cd.Go(Cd.Out.count(P(r, c)), Cd.Load.put(x, i, d, P(r, c))))), r) : Cd.Out}:
  +cell = load(x, i, d, r, c)
  E(r, test(Ma.Op.kind{}, x, Cd.Packed(), r, here(r, cell), calc(Cd.Special.field(s, i, x), d, r, go(r, here(r, c), cell))))

def field.law(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out, +c: Cut<r>) -> {Cd.Field.put(s, i, x, d, L(r, c)) == J(Cd.Field.put(s, i, x, d, P(r, c)), r) : Cd.Out}:
  match s:
    case Nt.Special.none{}:
      load.law(x, i, d, r, c)
    case Nt.Special.zero{}:
      field.some(Nt.Special.zero{}, i, x, d, r, c)
    case Nt.Special.succ{}:
      field.some(Nt.Special.succ{}, i, x, d, r, c)
    case Nt.Special.wnil{}:
      field.some(Nt.Special.wnil{}, i, x, d, r, c)
    case Nt.Special.wcon{}:
      field.some(Nt.Special.wcon{}, i, x, d, r, c)
    case Nt.Special.u32{}:
      field.some(Nt.Special.u32{}, i, x, d, r, c)

def field(+s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out, +c: Cut<r>) -> Cut<r>:
  Cut{Cd.Field.put(s, i, x, d, L(r, c)), Cd.Field.put(s, i, x, d, P(r, c)), field.law(s, i, x, d, r, c)}

def exp.law(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +c: Cut<r>) -> {Cd.Exp.put(e, d, t, L(r, c)) == J(Cd.Exp.put(e, d, t, P(r, c)), r) : Cd.Out}:
  match e:
    case Nt.Exp.loc{+i}:
      give.law(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r, c)
    case Nt.Exp.imm{+w}:
      give.law(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r, c)
    case Nt.Exp.reg{+i}:
      give.law(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r, c)
    case Nt.Exp.load{+x, +i}:
      +l = load(Cd.Ref.local{t}, i, d, r, c)
      E(r, pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})), r, give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r, c),
        pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), r, load(Cd.Exp.ref(x, False{}, t), i, d, r, c), Cut{Cd.Exp.put(x, t, t, L(r, l)), Cd.Exp.put(x, t, t, P(r, l)), exp.law(x, t, t, r, l)})))
    case Nt.Exp.field{+k, +x, +i}:
      +o = field(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r, c)
      E(r, pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), r, o, Cut{Cd.Exp.put(x, t, t, L(r, o)), Cd.Exp.put(x, t, t, P(r, o)), exp.law(x, t, t, r, o)}))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r, c)
      +p = {pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), r, q, Cut{Cd.Exp.put(y, u, u, L(r, q)), Cd.Exp.put(y, u, u, P(r, q)), exp.law(y, u, u, r, q)}) : Cut<r>}
      E(r, pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), r, p, Cut{Cd.Exp.put(x, t, t, L(r, p)), Cd.Exp.put(x, t, t, P(r, p)), exp.law(x, t, t, r, p)}))
    case Nt.Exp.op{+o, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = calc(Cd.Op.calc(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r, c)
      +p = {pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), r, q, Cut{Cd.Exp.put(y, u, u, L(r, q)), Cd.Exp.put(y, u, u, P(r, q)), exp.law(y, u, u, r, q)}) : Cut<r>}
      E(r, pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), r, p, Cut{Cd.Exp.put(x, t, t, L(r, p)), Cd.Exp.put(x, t, t, P(r, p)), exp.law(x, t, t, r, p)}))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m = {Cut{Cd.Exp.put(b, d, t, L(r, c)), Cd.Exp.put(b, d, t, P(r, c)), exp.law(b, d, t, r, c)} : Cut<r>}
      +g = go(r, here(r, c), m)
      +h = {Cut{Cd.Exp.put(a, d, t, L(r, g)), Cd.Exp.put(a, d, t, P(r, g)), exp.law(a, d, t, r, g)} : Cut<r>}
      +q = steps(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), r, here(r, h), here(r, m), h)
      +p = {pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), r, q, Cut{Cd.Exp.put(y, u, u, L(r, q)), Cd.Exp.put(y, u, u, P(r, q)), exp.law(y, u, u, r, q)}) : Cut<r>}
      E(r, pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), r, p, Cut{Cd.Exp.put(x, t, t, L(r, p)), Cd.Exp.put(x, t, t, P(r, p)), exp.law(x, t, t, r, p)}))

def exp(+e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +c: Cut<r>) -> Cut<r>:
  Cut{Cd.Exp.put(e, d, t, L(r, c)), Cd.Exp.put(e, d, t, P(r, c)), exp.law(e, d, t, r, c)}

def need.law(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +c: Cut<r>) -> {Cd.Exp.need(e, ok, t, L(r, c)) == J(Cd.Exp.need(e, ok, t, P(r, c)), r) : Cd.Out}:
  E(r, pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), r, c, exp(e, t, t, r, c)))

def need(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +c: Cut<r>) -> Cut<r>:
  Cut{Cd.Exp.need(e, ok, t, L(r, c)), Cd.Exp.need(e, ok, t, P(r, c)), need.law(e, ok, t, r, c)}

# Words of calls
# --------------

def one(+o: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, +c: Cut<r>) -> Cut<r>:
  need(x, True{}, t, r, ins(Cd.Instr{o, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, r, c))

def two(+o: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, +c: Cut<r>) -> Cut<r>:
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  need(x, True{}, t, r, need(y, ok, u, r, ins(Cd.Instr{o, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), 0, Cd.Word32.k{U32.from_nat(i)}}, r, c)))

def jump.law(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +c: Cut<r>) -> {Cd.Jump.put(es, f, i, t, L(r, c)) == J(Cd.Jump.put(es, f, i, t, P(r, c)), r) : Cd.Out}:
  match es:
    case Nil{}:
      ins.law(Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, U32.from_nat(0n), f}, r, c)
    case Con{+x, Nil{}}:
      E(r, need(x, False{}, t, r, ins(Cd.Instr{Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, U32.from_nat(i), f}, r, c)))
    case Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, t)
      E(r, need(x, False{}, t, r, need(y, False{}, u, r, ins(Cd.Instr{Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), U32.from_nat(i), f}, r, c))))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      E(r, two(Ma.Op.arg_two{}, x, y, i, t, r, Cut{Cd.Jump.put(Con{z, rest}, f, 2n+i, t, L(r, c)), Cd.Jump.put(Con{z, rest}, f, 2n+i, t, P(r, c)), jump.law(Con{z, rest}, f, 2n+i, t, r, c)}))

def goto.law(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +c: Cut<r>) -> {Cd.Goto.put(es, g, n, i, t, L(r, c)) == J(Cd.Goto.put(es, g, n, i, t, P(r, c)), r) : Cd.Out}:
  match es:
    case Nil{}:
      E(r, need(g, False{}, t, r, ins(Cd.Instr{Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, U32.from_nat(0n), n}, r, c)))
    case Con{+y, Nil{}}:
      +u = Cd.Exp.next(g, False{}, t)
      E(r, need(g, False{}, t, r, need(y, False{}, u, r, ins(Cd.Instr{Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), U32.from_nat(i), n}, r, c))))
    case Con{+x, Con{+y, Nil{}}}:
      E(r, one(Ma.Op.arg{}, x, i, t, r, Cut{Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, L(r, c)), Cd.Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, P(r, c)), goto.law(Con{y, Nil{}}, g, n, 1n+i, t, r, c)}))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      E(r, two(Ma.Op.arg_two{}, x, y, i, t, r, Cut{Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, L(r, c)), Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, P(r, c)), goto.law(Con{z, rest}, g, n, 2n+i, t, r, c)}))

def call.law(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out, +c: Cut<r>) -> {Cd.Call.put(es, f, d, i, t, L(r, c)) == J(Cd.Call.put(es, f, d, i, t, P(r, c)), r) : Cd.Out}:
  match es:
    case Nil{}:
      uses.law(d, r, ins(Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, f, U32.from_nat(0n), Cd.Word32.k{U32.from_nat(d)}}, r, c))
    case Con{+x, Nil{}}:
      E(r, need(x, False{}, t, r, uses(d, r, ins(Cd.Instr{Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, U32.from_nat(i), Cd.Word32.k{U32.from_nat(d)}}, r, c))))
    case Con{+x, Con{+y, Nil{}}}:
      E(r, one(Ma.Op.call_arg{}, x, i, t, r, Cut{Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, L(r, c)), Cd.Call.put(Con{y, Nil{}}, f, d, 1n+i, t, P(r, c)), call.law(Con{y, Nil{}}, f, d, 1n+i, t, r, c)}))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      E(r, two(Ma.Op.call_arg_two{}, x, y, i, t, r, Cut{Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, L(r, c)), Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, P(r, c)), call.law(Con{z, rest}, f, d, 2n+i, t, r, c)}))

def call(+es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out, +c: Cut<r>) -> Cut<r>:
  Cut{Cd.Call.put(es, f, d, i, t, L(r, c)), Cd.Call.put(es, f, d, i, t, P(r, c)), call.law(es, f, d, i, t, r, c)}

# Cells
# -----

def needs.law(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out, +c: Cut<r>) -> {Cd.Exps.need(es, t, L(r, c)) == J(Cd.Exps.need(es, t, P(r, c)), r) : Cd.Out}:
  match es:
    case Nil{}:
      E(r, c)
    case Con{+e, +rest}:
      +u = Cd.Exp.next(e, False{}, t)
      need.law(e, False{}, t, r, Cut{Cd.Exps.need(rest, u, L(r, c)), Cd.Exps.need(rest, u, P(r, c)), needs.law(rest, u, r, c)})

def fields.law(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out, +c: Cut<r>) -> {Cd.Fields.put(es, i, t, L(r, c)) == J(Cd.Fields.put(es, i, t, P(r, c)), r) : Cd.Out}:
  match es:
    case Nil{}:
      E(r, c)
    case Con{+x, Nil{}}:
      ins.law(Cd.Instr{Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, r, c)
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      ins.law(Cd.Instr{Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), 0, Cd.Word32.k{U32.from_nat(i)}}, r,
        Cut{Cd.Fields.put(rest, 2n+i, v, L(r, c)), Cd.Fields.put(rest, 2n+i, v, P(r, c)), fields.law(rest, 2n+i, v, r, c)})

# the words of a cell in general, and those of one with two
def many.law(+es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out, +c: Cut<r>) ->
  {Cd.Exps.need(es, i, Cd.Fields.put(es, 0n, i, L(r, c))) == J(Cd.Exps.need(es, i, Cd.Fields.put(es, 0n, i, P(r, c))), r) : Cd.Out}:
  needs.law(es, i, r, Cut{Cd.Fields.put(es, 0n, i, L(r, c)), Cd.Fields.put(es, 0n, i, P(r, c)), fields.law(es, 0n, i, r, c)})

def cell.law(+t: Nt.Cell, es: List<&2, Nt.Exp>, +i: Nat, +r: Cd.Out, +c: Cut<r>) -> {Cd.Cell.fields(t, es, i, L(r, c)) == J(Cd.Cell.fields(t, es, i, P(r, c)), r) : Cd.Out}:
  match t es:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Con{+y, Nil{}}}:
      +u = Cd.Exp.next(x, False{}, i)
      E(r, need(x, False{}, i, r, need(y, True{}, u, r, ins(Cd.Instr{Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(1n)}}, r,
        ins(Cd.Instr{Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, i), 0, Cd.Word32.k{U32.from_nat(0n)}}, r, c)))))
    case Nt.Cell.pair{Bk.Quan.Q1{}} Con{+x, Con{+y, Nil{}}}:
      E(r, two(Ma.Op.cell_two{}, x, y, 0n, i, r, c))
    case Nt.Cell.pair{Bk.Quan.Q2{}} Con{+x, Con{+y, Nil{}}}:
      E(r, two(Ma.Op.cell_two{}, x, y, 0n, i, r, c))
    case Nt.Cell.ctor{_, _} Con{+x, Con{+y, Nil{}}}:
      E(r, two(Ma.Op.cell_two{}, x, y, 0n, i, r, c))
    case Nt.Cell.con{} Con{+x, Con{+y, Nil{}}}:
      E(r, two(Ma.Op.cell_two{}, x, y, 0n, i, r, c))
    case Nt.Cell.fun{} Con{+x, Con{+y, Nil{}}}:
      E(r, two(Ma.Op.cell_two{}, x, y, 0n, i, r, c))
    case Nt.Cell.exp{} Con{+x, Con{+y, Nil{}}}:
      E(r, two(Ma.Op.cell_two{}, x, y, 0n, i, r, c))
    case Nt.Cell.frame{} Con{+x, Con{+y, Nil{}}}:
      E(r, two(Ma.Op.cell_two{}, x, y, 0n, i, r, c))
    case _ Nil{}:
      many.law(Nil{}, i, r, c)
    case _ Con{+x, Nil{}}:
      many.law(Con{x, Nil{}}, i, r, c)
    case _ Con{+x, Con{+y, Con{+z, +rest}}}:
      many.law(Con{x, Con{y, Con{z, rest}}}, i, r, c)

def cell(+t: Nt.Cell, +es: List<&2, Nt.Exp>, +n: Nat, +r: Cd.Out, +c: Cut<r>) -> Cut<r>:
  +o = give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(t, False{}, True{})}, n, r, c)
  Cut{Cd.Cell.put(t, es, n, L(r, c)), Cd.Cell.put(t, es, n, P(r, c)), cell.law(t, es, n, r, o)}

# Pages
# -----

def reg(+i: U32, +x: Cd.Ref, +r: Cd.Out, +c: Cut<r>) -> Cut<r>:
  ins(Cd.Instr{Ma.Op.set{}, x, Cd.Ref.any{}, 0, Cd.Word32.k{i}}, r, c)

def grow(+b: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out, +c: Cut<r>) -> Cut<r>:
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Cd.Local(t)
  +no = give(Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, d, r, c)
  +yes = give(Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, d, r, reg(p, l, r, go(r, here(r, c), no)))
  +n = here(r, no)
  +ask = ins(Cd.Instr{Ma.Op.host{}, Cd.Const(b, 0), Cd.Ref.local{1n+t}, 0, Cd.Word32.k{Cd.Status.pages()}}, r,
    reg(q, Cd.Ref.reg{2}, r, test(Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, l, r, n, yes)))
  test(Ma.Op.lt{}, x, Cd.Const(65536, 0), r, n, give(Ma.Op.add{}, Cd.Ref.reg{p}, x, t, r, test(Ma.Op.lt{}, l, Cd.Const(65536, 0), r, n,
    test(Ma.Op.lt{}, Cd.Ref.reg{q}, l, r, here(r, yes), give(Ma.Op.sub{}, l, Cd.Ref.reg{q}, 1n+t, r, ask)))))

# Code
# ----

def code.law(c0: Nt.Ins, +n: Nat, +r: Cd.Out, +c: Cut<r>) -> {Cd.Ins.code(c0, n, L(r, c)) == J(Cd.Ins.code(c0, n, P(r, c)), r) : Cd.Out}:
  match c0:
    case Nt.Ins.let{+e, +d}:
      exp.law(e, n, n, r, {Cut{Cd.Ins.code(d, 1n+n, L(r, c)), Cd.Ins.code(d, 1n+n, P(r, c)), code.law(d, 1n+n, r, c)} : Cut<r>})
    case Nt.Ins.if{+o, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +m = {Cut{Cd.Ins.code(b, n, L(r, c)), Cd.Ins.code(b, n, P(r, c)), code.law(b, n, r, c)} : Cut<r>}
      +h = {Cut{Cd.Ins.code(a, n, L(r, m)), Cd.Ins.code(a, n, P(r, m)), code.law(a, n, r, m)} : Cut<r>}
      E(r, need(x, True{}, n, r, need(y, ok, u, r, steps(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), r, here(r, h), here(r, m), h))))
    case Nt.Ins.cell{+t, +es, +d}:
      E(r, cell(t, es, n, r, {Cut{Cd.Ins.code(d, 1n+n, L(r, c)), Cd.Ins.code(d, 1n+n, P(r, c)), code.law(d, 1n+n, r, c)} : Cut<r>}))
    case Nt.Ins.call{+u, +es, +d}:
      call.law(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{u}}, Cd.Word32.k{0}}, n, 0n, n, r, {Cut{Cd.Ins.code(d, 1n+n, L(r, c)), Cd.Ins.code(d, 1n+n, P(r, c)), code.law(d, 1n+n, r, c)} : Cut<r>})
    case Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      +u = Cd.Exp.next(x, True{}, n)
      +ok = Cd.Exp.ok2(x, True{}, n)
      +q = {Cut{Cd.Ins.code(d, 1n+n, L(r, c)), Cd.Ins.code(d, 1n+n, P(r, c)), code.law(d, 1n+n, r, c)} : Cut<r>}
      +m = call(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, r, test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), r, here(r, q),
        ins(Cd.Instr{Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(0n)}}, r, q)))
      +h = exp(a, n, n, r, go(r, here(r, q), m))
      E(r, need(x, True{}, n, r, need(y, ok, u, r, steps(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u)), r, here(r, h), here(r, m), h))))
    case Nt.Ins.store{+a, +i, +e, +d}:
      +u = Cd.Exp.next(a, False{}, n)
      E(r, need(a, False{}, n, r, need(e, True{}, u, r, ins(Cd.Instr{Ma.Op.store{}, Cd.Exp.ref(a, False{}, n), Cd.Exp.ref(e, True{}, u), 0, Cd.Word32.k{U32.from_nat(i)}}, r, {Cut{Cd.Ins.code(d, n, L(r, c)), Cd.Ins.code(d, n, P(r, c)), code.law(d, n, r, c)} : Cut<r>}))))
    case Nt.Ins.set{+i, +e, +d}:
      E(r, need(e, True{}, n, r, reg(U32.add(8, U32.from_nat(i)), Cd.Exp.ref(e, True{}, n), r, {Cut{Cd.Ins.code(d, n, L(r, c)), Cd.Ins.code(d, n, P(r, c)), code.law(d, n, r, c)} : Cut<r>})))
    case Nt.Ins.put{+a, +x, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      E(r, need(a, True{}, n, r, need(x, ok, u, r, give(Ma.Op.add{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(x, ok, u), n, r,
        need(e, True{}, 1n+n, r, ins(Cd.Instr{Ma.Op.put{}, Cd.Ref.local{n}, Cd.Exp.ref(e, True{}, 1n+n), 0, Cd.Word32.k{U32.from_nat(0n)}}, r, {Cut{Cd.Ins.code(d, n, L(r, c)), Cd.Ins.code(d, n, P(r, c)), code.law(d, n, r, c)} : Cut<r>}))))))
    case Nt.Ins.grow{+e, +d}:
      E(r, need(e, False{}, n, r, grow(1, Cd.Exp.ref(e, False{}, n), n, 1n+n, r, {Cut{Cd.Ins.code(d, 1n+n, L(r, c)), Cd.Ins.code(d, 1n+n, P(r, c)), code.law(d, 1n+n, r, c)} : Cut<r>})))
    case Nt.Ins.flat_get{+e, +d}:
      E(r, need(e, True{}, n, r, give(Ma.Op.flat_get{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, n, r, {Cut{Cd.Ins.code(d, 1n+n, L(r, c)), Cd.Ins.code(d, 1n+n, P(r, c)), code.law(d, 1n+n, r, c)} : Cut<r>})))
    case Nt.Ins.flat_set{+a, +e, +d}:
      +u = Cd.Exp.next(a, True{}, n)
      +ok = Cd.Exp.ok2(a, True{}, n)
      E(r, need(a, True{}, n, r, need(e, ok, u, r, ins(Cd.Instr{Ma.Op.flat_set{}, Cd.Exp.ref(a, True{}, n), Cd.Exp.ref(e, ok, u), 0, Cd.Word32.k{U32.from_nat(0n)}}, r, {Cut{Cd.Ins.code(d, n, L(r, c)), Cd.Ins.code(d, n, P(r, c)), code.law(d, n, r, c)} : Cut<r>}))))
    case Nt.Ins.flat_grow{+e, +d}:
      E(r, need(e, False{}, n, r, grow(2, Cd.Exp.ref(e, False{}, n), n, 1n+n, r, {Cut{Cd.Ins.code(d, 1n+n, L(r, c)), Cd.Ins.code(d, 1n+n, P(r, c)), code.law(d, 1n+n, r, c)} : Cut<r>})))
    case Nt.Ins.jump{+f, +es}:
      jump.law(es, Cd.Word32.fn{f}, 0n, n, r, c)
    case Nt.Ins.goto{+e, +es}:
      goto.law(es, e, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r, c)
    case Nt.Ins.ret{+e}:
      E(r, need(e, True{}, n, r, ins(Cd.Instr{Ma.Op.return{}, Cd.Exp.ref(e, True{}, n), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(0n)}}, r, c)))
    case Nt.Ins.trap{}:
      ins.law(Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, r, c)

# LAW: the code of c before a join is the code of c before its first part, joined to the other
def code.join(+c: Nt.Ins, +n: Nat, +p: Cd.Out, +r: Cd.Out) -> {Cd.Ins.code(c, n, J(p, r)) == J(Cd.Ins.code(c, n, p), r) : Cd.Out}:
  code.law(c, n, r, Cut{J(p, r), p, {==}})

# LAW: so the code of c can be made with nothing after it, and joined to r later
def code.apart(+c: Nt.Ins, +n: Nat, +r: Cd.Out) -> {Cd.Ins.code(c, n, r) == J(Cd.Ins.code(c, n, End()), r) : Cd.Out}:
  code.law(c, n, r, Cut{r, End(), Equal.sym(Cd.Out, J(End(), r), r, join.end(r))})

# LAW: and that of an expression
def exp.apart(+e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out) -> {Cd.Exp.put(e, d, t, r) == J(Cd.Exp.put(e, d, t, End()), r) : Cd.Out}:
  exp.law(e, d, t, r, Cut{r, End(), Equal.sym(Cd.Out, J(End(), r), r, join.end(r))})

# flat: the bound of the case of a constructor
# ============================================
#
# Select binds the word that Code.norm gives. The fields are loads from its cell; they are locals
# when the constructor can be a number.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/lin.bend as L
import ../../../Flat/impl.bend as Fa
import ../../../Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ./bytes_fits.bend as Fi
import ./bytes_step.bend as St
import ./bytes_flat.bend as Ft
import ./bytes_two.bend as Tw
import ../../../../Shared/proofs/split.bend as Sz
import ../../../../Shared/proofs/arith.bend as A
import ../../../Select/proofs/terms.bend as Te
import ../../../Flat/proofs/terms.bend as Te2
import ./terms.bend as Te3


def add.of2(z: Fi.Cls) -> Nat:
  Nat.add(60n, Nat.mul(9n, Fi.Cls.r(z)))

def Lt(a: Nat, b: Nat) -> Data:
  K.Yes(Nat.is_lt(a, b))

# The words of the fields
# -----------------------

# the words es0 after the words es, whose last one comes first
def Envs(es0: List<&2, Nt.Exp>, es: List<&2, Nt.Exp>) -> List<&2, Nt.Exp>:
  match es0:
    case Nil{}:
      es
    case Con{e, rest}:
      Envs(rest, Con{e, es})

def loads.with(r: Nat, +l: Nat, +i: Nat, +n: Nat, +es: List<&2, Nt.Exp>) -> {Sl.Env.with(Sl.Exp.loads(r, l, i), Sl.Env{n, es}) == Sl.Env{Nat.add(r, n), Envs(Sl.Exp.loads(r, l, i), es)} : Sl.Env}:
  match r:
    case 0n:
      {==}
    case 1n+(+q):
      +t1: Nt.Exp = Nt.Exp.load{Nt.Exp.loc{l}, i}
      %K.add.succ(q, n) : {Sl.Env.with(Sl.Exp.loads(q, l, 1n+i), Sl.Env{1n+n, Con{t1, es}}) == Sl.Env{_, Envs(Sl.Exp.loads(q, l, 1n+i), Con{t1, es})} : Sl.Env}
      loads.with(q, l, 1n+i, 1n+n, Con{t1, es})

def locs.with(r: Nat, +i: Nat, +n: Nat, +es: List<&2, Nt.Exp>) -> {Sl.Env.with(Sl.Exp.locs(r, i, Nil{}), Sl.Env{n, es}) == Sl.Env{Nat.add(r, n), Envs(Sl.Exp.locs(r, i, Nil{}), es)} : Sl.Env}:
  match r:
    case 0n:
      {==}
    case 1n+(+q):
      %K.add.succ(q, n) : {Sl.Env.with(Sl.Exp.locs(q, 1n+i, Nil{}), Sl.Env{1n+n, Con{Nt.Exp.loc{i}, es}}) == Sl.Env{_, Envs(Sl.Exp.locs(q, 1n+i, Nil{}), Con{Nt.Exp.loc{i}, es})} : Sl.Env}
      locs.with(q, 1n+i, 1n+n, Con{Nt.Exp.loc{i}, es})

# the words of the arm, and how many locals it has: the word itself is the local l
def Arm.words(f: Sl.Fields, r: Nat, +l: Nat) -> List<&2, Nt.Exp>:
  match f:
    case Sl.Fields.load{}:
      Sl.Exp.loads(r, l, 0n)
    case Sl.Fields.let{}:
      Sl.Exp.locs(r, 1n+l, Nil{})

def Arm.es(f: Sl.Fields, r: Nat, +l: Nat, es: List<&2, Nt.Exp>) -> List<&2, Nt.Exp>:
  Envs(Arm.words(f, r, l), Con{Nt.Exp.loc{l}, es})

def Arm.l(f: Sl.Fields, r: Nat, l: Nat) -> Nat:
  match f:
    case Sl.Fields.load{}:
      1n+l
    case Sl.Fields.let{}:
      Nat.add(r, 1n+l)

def Lets(f: Sl.Fields, n: Nat, r: Nat) -> Nat:
  match f:
    case Sl.Fields.load{}:
      0n
    case Sl.Fields.let{}:
      By.Lets.cost(n, r)

def lets.cost(s: Nt.Special, +n: Nat, +r: Nat) -> {By.Fields.cost(s, n, r) == Lets(Sl.Fields.of(s), n, r) : Nat}:
  match s:
    case Nt.Special.none{}:
      {==}
    case Nt.Special.zero{}:
      {==}
    case Nt.Special.succ{}:
      {==}
    case Nt.Special.wnil{}:
      {==}
    case Nt.Special.wcon{}:
      {==}
    case Nt.Special.u32{}:
      {==}

# Fields that are locals
# ----------------------

def fields.top(r: Nat, -j: List<&2, Word(8n)>, -x: Nt.Exp, -i: Nat, +c: Nt.Ins, +l: Nat) -> {Fi.Top(Sl.Ins.fields(r, j, x, i, c), l) == Fi.Top(c, Nat.add(r, l)) : Nat}:
  match r:
    case 0n:
      {==}
    case 1n+(+q):
      %K.add.succ(q, l) : {Fi.Top(Sl.Ins.fields(q, j, x, 1n+i, c), 1n+l) == Fi.Top(c, _) : Nat}
      fields.top(q, j, x, 1n+i, c, 1n+l)

# the room of the index i
def few.i(+q: Nat, +i: Nat, h: K.Yes(Nat.is_le(1n+Nat.add(q, i), 16n))) -> Lt(i, 16n):
  K.le.lt(i, 16n, L.le([q, i], [L.F{L.p.C(), L.C{16n}}], L.P{L.C{1n}, L.V{1n}}, L.C{16n}, (h, {==})))

def fields.within(r: Nat, +m: Nat, +e: Nat, +z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +j: List<&2, Word(8n)>, +x: Nt.Exp, +i: Nat, +c: Nt.Ins, +s: Nat, +b: Nat,
  h: Fi.Within(m, e, In.Z(Em.Ins.put(c, U32.from_nat(Nat.add(r, l)), Pi.Here(t, w, 0n))), z, Nat.add(r, l), t, w, s, b), +hx: En.Near(x, 1n+Fi.Cls.r(z), l, Fi.Cls.r(z)), +few: K.Yes(Nat.is_le(Nat.add(r, i), 16n)), +u: K.Yes.of6(r, l, e)) ->
  Fi.Within(m, e, In.Z(Em.Ins.put(Sl.Ins.fields(r, j, x, i, c), U32.from_nat(l), Pi.Here(t, w, 0n))), z, l, t, w, s, Nat.add(By.Lets.cost(r, Fi.Cls.r(z)), b)):
  match r:
    case 0n:
      h
    case 1n+(+q):
      +t3 = Pi.Here(t, w, 0n)
      +t1 = Em.Ins.put(Sl.Ins.fields(q, j, x, 1n+i, c), U32.from_nat(1n+l), t3)
      +y = In.Z(Em.Ins.put(Nt.Ins.let{Nt.Exp.field{j, x, i}, Sl.Ins.fields(q, j, x, 1n+i, c)}, U32.from_nat(l), t3))
      +a = In.Z(t1)
      +v = By.Lets.cost(q, Fi.Cls.r(z))
      +o = K.le.trans(1n+l, 1n+Nat.add(q, l), e, L.le([q, l], Nil{}, L.P{L.C{1n}, L.V{1n}}, L.p.C(), {==}), u)
      +t4 = K.trans.succ(l, e, o)
      Fi.within.up(m, e, y, z, l, t, w, s, Nat.add(Nat.add(49n, Nat.mul(6n, Fi.Cls.r(z))), Nat.add(v, b)), Nat.add(Nat.add(Nat.add(49n, Nat.mul(6n, Fi.Cls.r(z))), v), b),
        Fi.within.next(0n, m, z, l, 1n+l, e, t, w, y, a, s, Nat.add(49n, Nat.mul(6n, Fi.Cls.r(z))), Nat.add(v, b),
          fields.within(q, m, e, z, 1n+l, t, w, j, x, 1n+i, c, s, b,
            (%Equal.sym(Nat, Nat.add(q, 1n+l), 1n+Nat.add(q, l), K.add.succ(q, l)) : Fi.Within(m, e, In.Z(Em.Ins.put(c, U32.from_nat(_), t3)), z, _, t, w, s, b); h
              : Fi.Within(m, e, In.Z(Em.Ins.put(c, U32.from_nat(Nat.add(q, 1n+l)), t3)), z, Nat.add(q, 1n+l), t, w, s, b)),
            En.near.up(x, 1n+Fi.Cls.r(z), l, 1n+l, Fi.Cls.r(z), K.le.succ(l, l, K.le.refl(l)), hx),
            (%Equal.sym(Nat, Nat.add(q, 1n+i), 1n+Nat.add(q, i), K.add.succ(q, i)) : K.Yes(Nat.is_le(_, 16n)); few : K.Yes(Nat.is_le(Nat.add(q, 1n+i), 16n))),
            (%Equal.sym(Nat, Nat.add(q, 1n+l), 1n+Nat.add(q, l), K.add.succ(q, l)) : K.Yes(Nat.is_le(_, e)); u : K.Yes(Nat.is_le(Nat.add(q, 1n+l), e)))),
          L.le([l], Nil{}, L.P{L.C{0n}, L.M{32n, L.V{0n}}}, L.m.P(), {==}),
          Fi.imp.i(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(y, Fi.Gain(z, l, e)), Nat.add(Nat.add(49n, Nat.mul(6n, Fi.Cls.r(z))), Nat.add(a, Fi.Gain(z, 1n+l, e)))), +g =>
            (+t2 = Fi.ctx(z, False{}, l, e, t, w, 0n, g, t4, ({==}, K.le.of_zero(Nat.mul(24n, l)))); L.le([y, a, Fi.Gain(z, l, e), Fi.Gain(z, 1n+l, e), In.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z)], [L.F{L.V{0n}, L.P{L.P{L.C{1n}, L.V{5n}}, L.P{L.P{L.C{47n}, L.M{4n, L.V{5n}}}, L.P{L.C{1n}, L.P{L.V{4n}, L.V{1n}}}}}}, L.f.P4()], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.C{49n}, L.M{6n, L.V{5n}}}, L.P{L.V{1n}, L.V{3n}}}, (In.node([Pi.Pc.exp{x, 3n}, Pi.Pc.code{Em.Field.put(Nt.Special.of(j), i, t, Em.Put.set(U32.from_nat(l), t1)), 4n}], Fi.Cls.r(z), Fi.Cls.o(z), False{}, t, w, 0n, [(1n+Fi.Cls.r(z)), Nat.add(Nat.add(47n, Nat.mul(4n, Fi.Cls.r(z))), 1n+Nat.add(In.Dx(l), In.Z(t1)))], t2, L.P{L.V{3n}, L.V{4n}}, (En.real(x, 1n+Fi.Cls.r(z), l, z, e, t, w, g, t4, hx), In.field(Nt.Special.of(j), i, Fi.Cls.r(z), Fi.Cls.o(z), False{}, l, t, w, 0n, Em.Put.set(U32.from_nat(l), t1), t2, few.i(q, i, few))), {==}), (Fi.pay(z, l, e, t, w, g, t4), {==})))))),
        L.le([Fi.Cls.r(z), v, b], Nil{}, L.P{L.P{L.C{49n}, L.M{6n, L.V{0n}}}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.P{L.C{49n}, L.M{6n, L.V{0n}}}, L.V{1n}}, L.V{2n}}, {==}))

# Arrays
# ------

def Tree.fields(t: Sl.Tree, f: Sl.Fields) -> Sl.Fields:
  match t:
    case Sl.Tree.none{}:
      f
    case _:
      Sl.Fields.let{}

# the fields of j, with r of them: those of an array are locals
def Arm.f(+j: List<&2, Word(8n)>, r: Nat) -> Sl.Fields:
  Tree.fields(Sl.Tree.of(j, r), Te.of.of(j))

# what these fields cost, and what the test of an array costs more
def Arm.cost(t: Sl.Tree, f: Sl.Fields, n: Nat, +r: Nat) -> Nat:
  match t:
    case Sl.Tree.none{}:
      Lets(f, n, r)
    case _:
      Nat.add(120n, Nat.mul(18n, r))

def Seen(t: Sl.Tree, +r: Nat) -> Nat:
  match t:
    case Sl.Tree.none{}:
      0n
    case _:
      Nat.add(100n, Nat.mul(3n, r))

def add.Seen(+z: Fi.Cls, na: Nat, tr: Sl.Tree) -> Nat:
  Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Seen(tr, Fi.Cls.r(z))))


def seen.tree(+i: Nat, +r: Nat, h: K.Yes(Nat.is_le(1n+i, 1n+r))) -> K.Yes(Nat.is_le(100n+Nat.mul(3n, i), Nat.add(Nat.add(100n, Nat.mul(3n, r)), 1n+r))):
  L.le([i, r], [L.W{3n, L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}}], L.P{L.C{100n}, L.M{3n, L.V{0n}}}, L.P{L.P{L.C{100n}, L.M{3n, L.V{1n}}}, L.P{L.C{1n}, L.V{1n}}}, (h, {==}))

def seen.cheap(t: Sl.Tree, +l: Nat, +r: Nat, h: Pi.Cheap(Nt.Exp.loc{l}, 1n+r)) -> Pi.Cheap(Sl.Exp.seen(t, Nt.Exp.loc{l}), Nat.add(Seen(t, r), 1n+r)):
  match t:
    case Sl.Tree.none{}:
      h
    case Sl.Tree.leaf{}:
      ({==}, seen.tree(Pi.Idx(l), r, h))
    case Sl.Tree.node{}:
      ({==}, seen.tree(Pi.Idx(l), r, h))

# an array has the number of fields of its constructor
def Tree.ok(t: Sl.Tree, r: Nat) -> Data:
  match t:
    case Sl.Tree.none{}:
      Unit
    case Sl.Tree.leaf{}:
      {r == 1n : Nat}
    case Sl.Tree.node{}:
      {r == 2n : Nat}

def tree.ok(+j: List<&2, Word(8n)>, r: Nat) -> Tree.ok(Sl.Tree.of(j, r), r):
  match r:
    case 0n:
      Unit{}
    case 1n:
      Sz.bool(Te.same.leaf(j), b => Tree.ok(Sl.Tree.if(b, Sl.Tree.leaf{}), 1n), {==}, Unit{})
    case 2n:
      Sz.bool(Te.same.node(j), b2 => Tree.ok(Sl.Tree.if(b2, Sl.Tree.node{}), 2n), {==}, Unit{})
    case 3n+_:
      Unit{}

# the first half of the array j when first, else its second one, in the next local
def half.gen(first: Bool, g: Sl.Gen, +z: Fi.Cls, +j: Nat, +l: Nat, +t: U32, +w: Pi.Reg, +s: Nat, +b: Nat, +u: K.Yes(Nat.is_le(j, l)), h: Fi.Gen.fits(g, z, 1n+l, t, w, 0n, s, b)) ->
  Fi.Gen.fits(Sl.Gen.with(g, 0n, c => Nt.Ins.let{Sl.Exp.half(j, first), c}), z, l, t, w, 0n, s, Nat.add(add.of2(z), b)):
  match first g:
    case True{} Sl.Gen{+c, +m}:
      +t4: Pi.Pc = Pi.Pc.op{Em.Opcode.shr{}}
      +t3 = Pi.put.Here(c, l, t, w)
      +e = Fi.Top(c, 1n+l)
      +y = In.Z(Em.Ins.put(Nt.Ins.let{Sl.Exp.half(j, first), c}, U32.from_nat(l), Pi.Here(t, w, 0n)))
      +a = In.Z(t3)
      +o = {Fi.top.ge(c, 1n+l) : {Nat.is_le(1n+l, e) == first : Bool}}
      +v = {K.trans.succ(l, e, o) : {Nat.is_le(l, e) == first : Bool}}
      Fi.within.next(0n, m, z, l, 1n+l, e, t, w, y, a, s, add.of2(z), b, h, L.le([l], Nil{}, L.P{L.C{0n}, L.M{32n, L.V{0n}}}, L.m.P(), {==}),
        Fi.imp.i(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(y, Fi.Gain(z, l, e)), Nat.add(add.of2(z), Nat.add(a, Fi.Gain(z, 1n+l, e)))), +g =>
          (+t2 = Fi.ctx(z, False{}, l, e, t, w, 0n, g, v, ({==}, K.le.of_zero(Nat.mul(24n, l)))); (+t1 = Fi.dx.le(z, j, e, t, w, g, K.le.trans(j, l, e, u, v)); L.le([y, a, Fi.Gain(z, l, e), Fi.Gain(z, 1n+l, e), In.Dx(l), Fi.Cls.r(z)], [L.F{L.V{0n}, L.P{L.P{L.C{60n}, L.M{8n, L.V{5n}}}, L.P{L.V{4n}, L.V{1n}}}}, L.f.P4()], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.C{60n}, L.M{9n, L.V{5n}}}, L.P{L.V{1n}, L.V{3n}}}, ((+ht = In.tmp(Fi.Cls.r(z), Fi.Cls.o(z), False{}, t, w, 0n, t2); In.node([Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.i64{0, 63}, t4, Pi.Pc.i64{0, 1}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.tee{t}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, t4, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, t4, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, t4, Pi.Pc.i64{0, 1}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.op{Em.Opcode.and{}}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.i64{0, 38}, Pi.Pc.op{Em.Opcode.shl{}}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.mask{Em.Mask.no_u{}}, Pi.Pc.op{Em.Opcode.and{}}], [Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(0n), 1n}]}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{t3, 5n}], Fi.Cls.r(z), Fi.Cls.o(z), False{}, t, w, 0n, [0n, In.Dx(l), In.Z(t3)], t2, L.P{L.P{L.C{60n}, L.M{8n, L.V{1n}}}, L.P{L.V{4n}, L.V{5n}}}, (t1, ((t1, (ht, (ht, (ht, (ht, Unit{}))))), ((t1, ({==}, Unit{})), ({==}, K.le.refl(In.Z(t3)))))), {==})), (Fi.pay(z, l, e, t, w, g, v), {==})))))))
    case False{} Sl.Gen{+c, +m}:
      +t7: Pi.Pc = Pi.Pc.op{Em.Opcode.shr{}}
      +t6 = Pi.put.Here(c, l, t, w)
      +e = Fi.Top(c, 1n+l)
      +y = In.Z(Em.Ins.put(Nt.Ins.let{Sl.Exp.half(j, first), c}, U32.from_nat(l), Pi.Here(t, w, 0n)))
      +a = In.Z(t6)
      +o = {Fi.top.ge(c, 1n+l) : K.Yes(Nat.is_le(1n+l, e))}
      +v = {K.trans.succ(l, e, o) : K.Yes(Nat.is_le(l, e))}
      Fi.within.next(0n, m, z, l, 1n+l, e, t, w, y, a, s, add.of2(z), b, h, L.le([l], Nil{}, L.P{L.C{0n}, L.M{32n, L.V{0n}}}, L.m.P(), {==}),
        Fi.imp.i(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(y, Fi.Gain(z, l, e)), Nat.add(add.of2(z), Nat.add(a, Fi.Gain(z, 1n+l, e)))), +g =>
          (+t5 = Fi.dx.le(z, j, e, t, w, g, K.le.trans(j, l, e, u, v)); L.le([y, a, Fi.Gain(z, l, e), Fi.Gain(z, 1n+l, e), In.Dx(l), Fi.Cls.r(z)], [L.F{L.V{0n}, L.P{L.P{L.C{60n}, L.M{8n, L.V{5n}}}, L.P{L.V{4n}, L.V{1n}}}}, L.f.P4()], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.C{60n}, L.M{9n, L.V{5n}}}, L.P{L.V{1n}, L.V{3n}}}, ((+ht = In.tmp(Fi.Cls.r(z), Fi.Cls.o(z), first, t, w, 0n, Fi.ctx(z, first, l, e, t, w, 0n, g, v, ({==}, K.le.of_zero(Nat.mul(24n, l))))); In.node([Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.i64{0, 63}, t7, Pi.Pc.i64{0, 1}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.if{[Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.tee{t}, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, t7, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, t7, Pi.Pc.get{t}, Pi.Pc.i64{0, 39}, t7, Pi.Pc.i64{0, 1}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.op{Em.Opcode.and{}}, Pi.Pc.op{Em.Opcode.sub{}}, Pi.Pc.i64{0, 38}, Pi.Pc.op{Em.Opcode.shl{}}, Pi.Pc.op{Em.Opcode.add{}}, Pi.Pc.mask{Em.Mask.no_u{}}, Pi.Pc.op{Em.Opcode.and{}}], [Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(1n), 1n}]}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{t6, 5n}], Fi.Cls.r(z), Fi.Cls.o(z), first, t, w, 0n, [0n, In.Dx(l), In.Z(t6)], Fi.ctx(z, first, l, e, t, w, 0n, g, v, ({==}, K.le.of_zero(Nat.mul(24n, l)))), L.P{L.P{L.C{60n}, L.M{8n, L.V{1n}}}, L.P{L.V{4n}, L.V{5n}}}, (t5, ((t5, (ht, (ht, (ht, (ht, Unit{}))))), ((t5, ({==}, Unit{})), ({==}, K.le.refl(In.Z(t6)))))), {==})), (Fi.pay(z, l, e, t, w, g, v), {==}))))))

def leaf.gen(g: Sl.Gen, +z: Fi.Cls, +j: Nat, +l: Nat, +t: U32, +w: Pi.Reg, +s: Nat, +b: Nat, +u: K.Yes(Nat.is_le(j, l)), h: Fi.Gen.fits(g, z, 1n+l, t, w, 0n, s, b)) ->
  Fi.Gen.fits(Sl.Gen.with(g, Sl.Row.most(), c => Te.fix.ptr(j, c)), z, l, t, w, 0n, s, Nat.add(add.of2(z), b)):
  match g:
    case Sl.Gen{+c, +m}:
      +e = Fi.Top(c, 1n+l)
      +y = In.Z(Em.Ins.put(Te.fix.ptr(j, c), U32.from_nat(l), Pi.Here(t, w, 0n)))
      +a = In.Z(Pi.put.Here(c, l, t, w))
      +o = {Fi.top.ge(c, 1n+l) : K.Yes(Nat.is_le(1n+l, e))}
      +v = {K.trans.succ(l, e, o) : K.Yes(Nat.is_le(l, e))}
      Fi.within.next(8n, m, z, l, 1n+l, e, t, w, y, a, s, add.of2(z), b, h, L.le([l], Nil{}, L.P{L.C{8n}, L.M{32n, L.V{0n}}}, L.m.P(), {==}),
        Fi.imp.i(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(y, Fi.Gain(z, l, e)), Nat.add(add.of2(z), Nat.add(a, Fi.Gain(z, 1n+l, e)))), +g =>
          (+t2 = Fi.ctx(z, False{}, l, e, t, w, 0n, g, v, ({==}, K.le.of_zero(Nat.mul(24n, l)))); (+t1 = Fi.dx.le(z, j, e, t, w, g, K.le.trans(j, l, e, u, v)); L.le([y, a, Fi.Gain(z, l, e), Fi.Gain(z, 1n+l, e), In.Dx(l), Fi.Cls.r(z), Fi.Late.o(z)], [L.F{L.V{0n}, L.P{L.P{L.C{60n}, L.M{8n, L.V{5n}}}, L.P{L.V{6n}, L.P{L.V{4n}, L.V{1n}}}}}, L.f.P4(), L.F{L.V{6n}, L.C{0n}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.C{60n}, L.M{9n, L.V{5n}}}, L.P{L.V{1n}, L.V{3n}}}, ((+ht = In.tmp(Fi.Cls.r(z), Fi.Cls.o(z), False{}, t, w, 0n, t2); In.node([Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.i64{0, 37}, Pi.Pc.op{Em.Opcode.shr{}}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.i32{1}, Pi.Pc.op{Em.Opcode.and32{}}, Pi.Pc.if{[Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.op{Em.Opcode.wrap{}}, Pi.Pc.load{Em.Eight(0n), 1n}, Pi.Pc.fill{}], [Pi.Pc.save{}, Pi.Pc.get{U32.from_nat(j)}, Pi.Pc.call{U32.from_nat(Sl.Rt.leaf())}, Pi.Pc.back{}, Pi.Pc.tee{t}, Pi.Pc.mask{Em.Mask.none{}}, Pi.Pc.op{Em.Opcode.eq{}}, Pi.Pc.when{[Pi.Pc.i64{0, 2}, Pi.Pc.op{Em.Opcode.return{}}]}, Pi.Pc.get{t}]}, Pi.Pc.bind{l, 4n}, Pi.Pc.code{Em.Ins.put(c, U32.from_nat(1n+l), Em.At.whole(Pi.Here(t, w, 0n))), 5n}], Fi.Cls.r(z), Fi.Cls.o(z), False{}, t, w, 0n, [0n, In.Dx(l), In.Z(Pi.put.Here(c, l, t, w))], t2, L.P{L.P{L.C{60n}, L.M{8n, L.V{1n}}}, L.P{L.V{0n}, L.P{L.V{4n}, L.V{5n}}}}, (t1, ((t1, ({==}, Unit{})), ((t1, (ht, (Unit{}, (ht, Unit{})))), ({==}, In.whole(c, U32.from_nat(1n+l), t, w, 0n))))), {==})), (Fi.pay(z, l, e, t, w, g, v), ({==}, {==}))))))))

def halves.gen(g: Sl.Gen, +z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +s: Nat, +b: Nat, h: Fi.Gen.fits(g, z, 3n+l, t, w, 0n, s, b)) ->
  Fi.Gen.fits(Sl.Gen.with(g, 0n, c => Te.let.half(l, c)), z, 1n+l, t, w, 0n, s, Nat.add(Nat.add(120n, Nat.mul(18n, Fi.Cls.r(z))), b)):
  match g:
    case Sl.Gen{+c, +m}:
      +d = {Nt.Ins.let{Sl.Exp.half(l, False{}), c} : Nt.Ins}
      Fi.gen.up(Sl.Gen{Nt.Ins.let{Sl.Exp.half(l, True{}), d}, m}, z, 1n+l, t, w, 0n, s, Nat.add(add.of2(z), Nat.add(add.of2(z), b)), Nat.add(Nat.add(120n, Nat.mul(18n, Fi.Cls.r(z))), b),
        half.gen(True{}, Sl.Gen{d, m}, z, l, 1n+l, t, w, s, Nat.add(add.of2(z), b), K.le.succ(l, l, K.le.refl(l)),
          half.gen(False{}, g, z, l, 2n+l, t, w, s, b, K.succ.succ(l), h)),
        L.le([Fi.Cls.r(z), b], Nil{}, L.P{L.P{L.C{60n}, L.M{9n, L.V{0n}}}, L.P{L.P{L.C{60n}, L.M{9n, L.V{0n}}}, L.V{1n}}}, L.P{L.P{L.C{120n}, L.M{18n, L.V{0n}}}, L.V{1n}}, {==}))

# The case
# --------

# gh: the arm with its fields, gm: the other way; only: this one is stuck
def case.gen(gh: Sl.Gen, gm: Sl.Gen, only: Bool, +tr: Sl.Tree, +z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +j: List<&2, Word(8n)>, +r: Nat, +a: Nt.Exp, +na: Nat, +s1: Nat, +s2: Nat, +b1: Nat, +b2: Nat, +few: Lt(r, 16n), +ha: En.Near(a, na, l, Fi.Cls.r(z)),
  h1: Fi.Gen.fits(gh, z, 1n+l, t, w, 0n, s1, b1), h2: Fi.Gen.fits(gm, z, 1n+l, t, w, 0n, s2, Nat.add(b2, s1))) ->
  Fi.Gen.fits(Sl.Gen.with(Sl.Gen.or3(gh, Sl.Gen{Sl.Ins.stuck(), 0n}, gm, ch => co => cm => Sl.Arm.ins(only, j, r, Te3.seen.loc(tr, l), ch, co, cm)), 24n, d => Sl.Ins.norm(a, d)), z, l, t, w, 0n, s2, Nat.add(add.Seen(z, na, tr), Nat.add(b1, b2))):
  match gh gm only:
    case Sl.Gen{+ch, +m1} Sl.Gen{+cm, +m2} True{}:
      +t6 = L.le([l], Nil{}, L.P{L.C{24n}, L.M{32n, L.V{0n}}}, L.m.P(), {==})
      +t4 = Pi.put.Here(cm, l, t, w)
      +t3 = Pi.put.Here(ch, l, t, w)
      +t1: Nt.Ins = Nt.Ins.if{Nt.Test.exact{j, r}, Te3.seen.loc(tr, l), Sl.Exp.any(), ch, cm}
      +t2 = Em.Ins.put(Sl.Ins.norm(a, t1), U32.from_nat(l), Pi.Here(t, w, 0n))
      +e1 = Fi.Top(ch, 1n+l)
      +e2 = Fi.Top(cm, 1n+l)
      +e = Nat.max(e2, e1)
      +u = K.le.trans(1n+l, e2, e, Fi.top.ge(cm, 1n+l), A.max.l(e2, e1))
      +t7 = K.trans.succ(l, e, u)
      %Equal.sym(Nat, Fi.Top(Sl.Ins.norm(a, t1), l), e, (%Fi.top.if(Nt.Test.exact{j, r}, Te3.seen.loc(tr, l), Sl.Exp.any(), ch, cm, 1n+l) : {Fi.Top(Sl.Ins.norm(a, t1), l) == _ : Nat}; {==})) : Fi.Within(24n+Nat.max(m1, m2), _, In.Z(t2), z, l, t, w, s2, Nat.add(add.Seen(z, na, tr), Nat.add(b1, b2)))
      Tw.within.two(24n, m1, m2, z, l, 1n+l, 1n+l, e, e1, e2, t, w, In.Z(t2), In.Z(t3), In.Z(t4), s1, s2, add.Seen(z, na, tr), b1, b2, h1, h2, A.max.r(e2, e1), A.max.l(e2, e1), t6, t6,
        Fi.imp.i(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(In.Z(t2), Fi.Gain(z, l, e)), Nat.add(add.Seen(z, na, tr), Nat.add(Nat.add(In.Z(t3), Fi.Gain(z, 1n+l, e1)), Nat.add(In.Z(t4), Fi.Gain(z, 1n+l, e2))))), +g =>
          (+t5 = Fi.ctx(z, False{}, 1n+l, e, t, w, 0n, g, u, ({==}, K.of_zero.of2(l))); L.le([In.Z(t2), In.Z(Em.Ins.put(t1, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), In.Z(t3), In.Z(t4), Fi.Gain(z, l, e), Fi.Gain(z, 1n+l, e), Fi.Gain(z, 1n+l, e1), Fi.Gain(z, 1n+l, e2), In.Dx(l), Fi.Cls.r(z), na, Fi.Late.o(z), Seen(tr, Fi.Cls.r(z))], [L.F{L.V{0n}, L.P{L.P{L.C{30n}, L.M{3n, L.V{9n}}}, L.P{L.V{11n}, L.P{L.M{3n, L.V{10n}}, L.P{L.V{8n}, L.V{1n}}}}}}, L.F{L.V{11n}, L.C{0n}}, L.F{L.P{L.P{L.C{1n}, L.V{8n}}, L.V{4n}}, L.P{L.P{L.C{1n}, L.V{9n}}, L.V{5n}}}, L.F{L.V{5n}, L.P{L.V{7n}, L.V{6n}}}, L.F{L.V{1n}, L.P{L.P{L.V{12n}, L.P{L.C{1n}, L.V{9n}}}, L.P{L.P{L.C{61n}, L.M{4n, L.V{9n}}}, L.P{L.C{2n}, L.P{L.V{2n}, L.P{L.C{1n}, L.P{L.V{3n}, L.C{1n}}}}}}}}], L.P{L.V{0n}, L.V{4n}}, L.P{L.P{L.P{L.P{L.C{96n}, L.M{10n, L.V{9n}}}, L.M{3n, L.V{10n}}}, L.M{2n, L.V{12n}}}, L.P{L.P{L.V{2n}, L.V{6n}}, L.P{L.V{3n}, L.V{7n}}}}, (In.ctor.of(Fi.Cls.r(z), Fi.Cls.o(z), l, t, w, a, t1, na, Fi.ctx(z, False{}, l, e, t, w, 0n, g, t7, ({==}, K.le.of_zero(Nat.mul(24n, l)))), En.real(a, na, l, z, e, t, w, g, t7, ha)), ({==}, (Fi.pay(z, l, e, t, w, g, t7), (Fi.gain.split(z, 1n+l, e2, e1), (In.node([Pi.Pc.exp{Te3.seen.loc(tr, l), 3n}, Pi.Pc.code{Em.Is.exact(Nt.Special.of(j), j, r, t, [Em.Instr.if{t3, t4}]), 4n}], Fi.Cls.r(z), Fi.Cls.o(z), False{}, t, w, 0n, [Nat.add(Seen(tr, Fi.Cls.r(z)), 1n+Fi.Cls.r(z)), Nat.add(Nat.add(61n, Nat.mul(4n, Fi.Cls.r(z))), 2n+Nat.add(In.Z(t3), 1n+Nat.add(In.Z(t4), 1n)))], t5, L.P{L.V{3n}, L.V{4n}}, (seen.cheap(tr, l, Fi.Cls.r(z), St.loc.cheap(z, l, e, t, w, g, t7)), In.is.exact(Nt.Special.of(j), Fi.Cls.r(z), Fi.Cls.o(z), False{}, 1n+l, t, w, 0n, j, r, [Em.Instr.if{t3, t4}], t5, few)), {==}), {==})))))))))
    case Sl.Gen{+ch, +m1} Sl.Gen{+cm, +m2} False{}:
      +t21 = Nt.Special.of(j)
      +t20 = Pi.Here(t, w, 0n)
      +t19 = Te3.seen.loc(tr, l)
      +t17 = K.of_zero.of2(l)
      +t15 = L.le([l], Nil{}, L.P{L.C{24n}, L.M{32n, L.V{0n}}}, L.m.P(), {==})
      +t13 = Pi.put.Here(cm, l, t, w)
      +t12 = Pi.put.Here(ch, l, t, w)
      +t11 = {Nt.Ins.if{Nt.Test.ctor{j}, Te3.seen.loc(tr, l), Sl.Exp.any(), Te3.if.count(j, r, tr, l, ch), cm} : Nt.Ins}
      +t18 = Sl.Ins.norm(a, t11)
      +t10 = Em.Ins.put(Sl.Ins.stuck(), U32.from_nat(1n+l), t20)
      +t9 = Em.Ins.put(Te3.if.count(j, r, tr, l, ch), U32.from_nat(1n+l), t20)
      +t8 = Em.Ins.put(t18, U32.from_nat(l), t20)
      +e1 = Fi.Top(ch, 1n+l)
      +e2 = Fi.Top(cm, 1n+l)
      +e = Nat.max(e2, e1)
      +u = K.le.trans(1n+l, e2, e, Fi.top.ge(cm, 1n+l), A.max.l(e2, e1))
      +t16 = K.trans.succ(l, e, u)
      %Equal.sym(Nat, Fi.Top(t18, l), e, (%Fi.top.first(Nt.Test.count{j, r}, t19, Sl.Exp.any(), ch, 1n+l) : {Fi.Top(t18, l) == Nat.max(e2, _) : Nat}; %Fi.top.if(Nt.Test.ctor{j}, t19, Sl.Exp.any(), Te3.if.count(j, r, tr, l, ch), cm, 1n+l) : {Fi.Top(t18, l) == _ : Nat}; {==})) : Fi.Within(24n+Nat.max(m1, m2), _, In.Z(t8), z, l, t, w, s2, Nat.add(add.Seen(z, na, tr), Nat.add(b1, b2)))
      Tw.within.two(24n, m1, m2, z, l, 1n+l, 1n+l, e, e1, e2, t, w, In.Z(t8), In.Z(t12), In.Z(t13), s1, s2, add.Seen(z, na, tr), b1, b2, h1, h2, A.max.r(e2, e1), A.max.l(e2, e1), t15, t15,
        Fi.imp.i(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(In.Z(t8), Fi.Gain(z, l, e)), Nat.add(add.Seen(z, na, tr), Nat.add(Nat.add(In.Z(t12), Fi.Gain(z, 1n+l, e1)), Nat.add(In.Z(t13), Fi.Gain(z, 1n+l, e2))))), +g =>
          (+t14 = seen.cheap(tr, l, Fi.Cls.r(z), St.loc.cheap(z, l, e, t, w, g, t16)); L.le([In.Z(t8), In.Z(Em.Ins.put(t11, U32.from_nat(1n+l), t20)), In.Z(t12), In.Z(t13), Fi.Gain(z, l, e), Fi.Gain(z, 1n+l, e), Fi.Gain(z, 1n+l, e1), Fi.Gain(z, 1n+l, e2), In.Dx(l), Fi.Cls.r(z), na, Fi.Late.r(only, z), In.Z(t9), In.Z(t10), Seen(tr, Fi.Cls.r(z))], [L.F{L.V{0n}, L.P{L.P{L.C{30n}, L.M{3n, L.V{9n}}}, L.P{L.V{11n}, L.P{L.M{3n, L.V{10n}}, L.P{L.V{8n}, L.V{1n}}}}}}, L.W{2n, L.V{11n}, L.C{0n}}, L.F{L.P{L.P{L.C{1n}, L.V{8n}}, L.V{4n}}, L.P{L.P{L.C{1n}, L.V{9n}}, L.V{5n}}}, L.F{L.V{5n}, L.P{L.V{7n}, L.V{6n}}}, L.F{L.V{1n}, L.P{L.P{L.V{14n}, L.P{L.C{1n}, L.V{9n}}}, L.P{L.P{L.C{28n}, L.M{2n, L.V{9n}}}, L.P{L.C{2n}, L.P{L.V{12n}, L.P{L.C{1n}, L.P{L.V{3n}, L.C{1n}}}}}}}}, L.F{L.V{12n}, L.P{L.P{L.V{14n}, L.P{L.C{1n}, L.V{9n}}}, L.P{L.P{L.C{22n}, L.M{2n, L.V{9n}}}, L.P{L.C{2n}, L.P{L.V{2n}, L.P{L.C{1n}, L.P{L.V{13n}, L.C{1n}}}}}}}}, L.F{L.V{13n}, L.P{L.C{2n}, L.V{11n}}}], L.P{L.V{0n}, L.V{4n}}, L.P{L.P{L.P{L.P{L.C{96n}, L.M{10n, L.V{9n}}}, L.M{3n, L.V{10n}}}, L.M{2n, L.V{14n}}}, L.P{L.P{L.V{2n}, L.V{6n}}, L.P{L.V{3n}, L.V{7n}}}}, (In.ctor.of(Fi.Cls.r(z), Fi.Cls.o(z), l, t, w, a, t11, na, Fi.ctx(z, only, l, e, t, w, 0n, g, t16, ({==}, K.le.of_zero(Nat.mul(24n, l)))), En.real(a, na, l, z, e, t, w, g, t16, ha)), ({==}, (Fi.pay(z, l, e, t, w, g, t16), (Fi.gain.split(z, 1n+l, e2, e1), (In.node([Pi.Pc.exp{t19, 3n}, Pi.Pc.code{Em.Is.ctor(t21, j, t, [Em.Instr.if{t9, t13}]), 4n}], Fi.Cls.r(z), Fi.Cls.o(z), only, t, w, 0n, [Nat.add(Seen(tr, Fi.Cls.r(z)), 1n+Fi.Cls.r(z)), Nat.add(Nat.add(28n, Nat.mul(2n, Fi.Cls.r(z))), 2n+Nat.add(In.Z(t9), 1n+Nat.add(In.Z(t13), 1n)))], Fi.ctx(z, only, 1n+l, e, t, w, 0n, g, u, ({==}, t17)), L.P{L.V{3n}, L.V{4n}}, (t14, In.is.ctor(t21, Fi.Cls.r(z), Fi.Cls.o(z), only, 1n+l, t, w, 0n, j, [Em.Instr.if{t9, t13}], Fi.ctx(z, only, 1n+l, e, t, w, 0n, g, u, ({==}, t17)))), {==}), (In.node([Pi.Pc.exp{t19, 3n}, Pi.Pc.code{Em.Is.fields(t21, r, t, [Em.Instr.if{t12, t10}]), 4n}], Fi.Cls.r(z), Fi.Cls.o(z), only, t, w, 0n, [Nat.add(Seen(tr, Fi.Cls.r(z)), 1n+Fi.Cls.r(z)), Nat.add(Nat.add(22n, Nat.mul(2n, Fi.Cls.r(z))), 2n+Nat.add(In.Z(t12), 1n+Nat.add(In.Z(t10), 1n)))], Fi.ctx(z, only, 1n+l, e, t, w, 0n, g, u, ({==}, t17)), L.P{L.V{3n}, L.V{4n}}, (t14, In.is.fields(t21, Fi.Cls.r(z), Fi.Cls.o(z), only, 1n+l, t, w, 0n, r, [Em.Instr.if{t12, t10}], Fi.ctx(z, only, 1n+l, e, t, w, 0n, g, u, ({==}, t17)), few)), {==}), (In.stuck(Fi.Cls.r(z), Fi.Cls.o(z), only, 1n+l, t, w, 0n, Unit{}, Fi.ctx(z, only, 1n+l, e, t, w, 0n, g, u, ({==}, t17))), {==})))))))))))

# the same in Flat, with any bound that has room
def case.fits(rr: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +a: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +na: Nat, +b: Nat, +b1: Nat, +b2: Nat, +room: K.Yes(Nat.is_le(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Seen(Sl.Tree.named(j), Fi.Cls.r(z)))), Arm.cost(Sl.Tree.of(j, r), Sl.Fields.of(Nt.Special.of(j)), r, Fi.Cls.r(z))), Nat.add(b1, b2)), b)), +few: Lt(r, 16n), +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)),
  +h1: Fi.Fits(rr, z, Nat.add(r, 1n+n), Arm.es(Arm.f(j, r), r, l, es), k, Arm.l(Arm.f(j, r), r, l), t, w, 0n, b1), h2: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Fi.Fits(next(bs, u), z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, 0n, Nat.add(b2, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.or(rr, next, ch => cm => Fl.Code.norm{a, Fl.Code.arm{Fl.Atom.loc{n}, j, r, ch, Fl.Code.stuck{}, cm}}), z, n, es, k, l, t, w, 0n, b):
  +c = Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Seen(Sl.Tree.named(j), Fi.Cls.r(z))))
  +v = Arm.cost(Sl.Tree.of(j, r), Sl.Fields.of(Nt.Special.of(j)), r, Fi.Cls.r(z))
  Tw.or.fits(rr, next, ch => cm => Fl.Code.norm{a, Fl.Code.arm{Fl.Atom.loc{n}, j, r, ch, Fl.Code.stuck{}, cm}}, z, n, es, k, l, Nat.add(r, 1n+n), Arm.es(Arm.f(j, r), r, l, es), Arm.l(Arm.f(j, r), r, l), 1n+n, Con{Nt.Exp.loc{l}, es}, 1n+l, t, w, 0n, 0n, b, b1, b2, h1, h2,
    s1 => s2 => g1 => g2 => Fi.stuck.fits(z, False{}, l, t, w, 0n, s2, b, ({==}, K.le.of_zero(Nat.mul(24n, l))), L.le([By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), s1, s2, b1, b2, na, Fi.Cls.r(z), v, b, Seen(Sl.Tree.named(j), Fi.Cls.r(z))], [L.F{L.V{0n}, L.C{0n}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.V{2n}, L.P{L.V{4n}, L.V{1n}}}, L.F{L.P{L.P{L.P{L.P{L.P{L.C{96n}, L.M{10n, L.V{6n}}}, L.M{3n, L.V{5n}}}, L.M{2n, L.V{9n}}}, L.V{7n}}, L.P{L.V{3n}, L.V{4n}}}, L.V{8n}}], L.P{L.P{L.C{2n}, L.V{0n}}, L.V{2n}}, L.V{8n}, ({==}, (Fi.load.of(Sl.Gen{Sl.Ins.stuck(), 0n}, z, Arm.l(Arm.f(j, r), r, l), t, w, 0n, s1, b1, g1), (Fi.load.of(Sl.Gen{Sl.Ins.stuck(), 0n}, z, 1n+l, t, w, 0n, s2, Nat.add(b2, s1), g2), (room, {==})))))),
    +d1 => d2 => +s1 => s2 => g1 => g2 =>
      (%Equal.sym(Nt.Exp, En.At(1n+n, Con{Nt.Exp.loc{l}, es}, n), Nt.Exp.loc{l}, En.at.new(n, es, Nt.Exp.loc{l})) : Fi.Gen.fits(Sl.Gen.with(Sl.Gen.or3(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, _, 1n+l, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, env => m => Sl.Code.gen(d1, env, k, m)), Sl.Gen{Sl.Ins.stuck(), 0n}, Sl.Code.gen(d2, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), ch => co => cm => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, d2, Fl.Atom.loc{n}, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), _), ch, co, cm)), 24n, d => Sl.Ins.norm(Ft.Wd(n, es, a), d)), z, l, t, w, 0n, s2, b);
        Fi.gen.up(Sl.Gen.with(Sl.Gen.or3(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, Nt.Exp.loc{l}, 1n+l, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, env => m => Sl.Code.gen(d1, env, k, m)), Sl.Gen{Sl.Ins.stuck(), 0n}, Sl.Code.gen(d2, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), ch => co => cm => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, d2, Fl.Atom.loc{n}, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), Nt.Exp.loc{l}), ch, co, cm)), 24n, d => Sl.Ins.norm(Ft.Wd(n, es, a), d)), z, l, t, w, 0n, s2, Nat.add(c, Nat.add(Nat.add(v, b1), b2)), b,
          case.gen(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, Nt.Exp.loc{l}, 1n+l, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, env => m => Sl.Code.gen(d1, env, k, m)), Sl.Code.gen(d2, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, d2, Fl.Atom.loc{n}, j, r), Sl.Tree.named(j), z, l, t, w, j, r, Ft.Wd(n, es, a), na, s1, s2, Nat.add(v, b1), b2, few, ha,
            {\{Sl.Tree.none: \{Sl.Fields.load: ok2 => h3 => (%Equal.sym(Sl.Env, Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}), Sl.Env{Nat.add(r, 1n+n), Envs(Sl.Exp.loads(r, l, 0n), Con{Nt.Exp.loc{l}, es})}, loads.with(r, l, 0n, 1n+n, Con{Nt.Exp.loc{l}, es})) : Fi.Gen.fits(Sl.Code.gen(d1, _, k, 1n+l), z, 1n+l, t, w, 0n, s1, b1); h3); \{Sl.Fields.let: ok2 => h3 => (%Equal.sym(Sl.Env, Sl.Env.with(Sl.Exp.locs(r, 1n+l, Nil{}), Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}), Sl.Env{Nat.add(r, 1n+n), Envs(Sl.Exp.locs(r, 1n+l, Nil{}), Con{Nt.Exp.loc{l}, es})}, locs.with(r, 1n+l, 1n+n, Con{Nt.Exp.loc{l}, es})) : Fi.Gen.fits(Sl.Gen.with(Sl.Code.gen(d1, _, k, Nat.add(r, 1n+l)), 0n, c4 => Sl.Ins.fields(r, j, Nt.Exp.loc{l}, 0n, c4)), z, 1n+l, t, w, 0n, s1, Nat.add(By.Lets.cost(r, Fi.Cls.r(z)), b1)); {\{Sl.Gen: +c2 => +m2 => h22 => (%Equal.sym(Nat, Fi.Top(Sl.Ins.fields(r, j, Nt.Exp.loc{l}, 0n, c2), 1n+l), Fi.Top(c2, Nat.add(r, 1n+l)), fields.top(r, j, Nt.Exp.loc{l}, 0n, c2, 1n+l)) : Fi.Within(m2, _, In.Z(Em.Ins.put(Sl.Ins.fields(r, j, Nt.Exp.loc{l}, 0n, c2), U32.from_nat(1n+l), Pi.Here(t, w, 0n))), z, 1n+l, t, w, s1, Nat.add(By.Lets.cost(r, Fi.Cls.r(z)), b1)); fields.within(r, m2, Fi.Top(c2, Nat.add(r, 1n+l)), z, 1n+l, t, w, j, Nt.Exp.loc{l}, 0n, c2, s1, b1, h22, En.near.loc(l, Fi.Cls.r(z)), (%Equal.sym(Nat, Nat.add(r, 0n), r, K.add.zero(r)) : K.Yes(Nat.is_le(_, 16n)); K.lt.weak(r, 16n, few) : K.Yes(Nat.is_le(Nat.add(r, 0n), 16n))), Fi.top.ge(c2, Nat.add(r, 1n+l)))); \{}} : @g22: Sl.Gen -> @h22: Fi.Gen.fits(g22, z, Nat.add(r, 1n+l), t, w, 0n, s1, b1) -> Fi.Gen.fits(Sl.Gen.with(g22, 0n, c3 => Sl.Ins.fields(r, j, Nt.Exp.loc{l}, 0n, c3)), z, 1n+l, t, w, 0n, s1, Nat.add(By.Lets.cost(r, Fi.Cls.r(z)), b1))}(Sl.Code.gen(d1, Sl.Env{Nat.add(r, 1n+n), Envs(Sl.Exp.locs(r, 1n+l, Nil{}), Con{Nt.Exp.loc{l}, es})}, k, Nat.add(r, 1n+l)), h3)); \{}}}; \{Sl.Tree.node: \{Sl.Fields.load: ok2 => h3 => halves.gen(Sl.Code.gen(d1, Sl.Env{3n+n, Arm.es(Sl.Fields.let{}, 2n, l, es)}, k, 3n+l), z, l, t, w, s1, b1, (%ok2 : Fi.Gen.fits(Sl.Code.gen(d1, Sl.Env{Nat.add(_, 1n+n), Arm.es(Sl.Fields.let{}, _, l, es)}, k, Arm.l(Sl.Fields.let{}, _, l)), z, Arm.l(Sl.Fields.let{}, _, l), t, w, 0n, s1, b1); h3 : Fi.Gen.fits(Sl.Code.gen(d1, Sl.Env{Nat.add(2n, 1n+n), Arm.es(Sl.Fields.let{}, 2n, l, es)}, k, Arm.l(Sl.Fields.let{}, 2n, l)), z, Arm.l(Sl.Fields.let{}, 2n, l), t, w, 0n, s1, b1))); \{Sl.Fields.let: ok2 => h3 => halves.gen(Sl.Code.gen(d1, Sl.Env{3n+n, Arm.es(Sl.Fields.let{}, 2n, l, es)}, k, 3n+l), z, l, t, w, s1, b1, (%ok2 : Fi.Gen.fits(Sl.Code.gen(d1, Sl.Env{Nat.add(_, 1n+n), Arm.es(Sl.Fields.let{}, _, l, es)}, k, Arm.l(Sl.Fields.let{}, _, l)), z, Arm.l(Sl.Fields.let{}, _, l), t, w, 0n, s1, b1); h3 : Fi.Gen.fits(Sl.Code.gen(d1, Sl.Env{Nat.add(2n, 1n+n), Arm.es(Sl.Fields.let{}, 2n, l, es)}, k, Arm.l(Sl.Fields.let{}, 2n, l)), z, Arm.l(Sl.Fields.let{}, 2n, l), t, w, 0n, s1, b1))); \{}}}; \{Sl.Tree.leaf: \{Sl.Fields.load: ok2 => h3 => (+g = Sl.Code.gen(d1, Sl.Env{2n+n, Arm.es(Sl.Fields.let{}, 1n, l, es)}, k, 2n+l); Fi.gen.up(Sl.Gen.with(g, Sl.Row.most(), c4 => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c4}), z, 1n+l, t, w, 0n, s1, Nat.add(Nat.add(60n, Nat.mul(9n, Fi.Cls.r(z))), b1), Nat.add(Nat.add(120n, Nat.mul(18n, Fi.Cls.r(z))), b1), leaf.gen(g, z, l, 1n+l, t, w, s1, b1, K.le.succ(l, l, K.le.refl(l)), (%ok2 : Fi.Gen.fits(Sl.Code.gen(d1, Sl.Env{Nat.add(_, 1n+n), Arm.es(Sl.Fields.let{}, _, l, es)}, k, Arm.l(Sl.Fields.let{}, _, l)), z, Arm.l(Sl.Fields.let{}, _, l), t, w, 0n, s1, b1); h3 : Fi.Gen.fits(Sl.Code.gen(d1, Sl.Env{Nat.add(1n, 1n+n), Arm.es(Sl.Fields.let{}, 1n, l, es)}, k, Arm.l(Sl.Fields.let{}, 1n, l)), z, Arm.l(Sl.Fields.let{}, 1n, l), t, w, 0n, s1, b1))), L.le([Fi.Cls.r(z), b1], Nil{}, L.P{L.P{L.C{60n}, L.M{9n, L.V{0n}}}, L.V{1n}}, L.P{L.P{L.C{120n}, L.M{18n, L.V{0n}}}, L.V{1n}}, {==}))); \{Sl.Fields.let: ok2 => h3 => (+g = Sl.Code.gen(d1, Sl.Env{2n+n, Arm.es(Sl.Fields.let{}, 1n, l, es)}, k, 2n+l); Fi.gen.up(Sl.Gen.with(g, Sl.Row.most(), c4 => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c4}), z, 1n+l, t, w, 0n, s1, Nat.add(Nat.add(60n, Nat.mul(9n, Fi.Cls.r(z))), b1), Nat.add(Nat.add(120n, Nat.mul(18n, Fi.Cls.r(z))), b1), leaf.gen(g, z, l, 1n+l, t, w, s1, b1, K.le.succ(l, l, K.le.refl(l)), (%ok2 : Fi.Gen.fits(Sl.Code.gen(d1, Sl.Env{Nat.add(_, 1n+n), Arm.es(Sl.Fields.let{}, _, l, es)}, k, Arm.l(Sl.Fields.let{}, _, l)), z, Arm.l(Sl.Fields.let{}, _, l), t, w, 0n, s1, b1); h3 : Fi.Gen.fits(Sl.Code.gen(d1, Sl.Env{Nat.add(1n, 1n+n), Arm.es(Sl.Fields.let{}, 1n, l, es)}, k, Arm.l(Sl.Fields.let{}, 1n, l)), z, Arm.l(Sl.Fields.let{}, 1n, l), t, w, 0n, s1, b1))), L.le([Fi.Cls.r(z), b1], Nil{}, L.P{L.P{L.C{60n}, L.M{9n, L.V{0n}}}, L.V{1n}}, L.P{L.P{L.C{120n}, L.M{18n, L.V{0n}}}, L.V{1n}}, {==}))); \{}}}; \{}}}} : @tr2: Sl.Tree -> @f2: Sl.Fields -> @ok2: Tree.ok(tr2, r) -> @h3: Fi.Gen.fits(Sl.Code.gen(d1, Sl.Env{Nat.add(r, 1n+n), Arm.es(Tree.fields(tr2, f2), r, l, es)}, k, Arm.l(Tree.fields(tr2, f2), r, l)), z, Arm.l(Tree.fields(tr2, f2), r, l), t, w, 0n, s1, b1) -> Fi.Gen.fits(Sl.Arm.gen(f2, tr2, r, j, Nt.Exp.loc{l}, 1n+l, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, env3 => m4 => Sl.Code.gen(d1, env3, k, m4)), z, 1n+l, t, w, 0n, s1, Nat.add(Arm.cost(tr2, f2, r, Fi.Cls.r(z)), b1))}(Sl.Tree.of(j, r), Sl.Fields.of(Nt.Special.of(j)), tree.ok(j, r), g1), g2),
          L.le([c, v, b1, b2, b], [L.F{L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}, L.V{4n}}], L.P{L.V{0n}, L.P{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}}, L.V{4n}, (room, {==})))
        : Fi.Gen.fits(Sl.Gen.with(Sl.Gen.or3(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, En.At(1n+n, Con{Nt.Exp.loc{l}, es}, n), 1n+l, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, env => m => Sl.Code.gen(d1, env, k, m)), Sl.Gen{Sl.Ins.stuck(), 0n}, Sl.Code.gen(d2, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), ch => co => cm => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, d2, Fl.Atom.loc{n}, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), En.At(1n+n, Con{Nt.Exp.loc{l}, es}, n)), ch, co, cm)), 24n, d => Sl.Ins.norm(Ft.Wd(n, es, a), d)), z, l, t, w, 0n, s2, b)))

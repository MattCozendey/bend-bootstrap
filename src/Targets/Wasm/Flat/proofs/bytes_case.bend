# flat: the bound of the case of a constructor
# ============================================
#
# Select binds the word that Code.norm gives. The fields are loads from its cell; they are locals
# when the constructor can be a number.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Link/proofs/locals.bend as Lc
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ./bytes_fits.bend as Fi
import ./bytes_step.bend as St
import ./bytes_flat.bend as Ft
import ./bytes_two.bend as Tw

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Lt(a: Nat, b: Nat) -> Data:
  {Nat.is_lt(a, b) == True{} : Bool}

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
      %K.add.succ(q, n) : {Sl.Env.with(Sl.Exp.loads(q, l, 1n+i), Sl.Env{1n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, i}, es}}) == Sl.Env{_, Envs(Sl.Exp.loads(q, l, 1n+i), Con{Nt.Exp.load{Nt.Exp.loc{l}, i}, es})} : Sl.Env}
      loads.with(q, l, 1n+i, 1n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, i}, es})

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
def few.i(+q: Nat, +i: Nat, h: {Nat.is_le(1n+Nat.add(q, i), 16n) == True{} : Bool}) -> Lt(i, 16n):
  K.le.lt(i, 16n, Li.lin([q, i], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.k{16n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{16n}, {==}, (h, {==})))

def fields.within(r: Nat, +m: Nat, +e: Nat, +z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +j: List<&2, Word(8n)>, +x: Nt.Exp, +i: Nat, +c: Nt.Ins, +s: Nat, +b: Nat,
  h: Fi.Within(m, e, In.Z(Em.Ins.put(c, U32.from_nat(Nat.add(r, l)), Pi.Here(t, w, 0n))), z, Nat.add(r, l), t, w, s, b), +hx: En.Near(x, 1n+Fi.Cls.r(z), l, Fi.Cls.r(z)), +few: {Nat.is_le(Nat.add(r, i), 16n) == True{} : Bool}, +u: {Nat.is_le(Nat.add(r, l), e) == True{} : Bool}) ->
  Fi.Within(m, e, In.Z(Em.Ins.put(Sl.Ins.fields(r, j, x, i, c), U32.from_nat(l), Pi.Here(t, w, 0n))), z, l, t, w, s, Nat.add(By.Lets.cost(r, Fi.Cls.r(z)), b)):
  match r:
    case 0n:
      h
    case 1n+(+q):
      +y = In.Z(Em.Ins.put(Nt.Ins.let{Nt.Exp.field{j, x, i}, Sl.Ins.fields(q, j, x, 1n+i, c)}, U32.from_nat(l), Pi.Here(t, w, 0n)))
      +a = In.Z(Em.Ins.put(Sl.Ins.fields(q, j, x, 1n+i, c), U32.from_nat(1n+l), Pi.Here(t, w, 0n)))
      +v = By.Lets.cost(q, Fi.Cls.r(z))
      +o = K.le.trans(1n+l, 1n+Nat.add(q, l), e, Li.lin([q, l], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}, {==}), u)
      Fi.within.up(m, e, y, z, l, t, w, s, Nat.add(Nat.add(49n, Nat.mul(6n, Fi.Cls.r(z))), Nat.add(v, b)), Nat.add(Nat.add(Nat.add(49n, Nat.mul(6n, Fi.Cls.r(z))), v), b),
        Fi.within.next(0n, m, z, l, 1n+l, e, t, w, y, a, s, Nat.add(49n, Nat.mul(6n, Fi.Cls.r(z))), Nat.add(v, b),
          fields.within(q, m, e, z, 1n+l, t, w, j, x, 1n+i, c, s, b,
            (%Equal.sym(Nat, Nat.add(q, 1n+l), 1n+Nat.add(q, l), K.add.succ(q, l)) : Fi.Within(m, e, In.Z(Em.Ins.put(c, U32.from_nat(_), Pi.Here(t, w, 0n))), z, _, t, w, s, b); h
              : Fi.Within(m, e, In.Z(Em.Ins.put(c, U32.from_nat(Nat.add(q, 1n+l)), Pi.Here(t, w, 0n))), z, Nat.add(q, 1n+l), t, w, s, b)),
            En.near.up(x, 1n+Fi.Cls.r(z), l, 1n+l, Fi.Cls.r(z), K.le.succ(l, l, K.le.refl(l)), hx),
            (%Equal.sym(Nat, Nat.add(q, 1n+i), 1n+Nat.add(q, i), K.add.succ(q, i)) : {Nat.is_le(_, 16n) == True{} : Bool}; few : {Nat.is_le(Nat.add(q, 1n+i), 16n) == True{} : Bool}),
            (%Equal.sym(Nat, Nat.add(q, 1n+l), 1n+Nat.add(q, l), K.add.succ(q, l)) : {Nat.is_le(_, e) == True{} : Bool}; u : {Nat.is_le(Nat.add(q, 1n+l), e) == True{} : Bool})),
          Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.mul{32n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}),
          Fi.imp.i(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(y, Fi.Gain(z, l, e)), Nat.add(Nat.add(49n, Nat.mul(6n, Fi.Cls.r(z))), Nat.add(a, Fi.Gain(z, 1n+l, e)))), +g =>
            Li.lin([y, a, Fi.Gain(z, l, e), Fi.Gain(z, 1n+l, e), In.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{47n}, Li.Ex.mul{4n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{49n}, Li.Ex.mul{6n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==}, (In.let.field(Fi.Cls.r(z), Fi.Cls.o(z), False{}, l, t, w, 0n, j, x, i, Sl.Ins.fields(q, j, x, 1n+i, c), 1n+Fi.Cls.r(z), Fi.ctx(z, False{}, l, e, t, w, 0n, g, K.le.trans(l, 1n+l, e, K.le.succ(l, l, K.le.refl(l)), o), ({==}, K.le.of_zero(Nat.mul(24n, l)))), En.real(x, 1n+Fi.Cls.r(z), l, z, e, t, w, g, K.le.trans(l, 1n+l, e, K.le.succ(l, l, K.le.refl(l)), o), hx), few.i(q, i, few)), (Fi.pay(z, l, e, t, w, g, K.le.trans(l, 1n+l, e, K.le.succ(l, l, K.le.refl(l)), o)), {==}))))),
        Li.lin([Fi.Cls.r(z), v, b], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{49n}, Li.Ex.mul{6n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{49n}, Li.Ex.mul{6n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, {==}))

def fields.gen(g: Sl.Gen, +r: Nat, +z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +j: List<&2, Word(8n)>, +x: Nt.Exp, +s: Nat, +b: Nat, h: Fi.Gen.fits(g, z, Nat.add(r, l), t, w, 0n, s, b), +hx: En.Near(x, 1n+Fi.Cls.r(z), l, Fi.Cls.r(z)), +few: {Nat.is_le(Nat.add(r, 0n), 16n) == True{} : Bool}) ->
  Fi.Gen.fits(Sl.Gen.with(g, 0n, c => Sl.Ins.fields(r, j, x, 0n, c)), z, l, t, w, 0n, s, Nat.add(By.Lets.cost(r, Fi.Cls.r(z)), b)):
  match g:
    case Sl.Gen{+c, +m}:
      %Equal.sym(Nat, Fi.Top(Sl.Ins.fields(r, j, x, 0n, c), l), Fi.Top(c, Nat.add(r, l)), fields.top(r, j, x, 0n, c, l)) : Fi.Within(m, _, In.Z(Em.Ins.put(Sl.Ins.fields(r, j, x, 0n, c), U32.from_nat(l), Pi.Here(t, w, 0n))), z, l, t, w, s, Nat.add(By.Lets.cost(r, Fi.Cls.r(z)), b))
      fields.within(r, m, Fi.Top(c, Nat.add(r, l)), z, l, t, w, j, x, 0n, c, s, b, h, hx, few, Fi.top.ge(c, Nat.add(r, l)))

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
  Tree.fields(Sl.Tree.of(j, r), Sl.Fields.of(Nt.Special.of(j)))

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

def seen.tree(+i: Nat, +r: Nat, h: {Nat.is_le(1n+i, 1n+r) == True{} : Bool}) -> {Nat.is_le(100n+Nat.mul(3n, i), Nat.add(Nat.add(100n, Nat.mul(3n, r)), 1n+r)) == True{} : Bool}:
  Li.lin([i, r], [Li.Hy{3n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{100n}, Li.Ex.mul{3n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{100n}, Li.Ex.mul{3n, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (h, {==}))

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

def tree.leaf(b: Bool) -> Tree.ok(Sl.Tree.if(b, Sl.Tree.leaf{}), 1n):
  match b:
    case True{}:
      {==}
    case False{}:
      Unit{}

def tree.node(b: Bool) -> Tree.ok(Sl.Tree.if(b, Sl.Tree.node{}), 2n):
  match b:
    case True{}:
      {==}
    case False{}:
      Unit{}

def tree.ok(+j: List<&2, Word(8n)>, r: Nat) -> Tree.ok(Sl.Tree.of(j, r), r):
  match r:
    case 0n:
      Unit{}
    case 1n:
      tree.leaf(Nm.Name.same(j, Sl.Name.leaf()))
    case 2n:
      tree.node(Nm.Name.same(j, Sl.Name.node()))
    case 3n+_:
      Unit{}

# the first half of the array j when first, else its second one, in the next local
def half.gen(first: Bool, g: Sl.Gen, +z: Fi.Cls, +j: Nat, +l: Nat, +t: U32, +w: Pi.Reg, +s: Nat, +b: Nat, +u: {Nat.is_le(j, l) == True{} : Bool}, h: Fi.Gen.fits(g, z, 1n+l, t, w, 0n, s, b)) ->
  Fi.Gen.fits(Sl.Gen.with(g, 0n, c => Nt.Ins.let{Sl.Exp.half(j, first), c}), z, l, t, w, 0n, s, Nat.add(Nat.add(60n, Nat.mul(9n, Fi.Cls.r(z))), b)):
  match first g:
    case True{} Sl.Gen{+c, +m}:
      +e = Fi.Top(c, 1n+l)
      +y = In.Z(Em.Ins.put(Nt.Ins.let{Sl.Exp.half(j, True{}), c}, U32.from_nat(l), Pi.Here(t, w, 0n)))
      +a = In.Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n)))
      +o = {Fi.top.ge(c, 1n+l) : {Nat.is_le(1n+l, e) == True{} : Bool}}
      +v = {K.le.trans(l, 1n+l, e, K.le.succ(l, l, K.le.refl(l)), o) : {Nat.is_le(l, e) == True{} : Bool}}
      Fi.within.next(0n, m, z, l, 1n+l, e, t, w, y, a, s, Nat.add(60n, Nat.mul(9n, Fi.Cls.r(z))), b, h, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.mul{32n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}),
        Fi.imp.i(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(y, Fi.Gain(z, l, e)), Nat.add(Nat.add(60n, Nat.mul(9n, Fi.Cls.r(z))), Nat.add(a, Fi.Gain(z, 1n+l, e)))), +g =>
          Li.lin([y, a, Fi.Gain(z, l, e), Fi.Gain(z, 1n+l, e), In.Dx(l), Fi.Cls.r(z)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{60n}, Li.Ex.mul{8n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{60n}, Li.Ex.mul{9n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==},
            (In.half.first(Fi.Cls.r(z), Fi.Cls.o(z), False{}, l, t, w, 0n, j, c, Fi.ctx(z, False{}, l, e, t, w, 0n, g, v, ({==}, K.le.of_zero(Nat.mul(24n, l)))), Fi.dx.le(z, j, e, t, w, g, K.le.trans(j, l, e, u, v))), (Fi.pay(z, l, e, t, w, g, v), {==})))))
    case False{} Sl.Gen{+c, +m}:
      +e = Fi.Top(c, 1n+l)
      +y = In.Z(Em.Ins.put(Nt.Ins.let{Sl.Exp.half(j, False{}), c}, U32.from_nat(l), Pi.Here(t, w, 0n)))
      +a = In.Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n)))
      +o = {Fi.top.ge(c, 1n+l) : {Nat.is_le(1n+l, e) == True{} : Bool}}
      +v = {K.le.trans(l, 1n+l, e, K.le.succ(l, l, K.le.refl(l)), o) : {Nat.is_le(l, e) == True{} : Bool}}
      Fi.within.next(0n, m, z, l, 1n+l, e, t, w, y, a, s, Nat.add(60n, Nat.mul(9n, Fi.Cls.r(z))), b, h, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.mul{32n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}),
        Fi.imp.i(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(y, Fi.Gain(z, l, e)), Nat.add(Nat.add(60n, Nat.mul(9n, Fi.Cls.r(z))), Nat.add(a, Fi.Gain(z, 1n+l, e)))), +g =>
          Li.lin([y, a, Fi.Gain(z, l, e), Fi.Gain(z, 1n+l, e), In.Dx(l), Fi.Cls.r(z)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{60n}, Li.Ex.mul{8n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{60n}, Li.Ex.mul{9n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==},
            (In.half.second(Fi.Cls.r(z), Fi.Cls.o(z), False{}, l, t, w, 0n, j, c, Fi.ctx(z, False{}, l, e, t, w, 0n, g, v, ({==}, K.le.of_zero(Nat.mul(24n, l)))), Fi.dx.le(z, j, e, t, w, g, K.le.trans(j, l, e, u, v))), (Fi.pay(z, l, e, t, w, g, v), {==})))))

def leaf.gen(g: Sl.Gen, +z: Fi.Cls, +j: Nat, +l: Nat, +t: U32, +w: Pi.Reg, +s: Nat, +b: Nat, +u: {Nat.is_le(j, l) == True{} : Bool}, h: Fi.Gen.fits(g, z, 1n+l, t, w, 0n, s, b)) ->
  Fi.Gen.fits(Sl.Gen.with(g, Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{j}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{j}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{j}], c}), z, l, t, w, 0n, s, Nat.add(Nat.add(60n, Nat.mul(9n, Fi.Cls.r(z))), b)):
  match g:
    case Sl.Gen{+c, +m}:
      +e = Fi.Top(c, 1n+l)
      +y = In.Z(Em.Ins.put(Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{j}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{j}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{j}], c}, U32.from_nat(l), Pi.Here(t, w, 0n)))
      +a = In.Z(Em.Ins.put(c, U32.from_nat(1n+l), Pi.Here(t, w, 0n)))
      +o = {Fi.top.ge(c, 1n+l) : {Nat.is_le(1n+l, e) == True{} : Bool}}
      +v = {K.le.trans(l, 1n+l, e, K.le.succ(l, l, K.le.refl(l)), o) : {Nat.is_le(l, e) == True{} : Bool}}
      Fi.within.next(8n, m, z, l, 1n+l, e, t, w, y, a, s, Nat.add(60n, Nat.mul(9n, Fi.Cls.r(z))), b, h, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.mul{32n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}),
        Fi.imp.i(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(y, Fi.Gain(z, l, e)), Nat.add(Nat.add(60n, Nat.mul(9n, Fi.Cls.r(z))), Nat.add(a, Fi.Gain(z, 1n+l, e)))), +g =>
          Li.lin([y, a, Fi.Gain(z, l, e), Fi.Gain(z, 1n+l, e), In.Dx(l), Fi.Cls.r(z), By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{60n}, Li.Ex.mul{8n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{60n}, Li.Ex.mul{9n, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}, {==},
            (In.leaf.of(Fi.Cls.r(z), Fi.Cls.o(z), l, t, w, j, c, Fi.ctx(z, False{}, l, e, t, w, 0n, g, v, ({==}, K.le.of_zero(Nat.mul(24n, l)))), Fi.dx.le(z, j, e, t, w, g, K.le.trans(j, l, e, u, v))), (Fi.pay(z, l, e, t, w, g, v), ({==}, {==}))))))

def halves.gen(g: Sl.Gen, +z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +s: Nat, +b: Nat, h: Fi.Gen.fits(g, z, 3n+l, t, w, 0n, s, b)) ->
  Fi.Gen.fits(Sl.Gen.with(g, 0n, c => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), c}}), z, 1n+l, t, w, 0n, s, Nat.add(Nat.add(120n, Nat.mul(18n, Fi.Cls.r(z))), b)):
  match g:
    case Sl.Gen{+c, +m}:
      +d = {Nt.Ins.let{Sl.Exp.half(l, False{}), c} : Nt.Ins}
      Fi.gen.up(Sl.Gen{Nt.Ins.let{Sl.Exp.half(l, True{}), d}, m}, z, 1n+l, t, w, 0n, s, Nat.add(Nat.add(60n, Nat.mul(9n, Fi.Cls.r(z))), Nat.add(Nat.add(60n, Nat.mul(9n, Fi.Cls.r(z))), b)), Nat.add(Nat.add(120n, Nat.mul(18n, Fi.Cls.r(z))), b),
        half.gen(True{}, Sl.Gen{d, m}, z, l, 1n+l, t, w, s, Nat.add(Nat.add(60n, Nat.mul(9n, Fi.Cls.r(z))), b), K.le.succ(l, l, K.le.refl(l)),
          half.gen(False{}, Sl.Gen{c, m}, z, l, 2n+l, t, w, s, b, K.le.succ(l, 1n+l, K.le.succ(l, l, K.le.refl(l))), h)),
        Li.lin([Fi.Cls.r(z), b], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{60n}, Li.Ex.mul{9n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{60n}, Li.Ex.mul{9n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{120n}, Li.Ex.mul{18n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, {==}, {==}))

# The arm
# -------

def arm.fits(tr: Sl.Tree, f: Sl.Fields, +r: Nat, +j: List<&2, Word(8n)>, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +d: Fl.Code, +z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +s: Nat, +b: Nat, +few: {Nat.is_le(Nat.add(r, 0n), 16n) == True{} : Bool}, ok: Tree.ok(tr, r),
  h: Fi.Gen.fits(Sl.Code.gen(d, Sl.Env{Nat.add(r, 1n+n), Arm.es(Tree.fields(tr, f), r, l, es)}, k, Arm.l(Tree.fields(tr, f), r, l)), z, Arm.l(Tree.fields(tr, f), r, l), t, w, 0n, s, b)) ->
  Fi.Gen.fits(Sl.Arm.gen(f, tr, r, j, Nt.Exp.loc{l}, 1n+l, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, env => m => Sl.Code.gen(d, env, k, m)), z, 1n+l, t, w, 0n, s, Nat.add(Arm.cost(tr, f, r, Fi.Cls.r(z)), b)):
  match tr f:
    case Sl.Tree.none{} Sl.Fields.load{}:
      %Equal.sym(Sl.Env, Sl.Env.with(Sl.Exp.loads(r, l, 0n), Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}), Sl.Env{Nat.add(r, 1n+n), Envs(Sl.Exp.loads(r, l, 0n), Con{Nt.Exp.loc{l}, es})}, loads.with(r, l, 0n, 1n+n, Con{Nt.Exp.loc{l}, es})) :
        Fi.Gen.fits(Sl.Code.gen(d, _, k, 1n+l), z, 1n+l, t, w, 0n, s, b)
      h
    case Sl.Tree.none{} Sl.Fields.let{}:
      %Equal.sym(Sl.Env, Sl.Env.with(Sl.Exp.locs(r, 1n+l, Nil{}), Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}), Sl.Env{Nat.add(r, 1n+n), Envs(Sl.Exp.locs(r, 1n+l, Nil{}), Con{Nt.Exp.loc{l}, es})}, locs.with(r, 1n+l, 1n+n, Con{Nt.Exp.loc{l}, es})) :
        Fi.Gen.fits(Sl.Gen.with(Sl.Code.gen(d, _, k, Nat.add(r, 1n+l)), 0n, c => Sl.Ins.fields(r, j, Nt.Exp.loc{l}, 0n, c)), z, 1n+l, t, w, 0n, s, Nat.add(By.Lets.cost(r, Fi.Cls.r(z)), b))
      fields.gen(Sl.Code.gen(d, Sl.Env{Nat.add(r, 1n+n), Envs(Sl.Exp.locs(r, 1n+l, Nil{}), Con{Nt.Exp.loc{l}, es})}, k, Nat.add(r, 1n+l)), r, z, 1n+l, t, w, j, Nt.Exp.loc{l}, s, b, h, En.near.loc(l, Fi.Cls.r(z)), few)
    case Sl.Tree.node{} Sl.Fields.load{}:
      halves.gen(Sl.Code.gen(d, Sl.Env{3n+n, Arm.es(Sl.Fields.let{}, 2n, l, es)}, k, 3n+l), z, l, t, w, s, b, (%ok : Fi.Gen.fits(Sl.Code.gen(d, Sl.Env{Nat.add(_, 1n+n), Arm.es(Sl.Fields.let{}, _, l, es)}, k, Arm.l(Sl.Fields.let{}, _, l)), z, Arm.l(Sl.Fields.let{}, _, l), t, w, 0n, s, b); h : Fi.Gen.fits(Sl.Code.gen(d, Sl.Env{Nat.add(2n, 1n+n), Arm.es(Sl.Fields.let{}, 2n, l, es)}, k, Arm.l(Sl.Fields.let{}, 2n, l)), z, Arm.l(Sl.Fields.let{}, 2n, l), t, w, 0n, s, b)))
    case Sl.Tree.node{} Sl.Fields.let{}:
      halves.gen(Sl.Code.gen(d, Sl.Env{3n+n, Arm.es(Sl.Fields.let{}, 2n, l, es)}, k, 3n+l), z, l, t, w, s, b, (%ok : Fi.Gen.fits(Sl.Code.gen(d, Sl.Env{Nat.add(_, 1n+n), Arm.es(Sl.Fields.let{}, _, l, es)}, k, Arm.l(Sl.Fields.let{}, _, l)), z, Arm.l(Sl.Fields.let{}, _, l), t, w, 0n, s, b); h : Fi.Gen.fits(Sl.Code.gen(d, Sl.Env{Nat.add(2n, 1n+n), Arm.es(Sl.Fields.let{}, 2n, l, es)}, k, Arm.l(Sl.Fields.let{}, 2n, l)), z, Arm.l(Sl.Fields.let{}, 2n, l), t, w, 0n, s, b)))
    case Sl.Tree.leaf{} Sl.Fields.load{}:
      +g = Sl.Code.gen(d, Sl.Env{2n+n, Arm.es(Sl.Fields.let{}, 1n, l, es)}, k, 2n+l)
      Fi.gen.up(Sl.Gen.with(g, Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c}), z, 1n+l, t, w, 0n, s, Nat.add(Nat.add(60n, Nat.mul(9n, Fi.Cls.r(z))), b), Nat.add(Nat.add(120n, Nat.mul(18n, Fi.Cls.r(z))), b),
        leaf.gen(g, z, l, 1n+l, t, w, s, b, K.le.succ(l, l, K.le.refl(l)), (%ok : Fi.Gen.fits(Sl.Code.gen(d, Sl.Env{Nat.add(_, 1n+n), Arm.es(Sl.Fields.let{}, _, l, es)}, k, Arm.l(Sl.Fields.let{}, _, l)), z, Arm.l(Sl.Fields.let{}, _, l), t, w, 0n, s, b); h : Fi.Gen.fits(Sl.Code.gen(d, Sl.Env{Nat.add(1n, 1n+n), Arm.es(Sl.Fields.let{}, 1n, l, es)}, k, Arm.l(Sl.Fields.let{}, 1n, l)), z, Arm.l(Sl.Fields.let{}, 1n, l), t, w, 0n, s, b))),
        Li.lin([Fi.Cls.r(z), b], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{60n}, Li.Ex.mul{9n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{120n}, Li.Ex.mul{18n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, {==}, {==}))
    case Sl.Tree.leaf{} Sl.Fields.let{}:
      +g = Sl.Code.gen(d, Sl.Env{2n+n, Arm.es(Sl.Fields.let{}, 1n, l, es)}, k, 2n+l)
      Fi.gen.up(Sl.Gen.with(g, Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c}), z, 1n+l, t, w, 0n, s, Nat.add(Nat.add(60n, Nat.mul(9n, Fi.Cls.r(z))), b), Nat.add(Nat.add(120n, Nat.mul(18n, Fi.Cls.r(z))), b),
        leaf.gen(g, z, l, 1n+l, t, w, s, b, K.le.succ(l, l, K.le.refl(l)), (%ok : Fi.Gen.fits(Sl.Code.gen(d, Sl.Env{Nat.add(_, 1n+n), Arm.es(Sl.Fields.let{}, _, l, es)}, k, Arm.l(Sl.Fields.let{}, _, l)), z, Arm.l(Sl.Fields.let{}, _, l), t, w, 0n, s, b); h : Fi.Gen.fits(Sl.Code.gen(d, Sl.Env{Nat.add(1n, 1n+n), Arm.es(Sl.Fields.let{}, 1n, l, es)}, k, Arm.l(Sl.Fields.let{}, 1n, l)), z, Arm.l(Sl.Fields.let{}, 1n, l), t, w, 0n, s, b))),
        Li.lin([Fi.Cls.r(z), b], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{60n}, Li.Ex.mul{9n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{120n}, Li.Ex.mul{18n, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, {==}, {==}))

# The case
# --------

# gh: the arm with its fields, gm: the other way; only: this one is stuck
def case.gen(gh: Sl.Gen, gm: Sl.Gen, only: Bool, +tr: Sl.Tree, +z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +j: List<&2, Word(8n)>, +r: Nat, +a: Nt.Exp, +na: Nat, +s1: Nat, +s2: Nat, +b1: Nat, +b2: Nat, +few: Lt(r, 16n), +ha: En.Near(a, na, l, Fi.Cls.r(z)),
  h1: Fi.Gen.fits(gh, z, 1n+l, t, w, 0n, s1, b1), h2: Fi.Gen.fits(gm, z, 1n+l, t, w, 0n, s2, Nat.add(b2, s1))) ->
  Fi.Gen.fits(Sl.Gen.with(Sl.Gen.or3(gh, Sl.Gen{Sl.Ins.stuck(), 0n}, gm, ch => co => cm => Sl.Arm.ins(only, j, r, Sl.Exp.seen(tr, Nt.Exp.loc{l}), ch, co, cm)), 24n, d => Sl.Ins.norm(a, d)), z, l, t, w, 0n, s2, Nat.add(Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Seen(tr, Fi.Cls.r(z)))), Nat.add(b1, b2))):
  match gh gm only:
    case Sl.Gen{+ch, +m1} Sl.Gen{+cm, +m2} True{}:
      +e1 = Fi.Top(ch, 1n+l)
      +e2 = Fi.Top(cm, 1n+l)
      +e = Nat.max(e2, e1)
      +u = K.le.trans(1n+l, e2, e, Fi.top.ge(cm, 1n+l), Lc.max.l(e2, e1))
      %Equal.sym(Nat, Fi.Top(Sl.Ins.norm(a, Nt.Ins.if{Nt.Test.exact{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, cm}), l), e, Equal.trans(Nat, Fi.Top(Sl.Ins.norm(a, Nt.Ins.if{Nt.Test.exact{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, cm}), l), Fi.Top(Nt.Ins.if{Nt.Test.exact{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, cm}, 1n+l), e, {==}, Fi.top.if(Nt.Test.exact{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, cm, 1n+l))) : Fi.Within(24n+Nat.max(m1, m2), _, In.Z(Em.Ins.put(Sl.Ins.norm(a, Nt.Ins.if{Nt.Test.exact{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, cm}), U32.from_nat(l), Pi.Here(t, w, 0n))), z, l, t, w, s2, Nat.add(Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Seen(tr, Fi.Cls.r(z)))), Nat.add(b1, b2)))
      Tw.within.two(24n, m1, m2, z, l, 1n+l, 1n+l, e, e1, e2, t, w, In.Z(Em.Ins.put(Sl.Ins.norm(a, Nt.Ins.if{Nt.Test.exact{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, cm}), U32.from_nat(l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(ch, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(cm, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), s1, s2, Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Seen(tr, Fi.Cls.r(z)))), b1, b2, h1, h2, Lc.max.r(e2, e1), Lc.max.l(e2, e1), Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.mul{32n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.mul{32n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}),
        Fi.imp.i(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Sl.Ins.norm(a, Nt.Ins.if{Nt.Test.exact{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, cm}), U32.from_nat(l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, e)), Nat.add(Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Seen(tr, Fi.Cls.r(z)))), Nat.add(Nat.add(In.Z(Em.Ins.put(ch, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, 1n+l, e1)), Nat.add(In.Z(Em.Ins.put(cm, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, 1n+l, e2))))), +g =>
          Li.lin([In.Z(Em.Ins.put(Sl.Ins.norm(a, Nt.Ins.if{Nt.Test.exact{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, cm}), U32.from_nat(l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Nt.Ins.if{Nt.Test.exact{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, cm}, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(ch, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(cm, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, e), Fi.Gain(z, 1n+l, e), Fi.Gain(z, 1n+l, e1), Fi.Gain(z, 1n+l, e2), In.Dx(l), Fi.Cls.r(z), na, By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), Seen(tr, Fi.Cls.r(z))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{3n, Li.Ex.v{9n}}}, Li.Ex.add{Li.Ex.v{11n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{10n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{1n}}}}}}, Li.Hy{1n, Li.Ex.v{11n}, Li.Ex.k{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{8n}}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{9n}}, Li.Ex.v{5n}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{6n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{12n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{9n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{61n}, Li.Ex.mul{4n, Li.Ex.v{9n}}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{1n}}}}}}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{96n}, Li.Ex.mul{10n, Li.Ex.v{9n}}}, Li.Ex.mul{3n, Li.Ex.v{10n}}}, Li.Ex.mul{2n, Li.Ex.v{12n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{7n}}}}, {==}, (In.ctor.of(Fi.Cls.r(z), Fi.Cls.o(z), l, t, w, a, Nt.Ins.if{Nt.Test.exact{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, cm}, na, Fi.ctx(z, False{}, l, e, t, w, 0n, g, K.le.trans(l, 1n+l, e, K.le.succ(l, l, K.le.refl(l)), u), ({==}, K.le.of_zero(Nat.mul(24n, l)))), En.real(a, na, l, z, e, t, w, g, K.le.trans(l, 1n+l, e, K.le.succ(l, l, K.le.refl(l)), u), ha)), ({==}, (Fi.pay(z, l, e, t, w, g, K.le.trans(l, 1n+l, e, K.le.succ(l, l, K.le.refl(l)), u)), (Fi.gain.split(z, 1n+l, e2, e1), (In.arm.only(Fi.Cls.r(z), Fi.Cls.o(z), False{}, 1n+l, t, w, 0n, j, r, Sl.Exp.seen(tr, Nt.Exp.loc{l}), ch, cm, Nat.add(Seen(tr, Fi.Cls.r(z)), 1n+Fi.Cls.r(z)), Fi.ctx(z, False{}, 1n+l, e, t, w, 0n, g, u, ({==}, K.le.of_zero(Nat.mul(24n, 1n+l)))), seen.cheap(tr, l, Fi.Cls.r(z), St.loc.cheap(z, l, e, t, w, g, K.le.trans(l, 1n+l, e, K.le.succ(l, l, K.le.refl(l)), u))), few), {==}))))))))
    case Sl.Gen{+ch, +m1} Sl.Gen{+cm, +m2} False{}:
      +e1 = Fi.Top(ch, 1n+l)
      +e2 = Fi.Top(cm, 1n+l)
      +e = Nat.max(e2, e1)
      +u = K.le.trans(1n+l, e2, e, Fi.top.ge(cm, 1n+l), Lc.max.l(e2, e1))
      %Equal.sym(Nat, Fi.Top(Sl.Ins.norm(a, Nt.Ins.if{Nt.Test.ctor{j}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm}), l), e, Equal.trans(Nat, Fi.Top(Sl.Ins.norm(a, Nt.Ins.if{Nt.Test.ctor{j}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm}), l), Fi.Top(Nt.Ins.if{Nt.Test.ctor{j}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm}, 1n+l), e, {==}, Equal.trans(Nat, Fi.Top(Nt.Ins.if{Nt.Test.ctor{j}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm}, 1n+l), Nat.max(e2, Fi.Top(Nt.Ins.if{Nt.Test.count{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, 1n+l)), e, Fi.top.if(Nt.Test.ctor{j}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm, 1n+l), Equal.cong(Nat, Nat, x => Nat.max(e2, x), Fi.Top(Nt.Ins.if{Nt.Test.count{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, 1n+l), e1, Fi.top.first(Nt.Test.count{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, 1n+l))))) : Fi.Within(24n+Nat.max(m1, m2), _, In.Z(Em.Ins.put(Sl.Ins.norm(a, Nt.Ins.if{Nt.Test.ctor{j}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm}), U32.from_nat(l), Pi.Here(t, w, 0n))), z, l, t, w, s2, Nat.add(Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Seen(tr, Fi.Cls.r(z)))), Nat.add(b1, b2)))
      Tw.within.two(24n, m1, m2, z, l, 1n+l, 1n+l, e, e1, e2, t, w, In.Z(Em.Ins.put(Sl.Ins.norm(a, Nt.Ins.if{Nt.Test.ctor{j}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm}), U32.from_nat(l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(ch, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(cm, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), s1, s2, Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Seen(tr, Fi.Cls.r(z)))), b1, b2, h1, h2, Lc.max.r(e2, e1), Lc.max.l(e2, e1), Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.mul{32n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.mul{32n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}),
        Fi.imp.i(Fi.Go(z, e, t, w), Nat.is_le(Nat.add(In.Z(Em.Ins.put(Sl.Ins.norm(a, Nt.Ins.if{Nt.Test.ctor{j}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm}), U32.from_nat(l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, e)), Nat.add(Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Seen(tr, Fi.Cls.r(z)))), Nat.add(Nat.add(In.Z(Em.Ins.put(ch, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, 1n+l, e1)), Nat.add(In.Z(Em.Ins.put(cm, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, 1n+l, e2))))), +g =>
          Li.lin([In.Z(Em.Ins.put(Sl.Ins.norm(a, Nt.Ins.if{Nt.Test.ctor{j}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm}), U32.from_nat(l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Nt.Ins.if{Nt.Test.ctor{j}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm}, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(ch, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(cm, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Fi.Gain(z, l, e), Fi.Gain(z, 1n+l, e), Fi.Gain(z, 1n+l, e1), Fi.Gain(z, 1n+l, e2), In.Dx(l), Fi.Cls.r(z), na, By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), In.Z(Em.Ins.put(Nt.Ins.if{Nt.Test.count{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, U32.from_nat(1n+l), Pi.Here(t, w, 0n))), In.Z(Em.Ins.put(Sl.Ins.stuck(), U32.from_nat(1n+l), Pi.Here(t, w, 0n))), Seen(tr, Fi.Cls.r(z))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.mul{3n, Li.Ex.v{9n}}}, Li.Ex.add{Li.Ex.v{11n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{10n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{1n}}}}}}, Li.Hy{2n, Li.Ex.v{11n}, Li.Ex.k{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{8n}}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{9n}}, Li.Ex.v{5n}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{6n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{14n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{9n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{2n, Li.Ex.v{9n}}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{12n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{1n}}}}}}}}, Li.Hy{1n, Li.Ex.v{12n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{14n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{9n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{22n}, Li.Ex.mul{2n, Li.Ex.v{9n}}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{13n}, Li.Ex.k{1n}}}}}}}}, Li.Hy{1n, Li.Ex.v{13n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{11n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{96n}, Li.Ex.mul{10n, Li.Ex.v{9n}}}, Li.Ex.mul{3n, Li.Ex.v{10n}}}, Li.Ex.mul{2n, Li.Ex.v{14n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{7n}}}}, {==}, (In.ctor.of(Fi.Cls.r(z), Fi.Cls.o(z), l, t, w, a, Nt.Ins.if{Nt.Test.ctor{j}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm}, na, Fi.ctx(z, False{}, l, e, t, w, 0n, g, K.le.trans(l, 1n+l, e, K.le.succ(l, l, K.le.refl(l)), u), ({==}, K.le.of_zero(Nat.mul(24n, l)))), En.real(a, na, l, z, e, t, w, g, K.le.trans(l, 1n+l, e, K.le.succ(l, l, K.le.refl(l)), u), ha)), ({==}, (Fi.pay(z, l, e, t, w, g, K.le.trans(l, 1n+l, e, K.le.succ(l, l, K.le.refl(l)), u)), (Fi.gain.split(z, 1n+l, e2, e1), (In.arm.ctor(Fi.Cls.r(z), Fi.Cls.o(z), False{}, 1n+l, t, w, 0n, j, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Nt.Ins.if{Nt.Test.count{j, r}, Sl.Exp.seen(tr, Nt.Exp.loc{l}), Sl.Exp.any(), ch, Sl.Ins.stuck()}, cm, Nat.add(Seen(tr, Fi.Cls.r(z)), 1n+Fi.Cls.r(z)), Fi.ctx(z, False{}, 1n+l, e, t, w, 0n, g, u, ({==}, K.le.of_zero(Nat.mul(24n, 1n+l)))), seen.cheap(tr, l, Fi.Cls.r(z), St.loc.cheap(z, l, e, t, w, g, K.le.trans(l, 1n+l, e, K.le.succ(l, l, K.le.refl(l)), u)))), (In.arm.count(Fi.Cls.r(z), Fi.Cls.o(z), False{}, 1n+l, t, w, 0n, j, r, Sl.Exp.seen(tr, Nt.Exp.loc{l}), ch, Sl.Ins.stuck(), Nat.add(Seen(tr, Fi.Cls.r(z)), 1n+Fi.Cls.r(z)), Fi.ctx(z, False{}, 1n+l, e, t, w, 0n, g, u, ({==}, K.le.of_zero(Nat.mul(24n, 1n+l)))), seen.cheap(tr, l, Fi.Cls.r(z), St.loc.cheap(z, l, e, t, w, g, K.le.trans(l, 1n+l, e, K.le.succ(l, l, K.le.refl(l)), u))), few), (In.stuck(Fi.Cls.r(z), Fi.Cls.o(z), False{}, 1n+l, t, w, 0n, Unit{}, Fi.ctx(z, False{}, 1n+l, e, t, w, 0n, g, u, ({==}, K.le.of_zero(Nat.mul(24n, 1n+l))))), {==}))))))))))

# the same in Flat, with any bound that has room
def case.fits(rr: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, +z: Fi.Cls, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +a: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +na: Nat, +b: Nat, +b1: Nat, +b2: Nat, +room: {Nat.is_le(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Seen(Sl.Tree.named(j), Fi.Cls.r(z)))), Arm.cost(Sl.Tree.of(j, r), Sl.Fields.of(Nt.Special.of(j)), r, Fi.Cls.r(z))), Nat.add(b1, b2)), b) == True{} : Bool}, +few: Lt(r, 16n), +ha: En.Near(Ft.Wd(n, es, a), na, l, Fi.Cls.r(z)),
  +h1: Fi.Fits(rr, z, Nat.add(r, 1n+n), Arm.es(Arm.f(j, r), r, l, es), k, Arm.l(Arm.f(j, r), r, l), t, w, 0n, b1), h2: @+bs: List<&2, Fl.Block> -> @+u: Nat -> Fi.Fits(next(bs, u), z, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, 0n, Nat.add(b2, Fi.Load(bs)))) ->
  Fi.Fits(Fa.Flat.or(rr, next, ch => cm => Fl.Code.norm{a, Fl.Code.arm{Fl.Atom.loc{n}, j, r, ch, Fl.Code.stuck{}, cm}}), z, n, es, k, l, t, w, 0n, b):
  +c = Nat.add(Nat.add(Nat.add(96n, Nat.mul(10n, Fi.Cls.r(z))), Nat.mul(3n, na)), Nat.mul(2n, Seen(Sl.Tree.named(j), Fi.Cls.r(z))))
  +v = Arm.cost(Sl.Tree.of(j, r), Sl.Fields.of(Nt.Special.of(j)), r, Fi.Cls.r(z))
  Tw.or.fits(rr, next, ch => cm => Fl.Code.norm{a, Fl.Code.arm{Fl.Atom.loc{n}, j, r, ch, Fl.Code.stuck{}, cm}}, z, n, es, k, l, Nat.add(r, 1n+n), Arm.es(Arm.f(j, r), r, l, es), Arm.l(Arm.f(j, r), r, l), 1n+n, Con{Nt.Exp.loc{l}, es}, 1n+l, t, w, 0n, 0n, b, b1, b2, h1, h2,
    s1 => s2 => g1 => g2 => Fi.stuck.fits(z, False{}, l, t, w, 0n, s2, b, ({==}, K.le.of_zero(Nat.mul(24n, l))), Li.lin([By.Late(False{}, Fi.Cls.r(z), Fi.Cls.o(z)), s1, s2, b1, b2, na, Fi.Cls.r(z), v, b, Seen(Sl.Tree.named(j), Fi.Cls.r(z))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{96n}, Li.Ex.mul{10n, Li.Ex.v{6n}}}, Li.Ex.mul{3n, Li.Ex.v{5n}}}, Li.Ex.mul{2n, Li.Ex.v{9n}}}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.v{8n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{2n}}, Li.Ex.v{8n}, {==}, ({==}, (Fi.load.of(Sl.Gen{Sl.Ins.stuck(), 0n}, z, Arm.l(Arm.f(j, r), r, l), t, w, 0n, s1, b1, g1), (Fi.load.of(Sl.Gen{Sl.Ins.stuck(), 0n}, z, 1n+l, t, w, 0n, s2, Nat.add(b2, s1), g2), (room, {==})))))),
    d1 => d2 => s1 => s2 => g1 => g2 =>
      (%Equal.sym(Nt.Exp, En.At(1n+n, Con{Nt.Exp.loc{l}, es}, n), Nt.Exp.loc{l}, En.at.new(n, es, Nt.Exp.loc{l})) : Fi.Gen.fits(Sl.Gen.with(Sl.Gen.or3(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, _, 1n+l, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, env => m => Sl.Code.gen(d1, env, k, m)), Sl.Gen{Sl.Ins.stuck(), 0n}, Sl.Code.gen(d2, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), ch => co => cm => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, d2, Fl.Atom.loc{n}, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), _), ch, co, cm)), 24n, d => Sl.Ins.norm(Ft.Wd(n, es, a), d)), z, l, t, w, 0n, s2, b);
        Fi.gen.up(Sl.Gen.with(Sl.Gen.or3(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, Nt.Exp.loc{l}, 1n+l, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, env => m => Sl.Code.gen(d1, env, k, m)), Sl.Gen{Sl.Ins.stuck(), 0n}, Sl.Code.gen(d2, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), ch => co => cm => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, d2, Fl.Atom.loc{n}, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), Nt.Exp.loc{l}), ch, co, cm)), 24n, d => Sl.Ins.norm(Ft.Wd(n, es, a), d)), z, l, t, w, 0n, s2, Nat.add(c, Nat.add(Nat.add(v, b1), b2)), b,
          case.gen(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, Nt.Exp.loc{l}, 1n+l, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, env => m => Sl.Code.gen(d1, env, k, m)), Sl.Code.gen(d2, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, d2, Fl.Atom.loc{n}, j, r), Sl.Tree.named(j), z, l, t, w, j, r, Ft.Wd(n, es, a), na, s1, s2, Nat.add(v, b1), b2, few, ha,
            arm.fits(Sl.Tree.of(j, r), Sl.Fields.of(Nt.Special.of(j)), r, j, n, es, k, d1, z, l, t, w, s1, b1, (%Equal.sym(Nat, Nat.add(r, 0n), r, K.add.zero(r)) : {Nat.is_le(_, 16n) == True{} : Bool}; K.lt.weak(r, 16n, few) : {Nat.is_le(Nat.add(r, 0n), 16n) == True{} : Bool}), tree.ok(j, r), g1), g2),
          Li.lin([c, v, b1, b2, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}, {==}, (room, {==})))
        : Fi.Gen.fits(Sl.Gen.with(Sl.Gen.or3(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, En.At(1n+n, Con{Nt.Exp.loc{l}, es}, n), 1n+l, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, env => m => Sl.Code.gen(d1, env, k, m)), Sl.Gen{Sl.Ins.stuck(), 0n}, Sl.Code.gen(d2, Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), ch => co => cm => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), Fl.Code.stuck{}, d2, Fl.Atom.loc{n}, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), En.At(1n+n, Con{Nt.Exp.loc{l}, es}, n)), ch, co, cm)), 24n, d => Sl.Ins.norm(Ft.Wd(n, es, a), d)), z, l, t, w, 0n, s2, b)))

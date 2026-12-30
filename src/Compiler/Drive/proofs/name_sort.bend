# Drive: the constructors that are numbers for sure
# =================================================
#
# What Dr.Ctor.sort claims of a constructor that is not built is true.

import Base
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../../Shared/proofs/lin.bend as Li
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_names.bend as Tn
import ./val_kit.bend as K
import ./val_num.bend as N
import ./val_pack.bend as P

# Lists of one symbol and of two
# ------------------------------

def nil.use(-G: Cd.Val -> Type, -z: Cd.Val, h: R.Is(Some{Cd.Val.nil{}}, z), g: G(Cd.Val.nil{})) -> G(z):
  K.is.use(Cd.Val.nil{}, G, z, h, g)

def one.use(m: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -ys: Cd.Val, h: R.Is(Cd.Atom.vals.con(m, Some{Cd.Val.nil{}}), ys), f: @+y: Cd.Val -> @+a: R.Is(m, y) -> G(D.K.one(y))) -> G(ys):
  K.con.use(m, Some{Cd.Val.nil{}}, G, ys, h, y => z => a => b => nil.use(z2 => G(Cd.Val.con{y, z2}), z, b, f(y, a)))

def two.use(m: Maybe<&2, Cd.Val>, +n: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -ys: Cd.Val, h: R.Is(Cd.Atom.vals.con(m, Cd.Atom.vals.con(n, Some{Cd.Val.nil{}})), ys),
  f: @+y: Cd.Val -> @+a: R.Is(m, y) -> @+z: Cd.Val -> @+b: R.Is(n, z) -> G(Cd.Val.con{y, D.K.one(z)})) -> G(ys):
  K.con.use(m, Cd.Atom.vals.con(n, Some{Cd.Val.nil{}}), G, ys, h, y => z => a => b => one.use(n, z2 => G(Cd.Val.con{y, z2}), z, b, f(y, a)))

# Bools
# -----

# v is a Bool of K
def Bit(-v: Cd.Val) -> Data:
  Sigma<&2, &2, Bool, b => {D.K.bool(b) == v : Cd.Val}>

def label.bit(m: Maybe<&2, Bool>, +k: List<&2, Word(8n)>, -v: Cd.Val, e: {Pg.Program.unbit(k) == m : Maybe<&2, Bool>}, b: R.True(Maybe.is_some(&2, Bool, m)), h: R.Is(Some{D.K.ctor(k, Cd.Val.nil{})}, v)) -> Bit(v):
  match m:
    case Some{+c}:
      (c, (%P.unbit.name(k, c, e) : {D.K.ctor(_, Cd.Val.nil{}) == v : Cd.Val}; K.some.inj(Cd.Val, D.K.ctor(k, Cd.Val.nil{}), v, h)))
    case None{}:
      K.ff(Bit(v), b)

# a constant that is a Bool
def val.bit(u: Fl.Val, -kd: List<&2, Cd.Def>, -v: Cd.Val, b: R.True(Dr.Val.is_bool(u)), h: R.Is(D.Imm.den(kd, u), v)) -> Bit(v):
  match u:
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      label.bit(Pg.Program.unbit(k), k, v, {==}, b, h)
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      K.ff(Bit(v), b)
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      K.ff(Bit(v), b)
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      K.ff(Bit(v), b)
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      K.ff(Bit(v), b)
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      K.ff(Bit(v), b)
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      K.ff(Bit(v), b)
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      K.ff(Bit(v), b)
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      K.ff(Bit(v), b)
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      K.ff(Bit(v), b)
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      K.ff(Bit(v), b)
    case Fl.Val.ctor{_, Fl.Val.con{_, _}}:
      K.ff(Bit(v), b)
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      K.ff(Bit(v), b)
    case Fl.Val.lab{_}:
      K.ff(Bit(v), b)
    case Fl.Val.rfl{}:
      K.ff(Bit(v), b)
    case Fl.Val.opq{}:
      K.ff(Bit(v), b)
    case Fl.Val.tup{_, _, _}:
      K.ff(Bit(v), b)
    case Fl.Val.nat{_}:
      K.ff(Bit(v), b)
    case Fl.Val.u32{_}:
      K.ff(Bit(v), b)
    case Fl.Val.word{_, _}:
      K.ff(Bit(v), b)
    case Fl.Val.odd{_}:
      K.ff(Bit(v), b)
    case Fl.Val.fun{_, _}:
      K.ff(Bit(v), b)
    case Fl.Val.exp{_, _}:
      K.ff(Bit(v), b)
    case Fl.Val.nil{}:
      K.ff(Bit(v), b)
    case Fl.Val.con{_, _}:
      K.ff(Bit(v), b)

def pick.bit(c: Bool, +u: Fl.Val, +w: Fl.Val, -kd: List<&2, Cd.Def>, -r: D.Rho(), -v: Cd.Val, b: R.True(Bool.and(Dr.Val.is_bool(u), Dr.Val.is_bool(w))),
  h: R.Is(D.Sym.den(kd, r, R.K.pick(c, Dr.Sym.imm{u}, Dr.Sym.imm{w})), v)) -> Bit(v):
  match c:
    case True{}:
      val.bit(u, kd, v, K.and.l(Dr.Val.is_bool(u), Dr.Val.is_bool(w), b), h)
    case False{}:
      val.bit(w, kd, v, K.and.r(Dr.Val.is_bool(u), Dr.Val.is_bool(w), b), h)

def known.bit(-o: Nt.Rel, -a: Dr.Sym, -b0: Dr.Sym, +u: Fl.Val, +w: Fl.Val, -E: D.Env, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, b: R.True(Bool.and(Dr.Val.is_bool(u), Dr.Val.is_bool(w))),
  h: R.Known(Dr.Node.pick{o, a, b0, Dr.Sym.imm{u}, Dr.Sym.imm{w}}, E, env, r, v)) -> Bit(v):
  (_, h1) = h
  (_, h2) = h1
  (c, h3) = h2
  (_, h4) = h3
  (_, h5) = h4
  (_, h6) = h5
  (d, _) = h6
  pick.bit(c, u, w, D.Env.defs(E), r, v, b, d)

# what Dr.Look.is_bool says of a symbol
def look.bit(l: Dr.Look, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, b: R.True(Dr.Look.is_bool(l)), h: T.Look.is(l, s, x, env, r, v)) -> Bit(v):
  match l:
    case Dr.Look.imm{+u}:
      val.bit(u, R.Cx.defs(x), v, b, h)
    case Dr.Look.con{_, _}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.pick{+o, +a, +b0, Dr.Sym.imm{+u}, Dr.Sym.imm{+w}}, +so, +up}}:
      (_, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (k, _) = h4
      known.bit(o, a, b0, u, w, R.Cx.env(x), env, r, v, b, k)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pick{_, _, _, Dr.Sym.imm{_}, Dr.Sym.nam{_}}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pick{_, _, _, Dr.Sym.imm{_}, Dr.Sym.con{_, _}}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pick{_, _, _, Dr.Sym.nam{_}, _}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pick{_, _, _, Dr.Sym.con{_, _}, _}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.any{}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.tup{_, _, _}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.row{_}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.ctor{_, _}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.norm{_}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.view{_, _}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.two{_, _, _}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.fun{_, _, _}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pap{_, _, _}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.exp{_, _}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.part{_, _, _}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.rest{_, _}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.tail{_, _, _}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.open{_}, _, _}}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.prim{_, _, _}, _, _}}:
      K.ff(Bit(v), b)

# Kinds
# -----

# what a sort says of the value v alone, wherever it is
def Says(so: Dr.Sort, -v: Cd.Val) -> Data:
  match so:
    case Dr.Sort.num{t}:
      Sigma<&2, &2, Nt.Number, z => R.P2({v == D.K.num(z) : Cd.Val}, N.Of(z, t))>
    case _:
      Unit

def sorted.kind(so: Dr.Sort, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -env: Fl.Val, -v: Cd.Val, h: R.Sorted(so, at, x, i, env, v)) -> Says(so, v):
  match so:
    case Dr.Sort.num{_}:
      (z, h1) = h
      (e, h2) = h1
      (k, _) = h2
      (z, (e, k))
    case Dr.Sort.any{}:
      Unit{}
    case Dr.Sort.free{}:
      Unit{}
    case Dr.Sort.data{}:
      Unit{}

def imm.kind(u: Fl.Val, -kd: List<&2, Cd.Def>, -v: Cd.Val, h: R.Is(D.Imm.den(kd, u), v)) -> Says(Dr.Val.sort(Fl.Val.number(u)), v):
  match u:
    case Fl.Val.nat{+n}:
      (Nt.Number.nat{n}, (Equal.sym(Cd.Val, D.K.nat(n), v, K.some.inj(Cd.Val, D.K.nat(n), v, h)), {==}))
    case Fl.Val.u32{+a}:
      (Nt.Number.u32{a}, (Equal.sym(Cd.Val, D.K.u32(a), v, K.some.inj(Cd.Val, D.K.u32(a), v, h)), {==}))
    case Fl.Val.word{+n, +w}:
      (Nt.Number.word{n, w}, (Equal.sym(Cd.Val, D.K.word(n, w), v, K.some.inj(Cd.Val, D.K.word(n, w), v, h)), N.nat.same(n)))
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def look.kind(l: Dr.Look, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: T.Look.is(l, s, x, env, r, v)) -> Says(Dr.Look.sort(l), v):
  match l:
    case Dr.Look.imm{+u}:
      imm.kind(u, R.Cx.defs(x), v, h)
    case Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{+i, Dr.Ent{+at, +nd, +so, +up}}:
      (_, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (g, _) = h5
      sorted.kind(so, at, x, i, env, v, g)

# Numbers
# -------

def double.lt(i: Nat, m: Nat, h: R.True(Nat.is_lt(i, m))) -> R.True(Nat.is_le(2n+Nat.double(i), Nat.double(m))):
  match i m:
    case 0n 0n:
      K.ff(R.True(Nat.is_le(2n, 0n)), h)
    case 0n 1n+q:
      Li.le.zero(Nat.double(q))
    case 1n+p 0n:
      K.ff(R.True(Nat.is_le(4n+Nat.double(p), 0n)), h)
    case 1n+p 1n+q:
      double.lt(p, q, h)

# the name m, which comes after the name i, can count one more
def few.succ(+n: Nat, -x: R.Cx, +i: Nat, +m: Nat, h: R.Few(Nt.Number.nat{n}, x, i), l: R.True(Nat.is_lt(i, m))) -> R.Few(Nt.Number.nat{1n+n}, x, m):
  (+w, a) = h
  (e, g) = a
  (w, (e, Li.lin([w, Nat.double(n), Nat.double(i), Nat.double(m)], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
    Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, {==}, (g, double.lt(i, m, l), {==}))))

def Succ(-z: Nt.Number, -x: R.Cx, -i: Nat, -m: Nat, -env: Fl.Val) -> Type:
  @f: R.Few(z, x, i) -> R.Sorted(Dr.Sort.num{Nt.Num.nat{}}, None{}, x, m, env, D.K.ctor(Nt.Name.succ(), D.K.one(D.K.num(z))))

def succ.of(z: Nt.Number, k: N.Of(z, Nt.Num.nat{}), -x: R.Cx, +i: Nat, +m: Nat, -env: Fl.Val, l: R.True(Nat.is_lt(i, m))) -> Succ(z, x, i, m, env):
  N.nat.use(z, k, z2 => Succ(z2, x, i, m, env), n => f => (Nt.Number.nat{1n+n}, ({==}, ({==}, (Unit{}, few.succ(n, x, i, m, f, l))))))

# Succ of a Nat
def sort.nat(so: Dr.Sort, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, +i: Nat, +m: Nat, -env: Fl.Val, -y: Cd.Val, l: R.True(Nat.is_lt(i, m)), h: R.Sorted(so, at, x, i, env, y)) ->
  R.Sorted(Dr.Ctor.sort.nat(so), None{}, x, m, env, D.K.ctor(Nt.Name.succ(), D.K.one(y))):
  match so:
    case Dr.Sort.any{}:
      Unit{}
    case Dr.Sort.free{}:
      Unit{}
    case Dr.Sort.data{}:
      Unit{}
    case Dr.Sort.num{Nt.Num.u32{}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{_}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.nat{}}:
      (+z, h1) = h
      (e, h2) = h1
      (k, h3) = h2
      (_, f) = h3
      %Equal.sym(Cd.Val, y, D.K.num(z), e) : R.Sorted(Dr.Sort.num{Nt.Num.nat{}}, None{}, x, m, env, D.K.ctor(Nt.Name.succ(), D.K.one(_)))
      succ.of(z, k, x, i, m, env, l)(f)

# the U32 of a Word
def sort.u32(so: Dr.Sort, -x: R.Cx, -m: Nat, -env: Fl.Val, -y: Cd.Val, h: Says(so, y)) ->
  R.Sorted(Dr.Ctor.sort.u32(so), None{}, x, m, env, D.K.ctor(Nt.Name.u32(), D.K.one(y))):
  match so:
    case Dr.Sort.any{}:
      Unit{}
    case Dr.Sort.free{}:
      Unit{}
    case Dr.Sort.data{}:
      Unit{}
    case Dr.Sort.num{Nt.Num.u32{}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.nat{}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{32n}}:
      (+z, h1) = h
      (e, k) = h1
      %Equal.sym(Cd.Val, y, D.K.num(z), e) : R.Sorted(Dr.Sort.num{Nt.Num.u32{}}, None{}, x, m, env, D.K.ctor(Nt.Name.u32(), D.K.one(_)))
      N.word.use(32n, z, k, z2 => R.Sorted(Dr.Sort.num{Nt.Num.u32{}}, None{}, x, m, env, D.K.ctor(Nt.Name.u32(), D.K.one(D.K.num(z2)))), w => (Nt.Number.u32{U32{w}}, ({==}, ({==}, (Unit{}, Unit{})))))
    case Dr.Sort.num{Nt.Num.word{0n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{1n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{2n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{3n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{4n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{5n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{6n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{7n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{8n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{9n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{10n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{11n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{12n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{13n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{14n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{15n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{16n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{17n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{18n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{19n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{20n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{21n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{22n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{23n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{24n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{25n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{26n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{27n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{28n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{29n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{30n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{31n}}:
      Unit{}
    case Dr.Sort.num{Nt.Num.word{33n+_}}:
      Unit{}

def word.if(small: Bool, +n: Nat, +z: Nt.Number, k: N.Of(z, Nt.Num.word{n}), -x: R.Cx, -m: Nat, -env: Fl.Val, -y: Cd.Val, b: Bit(y)) ->
  R.Sorted(Dr.Sort.when(small, Dr.Sort.num{Nt.Num.word{1n+n}}), None{}, x, m, env, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{y, D.K.one(D.K.num(z))})):
  match small:
    case False{}:
      Unit{}
    case True{}:
      (+c, e) = b
      %e : R.Sorted(Dr.Sort.num{Nt.Num.word{1n+n}}, None{}, x, m, env, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{_, D.K.one(D.K.num(z))}))
      N.word.use(n, z, k, z2 => R.Sorted(Dr.Sort.num{Nt.Num.word{1n+n}}, None{}, x, m, env, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{D.K.bool(c), D.K.one(D.K.num(z2))})),
        w => (Nt.Number.word{1n+n, WCon{c, w}}, ({==}, (N.nat.same(n), (Unit{}, Unit{})))))

# a Word of one bit more
def sort.word(bit: Bool, so: Dr.Sort, -x: R.Cx, -m: Nat, -env: Fl.Val, -y: Cd.Val, -z: Cd.Val, b: @e: R.True(bit) -> Bit(y), h: Says(so, z)) ->
  R.Sorted(Dr.Ctor.sort.word(bit, so), None{}, x, m, env, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{y, D.K.one(z)})):
  match bit so:
    case True{} Dr.Sort.num{Nt.Num.word{+n}}:
      (+z0, h1) = h
      (e, k) = h1
      %Equal.sym(Cd.Val, z, D.K.num(z0), e) : R.Sorted(Dr.Ctor.sort.word(True{}, Dr.Sort.num{Nt.Num.word{n}}), None{}, x, m, env, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{y, D.K.one(_)}))
      word.if(Nat.is_lt(n, 32n), n, z0, k, x, m, env, y, b({==}))
    case True{} Dr.Sort.any{}:
      Unit{}
    case True{} Dr.Sort.free{}:
      Unit{}
    case True{} Dr.Sort.data{}:
      Unit{}
    case True{} Dr.Sort.num{Nt.Num.nat{}}:
      Unit{}
    case True{} Dr.Sort.num{Nt.Num.u32{}}:
      Unit{}
    case False{} _:
      Unit{}

# Constructors
# ------------

# Succ of the symbol p, which stands for y
def succ.sort(l: Dr.Look, -p: Dr.Sym, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), -y: Cd.Val, h: T.Look.is(l, p, x, env, r, y)) ->
  R.Sorted(Dr.Ctor.sort.succ(l), None{}, x, D.Rho.length(r), env, D.K.ctor(Nt.Name.succ(), D.K.one(y))):
  match l:
    case Dr.Look.imm{_}:
      Unit{}
    case Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{+i, Dr.Ent{+at, +nd, +so, +up}}:
      (_, h1) = h
      (q, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (s, _) = h5
      sort.nat(so, at, x, i, D.Rho.length(r), env, y, Tn.length.at(r, i, y, q), s)

# the claim for the constructor k of the label s with the fields as, which stand for ys
def Claim(s: Nt.Special, as: List<&2, Dr.Sym>, +t: Dr.Tab, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -k: List<&2, Word(8n)>, -ys: Cd.Val) -> Data:
  R.Sorted(Dr.Ctor.sort(s, as, t), None{}, x, D.Rho.length(r), env, D.K.ctor(k, ys))

def claim.succ(+p: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +k: List<&2, Word(8n)>, e: P.Named(Nt.Special.succ{}, k), -ys: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, [p]), ys)) ->
  Claim(Nt.Special.succ{}, [p], t, x, env, r, k, ys):
  %Equal.sym(List<&2, Word(8n)>, k, Nt.Name.succ(), e) : Claim(Nt.Special.succ{}, [p], t, x, env, r, _, ys)
  one.use(D.Sym.den(R.Cx.defs(x), r, p), zs => Claim(Nt.Special.succ{}, [p], t, x, env, r, Nt.Name.succ(), zs), ys, d,
    y => a => succ.sort(Dr.Tab.look(t, p), p, x, env, r, y, Tn.look(p, t, x, env, r, h, y, a)))

def claim.u32(+p: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +k: List<&2, Word(8n)>, e: P.Named(Nt.Special.u32{}, k), -ys: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, [p]), ys)) ->
  Claim(Nt.Special.u32{}, [p], t, x, env, r, k, ys):
  %Equal.sym(List<&2, Word(8n)>, k, Nt.Name.u32(), e) : Claim(Nt.Special.u32{}, [p], t, x, env, r, _, ys)
  one.use(D.Sym.den(R.Cx.defs(x), r, p), zs => Claim(Nt.Special.u32{}, [p], t, x, env, r, Nt.Name.u32(), zs), ys, d,
    y => a => sort.u32(Dr.Look.sort(Dr.Tab.look(t, p)), x, D.Rho.length(r), env, y, look.kind(Dr.Tab.look(t, p), p, x, env, r, y, Tn.look(p, t, x, env, r, h, y, a))))

def claim.word(+b: Dr.Sym, +p: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +k: List<&2, Word(8n)>, e: P.Named(Nt.Special.wcon{}, k), -ys: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, [b, p]), ys)) ->
  Claim(Nt.Special.wcon{}, [b, p], t, x, env, r, k, ys):
  %Equal.sym(List<&2, Word(8n)>, k, Pg.Program.name.wcon(), e) : Claim(Nt.Special.wcon{}, [b, p], t, x, env, r, _, ys)
  two.use(D.Sym.den(R.Cx.defs(x), r, b), D.Sym.den(R.Cx.defs(x), r, p), zs => Claim(Nt.Special.wcon{}, [b, p], t, x, env, r, Pg.Program.name.wcon(), zs), ys, d,
    y => a => z => c => sort.word(Dr.Look.is_bool(Dr.Tab.look(t, b)), Dr.Look.sort(Dr.Tab.look(t, p)), x, D.Rho.length(r), env, y, z,
      g => look.bit(Dr.Tab.look(t, b), b, x, env, r, y, g, Tn.look(b, t, x, env, r, h, y, a)), look.kind(Dr.Tab.look(t, p), p, x, env, r, z, Tn.look(p, t, x, env, r, h, z, c))))

# what Dr.Ctor.sort claims is true
def ctor.claim(s: Nt.Special, as: List<&2, Dr.Sym>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +k: List<&2, Word(8n)>, e: P.Named(s, k), -ys: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, as), ys)) ->
  Claim(s, as, t, x, env, r, k, ys):
  match s as:
    case Nt.Special.succ{} Con{+p, Nil{}}:
      claim.succ(p, t, x, env, r, h, k, e, ys, d)
    case Nt.Special.wcon{} Con{+b, Con{+p, Nil{}}}:
      claim.word(b, p, t, x, env, r, h, k, e, ys, d)
    case Nt.Special.u32{} Con{+p, Nil{}}:
      claim.u32(p, t, x, env, r, h, k, e, ys, d)
    case Nt.Special.succ{} Nil{}:
      Unit{}
    case Nt.Special.succ{} Con{_, Con{_, _}}:
      Unit{}
    case Nt.Special.wcon{} Nil{}:
      Unit{}
    case Nt.Special.wcon{} Con{_, Nil{}}:
      Unit{}
    case Nt.Special.wcon{} Con{_, Con{_, Con{_, _}}}:
      Unit{}
    case Nt.Special.u32{} Nil{}:
      Unit{}
    case Nt.Special.u32{} Con{_, Con{_, _}}:
      Unit{}
    case Nt.Special.zero{} _:
      Unit{}
    case Nt.Special.wnil{} _:
      Unit{}
    case Nt.Special.none{} _:
      Unit{}

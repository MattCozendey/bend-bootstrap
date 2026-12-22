# Drive: the constructors that are numbers for sure
# =================================================
#
# What Dr.Ctor.sort claims of a constructor that is not built is true.

import Base
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Naive/proofs/lin.bend as Li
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

def two.use(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -ys: Cd.Val, h: R.Is(Cd.Atom.vals.con(m, Cd.Atom.vals.con(n, Some{Cd.Val.nil{}})), ys),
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

# Succ of a Nat
def sort.nat(so: Dr.Sort, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, +i: Nat, +m: Nat, -env: Fl.Val, -y: Cd.Val, l: R.True(Nat.is_lt(i, m)), h: R.Sorted(so, at, x, i, env, y)) ->
  R.Sorted(Dr.Ctor.sort.nat(so), None{}, x, m, env, D.K.ctor(Nt.Name.succ(), D.K.one(y))):
  ?TODO

# the U32 of a Word
def sort.u32(so: Dr.Sort, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -m: Nat, -env: Fl.Val, -y: Cd.Val, h: R.Sorted(so, at, x, i, env, y)) ->
  R.Sorted(Dr.Ctor.sort.u32(so), None{}, x, m, env, D.K.ctor(Nt.Name.u32(), D.K.one(y))):
  ?TODO

# a Word of one bit more
def sort.word(bit: Bool, so: Dr.Sort, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -m: Nat, -env: Fl.Val, -y: Cd.Val, -z: Cd.Val, b: @e: R.True(bit) -> Bit(y), h: R.Sorted(so, at, x, i, env, z)) ->
  R.Sorted(Dr.Ctor.sort.word(bit, so), None{}, x, m, env, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{y, D.K.one(z)})):
  ?TODO

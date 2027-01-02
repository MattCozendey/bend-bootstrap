# Drive: the constructors that are numbers for sure
# =================================================
#
# What Dr.Ctor.sort claims of a constructor that is not built is true.

import Base
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/lin.bend as L
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_names.bend as Tn
import ./val_kit.bend as K
import ./val_num.bend as N
import ./val_pack.bend as P
import ../../../Shared/proofs/split.bend as By

# Lists of one symbol and of two
# ------------------------------

def one.use(m: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -ys: Cd.Val, h: R.Is(Cd.Atom.vals.con(m, Some{Cd.Val.nil{}}), ys), f: @+y: Cd.Val -> @+a: R.Is(m, y) -> G(D.K.one(y))) -> G(ys):
  K.con.use(m, Some{Cd.Val.nil{}}, G, ys, h, y => z => a => b => K.is.use(Cd.Val.nil{}, z2 => G(Cd.Val.con{y, z2}), z, b, f(y, a)))

def two.use(m: Maybe<&2, Cd.Val>, +n: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -ys: Cd.Val, h: R.Is(Cd.Atom.vals.con(m, Cd.Atom.vals.con(n, Some{Cd.Val.nil{}})), ys),
  f: @+y: Cd.Val -> @+a: R.Is(m, y) -> @+z: Cd.Val -> @+b: R.Is(n, z) -> G(Cd.Val.con{y, D.K.one(z)})) -> G(ys):
  K.con.use(m, Cd.Atom.vals.con(n, Some{Cd.Val.nil{}}), G, ys, h, y => z => a => b => one.use(n, z2 => G(Cd.Val.con{y, z2}), z, b, f(y, a)))

# Bools
# -----

# v is a Bool of K
def Bit(-v: Cd.Val) -> Data:
  Sigma<&2, &2, Bool, b => {D.K.bool(b) == v : Cd.Val}>

# a constant that is a Bool
def val.bit(u: Fl.Val, -kd: List<&2, Cd.Def>, -v: Cd.Val, b: R.True(Dr.Val.is_bool(u)), h: R.Is(D.Imm.den(kd, u), v)) -> Bit(v):
  match u:
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      By.maybe.of(Bool, Pg.Program.unbit(k), m => @b2: R.True(Maybe.is_some(&2, Bool, m)) -> Bit(v), e => b2 => K.ff(Bit(v), b2), +c => e => b2 => (c, (%P.unbit.name(k, c, e) : {D.K.ctor(_, Cd.Val.nil{}) == v : Cd.Val}; K.some.inj(Cd.Val, D.K.ctor(k, Cd.Val.nil{}), v, h))))(b)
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

# what Dr.Look.is_bool says of a symbol
def look.bit(l: Dr.Look, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, +b: R.True(Dr.Look.is_bool(l)), h: T.Look.is(l, s, x, env, r, v)) -> Bit(v):
  match l:
    case Dr.Look.imm{+u}:
      val.bit(u, R.Cx.defs(x), v, b, h)
    case Dr.Look.con{_, _}:
      K.ff(Bit(v), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pick{+o, +a, +b0, Dr.Sym.imm{+u}, Dr.Sym.imm{+w}}, _, _}}:
      (_, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (k, _) = h4
      (_, h12) = k
      (_, h22) = h12
      (c, h32) = h22
      (_, h42) = h32
      (_, h5) = h42
      (_, h6) = h5
      (d, _) = h6
      By.bool(c, c2 => @h7: R.Is(D.Sym.den(D.Env.defs(R.Cx.env(x)), r, R.K.pick(c2, Dr.Sym.imm{u}, Dr.Sym.imm{w})), v) -> Bit(v), h7 => val.bit(u, D.Env.defs(R.Cx.env(x)), v, K.and.l(Dr.Val.is_bool(u), Dr.Val.is_bool(w), b), h7), h7 => val.bit(w, D.Env.defs(R.Cx.env(x)), v, K.and.r(Dr.Val.is_bool(u), Dr.Val.is_bool(w), b), h7))(d)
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

def look.kind(l: Dr.Look, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: T.Look.is(l, s, x, env, r, v)) -> Says(Dr.Look.sort(l), v):
  match l:
    case Dr.Look.imm{+u}:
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
    case Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{+i, Dr.Ent{+at, _, +so, _}}:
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
      Kt.le.of_zero(Nat.double(q))
    case 1n+p 0n:
      K.ff(R.True(Nat.is_le(4n+Nat.double(p), 0n)), h)
    case 1n+p 1n+q:
      double.lt(p, q, h)

def Succ(-z: Nt.Number, -x: R.Cx, -i: Nat, -m: Nat, -env: Fl.Val) -> Type:
  @f: R.Few(z, x, i) -> R.Sorted(Dr.Sort.num{Nt.Num.nat{}}, None{}, x, m, env, D.K.ctor(Nt.Name.succ(), D.K.one(D.K.num(z))))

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

# the claim for the constructor k of the label s with the fields as, which stand for ys
def Claim(s: Nt.Special, as: List<&2, Dr.Sym>, +t: Dr.Tab, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -k: List<&2, Word(8n)>, -ys: Cd.Val) -> Data:
  R.Sorted(Dr.Ctor.sort(s, as, t), None{}, x, D.Rho.length(r), env, D.K.ctor(k, ys))

# what Dr.Ctor.sort claims is true
def ctor.claim(s: Nt.Special, as: List<&2, Dr.Sym>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +k: List<&2, Word(8n)>, e: P.Named(s, k), -ys: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, as), ys)) ->
  Claim(s, as, t, x, env, r, k, ys):
  match s as:
    case Nt.Special.succ{} Con{+p, Nil{}}:
      %Equal.sym(List<&2, Word(8n)>, k, Nt.Name.succ(), e) : Claim(Nt.Special.succ{}, [p], t, x, env, r, _, ys)
      one.use(D.Sym.den(R.Cx.defs(x), r, p), zs => Claim(Nt.Special.succ{}, [p], t, x, env, r, Nt.Name.succ(), zs), ys, d, y => a => {\{Dr.Look.imm: _ => h7 => Unit{}; \{Dr.Look.con: _ => _ => h7 => Unit{}; \{Dr.Look.nam: +i => \{Dr.Ent: +at => _ => +so => _ => \{Tuple: _ => \{Tuple: q => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: s2 => _ => {\{Dr.Sort.any: h6 => Unit{}; \{Dr.Sort.free: h6 => Unit{}; \{Dr.Sort.data: h6 => Unit{}; \{Dr.Sort.num: \{Nt.Num.u32: h6 => Unit{}; \{Nt.Num.word: _ => h6 => Unit{}; \{Nt.Num.nat: \{Tuple: +z => \{Tuple: e3 => \{Tuple: k2 => \{Tuple: _ => f => (%Equal.sym(Cd.Val, y, D.K.num(z), e3) : R.Sorted(Dr.Sort.num{Nt.Num.nat{}}, None{}, x, D.Rho.length(r), env, D.K.ctor(Nt.Name.succ(), D.K.one(_))); N.nat.use(z, k2, z2 => Succ(z2, x, i, D.Rho.length(r), env), n => f2 => (Nt.Number.nat{1n+n}, ({==}, ({==}, (Unit{}, {\{Tuple: +w => \{Tuple: e2 => g => (w, (e2, L.le([w, Nat.double(n), Nat.double(i), Nat.double(D.Rho.length(r))], [L.F{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, L.F{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}], L.P{L.C{2n}, L.V{1n}}, L.P{L.V{0n}, L.V{3n}}, (g, double.lt(i, D.Rho.length(r), Tn.length.at(r, i, y, q)), {==})))); \{}}; \{}} : @h22: R.Few(Nt.Number.nat{n}, x, i) -> R.Few(Nt.Number.nat{1n+n}, x, D.Rho.length(r))}(f2))))))(f)); \{}}; \{}}; \{}}; \{}}; \{}}}}; \{}}}}} : @so2: Dr.Sort -> @h6: R.Sorted(so2, at, x, i, env, y) -> R.Sorted(Dr.Ctor.sort.nat(so2), None{}, x, D.Rho.length(r), env, D.K.ctor(Nt.Name.succ(), D.K.one(y)))}(so, s2); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}}} : @l2: Dr.Look -> @h7: T.Look.is(l2, p, x, env, r, y) -> R.Sorted(Dr.Ctor.sort.succ(l2), None{}, x, D.Rho.length(r), env, D.K.ctor(Nt.Name.succ(), D.K.one(y)))}(Dr.Tab.look(t, p), Tn.look(p, t, x, env, r, h, y, a)))
    case Nt.Special.wcon{} Con{+b, Con{+p, Nil{}}}:
      %Equal.sym(List<&2, Word(8n)>, k, Pg.Program.name.wcon(), e) : Claim(Nt.Special.wcon{}, [b, p], t, x, env, r, _, ys)
      two.use(D.Sym.den(R.Cx.defs(x), r, b), D.Sym.den(R.Cx.defs(x), r, p), zs3 => Claim(Nt.Special.wcon{}, [b, p], t, x, env, r, Pg.Program.name.wcon(), zs3), ys, d, y3 => a3 => z3 => c => {\{True: \{Dr.Sort.num: \{Nt.Num.word: +n2 => b3 => \{Tuple: +z0 => \{Tuple: e32 => k22 => (%Equal.sym(Cd.Val, z3, D.K.num(z0), e32) : R.Sorted(Dr.Ctor.sort.word(True{}, Dr.Sort.num{Nt.Num.word{n2}}), None{}, x, D.Rho.length(r), env, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{y3, D.K.one(_)})); {\{False: b2 => Unit{}; \{True: \{Tuple: +c2 => e22 => (%e22 : R.Sorted(Dr.Sort.num{Nt.Num.word{1n+n2}}, None{}, x, D.Rho.length(r), env, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{_, D.K.one(D.K.num(z0))})); N.word.use(n2, z0, k22, z22 => R.Sorted(Dr.Sort.num{Nt.Num.word{1n+n2}}, None{}, x, D.Rho.length(r), env, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{D.K.bool(c2), D.K.one(D.K.num(z22))})), w2 => (Nt.Number.word{1n+n2, WCon{c2, w2}}, ({==}, (N.nat.same(n2), (Unit{}, Unit{})))))); \{}}; \{}}} : @small2: Bool -> @b2: Bit(y3) -> R.Sorted(Dr.Sort.when(small2, Dr.Sort.num{Nt.Num.word{1n+n2}}), None{}, x, D.Rho.length(r), env, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{y3, D.K.one(D.K.num(z0))}))}(Nat.is_lt(n2, 32n), b3({==}))); \{}}; \{}}; \{Nt.Num.nat: b3 => h2 => Unit{}; \{Nt.Num.u32: b3 => h2 => Unit{}; \{}}}}; \{Dr.Sort.any: b3 => h2 => Unit{}; \{Dr.Sort.free: b3 => h2 => Unit{}; \{Dr.Sort.data: b3 => h2 => Unit{}; \{}}}}}; \{False: _ => b3 => h2 => Unit{}; \{}}} : @bit2: Bool -> @so22: Dr.Sort -> @b3: (@e4: R.True(bit2) -> Bit(y3)) -> @h2: Says(so22, z3) -> R.Sorted(Dr.Ctor.sort.word(bit2, so22), None{}, x, D.Rho.length(r), env, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{y3, D.K.one(z3)}))}(Dr.Look.is_bool(Dr.Tab.look(t, b)), Dr.Look.sort(Dr.Tab.look(t, p)), g2 => look.bit(Dr.Tab.look(t, b), b, x, env, r, y3, g2, Tn.look(b, t, x, env, r, h, y3, a3)), look.kind(Dr.Tab.look(t, p), p, x, env, r, z3, Tn.look(p, t, x, env, r, h, z3, c))))
    case Nt.Special.u32{} Con{+p, Nil{}}:
      %Equal.sym(List<&2, Word(8n)>, k, Nt.Name.u32(), e) : Claim(Nt.Special.u32{}, [p], t, x, env, r, _, ys)
      one.use(D.Sym.den(R.Cx.defs(x), r, p), zs2 => Claim(Nt.Special.u32{}, [p], t, x, env, r, Nt.Name.u32(), zs2), ys, d, y2 => a2 => sort.u32(Dr.Look.sort(Dr.Tab.look(t, p)), x, D.Rho.length(r), env, y2, look.kind(Dr.Tab.look(t, p), p, x, env, r, y2, Tn.look(p, t, x, env, r, h, y2, a2))))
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

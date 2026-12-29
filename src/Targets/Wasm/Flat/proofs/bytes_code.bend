# flat: the plain code of a naive code has at most the bytes that the count says
# ===============================================================================
#
# An induction over the naive code. It holds in each class of functions: a block needs its code
# in all three.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Levels/impl.bend as Lv
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Link/proofs/locals.bend as Lc
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_piece.bend as Pi
import ./bytes_fits.bend as Fi
import ./bytes_flat.bend as Ft
import ./bytes_case.bend as Ca
import ./bytes_state.bend as Sa
import ./bytes_ends.bend as Ed
import ./bytes_hold.bend as Ho
import ./bytes_args.bend as Ar
import ./bytes_ways.bend as Wa

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Lt(a: Nat, b: Nat) -> Data:
  {Nat.is_lt(a, b) == True{} : Bool}

# Codes after a new cell
# ----------------------

# where there are new cells, the code makes a call soon (bytes.bend: Code.saves). m: how often it
# may pay for them before
def Calm(late: Bool, m: Nat) -> Data:
  match late:
    case False{}:
      Unit
    case True{}:
      Lt(m, 4n)

def calm.few(late: Bool, -m: Nat, h: Lt(m, 4n)) -> Calm(late, m):
  match late:
    case False{}:
      Unit{}
    case True{}:
      h

def calm.le(late: Bool, +m: Nat, +q: Nat, h: Calm(late, m), g: {Nat.is_le(q, m) == True{} : Bool}) -> Calm(late, q):
  match late:
    case False{}:
      Unit{}
    case True{}:
      K.le.lt(q, 4n, K.le.trans(1n+q, 1n+m, 4n, g, K.lt.le(m, 4n, h)))

# a pair or a constructor is never taken apart there
def calm.none(late: Bool, -l: Nat, +p: Nat, cs: Fi.Cells(late, l, p), h: Calm(late, 4n)) -> {p == 0n : Nat}:
  match late:
    case False{}:
      (e, _) = cs
      e
    case True{}:
      K.ff({p == 0n : Nat}, h)

def none(+l: Nat) -> Fi.Cells(False{}, l, 0n):
  ({==}, K.le.of_zero(Nat.mul(24n, l)))

# a code that ends at once
def ret.slim(d: Cd.Code, e: By.Ok(By.Code.is_ret(d))) -> By.Slim(d):
  match d:
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{+v}:
      K.ff(By.Slim(Cd.Code.lit{v}), e)
    case Cd.Code.eval{+a}:
      K.ff(By.Slim(Cd.Code.eval{a}), e)
    case Cd.Code.app{+q, +f, +x}:
      K.ff(By.Slim(Cd.Code.app{q, f, x}), e)
    case Cd.Code.apply{+q, +f, +x}:
      K.ff(By.Slim(Cd.Code.apply{q, f, x}), e)
    case Cd.Code.call{+j, +as}:
      K.ff(By.Slim(Cd.Code.call{j, as}), e)
    case Cd.Code.jump{+j}:
      K.ff(By.Slim(Cd.Code.jump{j}), e)
    case Cd.Code.push{+f, +as, +d}:
      K.ff(By.Slim(Cd.Code.push{f, as, d}), e)
    case Cd.Code.tup{+q, +a, +b, +d}:
      K.ff(By.Slim(Cd.Code.tup{q, a, b, d}), e)
    case Cd.Code.con{+a, +b, +d}:
      K.ff(By.Slim(Cd.Code.con{a, b, d}), e)
    case Cd.Code.clo{+q, +f, +as, +d}:
      K.ff(By.Slim(Cd.Code.clo{q, f, as, d}), e)
    case Cd.Code.exp{+f, +as, +d}:
      K.ff(By.Slim(Cd.Code.exp{f, as, d}), e)
    case Cd.Code.pap{+j, +q, +a, +d}:
      K.ff(By.Slim(Cd.Code.pap{j, q, a, d}), e)
    case Cd.Code.open{+a, +d}:
      K.ff(By.Slim(Cd.Code.open{a, d}), e)
    case Cd.Code.split{+q, +a, +d}:
      K.ff(By.Slim(Cd.Code.split{q, a, d}), e)
    case Cd.Code.unpair{+a, +d}:
      K.ff(By.Slim(Cd.Code.unpair{a, d}), e)
    case Cd.Code.data{+a, +d}:
      K.ff(By.Slim(Cd.Code.data{a, d}), e)
    case Cd.Code.mat{+a, +j, +h, +m}:
      K.ff(By.Slim(Cd.Code.mat{a, j, h, m}), e)
    case Cd.Code.case{+a, +j, +r, +h, +m}:
      K.ff(By.Slim(Cd.Code.case{a, j, r, h, m}), e)
    case Cd.Code.rfl{+a, +d}:
      K.ff(By.Slim(Cd.Code.rfl{a, d}), e)
    case Cd.Code.min{+a, +b}:
      K.ff(By.Slim(Cd.Code.min{a, b}), e)
    case Cd.Code.cut{+as, +d}:
      K.ff(By.Slim(Cd.Code.cut{as, d}), e)
    case Cd.Code.more{+a, +h, +m}:
      K.ff(By.Slim(Cd.Code.more{a, h, m}), e)
    case Cd.Code.stuck{}:
      K.ff(By.Slim(Cd.Code.stuck{}), e)

def ret.few(d: Cd.Code, e: By.Ok(By.Code.is_ret(d))) -> Lt(By.Code.saves(d), 4n):
  match d:
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{+v}:
      K.ff(Lt(By.Code.saves(Cd.Code.lit{v}), 4n), e)
    case Cd.Code.eval{+a}:
      K.ff(Lt(By.Code.saves(Cd.Code.eval{a}), 4n), e)
    case Cd.Code.app{+q, +f, +x}:
      K.ff(Lt(By.Code.saves(Cd.Code.app{q, f, x}), 4n), e)
    case Cd.Code.apply{+q, +f, +x}:
      K.ff(Lt(By.Code.saves(Cd.Code.apply{q, f, x}), 4n), e)
    case Cd.Code.call{+j, +as}:
      K.ff(Lt(By.Code.saves(Cd.Code.call{j, as}), 4n), e)
    case Cd.Code.jump{+j}:
      K.ff(Lt(By.Code.saves(Cd.Code.jump{j}), 4n), e)
    case Cd.Code.push{+f, +as, +d}:
      K.ff(Lt(By.Code.saves(Cd.Code.push{f, as, d}), 4n), e)
    case Cd.Code.tup{+q, +a, +b, +d}:
      K.ff(Lt(By.Code.saves(Cd.Code.tup{q, a, b, d}), 4n), e)
    case Cd.Code.con{+a, +b, +d}:
      K.ff(Lt(By.Code.saves(Cd.Code.con{a, b, d}), 4n), e)
    case Cd.Code.clo{+q, +f, +as, +d}:
      K.ff(Lt(By.Code.saves(Cd.Code.clo{q, f, as, d}), 4n), e)
    case Cd.Code.exp{+f, +as, +d}:
      K.ff(Lt(By.Code.saves(Cd.Code.exp{f, as, d}), 4n), e)
    case Cd.Code.pap{+j, +q, +a, +d}:
      K.ff(Lt(By.Code.saves(Cd.Code.pap{j, q, a, d}), 4n), e)
    case Cd.Code.open{+a, +d}:
      K.ff(Lt(By.Code.saves(Cd.Code.open{a, d}), 4n), e)
    case Cd.Code.split{+q, +a, +d}:
      K.ff(Lt(By.Code.saves(Cd.Code.split{q, a, d}), 4n), e)
    case Cd.Code.unpair{+a, +d}:
      K.ff(Lt(By.Code.saves(Cd.Code.unpair{a, d}), 4n), e)
    case Cd.Code.data{+a, +d}:
      K.ff(Lt(By.Code.saves(Cd.Code.data{a, d}), 4n), e)
    case Cd.Code.mat{+a, +j, +h, +m}:
      K.ff(Lt(By.Code.saves(Cd.Code.mat{a, j, h, m}), 4n), e)
    case Cd.Code.case{+a, +j, +r, +h, +m}:
      K.ff(Lt(By.Code.saves(Cd.Code.case{a, j, r, h, m}), 4n), e)
    case Cd.Code.rfl{+a, +d}:
      K.ff(Lt(By.Code.saves(Cd.Code.rfl{a, d}), 4n), e)
    case Cd.Code.min{+a, +b}:
      K.ff(Lt(By.Code.saves(Cd.Code.min{a, b}), 4n), e)
    case Cd.Code.cut{+as, +d}:
      K.ff(Lt(By.Code.saves(Cd.Code.cut{as, d}), 4n), e)
    case Cd.Code.more{+a, +h, +m}:
      K.ff(Lt(By.Code.saves(Cd.Code.more{a, h, m}), 4n), e)
    case Cd.Code.stuck{}:
      K.ff(Lt(By.Code.saves(Cd.Code.stuck{}), 4n), e)

def least.l(+a: Nat, +b: Nat, +c: Nat) -> {Nat.is_le(a, Nat.add(c, Nat.add(a, b))) == True{} : Bool}:
  Li.lin([a, b, c], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}, {==})

def least.r(+a: Nat, +b: Nat, +c: Nat) -> {Nat.is_le(b, Nat.add(c, Nat.add(a, b))) == True{} : Bool}:
  Li.lin([a, b, c], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}, {==})

def room(+r: Nat, few: Lt(r, 16n)) -> {Nat.is_le(Nat.add(r, 0n), 16n) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(r, 0n), r, K.add.zero(r)) : {Nat.is_le(_, 16n) == True{} : Bool}
  K.lt.weak(r, 16n, few)

# The induction
# -------------

# FACT: in a function of the class z, the code of c and its blocks have at most the cost of c.
# kn: what the count knows of the environment; k: the frame below, nk its price; bs: the blocks
# that are there already
def fits(c: Cd.Code, +o: Fa.Place, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +bs: List<&2, Fl.Block>, +u: Nat, +z: Fi.Cls, +k: Nt.Exp, +nk: Nat, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat,
  +slim: By.Slim(c), +st: Sa.Is(env, kn, n, es, l, Fi.Cls.r(z)), +hk: En.Near(k, nk, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), +calm: Calm(late, By.Code.saves(c))) ->
  Fi.Fits(Fa.Code.flat(c, o, env, n, bs, u), z, n, es, k, l, t, w, p, Nat.add(By.Code.cost(c, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), Fi.Load(bs))):
  match c:
    case Cd.Code.ret{+a}:
      Ed.give(z, late, l, t, w, p, Fi.Load(bs), Ft.Wd(n, es, Fa.Atom.flat(env, a)), k, By.Atom.price(a, kn, Fi.Cls.r(z)), nk, cs, Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), hk)
    case Cd.Code.lit{+v}:
      Ar.lit(v, z, late, n, es, k, l, t, w, p, nk, kn, Fi.Load(bs), cs, hk)
    case Cd.Code.eval{+a}:
      Ed.eval(z, late, l, t, w, p, Fi.Load(bs), Ft.Wd(n, es, Fa.Atom.flat(env, a)), k, By.Atom.price(a, kn, Fi.Cls.r(z)), nk, cs, Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), hk)
    case Cd.Code.app{+q, +f, +x}:
      Ed.app(z, late, l, t, w, p, Fi.Load(bs), q, Ft.Wd(n, es, Fa.Atom.flat(env, f)), Ft.Wd(n, es, Fa.Atom.flat(env, x)), k, By.Atom.price(f, kn, Fi.Cls.r(z)), nk, By.Atom.price(x, kn, Fi.Cls.r(z)), cs, Sa.atom.near(f, env, kn, n, es, l, Fi.Cls.r(z), st), Sa.atom.near(x, env, kn, n, es, l, Fi.Cls.r(z), st), hk)
    case Cd.Code.apply{+q, +f, +x}:
      Ed.apply(z, late, l, t, w, p, Fi.Load(bs), q, Ft.Wd(n, es, Fa.Atom.flat(env, f)), Ft.Wd(n, es, Fa.Atom.flat(env, x)), k, By.Atom.price(f, kn, Fi.Cls.r(z)), nk, By.Atom.price(x, kn, Fi.Cls.r(z)), cs, Sa.atom.near(f, env, kn, n, es, l, Fi.Cls.r(z), st), Sa.atom.near(x, env, kn, n, es, l, Fi.Cls.r(z), st), hk)
    case Cd.Code.call{+j, +as}:
      Ar.call(j, as, o, env, kn, z, late, n, es, k, l, t, w, p, nk, Fi.Load(bs), st, cs, hk)
    case Cd.Code.jump{+j}:
      Ed.jump0(z, late, l, t, w, p, Fi.Load(bs), Nt.Side.call{}, j, 0n, k, nk, cs, hk)
    case Cd.Code.push{+f, +as, +d}:
      (a1, a2) = slim
      (one, soon) = a1
      (+sf, sd) = a2
      Ho.push(as, f, o, bs, u, e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.small{}, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n, False{}, 2n, t2, w2, 0n, sf, st2, hk2, none(2n), Unit{}), e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.mid{}, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n, False{}, 2n, t2, w2, 0n, sf, st2, hk2, none(2n), Unit{}), e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.large{}, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 6n, False{}, 2n, t2, w2, 0n, sf, st2, hk2, none(2n), Unit{}), bs2 => u2 => Fa.Code.flat(d, o, env, n, bs2, u2), z, late, n, es, k, l, t, w, p, nk, By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), kn, 1n+Fi.Cls.r(z), True{}), kn, env, st, cs, hk,
        p1 => c1 => bs2 => u2 => fits(d, o, env, kn, n, es, bs2, u2, z, Nt.Exp.loc{l}, 1n+Fi.Cls.r(z), True{}, 1n+l, t, w, p1, sd, Sa.more(env, kn, n, es, l, 1n+l, Fi.Cls.r(z), Sa.next(l), st), En.near.loc(l, Fi.Cls.r(z)), c1, soon), one)
    case Cd.Code.tup{+q, +a, +b, +d}:
      Wa.tup(Fa.Code.flat(d, o, Fa.Env.level(env, n), 1n+n, bs, u), z, late, n, es, k, l, t, w, p, bs, cs, q, Fa.Atom.flat(env, a), Fa.Atom.flat(env, b), By.Atom.price(a, kn, Fi.Cls.r(z)), By.Atom.price(b, kn, Fi.Cls.r(z)), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), nk, True{}), Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), Sa.atom.near(b, env, kn, n, es, l, Fi.Cls.r(z), st), fits(d, o, Fa.Env.level(env, n), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), 1n+n, Con{Nt.Exp.loc{l}, es}, bs, u, z, k, nk, True{}, 1n+l, t, w, Nat.add(p, 16n), ret.slim(d, slim), Sa.loc(env, kn, n, es, l, Fi.Cls.r(z), st), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), Sa.next(l), hk), Ho.cells.more(late, l, p, cs), ret.few(d, slim)))
    case Cd.Code.con{+a, +b, +d}:
      Wa.con(Fa.Code.flat(d, o, Fa.Env.push(env, Fa.Sym.list{n, Fa.Env.sym(env, a), Fa.Env.sym(env, b)}), 1n+n, bs, u), z, late, n, es, k, l, t, w, p, bs, cs, Fa.Atom.flat(env, a), Fa.Atom.flat(env, b), By.Atom.price(a, kn, Fi.Cls.r(z)), By.Atom.price(b, kn, Fi.Cls.r(z)), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.list{By.Atom.know(a, kn), By.Atom.know(b, kn)}]), nk, False{}), Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), Sa.atom.near(b, env, kn, n, es, l, Fi.Cls.r(z), st), fits(d, o, Fa.Env.push(env, Fa.Sym.list{n, Fa.Env.sym(env, a), Fa.Env.sym(env, b)}), By.Env.with(kn, [By.Know.list{By.Atom.know(a, kn), By.Atom.know(b, kn)}]), 1n+n, Con{Nt.Exp.loc{l}, es}, bs, u, z, k, nk, False{}, 1n+l, t, w, 0n, slim, Sa.con(a, b, env, kn, n, es, l, Fi.Cls.r(z), st), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), Sa.next(l), hk), none(1n+l), Unit{}))
    case Cd.Code.clo{False{}, +f, +as, +d}:
      (a1, +sf) = slim
      (one, +isret) = a1
      Ho.live(as, f, o, bs, u, e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.small{}, Nt.Exp.loc{2n}, 2n, False{}, 3n, t2, w2, 0n, sf, st2, hk2, none(3n), Unit{}), e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.mid{}, Nt.Exp.loc{2n}, 2n, False{}, 3n, t2, w2, 0n, sf, st2, hk2, none(3n), Unit{}), e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.large{}, Nt.Exp.loc{2n}, 2n, False{}, 3n, t2, w2, 0n, sf, st2, hk2, none(3n), Unit{}), bs2 => u2 => a => n2 => Fa.Code.flat(d, o, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2), z, late, n, es, k, l, t, w, p, nk, d, kn, env, st, cs,
        v => hv => bs2 => u2 => fits(d, o, Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.imm{v}}), By.Env.with(kn, [By.Know.imm{}]), n, es, bs2, u2, z, k, nk, late, l, t, w, p, ret.slim(d, isret), Sa.imm(env, kn, n, es, l, Fi.Cls.r(z), v, hv, st), hk, cs, calm.few(late, By.Code.saves(d), ret.few(d, isret))),
        p1 => c1 => bs2 => u2 => fits(d, o, Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), 1n+n, Con{Nt.Exp.loc{l}, es}, bs2, u2, z, k, nk, True{}, 1n+l, t, w, p1, ret.slim(d, isret), Sa.loc(env, kn, n, es, l, Fi.Cls.r(z), st), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), Sa.next(l), hk), c1, calm.few(True{}, By.Code.saves(d), ret.few(d, isret))), one)
    case Cd.Code.clo{True{}, +f, +as, +d}:
      (a1, +sf) = slim
      (one, +isret) = a1
      Ho.dead(as, f, o, bs, u, e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.small{}, Nt.Exp.loc{2n}, 2n, False{}, 4n, t2, w2, 0n, sf, st2, hk2, none(4n), Unit{}), e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.mid{}, Nt.Exp.loc{2n}, 2n, False{}, 4n, t2, w2, 0n, sf, st2, hk2, none(4n), Unit{}), e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.large{}, Nt.Exp.loc{2n}, 2n, False{}, 4n, t2, w2, 0n, sf, st2, hk2, none(4n), Unit{}), bs2 => u2 => a => n2 => Fa.Code.flat(d, o, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2), z, late, n, es, k, l, t, w, p, nk, d, kn, env, st, cs,
        v => hv => bs2 => u2 => fits(d, o, Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.imm{v}}), By.Env.with(kn, [By.Know.imm{}]), n, es, bs2, u2, z, k, nk, late, l, t, w, p, ret.slim(d, isret), Sa.imm(env, kn, n, es, l, Fi.Cls.r(z), v, hv, st), hk, cs, calm.few(late, By.Code.saves(d), ret.few(d, isret))),
        p1 => c1 => bs2 => u2 => fits(d, o, Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), 1n+n, Con{Nt.Exp.loc{l}, es}, bs2, u2, z, k, nk, True{}, 1n+l, t, w, p1, ret.slim(d, isret), Sa.loc(env, kn, n, es, l, Fi.Cls.r(z), st), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), Sa.next(l), hk), c1, calm.few(True{}, By.Code.saves(d), ret.few(d, isret))), one)
    case Cd.Code.exp{+f, +as, +d}:
      (a1, +sf) = slim
      (one, +isret) = a1
      Ho.exp(as, f, o, bs, u, e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.small{}, Nt.Exp.loc{1n}, 2n, False{}, 2n, t2, w2, 0n, sf, st2, hk2, none(2n), Unit{}), e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.mid{}, Nt.Exp.loc{1n}, 2n, False{}, 2n, t2, w2, 0n, sf, st2, hk2, none(2n), Unit{}), e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.large{}, Nt.Exp.loc{1n}, 2n, False{}, 2n, t2, w2, 0n, sf, st2, hk2, none(2n), Unit{}), bs2 => u2 => a => n2 => Fa.Code.flat(d, o, Fa.Env.push(env, Fa.Sym.atom{a}), n2, bs2, u2), z, late, n, es, k, l, t, w, p, nk, d, kn, env, st, cs,
        v => hv => bs2 => u2 => fits(d, o, Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.imm{v}}), By.Env.with(kn, [By.Know.imm{}]), n, es, bs2, u2, z, k, nk, late, l, t, w, p, ret.slim(d, isret), Sa.imm(env, kn, n, es, l, Fi.Cls.r(z), v, hv, st), hk, cs, calm.few(late, By.Code.saves(d), ret.few(d, isret))),
        p1 => c1 => bs2 => u2 => fits(d, o, Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), 1n+n, Con{Nt.Exp.loc{l}, es}, bs2, u2, z, k, nk, True{}, 1n+l, t, w, p1, ret.slim(d, isret), Sa.loc(env, kn, n, es, l, Fi.Cls.r(z), st), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), Sa.next(l), hk), c1, calm.few(True{}, By.Code.saves(d), ret.few(d, isret))), one)
    case Cd.Code.pap{+j, +q, +a, +d}:
      Wa.pap(Fa.Code.flat(d, o, Fa.Env.level(env, n), 1n+n, bs, u), z, late, n, es, k, l, t, w, p, bs, cs, Fa.Fn.pap(j, q), Fa.Atom.flat(env, a), By.Atom.price(a, kn, Fi.Cls.r(z)), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), nk, True{}), Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), fits(d, o, Fa.Env.level(env, n), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), 1n+n, Con{Nt.Exp.loc{l}, es}, bs, u, z, k, nk, True{}, 1n+l, t, w, Nat.add(p, 16n), ret.slim(d, slim), Sa.loc(env, kn, n, es, l, Fi.Cls.r(z), st), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), Sa.next(l), hk), Ho.cells.more(late, l, p, cs), ret.few(d, slim)))
    case Cd.Code.open{+a, +d}:
      Wa.open(By.Atom.know(a, kn), Fa.Env.sym(env, a), z, late, n, es, k, l, t, w, p, bs, u, cs, Sa.atom.know(a, env, kn, n, es, l, Fi.Cls.r(z), st), d, o, env, kn, nk,
        ka => kb => x => y => f => g => fits(d, o, Fa.Env.push(Fa.Env.push(env, x), y), By.Env.with(kn, [ka, kb]), n, es, bs, u, z, k, nk, late, l, t, w, p, slim, Sa.parts(env, kn, n, es, l, Fi.Cls.r(z), ka, kb, x, y, f, g, st), hk, cs, calm.le(late, Nat.max(1n, By.Code.saves(d)), By.Code.saves(d), calm, Lc.max.r(1n, By.Code.saves(d)))),
        fits(d, o, Fa.Env.push(Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}), Fa.Sym.atom{Fl.Atom.loc{1n+n}}), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z)), By.Know.loc(Fi.Cls.r(z))]), 2n+n, Con{Nt.Exp.loc{1n+l}, Con{Nt.Exp.loc{l}, es}}, bs, u, z, k, nk, False{}, 2n+l, t, w, 0n, slim, Sa.open(env, kn, n, es, l, Fi.Cls.r(z), st), En.near.up(k, nk, l, 2n+l, Fi.Cls.r(z), K.le.succ(l, 1n+l, Sa.next(l)), hk), none(2n+l), Unit{}))
    case Cd.Code.split{+q, +a, +d}:
      %Equal.sym(Nat, p, 0n, calm.none(late, l, p, cs, calm)) : Fi.Fits(Fa.Code.flat(Cd.Code.split{q, a, d}, o, env, n, bs, u), z, n, es, k, l, t, w, _, Nat.add(By.Code.cost(Cd.Code.split{q, a, d}, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), Fi.Load(bs)))
      Wa.split(Fa.Code.flat(d, o, Fa.Env.levels(2n, n, env), 2n+n, bs, u), z, n, es, k, l, t, w, bs, u, q, Fa.Atom.flat(env, a), By.Atom.price(a, kn, Fi.Cls.r(z)), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.load(Fi.Cls.r(z)), By.Know.load(Fi.Cls.r(z))]), nk, False{}), Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), fits(d, o, Fa.Env.levels(2n, n, env), By.Env.with(kn, [By.Know.load(Fi.Cls.r(z)), By.Know.load(Fi.Cls.r(z))]), 2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, es}}, bs, u, z, k, nk, False{}, 1n+l, t, w, 0n, slim, Sa.split(env, kn, n, es, l, Fi.Cls.r(z), st), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), Sa.next(l), hk), none(1n+l), Unit{}))
    case Cd.Code.unpair{+a, +d}:
      %Equal.sym(Nat, p, 0n, calm.none(late, l, p, cs, calm)) : Fi.Fits(Fa.Code.flat(Cd.Code.unpair{a, d}, o, env, n, bs, u), z, n, es, k, l, t, w, _, Nat.add(By.Code.cost(Cd.Code.unpair{a, d}, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), Fi.Load(bs)))
      Wa.unpair(Fa.Code.flat(d, o, Fa.Env.levels(3n, n, env), 3n+n, bs, u), z, n, es, k, l, t, w, bs, u, Fa.Atom.flat(env, a), By.Atom.price(a, kn, Fi.Cls.r(z)), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z)), By.Know.load(Fi.Cls.r(z)), By.Know.load(Fi.Cls.r(z))]), nk, False{}), Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), fits(d, o, Fa.Env.levels(3n, n, env), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z)), By.Know.load(Fi.Cls.r(z)), By.Know.load(Fi.Cls.r(z))]), 3n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Con{Nt.Exp.loc{1n+l}, es}}}, bs, u, z, k, nk, False{}, 2n+l, t, w, 0n, slim, Sa.unpair(env, kn, n, es, l, Fi.Cls.r(z), st), En.near.up(k, nk, l, 2n+l, Fi.Cls.r(z), K.le.succ(l, 1n+l, Sa.next(l)), hk), none(2n+l), Unit{}))
    case Cd.Code.data{+a, +d}:
      Wa.data(Fa.Code.flat(d, o, env, n, bs, u), z, late, n, es, k, l, t, w, p, bs, u, cs, Fa.Atom.flat(env, a), By.Atom.price(a, kn, Fi.Cls.r(z)), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), fits(d, o, env, kn, n, es, bs, u, z, k, nk, late, l, t, w, p, slim, st, hk, cs, calm.le(late, 1n+By.Code.saves(d), By.Code.saves(d), calm, Sa.next(By.Code.saves(d)))))
    case Cd.Code.mat{+a, +j, +h, +m}:
      (sh, +sm) = slim
      Wa.mat(By.Atom.know(a, kn), Fa.Env.sym(env, a), z, late, n, es, k, l, t, w, p, bs, u, cs, j, Sa.atom.know(a, env, kn, n, es, l, Fi.Cls.r(z), st), Fa.Code.flat(h, o, env, n, bs, u), Fa.Code.flat(m, o, env, n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, env, n, bs2, u2), By.Code.cost(h, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), By.Code.cost(m, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late),
        fits(h, o, env, kn, n, es, bs, u, z, k, nk, late, l, t, w, p, sh, st, hk, cs, calm.le(late, Nat.add(2n, Nat.add(By.Code.saves(h), By.Code.saves(m))), By.Code.saves(h), calm, least.l(By.Code.saves(h), By.Code.saves(m), 2n))),
        fits(m, o, env, kn, n, es, bs, u, z, k, nk, late, l, t, w, p, sm, st, hk, cs, calm.le(late, Nat.add(2n, Nat.add(By.Code.saves(h), By.Code.saves(m))), By.Code.saves(m), calm, least.r(By.Code.saves(h), By.Code.saves(m), 2n))),
        bs2 => u2 => fits(m, o, env, kn, n, es, bs2, u2, z, k, nk, late, l, t, w, p, sm, st, hk, cs, calm.le(late, Nat.add(2n, Nat.add(By.Code.saves(h), By.Code.saves(m))), By.Code.saves(m), calm, least.r(By.Code.saves(h), By.Code.saves(m), 2n))))
    case Cd.Code.case{+a, +j, +r, +h, +m}:
      (+few, s2) = slim
      (sh, sm) = s2
      %Equal.sym(Nat, p, 0n, calm.none(late, l, p, cs, calm)) : Fi.Fits(Fa.Code.flat(Cd.Code.case{a, j, r, h, m}, o, env, n, bs, u), z, n, es, k, l, t, w, _, Nat.add(By.Code.cost(Cd.Code.case{a, j, r, h, m}, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), Fi.Load(bs)))
      Wa.ctor(Fa.Code.flat(h, o, Fa.Env.levels(r, 1n+n, env), Nat.add(r, 1n+n), bs, u), bs2 => u2 => Fa.Code.flat(m, o, env, 1n+n, bs2, u2), z, n, es, k, l, t, w, bs, u, Fa.Atom.flat(env, a), j, r, By.Atom.price(a, kn, Fi.Cls.r(z)), By.Code.cost(h, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, By.Loads.know(r, Fi.Cls.r(z))), nk, False{}), By.Code.cost(m, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, False{}), few, Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st),
        fits(h, o, Fa.Env.levels(r, 1n+n, env), By.Env.with(kn, By.Loads.know(r, Fi.Cls.r(z))), Nat.add(r, 1n+n), Ca.Arm.es(Ca.Arm.f(j, r), r, l, es), bs, u, z, k, nk, False{}, Ca.Arm.l(Ca.Arm.f(j, r), r, l), t, w, 0n, sh, Sa.arm(Ca.Arm.f(j, r), r, env, kn, n, es, l, Fi.Cls.r(z), room(r, few), st), En.near.up(k, nk, l, Ca.Arm.l(Ca.Arm.f(j, r), r, l), Fi.Cls.r(z), K.le.trans(l, 1n+l, Ca.Arm.l(Ca.Arm.f(j, r), r, l), Sa.next(l), Sa.arm.l(Ca.Arm.f(j, r), r, l)), hk), none(Ca.Arm.l(Ca.Arm.f(j, r), r, l)), Unit{}),
        bs2 => u2 => fits(m, o, env, kn, 1n+n, Con{Nt.Exp.loc{l}, es}, bs2, u2, z, k, nk, False{}, 1n+l, t, w, 0n, sm, Sa.word(env, kn, n, es, Nt.Exp.loc{l}, l, 1n+l, Fi.Cls.r(z), Sa.next(l), st), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), Sa.next(l), hk), none(1n+l), Unit{}))
    case Cd.Code.rfl{+a, +d}:
      Wa.rfl(Fa.Code.flat(d, o, env, n, bs, u), z, late, n, es, k, l, t, w, p, bs, u, cs, Fa.Atom.flat(env, a), By.Atom.price(a, kn, Fi.Cls.r(z)), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), fits(d, o, env, kn, n, es, bs, u, z, k, nk, late, l, t, w, p, slim, st, hk, cs, calm.le(late, 1n+By.Code.saves(d), By.Code.saves(d), calm, Sa.next(By.Code.saves(d)))))
    case Cd.Code.min{+a, +b}:
      Ed.least(z, late, l, t, w, p, Fi.Load(bs), Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k, By.Atom.price(a, kn, Fi.Cls.r(z)), By.Atom.price(b, kn, Fi.Cls.r(z)), nk, cs, Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), Sa.atom.near(b, env, kn, n, es, l, Fi.Cls.r(z), st), hk)
    case Cd.Code.cut{+as, +d}:
      fits(d, o, Fa.Env.cut(as, env, Lv.Levels.none(Fa.Sym)), By.Atoms.know(as, kn), n, es, bs, u, z, k, nk, late, l, t, w, p, slim, Sa.cut(as, env, kn, n, es, l, Fi.Cls.r(z), st), hk, cs, calm)
    case Cd.Code.more{+a, +h, +m}:
      (sh, +sm) = slim
      Wa.more(By.Atom.know(a, kn), Fa.Env.sym(env, a), z, late, n, es, k, l, t, w, p, bs, u, cs, Sa.atom.know(a, env, kn, n, es, l, Fi.Cls.r(z), st), Fa.Code.flat(h, o, env, n, bs, u), Fa.Code.flat(m, o, env, n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, env, n, bs2, u2), By.Code.cost(h, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), By.Code.cost(m, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late),
        fits(h, o, env, kn, n, es, bs, u, z, k, nk, late, l, t, w, p, sh, st, hk, cs, calm.le(late, Nat.add(1n, Nat.add(By.Code.saves(h), By.Code.saves(m))), By.Code.saves(h), calm, least.l(By.Code.saves(h), By.Code.saves(m), 1n))),
        fits(m, o, env, kn, n, es, bs, u, z, k, nk, late, l, t, w, p, sm, st, hk, cs, calm.le(late, Nat.add(1n, Nat.add(By.Code.saves(h), By.Code.saves(m))), By.Code.saves(m), calm, least.r(By.Code.saves(h), By.Code.saves(m), 1n))),
        bs2 => u2 => fits(m, o, env, kn, n, es, bs2, u2, z, k, nk, late, l, t, w, p, sm, st, hk, cs, calm.le(late, Nat.add(1n, Nat.add(By.Code.saves(h), By.Code.saves(m))), By.Code.saves(m), calm, least.r(By.Code.saves(h), By.Code.saves(m), 1n))))
    case Cd.Code.stuck{}:
      Fi.stuck.fits(z, late, l, t, w, p, Fi.Load(bs), Nat.add(Nat.add(2n, By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))), Fi.Load(bs)), cs, K.le.refl(Nat.add(Nat.add(2n, By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))), Fi.Load(bs))))

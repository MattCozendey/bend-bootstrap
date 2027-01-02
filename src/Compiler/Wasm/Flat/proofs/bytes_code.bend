# flat: the plain code of a naive code has at most the bytes that the count says
# ===============================================================================
#
# An induction over the naive code. It holds in each class of functions: a block needs its code
# in all three.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../Levels/impl.bend as Lv
import ../../../Code/impl.bend as Cd
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../../Shared/proofs/lin.bend as L
import ../../../Flat/impl.bend as Fa
import ../../../Flat/proofs/bytes.bend as By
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
import ../../../../Shared/proofs/arith.bend as A
import ./bytes_step.bend as Byt
import ../../../Select/impl.bend as Imp
import ../../../Flat/proofs/kit.bend as Kit
import ./bytes_ins.bend as Byt2
import ../../Emit/impl.bend as Imp2
import ../../../../Shared/proofs/split.bend as Spl
import ./terms.bend as Te
import ../../../Select/proofs/terms.bend as Te2
import ../../../Drive/proofs/terms.bend as Te3
import ../../../Flat/proofs/terms.bend as Te4
import ../../../Spirv/Build/proofs/terms.bend as Te5

def price.r(a: Cd.Atom, kn: List<&2, By.Know>, z: Fi.Cls) -> Nat:
  By.Atom.price(a, kn, Fi.Cls.r(z))

def Lt(a: Nat, b: Nat) -> Data:
  K.Yes(Nat.is_lt(a, b))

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

def calm.le(late: Bool, +m: Nat, +q: Nat, h: Calm(late, m), g: K.Yes(Nat.is_le(q, m))) -> Calm(late, q):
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
def ret.slim(d: Cd.Code, e: K.Yes(By.Code.is_ret(d))) -> By.Slim(d):
  match d:
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
      K.ff(By.Slim(d), e)
    case Cd.Code.eval{_}:
      K.ff(By.Slim(d), e)
    case Cd.Code.app{_, _, _}:
      K.ff(By.Slim(d), e)
    case Cd.Code.apply{_, _, _}:
      K.ff(By.Slim(d), e)
    case Cd.Code.call{_, _}:
      K.ff(By.Slim(d), e)
    case Cd.Code.jump{_}:
      K.ff(By.Slim(d), e)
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
    case Cd.Code.mat{_, _, _, _}:
      K.ff(By.Slim(d), e)
    case Cd.Code.case{_, _, _, _, _}:
      K.ff(By.Slim(d), e)
    case Cd.Code.rfl{+a, +d}:
      K.ff(By.Slim(Cd.Code.rfl{a, d}), e)
    case Cd.Code.min{_, _}:
      K.ff(By.Slim(d), e)
    case Cd.Code.cut{+as, +d}:
      K.ff(By.Slim(Cd.Code.cut{as, d}), e)
    case Cd.Code.more{_, _, _}:
      K.ff(By.Slim(d), e)
    case Cd.Code.stuck{}:
      K.ff(By.Slim(d), e)

def ret.few(d: Cd.Code, e: K.Yes(By.Code.is_ret(d))) -> Lt(By.Code.saves(d), 4n):
  match d:
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
      K.ff(Lt(By.Code.saves(d), 4n), e)
    case Cd.Code.eval{_}:
      K.ff(Lt(By.Code.saves(d), 4n), e)
    case Cd.Code.app{_, _, _}:
      K.ff(Lt(By.Code.saves(d), 4n), e)
    case Cd.Code.apply{_, _, _}:
      K.ff(Lt(By.Code.saves(d), 4n), e)
    case Cd.Code.call{_, _}:
      K.ff(Lt(By.Code.saves(d), 4n), e)
    case Cd.Code.jump{_}:
      K.ff(Lt(By.Code.saves(d), 4n), e)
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
    case Cd.Code.mat{_, _, _, _}:
      K.ff(Lt(By.Code.saves(d), 4n), e)
    case Cd.Code.case{_, _, _, _, _}:
      K.ff(Lt(By.Code.saves(d), 4n), e)
    case Cd.Code.rfl{+a, +d}:
      K.ff(Lt(By.Code.saves(Cd.Code.rfl{a, d}), 4n), e)
    case Cd.Code.min{_, _}:
      K.ff(Lt(By.Code.saves(d), 4n), e)
    case Cd.Code.cut{+as, +d}:
      K.ff(Lt(By.Code.saves(Cd.Code.cut{as, d}), 4n), e)
    case Cd.Code.more{_, _, _}:
      K.ff(Lt(By.Code.saves(d), 4n), e)
    case Cd.Code.stuck{}:
      K.ff(Lt(By.Code.saves(d), 4n), e)

def least.l(+a: Nat, +b: Nat, +c: Nat) -> K.Yes(Nat.is_le(a, Nat.add(c, Nat.add(a, b)))):
  L.le([a, b, c], Nil{}, L.V{0n}, L.P{L.V{2n}, L.P{L.V{0n}, L.V{1n}}}, {==})

def least.r(+a: Nat, +b: Nat, +c: Nat) -> K.Yes(Nat.is_le(b, Nat.add(c, Nat.add(a, b)))):
  L.le([a, b, c], Nil{}, L.V{1n}, L.P{L.V{2n}, L.P{L.V{0n}, L.V{1n}}}, {==})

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
      Ed.give(z, late, l, t, w, p, Fi.Load(bs), Ft.wd.flat(n, es, env, a), k, price.r(a, kn, z), nk, cs, Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), hk)
    case Cd.Code.lit{+v}:
      Ar.lit(v, z, late, n, es, k, l, t, w, p, nk, kn, Fi.Load(bs), cs, hk)
    case Cd.Code.eval{+a}:
      +t1 = Ft.wd.flat(n, es, env, a)
      Fi.end.fits(Imp.Ins.eval(t1, k), z, l, t, w, p, Fi.Load(bs), Nat.add(50n, Nat.add(Nat.mul(3n, Fi.Late.r(late, z)), Nat.add(Nat.mul(4n, nk), Nat.mul(8n, price.r(a, kn, z))))), (%Equal.sym(Nat, Nat.max(l, Nat.max(l, 0n)), Nat.max(l, 0n), Ed.max.same(l)) : {Nat.max(l, _) == Nat.max(l, 0n) : Nat}; Ed.max.same(l)), g => Byt2.eval(Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, t1, k, price.r(a, kn, z), nk, Fi.ctx(z, late, l, l, t, w, p, g, K.le.refl(l), cs), En.real(t1, price.r(a, kn, z), l, z, l, t, w, g, K.le.refl(l), Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st)), En.real(k, nk, l, z, l, t, w, g, K.le.refl(l), hk)))
    case Cd.Code.app{+q, +f, +x}:
      +t4 = Ft.wd.flat(n, es, env, x)
      +t3 = Ft.wd.flat(n, es, env, f)
      Fi.end.fits(Imp.Ins.app(q, t3, t4, k), z, l, t, w, p, Fi.Load(bs), Nat.add(By.Two(q, 31n, 39n), Nat.add(Nat.mul(2n, Fi.Late.r(late, z)), Nat.add(nk, Nat.add(Nat.mul(5n, price.r(f, kn, z)), price.r(x, kn, z))))), Ed.app.top(t3, q, t4, k, l), g => Ed.app.put(t3, q, Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, t4, k, price.r(f, kn, z), nk, price.r(x, kn, z), Fi.ctx(z, late, l, l, t, w, p, g, K.le.refl(l), cs), En.real(t3, price.r(f, kn, z), l, z, l, t, w, g, K.le.refl(l), Sa.atom.near(f, env, kn, n, es, l, Fi.Cls.r(z), st)), En.real(t4, price.r(x, kn, z), l, z, l, t, w, g, K.le.refl(l), Sa.atom.near(x, env, kn, n, es, l, Fi.Cls.r(z), st)), En.real(k, nk, l, z, l, t, w, g, K.le.refl(l), hk)))
    case Cd.Code.apply{+q, +f, +x}:
      Fi.end.fits(Ft.jump.rt(q, n, es, env, f, x, k), z, l, t, w, p, Fi.Load(bs), Nat.add(2n, Nat.add(Fi.Late.r(late, z), Nat.add(nk, Nat.add(price.r(f, kn, z), price.r(x, kn, z))))), {==}, g => Byt2.apply(Fi.Cls.r(z), Fi.Cls.o(z), late, l, t, w, p, q, Ft.wd.flat(n, es, env, f), Ft.wd.flat(n, es, env, x), k, price.r(f, kn, z), nk, price.r(x, kn, z), Fi.ctx(z, late, l, l, t, w, p, g, K.le.refl(l), cs), En.real(Ft.wd.flat(n, es, env, f), price.r(f, kn, z), l, z, l, t, w, g, K.le.refl(l), Sa.atom.near(f, env, kn, n, es, l, Fi.Cls.r(z), st)), En.real(Ft.wd.flat(n, es, env, x), price.r(x, kn, z), l, z, l, t, w, g, K.le.refl(l), Sa.atom.near(x, env, kn, n, es, l, Fi.Cls.r(z), st)), En.real(k, nk, l, z, l, t, w, g, K.le.refl(l), hk)))
    case Cd.Code.call{+j, +as}:
      +t7: L.E = L.P{L.P{L.C{13n}, L.P{L.V{0n}, L.P{L.V{2n}, L.V{1n}}}}, L.V{3n}}
      +t6 = Fa.Atoms.flat(env, as)
      Spl.maybe(List<&2, Fl.Atom>, Fa.Atoms.fit(Fa.Place.args(o, j), t6), m => @opt: Ar.Opt(m, By.Args.cost(as, kn, Fi.Cls.r(z)), n, es, l, Fi.Cls.r(z)) -> Fi.Gen.fits(Imp.Code.gen(Fa.Call.code(m, j, t6, n), Imp.Env{n, es}, k, l), z, l, t, w, p, Fi.Load(bs), Nat.add(By.Code.cost(Cd.Code.call{j, as}, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), Fi.Load(bs))), opt => (+lt = Fi.Late.r(late, z); +ps = By.Args.cost(as, kn, Fi.Cls.r(z)); +g = Imp.Code.gen(Fa.Atoms.list(t6, n, a => m1 => Te4.jump.tree(j, a)), Imp.Env{n, es}, k, l); Ar.has.get(g, z, l, t, w, p, Fi.Load(bs), Nat.add(Nat.add(13n, Nat.add(lt, Nat.add(nk, ps))), Fi.Load(bs)), Ar.has.up(g, z, l, t, w, p, Fi.Load(bs), Nat.add(Nat.add(lt, Nat.add(8n, Nat.add(ps, Nat.add(5n, nk)))), Fi.Load(bs)), Nat.add(Nat.add(13n, Nat.add(lt, Nat.add(nk, ps))), Fi.Load(bs)), Ar.list.at(as, a => m1 => Te4.jump.tree(j, a), env, kn, z, t, w, Fi.Load(bs), k, nk, Nat.add(5n, nk), n, es, l, p, late, st, hk, cs, +n2 => +es2 => +l2 => +p2 => +late2 => +a2 => +c => _ => ha => hk2 => cs2 => (+t8 = Ft.Wd(n2, es2, a2); (+lt2 = Fi.Late.r(late2, z); +g3 = {Imp.Gen{Nt.Ins.jump{Nt.Fn.tree(j), [t8, k]}, 0n} : Imp.Gen}; Ar.has.up(g3, z, l2, t, w, p2, Fi.Load(bs), Nat.add(Nat.add(5n, Nat.add(lt2, Nat.add(c, nk))), Fi.Load(bs)), Nat.add(Nat.add(lt2, Nat.add(c, Nat.add(5n, nk))), Fi.Load(bs)), Ar.has.of(g3, z, l2, t, w, p2, Fi.Load(bs), Nat.add(Nat.add(5n, Nat.add(lt2, Nat.add(c, nk))), Fi.Load(bs)), Fi.end.fits(Nt.Ins.jump{Nt.Fn.def{Nt.Side.tree{}, j, 0n}, [t8, k]}, z, l2, t, w, p2, Fi.Load(bs), Nat.add(5n, Fi.add.of3(late2, z, c, nk)), {==}, g => Byt2.node([Pi.Pc.save{}, Pi.Pc.exp{t8, 3n}, Pi.Pc.exp{k, 4n}, Pi.Pc.jump{Nt.Fn.def{Nt.Side.tree{}, j, 0n}, 4n}], Fi.Cls.r(z), Fi.Cls.o(z), late2, t, w, p2, [c, nk], Fi.ctx(z, late2, l2, l2, t, w, p2, g, K.le.refl(l2), cs2), L.P{L.C{5n}, L.P{L.V{0n}, L.P{L.V{3n}, L.V{4n}}}}, (En.real(t8, c, l2, z, l2, t, w, g, K.le.refl(l2), ha), (En.real(k, nk, l2, z, l2, t, w, g, K.le.refl(l2), hk2), ({==}, Unit{}))), {==}))), L.le([lt2, c, nk, Fi.Load(bs)], Nil{}, L.P{L.P{L.C{5n}, L.p.V()}, L.V{3n}}, L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.C{5n}, L.V{2n}}}}, L.V{3n}}, {==}))))), L.le([lt, ps, nk, Fi.Load(bs)], Nil{}, L.P{L.P{L.V{0n}, L.P{L.C{8n}, L.P{L.V{1n}, L.P{L.C{5n}, L.V{2n}}}}}, L.V{3n}}, t7, {==})))), +xs => opt => (+t9 = Imp.Atom.exps.then(Imp.Env{n, es}, xs, [k]); (+t5: Nt.Ins = Nt.Ins.jump{Nt.Fn.call(j), t9}; (+lt = Fi.Late.r(late, z); +ps = By.Args.cost(as, kn, Fi.Cls.r(z)); Fi.gen.up(Imp.Gen{t5, 0n}, z, l, t, w, p, Fi.Load(bs), Nat.add(Nat.add(5n, Nat.add(lt, Nat.add(ps, nk))), Fi.Load(bs)), Nat.add(Nat.add(13n, Nat.add(lt, Nat.add(nk, ps))), Fi.Load(bs)), Fi.end.fits(t5, z, l, t, w, p, Fi.Load(bs), Nat.add(5n, Fi.add.of3(late, z, ps, nk)), {==}, +g2 => {\{Tuple: _ => \{Tuple: reg => \{Tuple: some => pend => (+xs2 = {Con{Imp2.Instr.jump{Nt.Fn.call(j)}, Nil{}} : Pi.Is()}; +ps2 = Imp2.Exp.puts(t9, Pi.Here(t, w, p), xs2); L.le([Byt2.Z(Imp2.Hp.save(Pi.Reg.hp(w, p), ps2)), Fi.Late.r(late, z), Byt2.Z(ps2), ps, nk], [L.f.V2(), L.F{L.V{2n}, L.P{L.V{3n}, L.P{L.V{4n}, L.C{5n}}}}], L.V{0n}, L.P{L.C{5n}, L.P{L.V{1n}, L.P{L.V{3n}, L.V{4n}}}}, (Pi.save.put(w, Fi.Cls.r(z), Fi.Cls.o(z), late, p, ps2, reg, some, pend), (Ar.puts.le(xs, ps, n, es, z, l, t, w, p, k, nk, xs2, g2, En.real(k, nk, l, z, l, t, w, g2, K.le.refl(l), hk), opt), {==})))); \{}}; \{}}; \{}} : @cx2: Byt2.Ctx(Fi.Cls.r(z), Fi.Cls.o(z), late, t, w, p) -> K.Yes(Nat.is_le(Byt2.Z(Imp2.Ins.put(t5, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(5n, Fi.add.of3(late, z, ps, nk))))}(Fi.ctx(z, late, l, l, t, w, p, g2, K.le.refl(l), cs))), L.le([lt, ps, nk, Fi.Load(bs)], Nil{}, L.P{L.P{L.C{5n}, L.p.V()}, L.V{3n}}, t7, {==}))))))(Ar.fit.sum(Fa.Place.args(o, j), t6, By.Args.cost(as, kn, Fi.Cls.r(z)), n, es, l, Fi.Cls.r(z), Ar.sum.args(as, env, kn, n, es, l, Fi.Cls.r(z), st)))
    case Cd.Code.jump{+j}:
      Fi.end.fits(Nt.Ins.jump{Te3.def.call(j), [k]}, z, l, t, w, p, Fi.Load(bs), Nat.add(5n, Nat.add(Fi.Late.r(late, z), nk)), {==}, g => Byt2.node([Pi.Pc.save{}, Pi.Pc.exp{k, 3n}, Pi.Pc.jump{Te3.def.call(j), 4n}], Fi.Cls.r(z), Fi.Cls.o(z), late, t, w, p, [nk], Fi.ctx(z, late, l, l, t, w, p, g, K.le.refl(l), cs), L.P{L.C{5n}, L.P{L.V{0n}, L.V{3n}}}, (En.real(k, nk, l, z, l, t, w, g, K.le.refl(l), hk), ({==}, Unit{})), {==}))
    case Cd.Code.push{+f, +as, +d}:
      (a1, a2) = slim
      (one, soon) = a1
      (+sf, sd) = a2
      Ho.push(as, f, o, bs, u, e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.small{}, Te.load.loc(), 6n, False{}, 2n, t2, w2, 0n, sf, st2, hk2, none(2n), Unit{}), e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.mid{}, Te.load.loc(), 6n, False{}, 2n, t2, w2, 0n, sf, st2, hk2, none(2n), Unit{}), e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.large{}, Te.load.loc(), 6n, False{}, 2n, t2, w2, 0n, sf, st2, hk2, none(2n), Unit{}), bs2 => u2 => Fa.Code.flat(d, o, env, n, bs2, u2), z, late, n, es, k, l, t, w, p, nk, By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), kn, 1n+Fi.Cls.r(z), True{}), kn, env, st, cs, hk,
        p1 => c1 => bs2 => u2 => fits(d, o, env, kn, n, es, bs2, u2, z, Nt.Exp.loc{l}, 1n+Fi.Cls.r(z), True{}, 1n+l, t, w, p1, sd, Sa.more(env, kn, n, es, l, 1n+l, Fi.Cls.r(z), A.le.next(l), st), En.near.loc(l, Fi.Cls.r(z)), c1, soon), one)
    case Cd.Code.tup{+q, +a, +b, +d}:
      +t1: L.E = L.P{L.C{37n}, L.P{L.M{6n, L.V{0n}}, L.M{4n, L.V{1n}}}}
      Fi.up(Fa.Flat.with(Fa.Code.flat(d, o, Fa.Env.level(env, n), 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(env, a), Fa.Atom.flat(env, b)}, d2}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Fi.add.o2(z), Nat.add(price.r(a, kn, z), price.r(b, kn, z))), Nat.add(Fi.cost.r(d, z, kn, nk), Fi.Load(bs))), Nat.add(Nat.add(Fi.add.o2(z), Nat.add(price.r(a, kn, z), Nat.add(price.r(b, kn, z), Fi.cost.r(d, z, kn, nk)))), Fi.Load(bs)), Byt.with.fits(Fa.Code.flat(d, o, Fa.Env.level(env, n), 1n+n, bs, u), d2 => Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(env, a), Fa.Atom.flat(env, b)}, d2}, z, late, n, es, k, l, 1n+n, Con{Nt.Exp.loc{l}, es}, k, 1n+l, t, w, p, Nat.add(p, 16n), Nat.add(Fi.add.o2(z), Nat.add(price.r(a, kn, z), price.r(b, kn, z))), Nat.add(Fi.cost.r(d, z, kn, nk), Fi.Load(bs)), fits(d, o, Fa.Env.level(env, n), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), 1n+n, Con{Nt.Exp.loc{l}, es}, bs, u, z, k, nk, True{}, 1n+l, t, w, Nat.add(p, 16n), ret.slim(d, slim), Sa.loc(env, kn, n, es, l, Fi.Cls.r(z), st), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), A.le.next(l), hk), Ar.cells.more(late, l, p, cs), ret.few(d, slim)), cs, L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), price.r(a, kn, z), price.r(b, kn, z)], [L.F{L.V{2n}, L.p.C9()}], L.P{L.C{2n}, L.V{2n}}, L.P{t1, L.P{L.V{3n}, L.V{4n}}}, (Ft.late.le(late, Fi.Cls.r(z), Fi.Cls.o(z)), {==})), d2 => s => g => Byt.pre.fits(Imp.Code.gen(d2, Imp.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), Byt.Pre.tup{q, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))}, 2n, z, l, 1n+l, t, w, p, Nat.add(p, 16n), s, Nat.add(Fi.add.o2(z), Nat.add(price.r(a, kn, z), price.r(b, kn, z))), Nat.add(Fi.cost.r(d, z, kn, nk), Fi.Load(bs)), g, L.le([l], Nil{}, L.P{L.C{2n}, L.M{32n, L.V{0n}}}, L.m.P(), {==}), i => {==}, i => Byt.step.tup(z, late, l, t, w, p, q, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), price.r(a, kn, z), price.r(b, kn, z), cs, Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), Sa.atom.near(b, env, kn, n, es, l, Fi.Cls.r(z), st), i))), L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), price.r(a, kn, z), price.r(b, kn, z), Fi.cost.r(d, z, kn, nk), Fi.Load(bs)], Nil{}, L.P{L.P{t1, L.P{L.V{3n}, L.V{4n}}}, L.P{L.V{5n}, L.V{6n}}}, L.P{L.P{t1, L.p.V2()}, L.V{6n}}, {==}))
    case Cd.Code.con{+a, +b, +d}:
      +t10: Fa.Sym = Fa.Sym.list{n, Fa.Env.sym(env, a), Fa.Env.sym(env, b)}
      Wa.con(Fa.Code.flat(d, o, Fa.Env.push(env, t10), 1n+n, bs, u), z, late, n, es, k, l, t, w, p, bs, cs, Fa.Atom.flat(env, a), Fa.Atom.flat(env, b), price.r(a, kn, z), price.r(b, kn, z), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [By.list.know(a, kn, b)]), nk, False{}), Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), Sa.atom.near(b, env, kn, n, es, l, Fi.Cls.r(z), st), fits(d, o, Fa.Env.push(env, t10), By.Env.with(kn, [By.list.know(a, kn, b)]), 1n+n, Con{Nt.Exp.loc{l}, es}, bs, u, z, k, nk, False{}, 1n+l, t, w, 0n, slim, (+e = {Nt.Exp.loc{l} : Nt.Exp}; Sa.adds(env, kn, 1n+n, Con{e, es}, 1n+l, Fi.Cls.r(z), [By.list.know(a, kn, b)], [t10], Sa.word(env, kn, n, es, e, l, 1n+l, Fi.Cls.r(z), A.le.next(l), st), ((Sa.last(n, es, e, 1n+Fi.Cls.r(z), 1n+l, Fi.Cls.r(z), En.near.loc(l, Fi.Cls.r(z))), (En.know.up(By.Atom.know(a, kn), Fa.Env.sym(env, a), n, es, e, l, 1n+l, Fi.Cls.r(z), A.le.next(l), Sa.atom.know(a, env, kn, n, es, l, Fi.Cls.r(z), st)), En.know.up(By.Atom.know(b, kn), Fa.Env.sym(env, b), n, es, e, l, 1n+l, Fi.Cls.r(z), A.le.next(l), Sa.atom.know(b, env, kn, n, es, l, Fi.Cls.r(z), st)))), Unit{}))), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), A.le.next(l), hk), none(1n+l), Unit{}))
    case Cd.Code.clo{False{}, +f, +as, +d}:
      (a1, +sf) = slim
      (one, +isret) = a1
      Ho.live(as, f, o, bs, u, e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.small{}, Nt.Exp.loc{2n}, 2n, False{}, 3n, t2, w2, 0n, sf, st2, hk2, none(3n), Unit{}), e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.mid{}, Nt.Exp.loc{2n}, 2n, False{}, 3n, t2, w2, 0n, sf, st2, hk2, none(3n), Unit{}), e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.large{}, Nt.Exp.loc{2n}, 2n, False{}, 3n, t2, w2, 0n, sf, st2, hk2, none(3n), Unit{}), bs2 => u2 => a => n2 => Fa.Code.flat(d, o, Te4.push.atom(env, a), n2, bs2, u2), z, late, n, es, k, l, t, w, p, nk, d, kn, env, st, cs,
        v => hv => bs2 => u2 => fits(d, o, Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.imm{v}}), By.Env.with(kn, [By.Know.imm{}]), n, es, bs2, u2, z, k, nk, late, l, t, w, p, ret.slim(d, isret), Sa.imm(env, kn, n, es, l, Fi.Cls.r(z), v, hv, st), hk, cs, calm.few(late, By.Code.saves(d), ret.few(d, isret))),
        p1 => c1 => bs2 => u2 => fits(d, o, Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), 1n+n, Con{Nt.Exp.loc{l}, es}, bs2, u2, z, k, nk, True{}, 1n+l, t, w, p1, ret.slim(d, isret), Sa.loc(env, kn, n, es, l, Fi.Cls.r(z), st), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), A.le.next(l), hk), c1, calm.few(True{}, By.Code.saves(d), ret.few(d, isret))), one)
    case Cd.Code.clo{True{}, +f, +as, +d}:
      (a1, +sf) = slim
      (one, +isret) = a1
      Ho.dead(as, f, o, bs, u, e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.small{}, Nt.Exp.loc{2n}, 2n, False{}, 4n, t2, w2, 0n, sf, st2, hk2, none(4n), Unit{}), e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.mid{}, Nt.Exp.loc{2n}, 2n, False{}, 4n, t2, w2, 0n, sf, st2, hk2, none(4n), Unit{}), e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.large{}, Nt.Exp.loc{2n}, 2n, False{}, 4n, t2, w2, 0n, sf, st2, hk2, none(4n), Unit{}), bs2 => u2 => a => n2 => Fa.Code.flat(d, o, Te4.push.atom(env, a), n2, bs2, u2), z, late, n, es, k, l, t, w, p, nk, d, kn, env, st, cs,
        v => hv => bs2 => u2 => fits(d, o, Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.imm{v}}), By.Env.with(kn, [By.Know.imm{}]), n, es, bs2, u2, z, k, nk, late, l, t, w, p, ret.slim(d, isret), Sa.imm(env, kn, n, es, l, Fi.Cls.r(z), v, hv, st), hk, cs, calm.few(late, By.Code.saves(d), ret.few(d, isret))),
        p1 => c1 => bs2 => u2 => fits(d, o, Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), 1n+n, Con{Nt.Exp.loc{l}, es}, bs2, u2, z, k, nk, True{}, 1n+l, t, w, p1, ret.slim(d, isret), Sa.loc(env, kn, n, es, l, Fi.Cls.r(z), st), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), A.le.next(l), hk), c1, calm.few(True{}, By.Code.saves(d), ret.few(d, isret))), one)
    case Cd.Code.exp{+f, +as, +d}:
      (a1, +sf) = slim
      (one, +isret) = a1
      Ho.exp(as, f, o, bs, u, e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.small{}, Nt.Exp.loc{1n}, 2n, False{}, 2n, t2, w2, 0n, sf, st2, hk2, none(2n), Unit{}), e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.mid{}, Nt.Exp.loc{1n}, 2n, False{}, 2n, t2, w2, 0n, sf, st2, hk2, none(2n), Unit{}), e2 => n2 => kn2 => es2 => st2 => hk2 => t2 => w2 => fits(f, o, Fa.Env.of(e2), kn2, n2, es2, bs, u, Fi.Cls.large{}, Nt.Exp.loc{1n}, 2n, False{}, 2n, t2, w2, 0n, sf, st2, hk2, none(2n), Unit{}), bs2 => u2 => a => n2 => Fa.Code.flat(d, o, Te4.push.atom(env, a), n2, bs2, u2), z, late, n, es, k, l, t, w, p, nk, d, kn, env, st, cs,
        v => hv => bs2 => u2 => fits(d, o, Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.imm{v}}), By.Env.with(kn, [By.Know.imm{}]), n, es, bs2, u2, z, k, nk, late, l, t, w, p, ret.slim(d, isret), Sa.imm(env, kn, n, es, l, Fi.Cls.r(z), v, hv, st), hk, cs, calm.few(late, By.Code.saves(d), ret.few(d, isret))),
        p1 => c1 => bs2 => u2 => fits(d, o, Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), 1n+n, Con{Nt.Exp.loc{l}, es}, bs2, u2, z, k, nk, True{}, 1n+l, t, w, p1, ret.slim(d, isret), Sa.loc(env, kn, n, es, l, Fi.Cls.r(z), st), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), A.le.next(l), hk), c1, calm.few(True{}, By.Code.saves(d), ret.few(d, isret))), one)
    case Cd.Code.pap{+j, +q, +a, +d}:
      +t11 = Fa.Code.flat(d, o, Fa.Env.level(env, n), 1n+n, bs, u)
      Fi.up(Fa.Flat.with(t11, d2 => Fl.Code.op{Te5.fun.pap(j, q, env, a), d2}), z, n, es, k, l, t, w, p, Nat.add(Nat.add(Fi.add.o(z), price.r(a, kn, z)), Nat.add(Fi.cost.r(d, z, kn, nk), Fi.Load(bs))), Nat.add(Nat.add(Fi.add.o(z), Nat.add(price.r(a, kn, z), Fi.cost.r(d, z, kn, nk))), Fi.Load(bs)), Ft.fn(t11, z, late, n, es, k, l, t, w, p, Fa.Fn.pap(j, q), Fa.Atom.flat(env, a), price.r(a, kn, z), Nat.add(Fi.cost.r(d, z, kn, nk), Fi.Load(bs)), cs, Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), fits(d, o, Fa.Env.level(env, n), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z))]), 1n+n, Con{Nt.Exp.loc{l}, es}, bs, u, z, k, nk, True{}, 1n+l, t, w, Nat.add(p, 16n), ret.slim(d, slim), Sa.loc(env, kn, n, es, l, Fi.Cls.r(z), st), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), A.le.next(l), hk), Ar.cells.more(late, l, p, cs), ret.few(d, slim))), L.le([Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), price.r(a, kn, z), Fi.cost.r(d, z, kn, nk), Fi.Load(bs)], Nil{}, L.P{L.P{L.p.C8(), L.V{3n}}, L.P{L.V{4n}, L.V{5n}}}, L.P{L.P{L.p.C8(), L.P{L.V{3n}, L.V{4n}}}, L.V{5n}}, {==}))
    case Cd.Code.open{+a, +d}:
      Wa.open(By.Atom.know(a, kn), Fa.Env.sym(env, a), z, late, n, es, k, l, t, w, p, bs, u, cs, Sa.atom.know(a, env, kn, n, es, l, Fi.Cls.r(z), st), d, o, env, kn, nk,
        ka => kb => x => y => f => g => fits(d, o, Te4.push.push(env, x, y), By.Env.with(kn, [ka, kb]), n, es, bs, u, z, k, nk, late, l, t, w, p, slim, Sa.adds(env, kn, n, es, l, Fi.Cls.r(z), [ka, kb], [x, y], st, (f, (g, Unit{}))), hk, cs, calm.le(late, Nat.max(1n, By.Code.saves(d)), By.Code.saves(d), calm, A.max.r(1n, By.Code.saves(d)))),
        fits(d, o, Te.push.push(env, n), By.Env.with(kn, [By.Know.loc(Fi.Cls.r(z)), By.Know.loc(Fi.Cls.r(z))]), 2n+n, Con{Nt.Exp.loc{1n+l}, Con{Nt.Exp.loc{l}, es}}, bs, u, z, k, nk, False{}, 2n+l, t, w, 0n, slim, Sa.two(env, kn, n, es, Nt.Exp.loc{l}, Nt.Exp.loc{1n+l}, 1n+Fi.Cls.r(z), 1n+Fi.Cls.r(z), l, 2n+l, Fi.Cls.r(z), K.le.succ(l, 1n+l, A.le.next(l)), En.near.up(Nt.Exp.loc{l}, 1n+Fi.Cls.r(z), 1n+l, 2n+l, Fi.Cls.r(z), A.le.next(1n+l), En.near.loc(l, Fi.Cls.r(z))), En.near.loc(1n+l, Fi.Cls.r(z)), st), En.near.up(k, nk, l, 2n+l, Fi.Cls.r(z), K.le.succ(l, 1n+l, A.le.next(l)), hk), none(2n+l), Unit{}))
    case Cd.Code.split{+q, +a, +d}:
      +t12 = By.Env.with(kn, [By.Know.load(Fi.Cls.r(z)), By.Know.load(Fi.Cls.r(z))])
      %Equal.sym(Nat, p, 0n, calm.none(late, l, p, cs, calm)) : Fi.Fits(Fa.Code.flat(Cd.Code.split{q, a, d}, o, env, n, bs, u), z, n, es, k, l, t, w, _, Nat.add(By.Code.cost(Cd.Code.split{q, a, d}, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), Fi.Load(bs)))
      Wa.split(Fa.Code.flat(d, o, Fa.Env.levels(2n, n, env), 2n+n, bs, u), z, n, es, k, l, t, w, bs, u, q, Fa.Atom.flat(env, a), price.r(a, kn, z), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), t12, nk, False{}), Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), fits(d, o, Fa.Env.levels(2n, n, env), t12, 2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Te2.load.loc(l), es}}, bs, u, z, k, nk, False{}, 1n+l, t, w, 0n, slim, Sa.two(env, kn, n, es, Te2.load.loc(l), Nt.Exp.load{Nt.Exp.loc{l}, 1n}, 5n+Fi.Cls.r(z), 5n+Fi.Cls.r(z), l, 1n+l, Fi.Cls.r(z), A.le.next(l), En.near.load(l, 0n, Fi.Cls.r(z), {==}), En.near.load(l, 1n, Fi.Cls.r(z), {==}), st), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), A.le.next(l), hk), none(1n+l), Unit{}))
    case Cd.Code.unpair{+a, +d}:
      +t14 = By.Know.loc(Fi.Cls.r(z))
      +t13 = By.Know.load(Fi.Cls.r(z))
      %Equal.sym(Nat, p, 0n, calm.none(late, l, p, cs, calm)) : Fi.Fits(Fa.Code.flat(Cd.Code.unpair{a, d}, o, env, n, bs, u), z, n, es, k, l, t, w, _, Nat.add(By.Code.cost(Cd.Code.unpair{a, d}, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), Fi.Load(bs)))
      Wa.unpair(Fa.Code.flat(d, o, Fa.Env.levels(3n, n, env), 3n+n, bs, u), z, n, es, k, l, t, w, bs, u, Fa.Atom.flat(env, a), price.r(a, kn, z), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), By.Env.with(kn, [t14, t13, t13]), nk, False{}), Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), fits(d, o, Fa.Env.levels(3n, n, env), By.Env.with(kn, [t14, t13, t13]), 3n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Te2.load.loc(l), Con{Nt.Exp.loc{1n+l}, es}}}, bs, u, z, k, nk, False{}, 2n+l, t, w, 0n, slim, (+e = {Nt.Exp.loc{1n+l} : Nt.Exp}; +f = {Te2.load.loc(l) : Nt.Exp}; +g = {Nt.Exp.load{Nt.Exp.loc{l}, 1n} : Nt.Exp}; +m = {2n+l : Nat}; +hf = En.near.up(f, 5n+Fi.Cls.r(z), 1n+l, m, Fi.Cls.r(z), A.le.next(1n+l), En.near.load(l, 0n, Fi.Cls.r(z), {==})); +hg = En.near.up(g, 5n+Fi.Cls.r(z), 1n+l, m, Fi.Cls.r(z), A.le.next(1n+l), En.near.load(l, 1n, Fi.Cls.r(z), {==})); +s0 = {Fa.Sym.atom{Fl.Atom.loc{n}} : Fa.Sym}; +s1 = {Fa.Sym.atom{Fl.Atom.loc{1n+n}} : Fa.Sym}; Sa.adds(env, kn, 3n+n, Con{g, Con{f, Con{e, es}}}, m, Fi.Cls.r(z), [t14, t13, t13], [s0, s1, Fa.Sym.atom{Fl.Atom.loc{2n+n}}], Sa.word(env, kn, 2n+n, Con{f, Con{e, es}}, g, m, m, Fi.Cls.r(z), K.le.refl(m), Sa.word(env, kn, 1n+n, Con{e, es}, f, m, m, Fi.Cls.r(z), K.le.refl(m), Sa.word(env, kn, n, es, e, l, m, Fi.Cls.r(z), K.le.succ(l, 1n+l, A.le.next(l)), st))), (Sa.keep(t14, s0, 2n+n, Con{f, Con{e, es}}, g, m, Fi.Cls.r(z), Sa.keep(t14, s0, 1n+n, Con{e, es}, f, m, Fi.Cls.r(z), Sa.last(n, es, e, 1n+Fi.Cls.r(z), m, Fi.Cls.r(z), En.near.loc(1n+l, Fi.Cls.r(z))))), (Sa.keep(t13, s1, 2n+n, Con{f, Con{e, es}}, g, m, Fi.Cls.r(z), Sa.last(1n+n, Con{e, es}, f, 5n+Fi.Cls.r(z), m, Fi.Cls.r(z), hf)), (Sa.last(2n+n, Con{f, Con{e, es}}, g, 5n+Fi.Cls.r(z), m, Fi.Cls.r(z), hg), Unit{}))))), En.near.up(k, nk, l, 2n+l, Fi.Cls.r(z), K.le.succ(l, 1n+l, A.le.next(l)), hk), none(2n+l), Unit{}))
    case Cd.Code.data{+a, +d}:
      Wa.data(Fa.Code.flat(d, o, env, n, bs, u), z, late, n, es, k, l, t, w, p, bs, u, cs, Fa.Atom.flat(env, a), price.r(a, kn, z), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), fits(d, o, env, kn, n, es, bs, u, z, k, nk, late, l, t, w, p, slim, st, hk, cs, calm.le(late, 1n+By.Code.saves(d), By.Code.saves(d), calm, A.le.next(By.Code.saves(d)))))
    case Cd.Code.mat{+a, +j, +h, +m}:
      (sh, +sm) = slim
      +t15 = calm.le(late, Nat.add(2n, Nat.add(By.Code.saves(h), By.Code.saves(m))), By.Code.saves(m), calm, least.r(By.Code.saves(h), By.Code.saves(m), 2n))
      Wa.mat(By.Atom.know(a, kn), Fa.Env.sym(env, a), z, late, n, es, k, l, t, w, p, bs, u, cs, j, Sa.atom.know(a, env, kn, n, es, l, Fi.Cls.r(z), st), Fa.Code.flat(h, o, env, n, bs, u), Fa.Code.flat(m, o, env, n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, env, n, bs2, u2), By.Code.cost(h, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), By.Code.cost(m, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late),
        fits(h, o, env, kn, n, es, bs, u, z, k, nk, late, l, t, w, p, sh, st, hk, cs, calm.le(late, Nat.add(2n, Nat.add(By.Code.saves(h), By.Code.saves(m))), By.Code.saves(h), calm, least.l(By.Code.saves(h), By.Code.saves(m), 2n))),
        fits(m, o, env, kn, n, es, bs, u, z, k, nk, late, l, t, w, p, sm, st, hk, cs, t15),
        bs2 => u2 => fits(m, o, env, kn, n, es, bs2, u2, z, k, nk, late, l, t, w, p, sm, st, hk, cs, t15))
    case Cd.Code.case{+a, +j, +r, +h, +m}:
      (+few, s2) = slim
      (sh, sm) = s2
      +t18 = Fa.Env.levels(r, 1n+n, env)
      +t17 = By.Env.with(kn, By.Loads.know(r, Fi.Cls.r(z)))
      +t16 = Ca.Arm.f(j, r)
      %Equal.sym(Nat, p, 0n, calm.none(late, l, p, cs, calm)) : Fi.Fits(Fa.Code.flat(Cd.Code.case{a, j, r, h, m}, o, env, n, bs, u), z, n, es, k, l, t, w, _, Nat.add(By.Code.cost(Cd.Code.case{a, j, r, h, m}, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), Fi.Load(bs)))
      Wa.ctor(Fa.Code.flat(h, o, t18, Nat.add(r, 1n+n), bs, u), bs2 => u2 => Fa.Code.flat(m, o, env, 1n+n, bs2, u2), z, n, es, k, l, t, w, bs, u, Fa.Atom.flat(env, a), j, r, price.r(a, kn, z), By.Code.cost(h, Fi.Cls.r(z), Fi.Cls.o(z), t17, nk, False{}), By.Code.cost(m, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, False{}), few, Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st),
        fits(h, o, t18, t17, Nat.add(r, 1n+n), Ca.Arm.es(t16, r, l, es), bs, u, z, k, nk, False{}, Ca.Arm.l(t16, r, l), t, w, 0n, sh, (+e = {Nt.Exp.loc{l} : Nt.Exp}; +m = Ca.Arm.l(t16, r, l); +ws = Ca.Arm.words(t16, r, l); %Equal.sym(Fa.Env(), t18, Lv.Levels.pushes(Fa.Sym, Sa.Levels(r, 1n+n), env), Sa.levels.is(r, 1n+n, env)) : Sa.Is(_, t17, Nat.add(r, 1n+n), Ca.Arm.es(t16, r, l, es), m, Fi.Cls.r(z)); Sa.adds(env, kn, Nat.add(r, 1n+n), Ca.Envs(ws, Con{e, es}), m, Fi.Cls.r(z), By.Loads.know(r, Fi.Cls.r(z)), Sa.Levels(r, 1n+n), Sa.words.is(ws, r, env, kn, 1n+n, Con{e, es}, 5n+Fi.Cls.r(z), m, Fi.Cls.r(z), Sa.arm.words(t16, r, l, Fi.Cls.r(z), (%Equal.sym(Nat, Nat.add(r, 0n), r, K.add.zero(r)) : K.Yes(Nat.is_le(_, 16n)); K.lt.weak(r, 16n, few))), Sa.word(env, kn, n, es, e, l, m, Fi.Cls.r(z), K.le.trans(l, 1n+l, m, A.le.next(l), Sa.arm.l(t16, r, l)), st)), Sa.words.rel(ws, r, 1n+n, Con{e, es}, m, Fi.Cls.r(z), Sa.arm.words(t16, r, l, Fi.Cls.r(z), (%Equal.sym(Nat, Nat.add(r, 0n), r, K.add.zero(r)) : K.Yes(Nat.is_le(_, 16n)); K.lt.weak(r, 16n, few)))))), En.near.up(k, nk, l, Ca.Arm.l(t16, r, l), Fi.Cls.r(z), K.le.trans(l, 1n+l, Ca.Arm.l(t16, r, l), A.le.next(l), Sa.arm.l(t16, r, l)), hk), none(Ca.Arm.l(t16, r, l)), Unit{}),
        bs2 => u2 => fits(m, o, env, kn, 1n+n, Con{Nt.Exp.loc{l}, es}, bs2, u2, z, k, nk, False{}, 1n+l, t, w, 0n, sm, Sa.word(env, kn, n, es, Nt.Exp.loc{l}, l, 1n+l, Fi.Cls.r(z), A.le.next(l), st), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), A.le.next(l), hk), none(1n+l), Unit{}))
    case Cd.Code.rfl{+a, +d}:
      Wa.rfl(Fa.Code.flat(d, o, env, n, bs, u), z, late, n, es, k, l, t, w, p, bs, u, cs, Fa.Atom.flat(env, a), price.r(a, kn, z), By.Code.cost(d, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st), fits(d, o, env, kn, n, es, bs, u, z, k, nk, late, l, t, w, p, slim, st, hk, cs, calm.le(late, 1n+By.Code.saves(d), By.Code.saves(d), calm, A.le.next(By.Code.saves(d)))))
    case Cd.Code.min{+a, +b}:
      Fi.gen.up(Imp.Gen{Nt.Ins.call{Imp.Rt.min(), [Ft.wd.flat(n, es, env, a), Ft.wd.flat(n, es, env, b)], Te.if.none(l, k)}, 0n}, z, l, t, w, p, Fi.Load(bs), Nat.add(Nat.add(Fi.add.of2(z), Fi.add.of3(late, z, price.r(a, kn, z), price.r(b, kn, z))), Nat.add(Nat.add(17n, Nat.add(Nat.mul(2n, Fi.Late.o(z)), Nat.add(Nat.mul(2n, 1n+Fi.Cls.r(z)), Nat.mul(2n, nk)))), Fi.Load(bs))), Nat.add(Nat.add(Nat.add(25n, Nat.mul(4n, Fi.Cls.r(z))), Nat.add(Fi.Late.r(late, z), Nat.add(Nat.mul(2n, nk), Nat.add(price.r(a, kn, z), price.r(b, kn, z))))), Fi.Load(bs)), Byt.pre.fits(Imp.Gen{Te.if.none(l, k), 0n}, Byt.Pre.least{Ft.wd.flat(n, es, env, a), Ft.wd.flat(n, es, env, b)}, 0n, z, l, 1n+l, t, w, p, 0n, Fi.Load(bs), Nat.add(Fi.add.of2(z), Fi.add.of3(late, z, price.r(a, kn, z), price.r(b, kn, z))), Nat.add(Nat.add(17n, Nat.add(Nat.mul(2n, Fi.Late.o(z)), Nat.add(Nat.mul(2n, 1n+Fi.Cls.r(z)), Nat.mul(2n, nk)))), Fi.Load(bs)), Fi.end.fits(Te.if.none(l, k), z, 1n+l, t, w, 0n, Fi.Load(bs), Nat.add(17n, Nat.add(Nat.mul(2n, Fi.Late.o(z)), Nat.add(Nat.mul(2n, 1n+Fi.Cls.r(z)), Nat.mul(2n, nk)))), Ed.max.same(1n+l), g => Byt2.found(Fi.Cls.r(z), Fi.Cls.o(z), False{}, 1n+l, t, w, 0n, Nt.Exp.loc{l}, k, 1n+Fi.Cls.r(z), nk, Fi.ctx(z, False{}, 1n+l, 1n+l, t, w, 0n, g, K.le.refl(1n+l), ({==}, K.of_zero.of2(l))), En.real(Nt.Exp.loc{l}, 1n+Fi.Cls.r(z), 1n+l, z, 1n+l, t, w, g, K.le.refl(1n+l), En.near.loc(l, Fi.Cls.r(z))), En.real(k, nk, 1n+l, z, 1n+l, t, w, g, K.le.refl(1n+l), En.near.up(k, nk, l, 1n+l, Fi.Cls.r(z), K.le.succ(l, l, K.le.refl(l)), hk)))), L.le([l], Nil{}, L.P{L.C{0n}, L.M{32n, L.V{0n}}}, L.m.P(), {==}), i => {==}, i => (+m = Fi.Top(i, 1n+l); +o = Fi.top.ge(i, 1n+l); +t1 = K.trans.succ(l, m, o); Fi.imp.i(Fi.Go(z, m, t, w), Nat.is_le(Nat.add(Byt2.Z(Imp2.Ins.put(Byt.Pre.ins(Byt.Pre.least{Ft.wd.flat(n, es, env, a), Ft.wd.flat(n, es, env, b)}, i), U32.from_nat(l), Pi.Here(t, w, p))), Fi.Gain(z, l, m)), Nat.add(Nat.add(Fi.add.of2(z), Fi.add.of3(late, z, price.r(a, kn, z), price.r(b, kn, z))), Nat.add(Byt2.Z(Pi.put.Here(i, l, t, w)), Fi.Gain(z, 1n+l, m)))), +g => L.le([Byt2.Z(Imp2.Ins.put(Byt.Pre.ins(Byt.Pre.least{Ft.wd.flat(n, es, env, a), Ft.wd.flat(n, es, env, b)}, i), U32.from_nat(l), Pi.Here(t, w, p))), Byt2.Z(Pi.put.Here(i, l, t, w)), Fi.Gain(z, l, m), Fi.Gain(z, 1n+l, m), Byt2.Dx(l), Fi.Cls.r(z), Fi.Cls.o(z), Fi.Late.r(late, z), price.r(a, kn, z), price.r(b, kn, z)], [L.F{L.V{0n}, L.P{L.P{L.C{6n}, L.V{5n}}, L.P{L.V{7n}, L.P{L.V{8n}, L.P{L.V{9n}, L.P{L.V{4n}, L.V{1n}}}}}}}, L.f.P4()], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.P{L.C{6n}, L.M{2n, L.V{5n}}}, L.P{L.V{7n}, L.P{L.V{8n}, L.V{9n}}}}, L.P{L.V{1n}, L.V{3n}}}, (Byt2.node([Pi.Pc.save{}, Pi.Pc.exp{Ft.wd.flat(n, es, env, a), 3n}, Pi.Pc.exp{Ft.wd.flat(n, es, env, b), 4n}, Pi.Pc.call{U32.from_nat(3n)}, Pi.Pc.back{}, Pi.Pc.bind{l, 5n}, Pi.Pc.code{Imp2.Ins.put(i, U32.from_nat(1n+l), Imp2.At.whole(Pi.Here(t, w, p))), 6n}], Fi.Cls.r(z), Fi.Cls.o(z), late, t, w, p, [price.r(a, kn, z), price.r(b, kn, z), Byt2.Dx(l), Byt2.Z(Pi.put.Here(i, l, t, w))], Fi.ctx(z, late, l, m, t, w, p, g, t1, cs), L.P{L.P{L.C{6n}, L.V{1n}}, L.P{L.V{0n}, L.P{L.V{3n}, L.p.V5()}}}, (En.real(Ft.wd.flat(n, es, env, a), price.r(a, kn, z), l, z, m, t, w, g, t1, Sa.atom.near(a, env, kn, n, es, l, Fi.Cls.r(z), st)), (En.real(Ft.wd.flat(n, es, env, b), price.r(b, kn, z), l, z, m, t, w, g, t1, Sa.atom.near(b, env, kn, n, es, l, Fi.Cls.r(z), st)), ({==}, Byt2.whole(i, U32.from_nat(1n+l), t, w, p)))), {==}), (Fi.pay(z, l, m, t, w, g, t1), {==})))))), L.le([Fi.Cls.r(z), Fi.Late.r(late, z), price.r(a, kn, z), price.r(b, kn, z), nk, Fi.Load(bs), Fi.Late.o(z)], [L.W{2n, L.V{6n}, L.C{0n}}], L.P{L.P{L.P{L.C{6n}, L.M{2n, L.V{0n}}}, L.p.V3()}, L.P{L.P{L.C{17n}, L.P{L.M{2n, L.V{6n}}, L.P{L.M{2n, L.P{L.C{1n}, L.V{0n}}}, L.M{2n, L.V{4n}}}}}, L.V{5n}}}, L.P{L.P{L.P{L.C{25n}, L.M{4n, L.V{0n}}}, L.P{L.V{1n}, L.P{L.M{2n, L.V{4n}}, L.P{L.V{2n}, L.V{3n}}}}}, L.V{5n}}, ({==}, {==})))
    case Cd.Code.cut{+as, +d}:
      fits(d, o, Fa.Env.cut(as, env, Lv.Levels.none(Fa.Sym)), By.Atoms.know(as, kn), n, es, bs, u, z, k, nk, late, l, t, w, p, slim, (Sa.Cut(as, env), (Sa.cut.is(as, env, Lv.Levels.none(Fa.Sym)), Sa.cut.rel(as, env, kn, n, es, l, Fi.Cls.r(z), st))), hk, cs, calm)
    case Cd.Code.more{+a, +h, +m}:
      (sh, +sm) = slim
      +t19 = calm.le(late, Nat.add(1n, Nat.add(By.Code.saves(h), By.Code.saves(m))), By.Code.saves(m), calm, least.r(By.Code.saves(h), By.Code.saves(m), 1n))
      Wa.more(By.Atom.know(a, kn), Fa.Env.sym(env, a), z, late, n, es, k, l, t, w, p, bs, u, cs, Sa.atom.know(a, env, kn, n, es, l, Fi.Cls.r(z), st), Fa.Code.flat(h, o, env, n, bs, u), Fa.Code.flat(m, o, env, n, bs, u), bs2 => u2 => Fa.Code.flat(m, o, env, n, bs2, u2), By.Code.cost(h, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), By.Code.cost(m, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late),
        fits(h, o, env, kn, n, es, bs, u, z, k, nk, late, l, t, w, p, sh, st, hk, cs, calm.le(late, Nat.add(1n, Nat.add(By.Code.saves(h), By.Code.saves(m))), By.Code.saves(h), calm, least.l(By.Code.saves(h), By.Code.saves(m), 1n))),
        fits(m, o, env, kn, n, es, bs, u, z, k, nk, late, l, t, w, p, sm, st, hk, cs, t19),
        bs2 => u2 => fits(m, o, env, kn, n, es, bs2, u2, z, k, nk, late, l, t, w, p, sm, st, hk, cs, t19))
    case Cd.Code.stuck{}:
      Fi.stuck.fits(z, late, l, t, w, p, Fi.Load(bs), Nat.add(Nat.add(2n, Fi.Late.r(late, z)), Fi.Load(bs)), cs, K.le.refl(Nat.add(Nat.add(2n, Fi.Late.r(late, z)), Fi.Load(bs))))

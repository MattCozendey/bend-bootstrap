# flat: the bytes of a block are at most its cost
# ===============================================
#
# A block that calls a function or gives a label back at once makes no cell; the count has its
# exact bytes (bytes.bend: Block.cost). Any other block has the cost of its function.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Link/impl.bend as Lk
import ../../Link/proofs/locals.bend as Lc
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../Build/proofs/status_code.bend as Sc
import ./bare.bend as Ba
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_num.bend as Nu
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ./bytes_fits.bend as Fi
import ./bytes_flat.bend as Ft
import ./bytes_state.bend as Sa
import ./bytes_ends.bend as Ed
import ./bytes_load.bend as Ld

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

# the function f of nw words with the code of r, and the blocks of r, have at most b bytes. The
# code starts with the n words es and the frame k
def Holds(r: Fa.Flat, f: Nt.Fn, +nw: Nat, n: Nat, es: List<&2, Nt.Exp>, k: Nt.Exp, b: Nat) -> Data:
  match r:
    case Fa.Flat{c, bs, _}:
      {Nat.is_le(Nat.add(7n+Sc.Fun.size(Ba.put(Sl.Gen.fun(Sl.Code.gen(c, Sl.Env{n, es}, k, nw), f, nw))), Fi.Load(bs)), b) == True{} : Bool}

# Blocks that make no cell
# ------------------------

def Gl() -> Pi.Reg:
  Pi.Reg.global{}

# the instruction i alone: c bytes for it, and 11 for the function
def bare(+i: Nt.Ins, +f: Nt.Fn, +nw: Nat, +s: Nat, +c: Nat, +four: Ld.Four(nw), +fit: Ok(N.fits(7n, 1n+Fi.Top(i, nw))), cells: {Lc.Cells(i, False{}) == False{} : Bool},
  h: @+g: Ok(Fi.Go(Fi.Cls.small{}, Fi.Top(i, nw), U32.from_nat(Fi.Top(i, nw)), Gl())) -> {Nat.is_le(In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(U32.from_nat(Fi.Top(i, nw)), Gl(), 0n))), c) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(7n+Sc.Fun.size(Ba.put(Nt.Fun{f, nw, i})), s), Nat.add(11n+c, s)) == True{} : Bool}:
  +t = Fi.Top(i, nw)
  +m = U32.from_nat(t)
  +u = Fi.top.ge(i, nw)
  %Equal.sym(Em.Seen, Em.Ins.seen(i, U32.from_nat(nw), Em.Seen{0, False{}}), Em.Seen{m, Lc.Cells(i, False{})}, Ld.tested.seen(0n, f, nw, i, N.fits.pred(32n, t, N.fits.more(7n, 25n, 1n+t, fit)))) :
    {Nat.is_le(Nat.add(7n+Sc.Fun.size(Em.Fun.body(_, Em.Type.words(nw), U32.from_nat(nw), i)), s), Nat.add(11n+c, s)) == True{} : Bool}
  %Equal.sym(Bool, Lc.Cells(i, False{}), False{}, cells) : {Nat.is_le(Nat.add(7n+Sc.Fun.size(Em.Fun.body(Em.Seen{m, _}, Em.Type.words(nw), U32.from_nat(nw), i)), s), Nat.add(11n+c, s)) == True{} : Bool}
  +n = {7n+Sc.Fun.size(Em.Fun.body(Em.Seen{m, False{}}, Em.Type.words(nw), U32.from_nat(nw), i)) : Nat}
  Li.lin([n, c, s], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{11n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{11n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, (Ld.body.load(False{}, m, Em.Type.words(nw), U32.from_nat(nw), i, 1n, 1n, c, (%Equal.sym(U32, U32.add(2, U32.sub(m, U32.from_nat(nw))), U32.from_nat(Nat.add(2n, Nat.sub(t, nw))), Ld.locals.num(t, nw, u)) : {Nat.is_le(Lk.Uleb.room(_), 1n) == True{} : Bool}; Nu.room7(Nat.add(2n, Nat.sub(t, nw)), Ld.locals.fit(nw, t, 7n, four, u, fit)) : {Nat.is_le(Lk.Uleb.room(U32.add(2, U32.sub(m, U32.from_nat(nw)))), 1n) == True{} : Bool}), Nu.room7(1n+t, fit), h(Ld.go.small(False{}, t, fit))), {==}))

# a function has at most 4 words, so its locals are few
def fit.end(nw: Nat, h: Ld.Four(nw)) -> Ok(N.fits(7n, 1n+Nat.max(nw, 0n))):
  match nw:
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 0n:
      match h:
    case 5n+_:
      match h:

def fit.least(nw: Nat, h: Ld.Four(nw)) -> Ok(N.fits(7n, 1n+Nat.max(1n+nw, Nat.max(1n+nw, 0n)))):
  match nw:
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 0n:
      match h:
    case 5n+_:
      match h:

# call a function with a list of arguments
def apply(+q: Bool, +a: Cd.Atom, +b: Cd.Atom, +nw: Nat, +four: Ld.Four(nw), +f: Nt.Fn, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +nk: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +st: Sa.Is(env, kn, n, es, nw, 1n), +hk: En.Near(k, nk, nw, 1n)) -> Holds(Fa.Flat{Fl.Code.apply{q, Fa.Atom.flat(env, a), Fa.Atom.flat(env, b)}, bs, u}, f, nw, n, es, k, Nat.add(Nat.add(13n, Nat.add(nk, Nat.add(By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n)))), Fi.Load(bs))):
  bare(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k]}, f, nw, Fi.Load(bs), Nat.add(2n, Nat.add(nk, Nat.add(By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n)))), four, fit.end(nw, four), {==}, g => In.apply(1n, 2n, False{}, nw, U32.from_nat(Fi.Top(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k]}, nw)), Gl(), 0n, q, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k, By.Atom.price(a, kn, 1n), nk, By.Atom.price(b, kn, 1n), Fi.ctx(Fi.Cls.small{}, False{}, nw, Fi.Top(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k]}, nw), U32.from_nat(Fi.Top(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k]}, nw)), Gl(), 0n, g, Fi.top.ge(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k]}, nw), ({==}, K.le.of_zero(Nat.mul(24n, nw)))), En.real(Ft.Wd(n, es, Fa.Atom.flat(env, a)), By.Atom.price(a, kn, 1n), nw, Fi.Cls.small{}, Fi.Top(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k]}, nw), U32.from_nat(Fi.Top(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k]}, nw)), Gl(), g, Fi.top.ge(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k]}, nw), Sa.atom.near(a, env, kn, n, es, nw, 1n, st)), En.real(Ft.Wd(n, es, Fa.Atom.flat(env, b)), By.Atom.price(b, kn, 1n), nw, Fi.Cls.small{}, Fi.Top(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k]}, nw), U32.from_nat(Fi.Top(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k]}, nw)), Gl(), g, Fi.top.ge(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k]}, nw), Sa.atom.near(b, env, kn, n, es, nw, 1n, st)), En.real(k, nk, nw, Fi.Cls.small{}, Fi.Top(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k]}, nw), U32.from_nat(Fi.Top(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k]}, nw)), Gl(), g, Fi.top.ge(Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(q)}, [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k]}, nw), hk)))

def app.cells(f: Nt.Exp, -d: Bool, -x: Nt.Exp, -k: Nt.Exp) -> {Lc.Cells(Sl.Ins.app(d, f, x, k), False{}) == False{} : Bool}:
  Ed.app.any(i => {Lc.Cells(i, False{}) == False{} : Bool}, f, d, x, k, {==}, g => e => {==})

# call the function f
def app.live(+a: Cd.Atom, +b: Cd.Atom, +nw: Nat, +four: Ld.Four(nw), +f: Nt.Fn, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +nk: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +st: Sa.Is(env, kn, n, es, nw, 1n), +hk: En.Near(k, nk, nw, 1n)) -> Holds(Fa.Flat{Fl.Code.app{False{}, Fa.Atom.flat(env, a), Fa.Atom.flat(env, b)}, bs, u}, f, nw, n, es, k, Nat.add(Nat.add(42n, Nat.add(nk, Nat.add(Nat.mul(5n, By.Atom.price(a, kn, 1n)), By.Atom.price(b, kn, 1n)))), Fi.Load(bs))):
  bare(Sl.Ins.app(False{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), f, nw, Fi.Load(bs), Nat.add(31n, Nat.add(nk, Nat.add(Nat.mul(5n, By.Atom.price(a, kn, 1n)), By.Atom.price(b, kn, 1n)))), four, (%Equal.sym(Nat, Fi.Top(Sl.Ins.app(False{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), Nat.max(nw, 0n), Ed.app.top(Ft.Wd(n, es, Fa.Atom.flat(env, a)), False{}, Ft.Wd(n, es, Fa.Atom.flat(env, b)), k, nw)) : Ok(N.fits(7n, 1n+_)); fit.end(nw, four) : Ok(N.fits(7n, 1n+Fi.Top(Sl.Ins.app(False{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw)))), app.cells(Ft.Wd(n, es, Fa.Atom.flat(env, a)), False{}, Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), g => Ed.app.put(Ft.Wd(n, es, Fa.Atom.flat(env, a)), False{}, 1n, 2n, False{}, nw, U32.from_nat(Fi.Top(Sl.Ins.app(False{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw)), Gl(), 0n, Ft.Wd(n, es, Fa.Atom.flat(env, b)), k, By.Atom.price(a, kn, 1n), nk, By.Atom.price(b, kn, 1n), Fi.ctx(Fi.Cls.small{}, False{}, nw, Fi.Top(Sl.Ins.app(False{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), U32.from_nat(Fi.Top(Sl.Ins.app(False{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw)), Gl(), 0n, g, Fi.top.ge(Sl.Ins.app(False{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), ({==}, K.le.of_zero(Nat.mul(24n, nw)))), En.real(Ft.Wd(n, es, Fa.Atom.flat(env, a)), By.Atom.price(a, kn, 1n), nw, Fi.Cls.small{}, Fi.Top(Sl.Ins.app(False{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), U32.from_nat(Fi.Top(Sl.Ins.app(False{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw)), Gl(), g, Fi.top.ge(Sl.Ins.app(False{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), Sa.atom.near(a, env, kn, n, es, nw, 1n, st)), En.real(Ft.Wd(n, es, Fa.Atom.flat(env, b)), By.Atom.price(b, kn, 1n), nw, Fi.Cls.small{}, Fi.Top(Sl.Ins.app(False{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), U32.from_nat(Fi.Top(Sl.Ins.app(False{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw)), Gl(), g, Fi.top.ge(Sl.Ins.app(False{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), Sa.atom.near(b, env, kn, n, es, nw, 1n, st)), En.real(k, nk, nw, Fi.Cls.small{}, Fi.Top(Sl.Ins.app(False{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), U32.from_nat(Fi.Top(Sl.Ins.app(False{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw)), Gl(), g, Fi.top.ge(Sl.Ins.app(False{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), hk)))

def app.dead(+a: Cd.Atom, +b: Cd.Atom, +nw: Nat, +four: Ld.Four(nw), +f: Nt.Fn, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +nk: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +st: Sa.Is(env, kn, n, es, nw, 1n), +hk: En.Near(k, nk, nw, 1n)) -> Holds(Fa.Flat{Fl.Code.app{True{}, Fa.Atom.flat(env, a), Fa.Atom.flat(env, b)}, bs, u}, f, nw, n, es, k, Nat.add(Nat.add(50n, Nat.add(nk, Nat.add(Nat.mul(5n, By.Atom.price(a, kn, 1n)), By.Atom.price(b, kn, 1n)))), Fi.Load(bs))):
  bare(Sl.Ins.app(True{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), f, nw, Fi.Load(bs), Nat.add(39n, Nat.add(nk, Nat.add(Nat.mul(5n, By.Atom.price(a, kn, 1n)), By.Atom.price(b, kn, 1n)))), four, (%Equal.sym(Nat, Fi.Top(Sl.Ins.app(True{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), Nat.max(nw, 0n), Ed.app.top(Ft.Wd(n, es, Fa.Atom.flat(env, a)), True{}, Ft.Wd(n, es, Fa.Atom.flat(env, b)), k, nw)) : Ok(N.fits(7n, 1n+_)); fit.end(nw, four) : Ok(N.fits(7n, 1n+Fi.Top(Sl.Ins.app(True{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw)))), app.cells(Ft.Wd(n, es, Fa.Atom.flat(env, a)), True{}, Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), g => Ed.app.put(Ft.Wd(n, es, Fa.Atom.flat(env, a)), True{}, 1n, 2n, False{}, nw, U32.from_nat(Fi.Top(Sl.Ins.app(True{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw)), Gl(), 0n, Ft.Wd(n, es, Fa.Atom.flat(env, b)), k, By.Atom.price(a, kn, 1n), nk, By.Atom.price(b, kn, 1n), Fi.ctx(Fi.Cls.small{}, False{}, nw, Fi.Top(Sl.Ins.app(True{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), U32.from_nat(Fi.Top(Sl.Ins.app(True{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw)), Gl(), 0n, g, Fi.top.ge(Sl.Ins.app(True{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), ({==}, K.le.of_zero(Nat.mul(24n, nw)))), En.real(Ft.Wd(n, es, Fa.Atom.flat(env, a)), By.Atom.price(a, kn, 1n), nw, Fi.Cls.small{}, Fi.Top(Sl.Ins.app(True{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), U32.from_nat(Fi.Top(Sl.Ins.app(True{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw)), Gl(), g, Fi.top.ge(Sl.Ins.app(True{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), Sa.atom.near(a, env, kn, n, es, nw, 1n, st)), En.real(Ft.Wd(n, es, Fa.Atom.flat(env, b)), By.Atom.price(b, kn, 1n), nw, Fi.Cls.small{}, Fi.Top(Sl.Ins.app(True{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), U32.from_nat(Fi.Top(Sl.Ins.app(True{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw)), Gl(), g, Fi.top.ge(Sl.Ins.app(True{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), Sa.atom.near(b, env, kn, n, es, nw, 1n, st)), En.real(k, nk, nw, Fi.Cls.small{}, Fi.Top(Sl.Ins.app(True{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), U32.from_nat(Fi.Top(Sl.Ins.app(True{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw)), Gl(), g, Fi.top.ge(Sl.Ins.app(True{}, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k), nw), hk)))

# the label that two labels meet at
def least.call(+r: Nat, +o: Nat, +l: Nat, +t: U32, +a: Nt.Exp, +b: Nt.Exp, +k: Nt.Exp, +na: Nat, +nb: Nat, +cx: In.Ctx(r, o, False{}, t, Pi.Reg.global{}, 0n), +ha: Pi.Cheap(a, na), +hb: Pi.Cheap(b, nb)) ->
  {Nat.is_le(In.Z(Em.Ins.put(Nt.Ins.call{3n, [a, b], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{l}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{l}, k)}}, U32.from_nat(l), Pi.Here(t, Pi.Reg.global{}, 0n))), Nat.add(3n, Nat.add(na, Nat.add(nb, Nat.add(In.Dx(l), In.Z(Em.Ins.put(Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{l}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{l}, k)}, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, 0n)))))))) == True{} : Bool}:
  In.node([Pi.Pc.exp{a, 3n}, Pi.Pc.exp{b, 4n}, Pi.Pc.call{U32.from_nat(3n)}, Pi.Pc.bind{l, 5n}, Pi.Pc.code{Em.Ins.put(Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{l}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{l}, k)}, U32.from_nat(1n+l), Em.At.whole(Pi.Here(t, Pi.Reg.global{}, 0n))), 6n}], r, o, False{}, t, Pi.Reg.global{}, 0n, [na, nb, In.Dx(l), In.Z(Em.Ins.put(Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{l}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{l}, k)}, U32.from_nat(1n+l), Pi.Here(t, Pi.Reg.global{}, 0n)))], cx, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}}, (ha, (hb, ({==}, In.whole(Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{l}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{l}, k)}, U32.from_nat(1n+l), t, Pi.Reg.global{}, 0n)))), {==})

def ge.least(+nw: Nat) -> {Nat.is_le(1n+nw, Nat.max(1n+nw, Nat.max(1n+nw, 0n))) == True{} : Bool}:
  Lc.max.l(1n+nw, Nat.max(1n+nw, 0n))

def least(+a: Cd.Atom, +b: Cd.Atom, +nw: Nat, +four: Ld.Four(nw), +f: Nt.Fn, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +nk: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +st: Sa.Is(env, kn, n, es, nw, 1n), +hk: En.Near(k, nk, nw, 1n)) -> Holds(Fa.Flat{Fl.Code.min{Fa.Atom.flat(env, a), Fa.Atom.flat(env, b)}, bs, u}, f, nw, n, es, k, Nat.add(Nat.add(36n, Nat.add(Nat.mul(2n, nk), Nat.add(By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n)))), Fi.Load(bs))):
  bare(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, f, nw, Fi.Load(bs), Nat.add(25n, Nat.add(Nat.mul(2n, nk), Nat.add(By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n)))), four, fit.least(nw, four), {==}, g => Li.lin([In.Z(Em.Ins.put(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, U32.from_nat(nw), Pi.Here(U32.from_nat(Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw)), Gl(), 0n))), In.Z(Em.Ins.put(Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}, U32.from_nat(1n+nw), Pi.Here(U32.from_nat(Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw)), Gl(), 0n))), In.Dx(nw), By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n), nk], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{17n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.mul{2n, Li.Ex.v{5n}}}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, {==}, (least.call(1n, 2n, nw, U32.from_nat(Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw)), Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b)), k, By.Atom.price(a, kn, 1n), By.Atom.price(b, kn, 1n), Fi.ctx(Fi.Cls.small{}, False{}, nw, Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw), U32.from_nat(Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw)), Gl(), 0n, g, Fi.top.ge(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw), ({==}, K.le.of_zero(Nat.mul(24n, nw)))), En.real(Ft.Wd(n, es, Fa.Atom.flat(env, a)), By.Atom.price(a, kn, 1n), nw, Fi.Cls.small{}, Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw), U32.from_nat(Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw)), Gl(), g, Fi.top.ge(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw), Sa.atom.near(a, env, kn, n, es, nw, 1n, st)), En.real(Ft.Wd(n, es, Fa.Atom.flat(env, b)), By.Atom.price(b, kn, 1n), nw, Fi.Cls.small{}, Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw), U32.from_nat(Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw)), Gl(), g, Fi.top.ge(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw), Sa.atom.near(b, env, kn, n, es, nw, 1n, st))), (Fi.dx.le(Fi.Cls.small{}, nw, Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw), U32.from_nat(Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw)), Gl(), g, Fi.top.ge(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw)), (In.found(1n, 2n, False{}, 1n+nw, U32.from_nat(Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw)), Gl(), 0n, Nt.Exp.loc{nw}, k, 2n, nk, Fi.ctx(Fi.Cls.small{}, False{}, 1n+nw, Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw), U32.from_nat(Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw)), Gl(), 0n, g, ge.least(nw), ({==}, K.le.of_zero(Nat.mul(24n, 1n+nw)))), En.real(Nt.Exp.loc{nw}, 2n, 1n+nw, Fi.Cls.small{}, Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw), U32.from_nat(Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw)), Gl(), g, ge.least(nw), En.near.loc(nw, 1n)), En.real(k, nk, nw, Fi.Cls.small{}, Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw), U32.from_nat(Fi.Top(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw)), Gl(), g, Fi.top.ge(Nt.Ins.call{Sl.Rt.min(), [Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, Fa.Atom.flat(env, b))], Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{nw}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{nw}, k)}}, nw), hk)), {==})))))

# no result
def stuck(+c0: Unit, +nw: Nat, +four: Ld.Four(nw), +f: Nt.Fn, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +nk: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +st: Sa.Is(env, kn, n, es, nw, 1n), +hk: En.Near(k, nk, nw, 1n)) -> Holds(Fa.Flat{Fl.Code.stuck{}, bs, u}, f, nw, n, es, k, Nat.add(13n, Fi.Load(bs))):
  bare(Sl.Ins.stuck(), f, nw, Fi.Load(bs), 2n, four, fit.end(nw, four), {==}, g => In.stuck(1n, 2n, False{}, nw, U32.from_nat(Fi.Top(Sl.Ins.stuck(), nw)), Gl(), 0n, Unit{}, Fi.ctx(Fi.Cls.small{}, False{}, nw, Fi.Top(Sl.Ins.stuck(), nw), U32.from_nat(Fi.Top(Sl.Ins.stuck(), nw)), Gl(), 0n, g, Fi.top.ge(Sl.Ins.stuck(), nw), ({==}, K.le.of_zero(Nat.mul(24n, nw))))))

# Every block
# -----------

def any(r: Fa.Flat, +nw: Nat, +four: Ld.Four(nw), +f: Nt.Fn, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +bs: List<&2, Fl.Block>, +x: Nat, +m: Nat, +y: Nat, h1: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(r, Fi.Cls.small{}, n, es, k, nw, t, w, 0n, Nat.add(x, Fi.Load(bs))), h2: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(r, Fi.Cls.mid{}, n, es, k, nw, t, w, 0n, Nat.add(m, Fi.Load(bs))), h3: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(r, Fi.Cls.large{}, n, es, k, nw, t, w, 0n, Nat.add(y, Fi.Load(bs)))) ->
  Holds(r, f, nw, n, es, k, Nat.add(By.Fun.cost(nw, x, m, y), Fi.Load(bs))):
  match r:
    case Fa.Flat{+c, +cs, _}:
      Ld.fun.load(Sl.Code.gen(c, Sl.Env{n, es}, k, nw), f, nw, Fi.Load(cs), Fi.Load(bs), x, m, y, four, h1, h2, h3)

# two lists that nobody uses
def lists.end(g: Cd.Code, +a: Cd.Atom, +b: Cd.Atom, +a2: Cd.Atom, +b2: Cd.Atom, +as: List<&2, Cd.Atom>, +o: Fa.Place, +nw: Nat, +four: Ld.Four(nw), +f: Nt.Fn, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +nk: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +x: Nat, +m: Nat, +y: Nat, +st: Sa.Is(env, kn, n, es, nw, 1n), +hk: En.Near(k, nk, nw, 1n), h1: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, g}}}, o, env, n, bs, u), Fi.Cls.small{}, n, es, k, nw, t, w, 0n, Nat.add(x, Fi.Load(bs))), h2: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, g}}}, o, env, n, bs, u), Fi.Cls.mid{}, n, es, k, nw, t, w, 0n, Nat.add(m, Fi.Load(bs))), h3: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, g}}}, o, env, n, bs, u), Fi.Cls.large{}, n, es, k, nw, t, w, 0n, Nat.add(y, Fi.Load(bs)))) -> Holds(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, g}}}, o, env, n, bs, u), f, nw, n, es, k, Nat.add(By.Block.cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, g}}}, kn, nw, nk, x, m, y), Fi.Load(bs))):
  match g:
    case Cd.Code.ret{+p0}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.ret{p0}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.lit{+p0}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.lit{p0}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.eval{+p0}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.eval{p0}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.app{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.app{p0, p1, p2}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.apply{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.apply{p0, p1, p2}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.call{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.call{p0, p1}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.jump{+p0}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.jump{p0}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.push{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.push{p0, p1, p2}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.tup{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.tup{p0, p1, p2, p3}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.con{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.con{p0, p1, p2}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.clo{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.clo{p0, p1, p2, p3}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.exp{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.exp{p0, p1, p2}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.pap{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.pap{p0, p1, p2, p3}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.open{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.open{p0, p1}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.split{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.split{p0, p1, p2}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.unpair{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.unpair{p0, p1}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.data{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.data{p0, p1}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.mat{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.mat{p0, p1, p2, p3}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.case{+p0, +p1, +p2, +p3, +p4}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.case{p0, p1, p2, p3, p4}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.rfl{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.rfl{p0, p1}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.min{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.min{p0, p1}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.cut{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.cut{p0, p1}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.more{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.cut{as, Cd.Code.more{p0, p1, p2}}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.stuck{}:
      stuck(Unit{}, nw, four, f, env, kn, n, es, k, nk, bs, u, st, hk)

def lists.cut(e: Cd.Code, +a: Cd.Atom, +b: Cd.Atom, +a2: Cd.Atom, +b2: Cd.Atom, +o: Fa.Place, +nw: Nat, +four: Ld.Four(nw), +f: Nt.Fn, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +nk: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +x: Nat, +m: Nat, +y: Nat, +st: Sa.Is(env, kn, n, es, nw, 1n), +hk: En.Near(k, nk, nw, 1n), h1: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, e}}, o, env, n, bs, u), Fi.Cls.small{}, n, es, k, nw, t, w, 0n, Nat.add(x, Fi.Load(bs))), h2: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, e}}, o, env, n, bs, u), Fi.Cls.mid{}, n, es, k, nw, t, w, 0n, Nat.add(m, Fi.Load(bs))), h3: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, e}}, o, env, n, bs, u), Fi.Cls.large{}, n, es, k, nw, t, w, 0n, Nat.add(y, Fi.Load(bs)))) -> Holds(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, e}}, o, env, n, bs, u), f, nw, n, es, k, Nat.add(By.Block.cost(Cd.Code.con{a, b, Cd.Code.con{a2, b2, e}}, kn, nw, nk, x, m, y), Fi.Load(bs))):
  match e:
    case Cd.Code.ret{+p0}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.ret{p0}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.lit{+p0}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.lit{p0}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.eval{+p0}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.eval{p0}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.app{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.app{p0, p1, p2}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.apply{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.apply{p0, p1, p2}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.call{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.call{p0, p1}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.jump{+p0}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.jump{p0}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.push{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.push{p0, p1, p2}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.tup{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.tup{p0, p1, p2, p3}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.con{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.con{p0, p1, p2}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.clo{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.clo{p0, p1, p2, p3}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.exp{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.exp{p0, p1, p2}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.pap{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.pap{p0, p1, p2, p3}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.open{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.open{p0, p1}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.split{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.split{p0, p1, p2}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.unpair{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.unpair{p0, p1}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.data{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.data{p0, p1}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.mat{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.mat{p0, p1, p2, p3}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.case{+p0, +p1, +p2, +p3, +p4}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.case{p0, p1, p2, p3, p4}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.rfl{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.rfl{p0, p1}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.min{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.min{p0, p1}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.cut{+p0, +p1}:
      lists.end(p1, a, b, a2, b2, p0, o, nw, four, f, env, kn, n, es, k, nk, bs, u, x, m, y, st, hk, h1, h2, h3)
    case Cd.Code.more{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.more{p0, p1, p2}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.stuck{}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.con{a2, b2, Cd.Code.stuck{}}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)

def lists(d: Cd.Code, +a: Cd.Atom, +b: Cd.Atom, +o: Fa.Place, +nw: Nat, +four: Ld.Four(nw), +f: Nt.Fn, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +nk: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +x: Nat, +m: Nat, +y: Nat, +st: Sa.Is(env, kn, n, es, nw, 1n), +hk: En.Near(k, nk, nw, 1n), h1: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), Fi.Cls.small{}, n, es, k, nw, t, w, 0n, Nat.add(x, Fi.Load(bs))), h2: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), Fi.Cls.mid{}, n, es, k, nw, t, w, 0n, Nat.add(m, Fi.Load(bs))), h3: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), Fi.Cls.large{}, n, es, k, nw, t, w, 0n, Nat.add(y, Fi.Load(bs)))) -> Holds(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), f, nw, n, es, k, Nat.add(By.Block.cost(Cd.Code.con{a, b, d}, kn, nw, nk, x, m, y), Fi.Load(bs))):
  match d:
    case Cd.Code.ret{+p0}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.ret{p0}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.lit{+p0}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.lit{p0}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.eval{+p0}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.eval{p0}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.app{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.app{p0, p1, p2}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.apply{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.apply{p0, p1, p2}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.call{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.call{p0, p1}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.jump{+p0}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.jump{p0}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.push{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.push{p0, p1, p2}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.tup{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.tup{p0, p1, p2, p3}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.con{+p0, +p1, +p2}:
      lists.cut(p2, a, b, p0, p1, o, nw, four, f, env, kn, n, es, k, nk, bs, u, x, m, y, st, hk, h1, h2, h3)
    case Cd.Code.clo{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.clo{p0, p1, p2, p3}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.exp{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.exp{p0, p1, p2}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.pap{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.pap{p0, p1, p2, p3}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.open{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.open{p0, p1}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.split{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.split{p0, p1, p2}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.unpair{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.unpair{p0, p1}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.data{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.data{p0, p1}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.mat{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.mat{p0, p1, p2, p3}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.case{+p0, +p1, +p2, +p3, +p4}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.case{p0, p1, p2, p3, p4}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.rfl{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.rfl{p0, p1}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.min{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.min{p0, p1}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.cut{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.cut{p0, p1}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.more{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.more{p0, p1, p2}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.stuck{}:
      any(Fa.Code.flat(Cd.Code.con{a, b, Cd.Code.stuck{}}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)

def app(d: Bool, +a: Cd.Atom, +b: Cd.Atom, +nw: Nat, +four: Ld.Four(nw), +f: Nt.Fn, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +nk: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +st: Sa.Is(env, kn, n, es, nw, 1n), +hk: En.Near(k, nk, nw, 1n)) -> Holds(Fa.Flat{Fl.Code.app{d, Fa.Atom.flat(env, a), Fa.Atom.flat(env, b)}, bs, u}, f, nw, n, es, k, Nat.add(Nat.add(By.Two(d, 42n, 50n), Nat.add(nk, Nat.add(Nat.mul(5n, By.Atom.price(a, kn, 1n)), By.Atom.price(b, kn, 1n)))), Fi.Load(bs))):
  match d:
    case False{}:
      app.live(a, b, nw, four, f, env, kn, n, es, k, nk, bs, u, st, hk)
    case True{}:
      app.dead(a, b, nw, four, f, env, kn, n, es, k, nk, bs, u, st, hk)

# FACT: a block has at most the bytes of its cost, when its code fits in each class
def block(c: Cd.Code, +o: Fa.Place, +nw: Nat, +four: Ld.Four(nw), +f: Nt.Fn, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +nk: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +x: Nat, +m: Nat, +y: Nat, +st: Sa.Is(env, kn, n, es, nw, 1n), +hk: En.Near(k, nk, nw, 1n), h1: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(c, o, env, n, bs, u), Fi.Cls.small{}, n, es, k, nw, t, w, 0n, Nat.add(x, Fi.Load(bs))), h2: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(c, o, env, n, bs, u), Fi.Cls.mid{}, n, es, k, nw, t, w, 0n, Nat.add(m, Fi.Load(bs))), h3: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(c, o, env, n, bs, u), Fi.Cls.large{}, n, es, k, nw, t, w, 0n, Nat.add(y, Fi.Load(bs)))) -> Holds(Fa.Code.flat(c, o, env, n, bs, u), f, nw, n, es, k, Nat.add(By.Block.cost(c, kn, nw, nk, x, m, y), Fi.Load(bs))):
  match c:
    case Cd.Code.ret{+p0}:
      any(Fa.Code.flat(Cd.Code.ret{p0}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.lit{+p0}:
      any(Fa.Code.flat(Cd.Code.lit{p0}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.eval{+p0}:
      any(Fa.Code.flat(Cd.Code.eval{p0}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.app{+p0, +p1, +p2}:
      app(p0, p1, p2, nw, four, f, env, kn, n, es, k, nk, bs, u, st, hk)
    case Cd.Code.apply{+p0, +p1, +p2}:
      apply(p0, p1, p2, nw, four, f, env, kn, n, es, k, nk, bs, u, st, hk)
    case Cd.Code.call{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.call{p0, p1}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.jump{+p0}:
      any(Fa.Code.flat(Cd.Code.jump{p0}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.push{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.push{p0, p1, p2}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.tup{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.tup{p0, p1, p2, p3}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.con{+p0, +p1, +p2}:
      lists(p2, p0, p1, o, nw, four, f, env, kn, n, es, k, nk, bs, u, x, m, y, st, hk, h1, h2, h3)
    case Cd.Code.clo{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.clo{p0, p1, p2, p3}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.exp{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.exp{p0, p1, p2}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.pap{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.pap{p0, p1, p2, p3}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.open{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.open{p0, p1}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.split{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.split{p0, p1, p2}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.unpair{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.unpair{p0, p1}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.data{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.data{p0, p1}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.mat{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.mat{p0, p1, p2, p3}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.case{+p0, +p1, +p2, +p3, +p4}:
      any(Fa.Code.flat(Cd.Code.case{p0, p1, p2, p3, p4}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.rfl{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.rfl{p0, p1}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.min{+p0, +p1}:
      least(p0, p1, nw, four, f, env, kn, n, es, k, nk, bs, u, st, hk)
    case Cd.Code.cut{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.cut{p0, p1}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.more{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.more{p0, p1, p2}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.stuck{}:
      any(Fa.Code.flat(Cd.Code.stuck{}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)

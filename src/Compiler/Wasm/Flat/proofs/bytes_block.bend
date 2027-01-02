# flat: the bytes of a block are at most its cost
# ===============================================
#
# A block that calls a function or gives a label back at once makes no cell; the count has its
# exact bytes (bytes.bend: Block.cost). Any other block has the cost of its function.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../Code/impl.bend as Cd
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../Link/impl.bend as Lk
import ../../Link/proofs/locals.bend as Lc
import ../../../../Shared/proofs/lin.bend as L
import ../../Build/proofs/status_code.bend as Sc
import ./bare.bend as Ba
import ../../../Flat/impl.bend as Fa
import ../../../Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_num.bend as Nu
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ./bytes_fits.bend as Fi
import ./bytes_flat.bend as Ft
import ./bytes_state.bend as Sa
import ./bytes_ends.bend as Ed
import ./bytes_load.bend as Ld
import ../../../../Shared/proofs/split.bend as Sz
import ../../../../Shared/proofs/arith.bend as A
import ./terms.bend as Te


# the function f of nw words with the code of r, and the blocks of r, have at most b bytes. The
# code starts with the n words es and the frame k

def Holds(r: Fa.Flat, f: Nt.Fn, +nw: Nat, n: Nat, es: List<&2, Nt.Exp>, k: Nt.Exp, b: Nat) -> Data:
  match r:
    case Fa.Flat{c, bs, _}:
      K.Yes(Nat.is_le(Nat.add(7n+Sc.Fun.size(Ba.put(Sl.Gen.fun(Sl.Code.gen(c, Sl.Env{n, es}, k, nw), f, nw))), Fi.Load(bs)), b))

# Blocks that make no cell
# ------------------------

def Gl() -> Pi.Reg:
  Pi.Reg.global{}

# the instruction i alone: c bytes for it, and 11 for the function
def bare(+i: Nt.Ins, +f: Nt.Fn, +nw: Nat, +s: Nat, +c: Nat, +four: Ld.Four(nw), +fit: K.Yes(N.fits(7n, 1n+Fi.Top(i, nw))), cells: K.No(Lc.Cells(i, False{})),
  h: @+g: K.Yes(Fi.Go(Fi.Cls.small{}, Fi.Top(i, nw), U32.from_nat(Fi.Top(i, nw)), Gl())) -> K.Yes(Nat.is_le(In.Z(Em.Ins.put(i, U32.from_nat(nw), Pi.Here(U32.from_nat(Fi.Top(i, nw)), Gl(), 0n))), c))) ->
  K.Yes(Nat.is_le(Nat.add(7n+Sc.Fun.size(Ba.put(Nt.Fun{f, nw, i})), s), Nat.add(11n+c, s))):
  +t1 = Em.Type.words(nw)
  +t = Fi.Top(i, nw)
  +m = U32.from_nat(t)
  -t2 = U32.add(2, U32.sub(m, U32.from_nat(nw)))
  +u = Fi.top.ge(i, nw)
  %Equal.sym(Em.Seen, Em.Ins.seen(i, U32.from_nat(nw), Em.Seen{0, False{}}), Em.Seen{m, Lc.Cells(i, False{})}, Ld.tested.seen(0n, f, nw, i, N.fits.pred(32n, t, N.fits.more(7n, 25n, 1n+t, fit)))) :
    K.Yes(Nat.is_le(Nat.add(7n+Sc.Fun.size(Em.Fun.body(_, t1, U32.from_nat(nw), i)), s), Nat.add(11n+c, s)))
  %Equal.sym(Bool, Lc.Cells(i, False{}), False{}, cells) : K.Yes(Nat.is_le(Nat.add(7n+Sc.Fun.size(Em.Fun.body(Em.Seen{m, _}, t1, U32.from_nat(nw), i)), s), Nat.add(11n+c, s)))
  +n = {7n+Sc.Fun.size(Em.Fun.body(Em.Seen{m, False{}}, t1, U32.from_nat(nw), i)) : Nat}
  L.le([n, c, s], [L.F{L.V{0n}, L.P{L.C{11n}, L.V{1n}}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.C{11n}, L.V{1n}}, L.V{2n}}, (Ld.body.load(False{}, m, t1, U32.from_nat(nw), i, 1n, 1n, c, (%Equal.sym(U32, t2, U32.from_nat(Nat.add(2n, Nat.sub(t, nw))), Ld.locals.num(t, nw, u)) : K.Yes(Nat.is_le(Lk.Uleb.room(_), 1n)); Nu.room7(Nat.add(2n, Nat.sub(t, nw)), Ld.locals.fit(nw, t, 7n, four, u, fit)) : K.Yes(Nat.is_le(Lk.Uleb.room(t2), 1n))), Nu.room7(1n+t, fit), h(Ld.go.small(False{}, t, fit))), {==}))

# a function has at most 4 words, so its locals are few
def fit.end(nw: Nat, h: Ld.Four(nw)) -> K.Yes(N.fits(7n, 1n+Nat.max(nw, 0n))):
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

def fit.least(nw: Nat, h: Ld.Four(nw)) -> K.Yes(N.fits(7n, 1n+Nat.max(1n+nw, Nat.max(1n+nw, 0n)))):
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

def app.cells(f: Nt.Exp, -d: Bool, -x: Nt.Exp, -k: Nt.Exp) -> K.No(Lc.Cells(Sl.Ins.app(d, f, x, k), False{})):
  Ed.app.any(i => K.No(Lc.Cells(i, False{})), f, d, x, k, {==}, g => e => {==})

# Every block
# -----------

def any(r: Fa.Flat, +nw: Nat, +four: Ld.Four(nw), +f: Nt.Fn, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +bs: List<&2, Fl.Block>, +x: Nat, +m: Nat, +y: Nat, h1: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(r, Fi.Cls.small{}, n, es, k, nw, t, w, 0n, Nat.add(x, Fi.Load(bs))), h2: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(r, Fi.Cls.mid{}, n, es, k, nw, t, w, 0n, Nat.add(m, Fi.Load(bs))), h3: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(r, Fi.Cls.large{}, n, es, k, nw, t, w, 0n, Nat.add(y, Fi.Load(bs)))) ->
  Holds(r, f, nw, n, es, k, Nat.add(By.Fun.cost(nw, x, m, y), Fi.Load(bs))):
  match r:
    case Fa.Flat{+c, +cs, _}:
      Ld.fun.load(Sl.Code.gen(c, Sl.Env{n, es}, k, nw), f, nw, Fi.Load(cs), Fi.Load(bs), x, m, y, four, h1, h2, h3)

def lists(d: Cd.Code, +a: Cd.Atom, +b: Cd.Atom, +o: Fa.Place, +nw: Nat, +four: Ld.Four(nw), +f: Nt.Fn, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +nk: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +x: Nat, +m: Nat, +y: Nat, +st: Sa.Is(env, kn, n, es, nw, 1n), +hk: En.Near(k, nk, nw, 1n), h1: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), Fi.Cls.small{}, n, es, k, nw, t, w, 0n, Nat.add(x, Fi.Load(bs))), h2: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), Fi.Cls.mid{}, n, es, k, nw, t, w, 0n, Nat.add(m, Fi.Load(bs))), h3: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), Fi.Cls.large{}, n, es, k, nw, t, w, 0n, Nat.add(y, Fi.Load(bs)))) -> Holds(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), f, nw, n, es, k, Nat.add(By.Block.cost(Cd.Code.con{a, b, d}, kn, nw, nk, x, m, y), Fi.Load(bs))):
  match d:
    case Cd.Code.ret{+p0}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.lit{+p0}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.eval{+p0}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.app{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.apply{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.call{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.jump{+p0}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.push{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.tup{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.con{+p0, +p1, +p2}:
      match p2:
        case Cd.Code.ret{+p03}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.lit{+p03}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.eval{+p03}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.app{+p03, +p13, +p23}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.apply{+p03, +p13, +p23}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.call{+p03, +p13}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.jump{+p03}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.push{+p03, +p13, +p23}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.tup{+p03, +p13, +p23, +p33}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.con{+p03, +p13, +p23}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.clo{+p03, +p13, +p23, +p33}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.exp{+p03, +p13, +p23}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.pap{+p03, +p13, +p23, +p33}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.open{+p03, +p13}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.split{+p03, +p13, +p23}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.unpair{+p03, +p13}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.data{+p03, +p13}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.mat{+p03, +p13, +p23, +p33}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.case{+p03, +p13, +p23, +p33, +p43}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.rfl{+p03, +p13}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.min{+p03, +p13}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.cut{+p03, +p13}:
          match p13:
            case Cd.Code.ret{+p02}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.lit{+p02}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.eval{+p02}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.app{+p02, +p12, +p22}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.apply{+p02, +p12, +p22}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.call{+p02, +p12}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.jump{+p02}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.push{+p02, +p12, +p22}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.tup{+p02, +p12, +p22, +p32}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.con{+p02, +p12, +p22}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.clo{+p02, +p12, +p22, +p32}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.exp{+p02, +p12, +p22}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.pap{+p02, +p12, +p22, +p32}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.open{+p02, +p12}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.split{+p02, +p12, +p22}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.unpair{+p02, +p12}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.data{+p02, +p12}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.mat{+p02, +p12, +p22, +p32}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.case{+p02, +p12, +p22, +p32, +p42}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.rfl{+p02, +p12}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.min{+p02, +p12}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.cut{+p02, +p12}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.more{+p02, +p12, +p22}:
              any(Fa.Code.flat(Te.con.cut(a, b, p0, p1, p03, p13), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
            case Cd.Code.stuck{}:
              bare(Sl.Ins.stuck(), f, nw, Fi.Load(bs), 2n, four, fit.end(nw, four), {==}, g2 => In.stuck(1n, 2n, False{}, nw, U32.from_nat(Fi.Top(Sl.Ins.stuck(), nw)), Gl(), 0n, Unit{}, Fi.ctx(Fi.Cls.small{}, False{}, nw, Fi.Top(Sl.Ins.stuck(), nw), U32.from_nat(Fi.Top(Sl.Ins.stuck(), nw)), Gl(), 0n, g2, Fi.top.ge(Sl.Ins.stuck(), nw), ({==}, K.le.of_zero(Nat.mul(24n, nw))))))
        case Cd.Code.more{+p03, +p13, +p23}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
        case Cd.Code.stuck{}:
          any(Fa.Code.flat(Te.con.con(a, b, p0, p1, p2), o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.clo{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.exp{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.pap{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.open{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.split{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.unpair{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.data{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.mat{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.case{+p0, +p1, +p2, +p3, +p4}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.rfl{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.min{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.cut{+p0, +p1}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.more{+p0, +p1, +p2}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.stuck{}:
      any(Fa.Code.flat(Cd.Code.con{a, b, d}, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)

# FACT: a block has at most the bytes of its cost, when its code fits in each class
def block(c: Cd.Code, +o: Fa.Place, +nw: Nat, +four: Ld.Four(nw), +f: Nt.Fn, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +nk: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +x: Nat, +m: Nat, +y: Nat, +st: Sa.Is(env, kn, n, es, nw, 1n), +hk: En.Near(k, nk, nw, 1n), h1: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(c, o, env, n, bs, u), Fi.Cls.small{}, n, es, k, nw, t, w, 0n, Nat.add(x, Fi.Load(bs))), h2: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(c, o, env, n, bs, u), Fi.Cls.mid{}, n, es, k, nw, t, w, 0n, Nat.add(m, Fi.Load(bs))), h3: @+t: U32 -> @+w: Pi.Reg -> Fi.Fits(Fa.Code.flat(c, o, env, n, bs, u), Fi.Cls.large{}, n, es, k, nw, t, w, 0n, Nat.add(y, Fi.Load(bs)))) -> Holds(Fa.Code.flat(c, o, env, n, bs, u), f, nw, n, es, k, Nat.add(By.Block.cost(c, kn, nw, nk, x, m, y), Fi.Load(bs))):
  match c:
    case Cd.Code.ret{+p0}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.lit{+p0}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.eval{+p0}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.app{+p0, +p1, +p2}:
      +t9 = Sa.atom.near(p2, env, kn, n, es, nw, 1n, st)
      +t8 = Sa.atom.near(p1, env, kn, n, es, nw, 1n, st)
      +t5: Fi.Cls = Fi.Cls.small{}
      +t4 = Ft.wd.flat(n, es, env, p2)
      +t3 = Ft.wd.flat(n, es, env, p1)
      +t2 = Sl.Ins.app(False{}, Ft.wd.flat(n, es, env, p1), Ft.wd.flat(n, es, env, p2), k)
      +t7 = Fi.top.ge(t2, nw)
      +t1 = Sl.Ins.app(True{}, Ft.wd.flat(n, es, env, p1), Ft.wd.flat(n, es, env, p2), k)
      +t6 = Fi.top.ge(t1, nw)
      Sz.bool(p0, d => Holds(Fa.Flat{Fl.Code.app{d, Fa.Atom.flat(env, p1), Fa.Atom.flat(env, p2)}, bs, u}, f, nw, n, es, k, Nat.add(Nat.add(By.Two(d, 42n, 50n), By.add.price(nk, p1, kn, p2)), Fi.Load(bs))), bare(t1, f, nw, Fi.Load(bs), Nat.add(39n, By.add.price(nk, p1, kn, p2)), four, (%Equal.sym(Nat, Fi.Top(t1, nw), Nat.max(nw, 0n), Ed.app.top(t3, True{}, t4, k, nw)) : K.Yes(N.fits(7n, 1n+_)); fit.end(nw, four) : K.Yes(N.fits(7n, 1n+Fi.Top(t1, nw)))), app.cells(t3, True{}, t4, k), g3 => Ed.app.put(t3, True{}, 1n, 2n, False{}, nw, U32.from_nat(Fi.Top(t1, nw)), Gl(), 0n, t4, k, By.Atom.price(p1, kn, 1n), nk, By.Atom.price(p2, kn, 1n), Fi.ctx(t5, False{}, nw, Fi.Top(t1, nw), U32.from_nat(Fi.Top(t1, nw)), Gl(), 0n, g3, t6, ({==}, K.le.of_zero(Nat.mul(24n, nw)))), En.real(t3, By.Atom.price(p1, kn, 1n), nw, t5, Fi.Top(t1, nw), U32.from_nat(Fi.Top(t1, nw)), Gl(), g3, t6, t8), En.real(t4, By.Atom.price(p2, kn, 1n), nw, t5, Fi.Top(t1, nw), U32.from_nat(Fi.Top(t1, nw)), Gl(), g3, t6, t9), En.real(k, nk, nw, t5, Fi.Top(t1, nw), U32.from_nat(Fi.Top(t1, nw)), Gl(), g3, t6, hk))), bare(t2, f, nw, Fi.Load(bs), Nat.add(31n, By.add.price(nk, p1, kn, p2)), four, (%Equal.sym(Nat, Fi.Top(t2, nw), Nat.max(nw, 0n), Ed.app.top(t3, False{}, t4, k, nw)) : K.Yes(N.fits(7n, 1n+_)); fit.end(nw, four) : K.Yes(N.fits(7n, 1n+Fi.Top(t2, nw)))), app.cells(t3, False{}, t4, k), g2 => Ed.app.put(t3, False{}, 1n, 2n, False{}, nw, U32.from_nat(Fi.Top(t2, nw)), Gl(), 0n, t4, k, By.Atom.price(p1, kn, 1n), nk, By.Atom.price(p2, kn, 1n), Fi.ctx(t5, False{}, nw, Fi.Top(t2, nw), U32.from_nat(Fi.Top(t2, nw)), Gl(), 0n, g2, t7, ({==}, K.le.of_zero(Nat.mul(24n, nw)))), En.real(t3, By.Atom.price(p1, kn, 1n), nw, t5, Fi.Top(t2, nw), U32.from_nat(Fi.Top(t2, nw)), Gl(), g2, t7, t8), En.real(t4, By.Atom.price(p2, kn, 1n), nw, t5, Fi.Top(t2, nw), U32.from_nat(Fi.Top(t2, nw)), Gl(), g2, t7, t9), En.real(k, nk, nw, t5, Fi.Top(t2, nw), U32.from_nat(Fi.Top(t2, nw)), Gl(), g2, t7, hk))))
    case Cd.Code.apply{+p0, +p1, +p2}:
      +t10 = Ft.jump.rt(p0, n, es, env, p1, p2, k)
      +t11 = Fi.top.ge(t10, nw)
      bare(t10, f, nw, Fi.Load(bs), Nat.add(2n, Nat.add(nk, By.add.price2(p1, kn, p2))), four, fit.end(nw, four), {==}, g => In.apply(1n, 2n, False{}, nw, U32.from_nat(Fi.Top(t10, nw)), Gl(), 0n, p0, Ft.wd.flat(n, es, env, p1), Ft.wd.flat(n, es, env, p2), k, By.Atom.price(p1, kn, 1n), nk, By.Atom.price(p2, kn, 1n), Fi.ctx(Fi.Cls.small{}, False{}, nw, Fi.Top(t10, nw), U32.from_nat(Fi.Top(t10, nw)), Gl(), 0n, g, t11, ({==}, K.le.of_zero(Nat.mul(24n, nw)))), En.real(Ft.wd.flat(n, es, env, p1), By.Atom.price(p1, kn, 1n), nw, Fi.Cls.small{}, Fi.Top(t10, nw), U32.from_nat(Fi.Top(t10, nw)), Gl(), g, t11, Sa.atom.near(p1, env, kn, n, es, nw, 1n, st)), En.real(Ft.wd.flat(n, es, env, p2), By.Atom.price(p2, kn, 1n), nw, Fi.Cls.small{}, Fi.Top(t10, nw), U32.from_nat(Fi.Top(t10, nw)), Gl(), g, t11, Sa.atom.near(p2, env, kn, n, es, nw, 1n, st)), En.real(k, nk, nw, Fi.Cls.small{}, Fi.Top(t10, nw), U32.from_nat(Fi.Top(t10, nw)), Gl(), g, t11, hk)))
    case Cd.Code.call{+p0, +p1}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.jump{+p0}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.push{+p0, +p1, +p2}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.tup{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.con{+p0, +p1, +p2}:
      lists(p2, p0, p1, o, nw, four, f, env, kn, n, es, k, nk, bs, u, x, m, y, st, hk, h1, h2, h3)
    case Cd.Code.clo{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.exp{+p0, +p1, +p2}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.pap{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.open{+p0, +p1}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.split{+p0, +p1, +p2}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.unpair{+p0, +p1}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.data{+p0, +p1}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.mat{+p0, +p1, +p2, +p3}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.case{+p0, +p1, +p2, +p3, +p4}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.rfl{+p0, +p1}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.min{+p0, +p1}:
      +t17 = Te.if.none(nw, k)
      +t15: Fi.Cls = Fi.Cls.small{}
      +t12 = {Nt.Ins.call{Sl.Rt.min(), [Ft.wd.flat(n, es, env, p0), Ft.wd.flat(n, es, env, p1)], Te.if.none(nw, k)} : Nt.Ins}
      +t16 = Pi.Here(U32.from_nat(Fi.Top(t12, nw)), Gl(), 0n)
      +t14 = Pi.Here(U32.from_nat(Fi.Top(t12, nw)), Pi.Reg.global{}, 0n)
      +t13 = Fi.top.ge(t12, nw)
      bare(t12, f, nw, Fi.Load(bs), Nat.add(25n, Nat.add(Nat.mul(2n, nk), By.add.price2(p0, kn, p1))), four, fit.least(nw, four), {==}, g4 => L.le([In.Z(Em.Ins.put(t12, U32.from_nat(nw), t16)), In.Z(Em.Ins.put(t17, U32.from_nat(1n+nw), t16)), In.Dx(nw), By.Atom.price(p0, kn, 1n), By.Atom.price(p1, kn, 1n), nk], [L.F{L.V{0n}, L.P{L.C{3n}, L.P{L.V{3n}, L.P{L.V{4n}, L.P{L.V{2n}, L.V{1n}}}}}}, L.F{L.V{2n}, L.C{1n}}, L.F{L.V{1n}, L.P{L.C{17n}, L.P{L.C{0n}, L.P{L.C{4n}, L.M{2n, L.V{5n}}}}}}], L.V{0n}, L.P{L.C{25n}, L.P{L.M{2n, L.V{5n}}, L.P{L.V{3n}, L.V{4n}}}}, (In.node([Pi.Pc.exp{Ft.wd.flat(n, es, env, p0), 3n}, Pi.Pc.exp{Ft.wd.flat(n, es, env, p1), 4n}, Pi.Pc.call{U32.from_nat(3n)}, Pi.Pc.bind{nw, 5n}, Pi.Pc.code{Em.Ins.put(t17, U32.from_nat(1n+nw), Em.At.whole(t14)), 6n}], 1n, 2n, False{}, U32.from_nat(Fi.Top(t12, nw)), Pi.Reg.global{}, 0n, [By.Atom.price(p0, kn, 1n), By.Atom.price(p1, kn, 1n), In.Dx(nw), In.Z(Em.Ins.put(t17, U32.from_nat(1n+nw), t14))], Fi.ctx(t15, False{}, nw, Fi.Top(t12, nw), U32.from_nat(Fi.Top(t12, nw)), Gl(), 0n, g4, t13, ({==}, K.le.of_zero(Nat.mul(24n, nw)))), L.P{L.C{3n}, L.P{L.V{3n}, L.p.V5()}}, (En.real(Ft.wd.flat(n, es, env, p0), By.Atom.price(p0, kn, 1n), nw, t15, Fi.Top(t12, nw), U32.from_nat(Fi.Top(t12, nw)), Gl(), g4, t13, Sa.atom.near(p0, env, kn, n, es, nw, 1n, st)), (En.real(Ft.wd.flat(n, es, env, p1), By.Atom.price(p1, kn, 1n), nw, t15, Fi.Top(t12, nw), U32.from_nat(Fi.Top(t12, nw)), Gl(), g4, t13, Sa.atom.near(p1, env, kn, n, es, nw, 1n, st)), ({==}, In.whole(t17, U32.from_nat(1n+nw), U32.from_nat(Fi.Top(t12, nw)), Pi.Reg.global{}, 0n)))), {==}), (Fi.dx.le(t15, nw, Fi.Top(t12, nw), U32.from_nat(Fi.Top(t12, nw)), Gl(), g4, t13), (In.found(1n, 2n, False{}, 1n+nw, U32.from_nat(Fi.Top(t12, nw)), Gl(), 0n, Nt.Exp.loc{nw}, k, 2n, nk, Fi.ctx(t15, False{}, 1n+nw, Fi.Top(t12, nw), U32.from_nat(Fi.Top(t12, nw)), Gl(), 0n, g4, A.max.l(nw, nw), ({==}, K.of_zero.of2(nw))), En.real(Nt.Exp.loc{nw}, 2n, 1n+nw, t15, Fi.Top(t12, nw), U32.from_nat(Fi.Top(t12, nw)), Gl(), g4, A.max.l(nw, nw), En.near.loc(nw, 1n)), En.real(k, nk, nw, t15, Fi.Top(t12, nw), U32.from_nat(Fi.Top(t12, nw)), Gl(), g4, t13, hk)), {==})))))
    case Cd.Code.cut{+p0, +p1}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.more{+p0, +p1, +p2}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)
    case Cd.Code.stuck{}:
      any(Fa.Code.flat(c, o, env, n, bs, u), nw, four, f, n, es, k, bs, x, m, y, h1, h2, h3)

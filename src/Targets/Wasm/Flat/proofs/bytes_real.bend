# flat: the law count
# ===================
#
# The main block of a def, and the blocks that its code makes, have at most the bytes of the count.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../Build/proofs/status_code.bend as Sc
import ../../../../Compiler/Flat/impl.bend as Fa
import ./bare.bend as Ba
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ./bytes_spec.bend as Sp
import ./bytes_piece.bend as Pi
import ./bytes_fits.bend as Fi
import ./bytes_state.bend as Sa
import ./bytes_block.bend as Bk
import ./bytes_code.bend as Co

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# The sum over all blocks
# -----------------------

def sum.app(xs: List<&2, Fl.Block>, +ys: List<&2, Fl.Block>) -> {Ba.Load(List.append(&2, Fl.Block, xs, ys)) == Nat.add(Ba.Load(xs), Ba.Load(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +x = Ba.Block.load(b)
      Equal.trans(Nat, Nat.add(x, Ba.Load(List.append(&2, Fl.Block, rest, ys))), Nat.add(x, Nat.add(Ba.Load(rest), Ba.Load(ys))), Nat.add(Nat.add(x, Ba.Load(rest)), Ba.Load(ys)),
        Equal.cong(Nat, Nat, n => Nat.add(x, n), Ba.Load(List.append(&2, Fl.Block, rest, ys)), Nat.add(Ba.Load(rest), Ba.Load(ys)), sum.app(rest, ys)),
        Equal.sym(Nat, Nat.add(Nat.add(x, Ba.Load(rest)), Ba.Load(ys)), Nat.add(x, Nat.add(Ba.Load(rest), Ba.Load(ys))), K.add.assoc(x, Ba.Load(rest), Ba.Load(ys))))

def sum.rev(bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>) -> {Ba.Load(Fa.Blocks.rev(bs, r)) == Nat.add(Fi.Load(bs), Ba.Load(r)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +x = Fi.Block.load(b)
      Equal.trans(Nat, Ba.Load(Fa.Blocks.rev(rest, Con{b, r})), Nat.add(Fi.Load(rest), Nat.add(x, Ba.Load(r))), Nat.add(Nat.add(x, Fi.Load(rest)), Ba.Load(r)), sum.rev(rest, Con{b, r}), Sc.swap(x, Fi.Load(rest), Ba.Load(r)))

# the main block of a function, and of any other def
def sum.fun(r: Fa.Flat, +f: Nt.Fn, +then: List<&2, Fl.Block>, +b: Nat, h: Bk.Holds(r, f, 2n, 1n, [Nt.Exp.loc{0n}], Nt.Exp.loc{1n}, b)) -> {Nat.is_le(Ba.Load(Fa.Flat.blocks(r, f, 1n, then)), Nat.add(b, Ba.Load(then))) == True{} : Bool}:
  match r:
    case Fa.Flat{+d, +bs, _}:
      +a = Fa.Blocks.rev(bs, Nil{})
      Li.lin([7n+Sc.Fun.size(Ba.put(Sl.Gen.fun(Sl.Code.gen(d, Sl.Env{1n, [Nt.Exp.loc{0n}]}, Nt.Exp.loc{1n}, 2n), f, 2n))), Fi.Load(bs), Ba.Load(then), b, Ba.Load(List.append(&2, Fl.Block, then, a)), Ba.Load(a)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, {==}, (h, (Pi.same.le(Ba.Load(List.append(&2, Fl.Block, then, a)), Nat.add(Ba.Load(then), Ba.Load(a)), sum.app(then, a)), (Pi.same.le(Ba.Load(a), Nat.add(Fi.Load(bs), 0n), sum.rev(bs, Nil{})), {==}))))

def sum.run(r: Fa.Flat, +f: Nt.Fn, +then: List<&2, Fl.Block>, +b: Nat, h: Bk.Holds(r, f, 1n, 0n, Nil{}, Nt.Exp.loc{0n}, b)) -> {Nat.is_le(Ba.Load(Fa.Flat.blocks(r, f, 0n, then)), Nat.add(b, Ba.Load(then))) == True{} : Bool}:
  match r:
    case Fa.Flat{+d, +bs, _}:
      +a = Fa.Blocks.rev(bs, Nil{})
      Li.lin([7n+Sc.Fun.size(Ba.put(Sl.Gen.fun(Sl.Code.gen(d, Sl.Env{0n, Nil{}}, Nt.Exp.loc{0n}, 1n), f, 1n))), Fi.Load(bs), Ba.Load(then), b, Ba.Load(List.append(&2, Fl.Block, then, a)), Ba.Load(a)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, {==}, (h, (Pi.same.le(Ba.Load(List.append(&2, Fl.Block, then, a)), Nat.add(Ba.Load(then), Ba.Load(a)), sum.app(then, a)), (Pi.same.le(Ba.Load(a), Nat.add(Fi.Load(bs), 0n), sum.rev(bs, Nil{})), {==}))))

def main.fun(+c: Cd.Code, +slim: By.Slim(c), +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +f: Nt.Fn, +u: Nat) -> Bk.Holds(Fa.Code.flat(c, Fa.Place{h, ns}, Fa.Env.of([Sp.Main.atom(True{})]), 1n, Nil{}, u), f, 2n, 1n, [Nt.Exp.loc{0n}], Nt.Exp.loc{1n}, Nat.add(By.Main.cost(c, Sp.Main.know(True{}), 2n), 0n)):
  Bk.block(c, Fa.Place{h, ns}, 2n, Unit{}, f, Fa.Env.of([Sp.Main.atom(True{})]), [Sp.Main.know(True{})], 1n, [Nt.Exp.loc{0n}], Nt.Exp.loc{1n}, 2n, Nil{}, u, By.Code.cost(c, 1n, 2n, [Sp.Main.know(True{})], 2n, False{}), By.Code.cost(c, 2n, 3n, [Sp.Main.know(True{})], 2n, False{}), By.Code.cost(c, 5n, 5n, [Sp.Main.know(True{})], 2n, False{}), Sa.main.fun(1n), ({==}, Sa.near.first(1n)), t => w => Co.fits(c, Fa.Place{h, ns}, Fa.Env.of([Sp.Main.atom(True{})]), [Sp.Main.know(True{})], 1n, [Nt.Exp.loc{0n}], Nil{}, u, Fi.Cls.small{}, Nt.Exp.loc{1n}, 2n, False{}, 2n, t, w, 0n, slim, Sa.main.fun(1n), ({==}, Sa.near.first(1n)), Co.none(2n), Unit{}), t => w => Co.fits(c, Fa.Place{h, ns}, Fa.Env.of([Sp.Main.atom(True{})]), [Sp.Main.know(True{})], 1n, [Nt.Exp.loc{0n}], Nil{}, u, Fi.Cls.mid{}, Nt.Exp.loc{1n}, 2n, False{}, 2n, t, w, 0n, slim, Sa.main.fun(2n), ({==}, Sa.near.first(2n)), Co.none(2n), Unit{}), t => w => Co.fits(c, Fa.Place{h, ns}, Fa.Env.of([Sp.Main.atom(True{})]), [Sp.Main.know(True{})], 1n, [Nt.Exp.loc{0n}], Nil{}, u, Fi.Cls.large{}, Nt.Exp.loc{1n}, 2n, False{}, 2n, t, w, 0n, slim, Sa.main.fun(5n), ({==}, Sa.near.first(5n)), Co.none(2n), Unit{}))

def main.run(+c: Cd.Code, +slim: By.Slim(c), +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +f: Nt.Fn, +u: Nat) -> Bk.Holds(Fa.Code.flat(c, Fa.Place{h, ns}, Fa.Env.of([Sp.Main.atom(False{})]), 0n, Nil{}, u), f, 1n, 0n, Nil{}, Nt.Exp.loc{0n}, Nat.add(By.Main.cost(c, Sp.Main.know(False{}), 1n), 0n)):
  Bk.block(c, Fa.Place{h, ns}, 1n, Unit{}, f, Fa.Env.of([Sp.Main.atom(False{})]), [Sp.Main.know(False{})], 0n, Nil{}, Nt.Exp.loc{0n}, 2n, Nil{}, u, By.Code.cost(c, 1n, 2n, [Sp.Main.know(False{})], 2n, False{}), By.Code.cost(c, 2n, 3n, [Sp.Main.know(False{})], 2n, False{}), By.Code.cost(c, 5n, 5n, [Sp.Main.know(False{})], 2n, False{}), Sa.main.run(1n), ({==}, Sa.near.first(1n)), t => w => Co.fits(c, Fa.Place{h, ns}, Fa.Env.of([Sp.Main.atom(False{})]), [Sp.Main.know(False{})], 0n, Nil{}, Nil{}, u, Fi.Cls.small{}, Nt.Exp.loc{0n}, 2n, False{}, 1n, t, w, 0n, slim, Sa.main.run(1n), ({==}, Sa.near.first(1n)), Co.none(1n), Unit{}), t => w => Co.fits(c, Fa.Place{h, ns}, Fa.Env.of([Sp.Main.atom(False{})]), [Sp.Main.know(False{})], 0n, Nil{}, Nil{}, u, Fi.Cls.mid{}, Nt.Exp.loc{0n}, 2n, False{}, 1n, t, w, 0n, slim, Sa.main.run(2n), ({==}, Sa.near.first(2n)), Co.none(1n), Unit{}), t => w => Co.fits(c, Fa.Place{h, ns}, Fa.Env.of([Sp.Main.atom(False{})]), [Sp.Main.know(False{})], 0n, Nil{}, Nil{}, u, Fi.Cls.large{}, Nt.Exp.loc{0n}, 2n, False{}, 1n, t, w, 0n, slim, Sa.main.run(5n), ({==}, Sa.near.first(5n)), Co.none(1n), Unit{}))

# The law
# -------

def by.sum(+bs: List<&2, Fl.Block>, +then: List<&2, Fl.Block>, +b: Nat, h: {Nat.is_le(Ba.Load(bs), Nat.add(Nat.add(b, 0n), Ba.Load(then))) == True{} : Bool}) -> {Nat.is_le(Sp.Blocks.load(bs), Nat.add(b, Sp.Blocks.load(then))) == True{} : Bool}:
  %K.add.zero(b) : {Nat.is_le(Ba.Load(bs), Nat.add(_, Ba.Load(then))) == True{} : Bool}
  h

def Sp.count(c, slim, fun, h, ns, f, u, then):
  match fun:
    case True{}:
      by.sum(Fa.Flat.blocks(Fa.Code.flat(c, Fa.Place{h, ns}, Fa.Env.of([Sp.Main.atom(True{})]), 1n, Nil{}, u), f, 1n, then), then, By.Main.cost(c, Sp.Main.know(True{}), 2n), sum.fun(Fa.Code.flat(c, Fa.Place{h, ns}, Fa.Env.of([Sp.Main.atom(True{})]), 1n, Nil{}, u), f, then, Nat.add(By.Main.cost(c, Sp.Main.know(True{}), 2n), 0n), main.fun(c, slim, h, ns, f, u)))
    case False{}:
      by.sum(Fa.Flat.blocks(Fa.Code.flat(c, Fa.Place{h, ns}, Fa.Env.of([Sp.Main.atom(False{})]), 0n, Nil{}, u), f, 0n, then), then, By.Main.cost(c, Sp.Main.know(False{}), 1n), sum.run(Fa.Code.flat(c, Fa.Place{h, ns}, Fa.Env.of([Sp.Main.atom(False{})]), 0n, Nil{}, u), f, then, Nat.add(By.Main.cost(c, Sp.Main.know(False{}), 1n), 0n), main.run(c, slim, h, ns, f, u)))

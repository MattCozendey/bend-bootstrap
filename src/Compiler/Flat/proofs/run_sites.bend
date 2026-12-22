# flat: the blocks of a code of K
# ===============================
#
# The blocks that Flat makes for the sites of a code, as a function of the levels, in the
# order of Code.sites (specs.bend). Flat gives exactly these (./run_flat.bend).

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_code.bend as C

def Blocks() -> Data:
  List<&2, Fl.Block>

def Blocks.app(as: List<&2, Fl.Block>, bs: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  List.append(&2, Fl.Block, as, bs)

def Open.blocks(l: Ps.Lv, +n: Nat, body: List<&2, Ps.Lv> -> Nat -> List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  match l:
    case Ps.Lv.con{_, a, b}:
      body([a, b], n)
    case l0:
      body([Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, Ps.Nat.less(Ps.Lv.size(l0))}], 2n+n)

def Blocks.if(ok: Bool, h: Unit -> List<&2, Fl.Block>, m: Unit -> List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  match ok:
    case True{}:
      h(Unit{})
    case False{}:
      m(Unit{})

def Apart.blocks(a: Fl.Atom, bs: Unit -> List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  match a:
    case Fl.Atom.loc{_}:
      bs(Unit{})
    case Fl.Atom.imm{_}:
      Nil{}

def Test.blocks(a: Fl.Atom, ok: Fl.Val -> Bool, bs: Unit -> List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  match a:
    case Fl.Atom.loc{_}:
      bs(Unit{})
    case Fl.Atom.imm{v}:
      Blocks.if(ok(v), bs, z => Nil{})

def Mat.blocks(a: Fl.Atom, k: List<&2, Word(8n)>, h: Unit -> List<&2, Fl.Block>, m: Unit -> List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  match a:
    case Fl.Atom.loc{_}:
      Blocks.app(h(Unit{}), m(Unit{}))
    case Fl.Atom.imm{Fl.Val.lab{j}}:
      Blocks.if(Sd.Name.is_eq(j, k), h, m)
    case Fl.Atom.imm{_}:
      Nil{}

def More.blocks(l: Ps.Lv, h: Unit -> List<&2, Fl.Block>, m: Unit -> List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  match l:
    case Ps.Lv.con{_, _, _}:
      h(Unit{})
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      m(Unit{})
    case _:
      Blocks.app(h(Unit{}), m(Unit{}))

# the blocks of the sites in f, then the one of f itself, which gets m values in the way w,
# then those of rest. u: the number of the first one
def Site.blocks(+f: Cd.Code, +o: Fa.Place, w: Fl.Way, +ls: List<&2, Ps.Lv>, +m: Nat, +u: Nat, inner: List<&2, Fl.Block>, rest: Nat -> List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  +v = Nat.add(C.Sites.count(f, ls, m), u)
  Blocks.app(inner, Con{Fl.Block{Fa.Place.fn(o, v), w, m, C.Code.plain(f, o, ls, m, u)}, rest(1n+v)})

def Code.blocks(c: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat) -> List<&2, Fl.Block>:
  match c:
    case Cd.Code.push{+f, as, +c2}:
      +xs = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n)
      +ys = Ps.Lvs.append(xs, [Ps.Lv.first(Ps.Code.gives(c2))])
      +m = {1n+Ps.Held.count(xs) : Nat}
      Site.blocks(f, o, Fl.Way.frame{}, ys, m, u, Code.blocks(f, o, ys, m, u), v => Code.blocks(c2, o, ls, n, v))
    case Cd.Code.clo{d, +f, as, _}:
      +xs = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n)
      +ys = Ps.Lvs.append(xs, [Ps.Lv.first(False{})])
      +m = {1n+Ps.Held.count(xs) : Nat}
      Site.blocks(f, o, Fl.Way.fun{d}, ys, m, u, Code.blocks(f, o, ys, m, u), v => Nil{})
    case Cd.Code.exp{+f, as, _}:
      +xs = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n)
      +m = Ps.Held.count(xs)
      Site.blocks(f, o, Fl.Way.exp{}, xs, m, u, Code.blocks(f, o, xs, m, u), v => Nil{})
    case Cd.Code.tup{_, _, _, d}:
      Code.blocks(d, o, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u)
    case Cd.Code.con{a, b, d}:
      Code.blocks(d, o, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), 1n+n, u)
    case Cd.Code.pap{_, _, _, d}:
      Code.blocks(d, o, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u)
    case Cd.Code.more{+a, +h, m}:
      +hs = Ps.Atom.fill(ls, a)
      More.blocks(Ps.Atom.lv(ls, a), z => Code.blocks(h, o, hs, n, u), z => Code.blocks(m, o, ls, n, C.More.next(Ps.Atom.lv(ls, a), C.Sites.count(h, hs, n), u)))
    case Cd.Code.open{a, d}:
      Open.blocks(Ps.Atom.lv(ls, a), n, es => m => Code.blocks(d, o, Ps.Lvs.append(ls, es), m, u))
    case Cd.Code.split{_, a, d}:
      Apart.blocks(C.Atom.at(ls, a), z => Code.blocks(d, o, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, u))
    case Cd.Code.unpair{a, d}:
      Apart.blocks(C.Atom.at(ls, a), z => Code.blocks(d, o, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, u))
    case Cd.Code.data{a, d}:
      Test.blocks(C.Atom.at(ls, a), v => Fl.Val.is_data(v), z => Code.blocks(d, o, ls, n, u))
    case Cd.Code.mat{+a, k, +h, m}:
      Mat.blocks(C.Atom.at(ls, a), k, z => Code.blocks(h, o, ls, n, u), z => Code.blocks(m, o, ls, n, C.Mat.next(C.Atom.at(ls, a), C.Sites.count(h, ls, n), u)))
    case Cd.Code.case{a, _, +r, +h, m}:
      +hs = Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n))
      Apart.blocks(C.Atom.at(ls, a), z => Blocks.app(Code.blocks(h, o, hs, Nat.add(r, 1n+n), u), Code.blocks(m, o, ls, 1n+n, Nat.add(C.Sites.count(h, hs, Nat.add(r, 1n+n)), u))))
    case Cd.Code.rfl{a, d}:
      Test.blocks(C.Atom.at(ls, a), v => Fa.Val.is_rfl(v), z => Code.blocks(d, o, ls, n, u))
    case Cd.Code.cut{as, d}:
      Code.blocks(d, o, Ps.Atoms.lvs(ls, as), n, u)
    case _:
      Nil{}

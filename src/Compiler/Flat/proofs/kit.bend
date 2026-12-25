# flat: what a choice of Flat gives, for any property P of the result
# ===================================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Fa

def if.any(-P: Fa.Flat -> Data, ok: Bool, -r: Unit -> Fa.Flat, -s: Unit -> Fa.Flat, x: P(r(Unit{})), y: P(s(Unit{}))) -> P(Fa.Flat.if(ok, r, s)):
  match ok:
    case True{}:
      x
    case False{}:
      y

def apart.any(-P: Fa.Flat -> Data, a: Fl.Atom, -bs: List<&2, Fl.Block>, -u: Nat, -r: Unit -> Fa.Flat, x: P(Fa.Flat.stuck(bs, u)), y: P(r(Unit{}))) -> P(Fa.Flat.apart(a, bs, u, r)):
  match a:
    case Fl.Atom.loc{_}:
      y
    case Fl.Atom.imm{_}:
      x

def test.any(-P: Fa.Flat -> Data, a: Fl.Atom, ok: Fl.Val -> Bool, -bs: List<&2, Fl.Block>, -u: Nat, -r: Unit -> Fa.Flat, -f: Fl.Code -> Fl.Code,
  x: P(Fa.Flat.stuck(bs, u)), y: P(r(Unit{})), z: P(Fa.Flat.with(r(Unit{}), f))) -> P(Fa.Flat.test(a, ok, bs, u, r, f)):
  match a:
    case Fl.Atom.loc{_}:
      z
    case Fl.Atom.imm{v}:
      if.any(P, ok(v), r, z => Fa.Flat.stuck(bs, u), y, x)

def mat.imm(-P: Fa.Flat -> Data, v: Fl.Val, k: List<&2, Word(8n)>, -bs: List<&2, Fl.Block>, -u: Nat, -h: Unit -> Fa.Flat, -m: Unit -> Fa.Flat, -both: Unit -> Fa.Flat,
  x: P(Fa.Flat.stuck(bs, u)), y: P(h(Unit{})), z: P(m(Unit{}))) -> P(Fa.Flat.mat(Fl.Atom.imm{v}, k, bs, u, h, m, both)):
  match v:
    case Fl.Val.lab{j}:
      if.any(P, Sd.Name.is_eq(j, k), h, m, y, z)
    case Fl.Val.rfl{}:
      x
    case Fl.Val.opq{}:
      x
    case Fl.Val.tup{_, _, _}:
      x
    case Fl.Val.ctor{_, _}:
      x
    case Fl.Val.nat{_}:
      x
    case Fl.Val.u32{_}:
      x
    case Fl.Val.word{_, _}:
      x
    case Fl.Val.odd{_}:
      x
    case Fl.Val.fun{_, _}:
      x
    case Fl.Val.exp{_, _}:
      x
    case Fl.Val.nil{}:
      x
    case Fl.Val.con{_, _}:
      x

def mat.any(-P: Fa.Flat -> Data, a: Fl.Atom, k: List<&2, Word(8n)>, -bs: List<&2, Fl.Block>, -u: Nat, -h: Unit -> Fa.Flat, -m: Unit -> Fa.Flat, -both: Unit -> Fa.Flat,
  x: P(Fa.Flat.stuck(bs, u)), y: P(h(Unit{})), z: P(m(Unit{})), w: P(both(Unit{}))) -> P(Fa.Flat.mat(a, k, bs, u, h, m, both)):
  match a:
    case Fl.Atom.loc{_}:
      w
    case Fl.Atom.imm{v}:
      mat.imm(P, v, k, bs, u, h, m, both, x, y, z)

def more.imm(-P: Fa.Flat -> Data, v: Fl.Val, -h: Unit -> Fa.Flat, -m: Unit -> Fa.Flat, -both: Unit -> Fa.Flat, z: P(m(Unit{})), w: P(both(Unit{}))) -> P(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{v}}, h, m, both)):
  match v:
    case Fl.Val.nil{}:
      z
    case Fl.Val.lab{_}:
      w
    case Fl.Val.rfl{}:
      w
    case Fl.Val.opq{}:
      w
    case Fl.Val.tup{_, _, _}:
      w
    case Fl.Val.ctor{_, _}:
      w
    case Fl.Val.nat{_}:
      w
    case Fl.Val.u32{_}:
      w
    case Fl.Val.word{_, _}:
      w
    case Fl.Val.odd{_}:
      w
    case Fl.Val.fun{_, _}:
      w
    case Fl.Val.exp{_, _}:
      w
    case Fl.Val.con{_, _}:
      w

def more.any(-P: Fa.Flat -> Data, s: Fa.Sym, -h: Unit -> Fa.Flat, -m: Unit -> Fa.Flat, -both: Unit -> Fa.Flat, y: P(h(Unit{})), z: P(m(Unit{})), w: P(both(Unit{}))) -> P(Fa.Flat.more(s, h, m, both)):
  match s:
    case Fa.Sym.list{_, _, _}:
      y
    case Fa.Sym.atom{Fl.Atom.loc{_}}:
      w
    case Fa.Sym.atom{Fl.Atom.imm{v}}:
      more.imm(P, v, h, m, both, z, w)

def with.any(-P: Fl.Code -> Data, c: Fl.Code, -f: Fl.Code -> Fl.Code, x: P(Fl.Code.stuck{}), y: P(f(c))) -> P(Fa.Code.with(c, f)):
  match c:
    case Fl.Code.stuck{}:
      x
    case Fl.Code.op{_, _}:
      y
    case Fl.Code.push{_, _, _}:
      y
    case Fl.Code.open{_, _}:
      y
    case Fl.Code.split{_, _, _}:
      y
    case Fl.Code.unpair{_, _}:
      y
    case Fl.Code.pair{_, _, _}:
      y
    case Fl.Code.data{_, _}:
      y
    case Fl.Code.rfl{_, _}:
      y
    case Fl.Code.mat{_, _, _, _}:
      y
    case Fl.Code.norm{_, _}:
      y
    case Fl.Code.arm{_, _, _, _, _, _}:
      y
    case Fl.Code.more{_, _, _}:
      y
    case Fl.Code.num{_, _, _, _}:
      y
    case Fl.Code.test{_, _, _, _, _}:
      y
    case Fl.Code.len{_, _, _}:
      y
    case Fl.Code.at{_, _, _, _, _}:
      y
    case Fl.Code.put{_, _, _, _, _, _}:
      y
    case Fl.Code.ret{_}:
      y
    case Fl.Code.eval{_}:
      y
    case Fl.Code.app{_, _, _}:
      y
    case Fl.Code.apply{_, _, _}:
      y
    case Fl.Code.jump{_, _}:
      y
    case Fl.Code.min{_, _}:
      y

def or.any(-P: Fl.Code -> Data, c: Fl.Code, d: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, x: P(Fl.Code.stuck{}), y: P(f(c, d))) -> P(Fa.Code.or(c, d, f)):
  match c d:
    case Fl.Code.stuck{} Fl.Code.stuck{}:
      x
    case Fl.Code.stuck{} Fl.Code.op{_, _}:
      y
    case Fl.Code.stuck{} Fl.Code.push{_, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.open{_, _}:
      y
    case Fl.Code.stuck{} Fl.Code.split{_, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.unpair{_, _}:
      y
    case Fl.Code.stuck{} Fl.Code.pair{_, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.data{_, _}:
      y
    case Fl.Code.stuck{} Fl.Code.rfl{_, _}:
      y
    case Fl.Code.stuck{} Fl.Code.mat{_, _, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.norm{_, _}:
      y
    case Fl.Code.stuck{} Fl.Code.arm{_, _, _, _, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.more{_, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.num{_, _, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.test{_, _, _, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.len{_, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.at{_, _, _, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.put{_, _, _, _, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.ret{_}:
      y
    case Fl.Code.stuck{} Fl.Code.eval{_}:
      y
    case Fl.Code.stuck{} Fl.Code.app{_, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.apply{_, _, _}:
      y
    case Fl.Code.stuck{} Fl.Code.jump{_, _}:
      y
    case Fl.Code.stuck{} Fl.Code.min{_, _}:
      y
    case Fl.Code.op{_, _} _:
      y
    case Fl.Code.push{_, _, _} _:
      y
    case Fl.Code.open{_, _} _:
      y
    case Fl.Code.split{_, _, _} _:
      y
    case Fl.Code.unpair{_, _} _:
      y
    case Fl.Code.pair{_, _, _} _:
      y
    case Fl.Code.data{_, _} _:
      y
    case Fl.Code.rfl{_, _} _:
      y
    case Fl.Code.mat{_, _, _, _} _:
      y
    case Fl.Code.norm{_, _} _:
      y
    case Fl.Code.arm{_, _, _, _, _, _} _:
      y
    case Fl.Code.more{_, _, _} _:
      y
    case Fl.Code.num{_, _, _, _} _:
      y
    case Fl.Code.test{_, _, _, _, _} _:
      y
    case Fl.Code.len{_, _, _} _:
      y
    case Fl.Code.at{_, _, _, _, _} _:
      y
    case Fl.Code.put{_, _, _, _, _, _} _:
      y
    case Fl.Code.ret{_} _:
      y
    case Fl.Code.eval{_} _:
      y
    case Fl.Code.app{_, _, _} _:
      y
    case Fl.Code.apply{_, _, _} _:
      y
    case Fl.Code.jump{_, _} _:
      y
    case Fl.Code.min{_, _} _:
      y

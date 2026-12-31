# flat: what a choice of Flat gives, for any property P of the result
# ===================================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as Fv
import ../../Face/impl.bend as Fc
import ../impl.bend as Fa
import ../../../Shared/proofs/nums.bend as Nu

def if.any(-P: Fa.Flat -> Data, ok: Bool, -r: Unit -> Fa.Flat, -s: Unit -> Fa.Flat, x: P(r(Unit{})), y: P(s(Unit{}))) -> P(Fa.Flat.if(ok, r, s)):
  match ok:
    case True{}: x
    case False{}: y

def apart.any(-P: Fa.Flat -> Data, a: Fl.Atom, -bs: List<&2, Fl.Block>, -u: Nat, -r: Unit -> Fa.Flat, x: P(Fa.Flat.stuck(bs, u)), y: P(r(Unit{}))) -> P(Fa.Flat.apart(a, bs, u, r)):
  match a:
    case Fl.Atom.loc{_}: y
    case Fl.Atom.imm{_}: x

def test.any(-P: Fa.Flat -> Data, a: Fl.Atom, ok: Fl.Val -> Bool, -bs: List<&2, Fl.Block>, -u: Nat, -r: Unit -> Fa.Flat, -f: Fl.Code -> Fl.Code,
  x: P(Fa.Flat.stuck(bs, u)), y: P(r(Unit{})), z: P(Fa.Flat.with(r(Unit{}), f))) -> P(Fa.Flat.test(a, ok, bs, u, r, f)):
  match a:
    case Fl.Atom.loc{_}: z
    case Fl.Atom.imm{v}: if.any(P, ok(v), r, z => Fa.Flat.stuck(bs, u), y, x)

def mat.imm(-P: Fa.Flat -> Data, v: Fl.Val, k: List<&2, Word(8n)>, -bs: List<&2, Fl.Block>, -u: Nat, -h: Unit -> Fa.Flat, -m: Unit -> Fa.Flat, -both: Unit -> Fa.Flat,
  x: P(Fa.Flat.stuck(bs, u)), y: P(h(Unit{})), z: P(m(Unit{}))) -> P(Fa.Flat.mat(Fl.Atom.imm{v}, k, bs, u, h, m, both)):
  Fv.val.at.f(0n, Fa.Flat, v,
    w => Fa.Flat.mat(Fl.Atom.imm{w}, k, bs, u, h, m, both), _ => Fa.Flat.stuck(bs, u),
    _ => r => P(r), +_ => x, {==}, +j => if.any(P, Sd.Name.is_eq(j, k), h, m, y, z))

def mat.any(-P: Fa.Flat -> Data, a: Fl.Atom, k: List<&2, Word(8n)>, -bs: List<&2, Fl.Block>, -u: Nat, -h: Unit -> Fa.Flat, -m: Unit -> Fa.Flat, -both: Unit -> Fa.Flat,
  x: P(Fa.Flat.stuck(bs, u)), y: P(h(Unit{})), z: P(m(Unit{})), w: P(both(Unit{}))) -> P(Fa.Flat.mat(a, k, bs, u, h, m, both)):
  match a:
    case Fl.Atom.loc{_}: w
    case Fl.Atom.imm{v}: mat.imm(P, v, k, bs, u, h, m, both, x, y, z)

def more.imm(-P: Fa.Flat -> Data, v: Fl.Val, -h: Unit -> Fa.Flat, -m: Unit -> Fa.Flat, -both: Unit -> Fa.Flat, z: P(m(Unit{})), w: P(both(Unit{}))) -> P(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{v}}, h, m, both)):
  Fv.val.at.f(11n, Fa.Flat, v,
    x => Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{x}}, h, m, both), _ => both(Unit{}),
    _ => r => P(r), +_ => w, {==}, z)

def more.any(-P: Fa.Flat -> Data, s: Fa.Sym, -h: Unit -> Fa.Flat, -m: Unit -> Fa.Flat, -both: Unit -> Fa.Flat, y: P(h(Unit{})), z: P(m(Unit{})), w: P(both(Unit{}))) -> P(Fa.Flat.more(s, h, m, both)):
  match s:
    case Fa.Sym.list{_, _, _}: y
    case Fa.Sym.atom{Fl.Atom.loc{_}}: w
    case Fa.Sym.atom{Fl.Atom.imm{v}}: more.imm(P, v, h, m, both, z, w)

def with.any(-P: Fl.Code -> Data, c: Fl.Code, -f: Fl.Code -> Fl.Code, x: P(Fl.Code.stuck{}), y: P(f(c))) -> P(Fa.Code.with(c, f)):
  Fv.code.at.f(Nu.n23(), Fl.Code, c, u => Fa.Code.with(u, f), f, u => r => {c == u : Fl.Code} -> P(r),
    +u => eq => (%eq : P(f(_)); y), {==}, _ => x)({==})

def or.any(-P: Fl.Code -> Data, c: Fl.Code, d: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, x: P(Fl.Code.stuck{}), y: P(f(c, d))) -> P(Fa.Code.or(c, d, f)):
  Fv.code.at.f(Nu.n23(), Fl.Code, c, u => Fa.Code.or(u, d, f), u => f(u, d), u => r => {c == u : Fl.Code} -> P(Fl.Code.stuck{}) -> P(f(c, d)) -> P(r),
    +u => eq => _ => y0 => (%eq : P(f(_, d)); y0), {==},
    ec => x0 => y0 => Fv.code.at.f(Nu.n23(), Fl.Code, d, v => Fa.Code.or(Fl.Code.stuck{}, v, f), v => f(Fl.Code.stuck{}, v), v => r => {d == v : Fl.Code} -> P(Fl.Code.stuck{}) -> P(f(c, d)) -> P(r),
      +v => ed => _ => y1 => (%ec : P(f(_, v)); (%ed : P(f(c, _)); y1)),
      {==}, _ => x1 => _ => x1)({==}, x0, y0))({==}, x, y)

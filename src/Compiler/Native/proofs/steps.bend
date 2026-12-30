# The walk to a call beside, step by step
# ======================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Nt
import ../calls.bend as Nc
import ./alike.bend as A
import ./acts.bend as Ac
import ./scan.bend as Sc
import ./walk.bend as Wa
import ./cover.bend as Co

def Is(m: Wa.MB()) -> Bool:
  K.Maybe.is(Nc.Beside, m)

def Found(+k: Nat, +bs: List<&2, Fl.Block>, +s: Fl.Step, +hs: Nc.Holes()) -> Bool:
  Is(Nc.Beside.find(k, bs, s, hs))

# The holes after a step
# ----------------------

def Next(+m: Maybe<&2, Nc.Holes()>, +xa: Nc.Holes(), +xb: Nc.Holes()) -> Data:
  A.Ex(Nc.Holes(), x => K.P2({m == Some{x} : Maybe<&2, Nc.Holes()>}, A.T(Co.Under(x, xa, xb))))

def under.eq(-hc: Nc.Holes(), +ha: Nc.Holes(), +hb: Nc.Holes(), +xa: Nc.Holes(), +xb: Nc.Holes(), u: A.T(Co.Under(hc, ha, hb)), pa: {Some{ha} == Some{xa} : Maybe<&2, Nc.Holes()>}, pb: {Some{hb} == Some{xb} : Maybe<&2, Nc.Holes()>}) ->
  A.T(Co.Under(hc, xa, xb)):
  %K.some.inj(Nc.Holes(), ha, xa, pa) : A.T(Co.Under(hc, _, xb))
  %K.some.inj(Nc.Holes(), hb, xb, pb) : A.T(Co.Under(hc, ha, _))
  u

def when.next(ba: Bool, bb: Bool, +bc: Bool, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), u: A.T(Co.Under(hc, ha, hb)), +xa: Nc.Holes(), +xb: Nc.Holes(), f: A.T(ba) -> A.T(bb) -> A.T(bc),
  pa: {Nc.Holes.when(ba, ha) == Some{xa} : Maybe<&2, Nc.Holes()>}, pb: {Nc.Holes.when(bb, hb) == Some{xb} : Maybe<&2, Nc.Holes()>}) -> Next(Nc.Holes.when(bc, hc), xa, xb):
  match ba bb:
    case True{} True{}:
      %Equal.sym(Bool, bc, True{}, f({==}, {==})) : Next(Nc.Holes.when(_, hc), xa, xb)
      (hc, ({==}, under.eq(hc, ha, hb, xa, xb, u, pa, pb)))
    case True{} False{}:
      K.none.some(Nc.Holes(), Next(Nc.Holes.when(bc, hc), xa, xb), xb, pb)
    case False{} True{}:
      K.none.some(Nc.Holes(), Next(Nc.Holes.when(bc, hc), xa, xb), xa, pa)
    case False{} False{}:
      K.none.some(Nc.Holes(), Next(Nc.Holes.when(bc, hc), xa, xb), xa, pa)

# the new value is a hole of hc only when it is one of ha or of hb
def under.new(+n: Nat, +hc: Nc.Holes(), +ha: Nc.Holes(), +hb: Nc.Holes(), t: A.T(Bool.or(Nc.Holes.has(ha, n), Nc.Holes.has(hb, n))), u: A.T(Co.Under(hc, ha, hb))) -> A.T(Co.Under(Con{n, hc}, ha, hb)):
  K.and.i(Bool.or(Nc.Holes.has(ha, n), Nc.Holes.has(hb, n)), Co.Under(hc, ha, hb), t, u)

def op.next(ba: Bool, bb: Bool, bc: Bool, cell: Bool, +n: Nat, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: A.T(Co.Under(hc, ha, hb)), +xa: Nc.Holes(), +xb: Nc.Holes(), f: A.T(ba) -> A.T(bb) -> A.T(bc),
  pa: {Nc.Op.holes.if(ba, cell, n, ha) == Some{xa} : Maybe<&2, Nc.Holes()>}, pb: {Nc.Op.holes.if(bb, cell, n, hb) == Some{xb} : Maybe<&2, Nc.Holes()>}) -> Next(Nc.Op.holes.if(bc, cell, n, hc), xa, xb):
  match ba bb bc cell:
    case True{} True{} True{} True{}:
      (hc, ({==}, under.eq(hc, ha, hb, xa, xb, u, pa, pb)))
    case True{} True{} True{} False{}:
      (hc, ({==}, under.eq(hc, ha, hb, xa, xb, u, pa, pb)))
    case True{} True{} False{} True{}:
      K.ff(Next(Nc.Op.holes.if(False{}, True{}, n, hc), xa, xb), f({==}, {==}))
    case True{} True{} False{} False{}:
      K.ff(Next(Nc.Op.holes.if(False{}, False{}, n, hc), xa, xb), f({==}, {==}))
    case True{} False{} True{} True{}:
      (hc, ({==}, under.eq(hc, ha, Con{n, hb}, xa, xb, Co.under.wide2(hc, ha, hb, n, u), pa, pb)))
    case True{} False{} True{} False{}:
      K.none.some(Nc.Holes(), Next(Nc.Op.holes.if(True{}, False{}, n, hc), xa, xb), xb, pb)
    case True{} False{} False{} True{}:
      (Con{n, hc}, ({==}, under.eq(Con{n, hc}, ha, Con{n, hb}, xa, xb, under.new(n, hc, ha, Con{n, hb}, Co.or.j(Nc.Holes.has(ha, n), Nc.Holes.has(Con{n, hb}, n), Co.has.first(n, hb)), Co.under.wide2(hc, ha, hb, n, u)), pa, pb)))
    case True{} False{} False{} False{}:
      K.none.some(Nc.Holes(), Next(Nc.Op.holes.if(False{}, False{}, n, hc), xa, xb), xb, pb)
    case False{} True{} True{} True{}:
      (hc, ({==}, under.eq(hc, Con{n, ha}, hb, xa, xb, Co.under.wide(hc, ha, hb, n, u), pa, pb)))
    case False{} True{} True{} False{}:
      K.none.some(Nc.Holes(), Next(Nc.Op.holes.if(True{}, False{}, n, hc), xa, xb), xa, pa)
    case False{} True{} False{} True{}:
      (Con{n, hc}, ({==}, under.eq(Con{n, hc}, Con{n, ha}, hb, xa, xb, under.new(n, hc, Con{n, ha}, hb, Co.or.i(Nc.Holes.has(Con{n, ha}, n), Nc.Holes.has(hb, n), Co.has.first(n, ha)), Co.under.wide(hc, ha, hb, n, u)), pa, pb)))
    case False{} True{} False{} False{}:
      K.none.some(Nc.Holes(), Next(Nc.Op.holes.if(False{}, False{}, n, hc), xa, xb), xa, pa)
    case False{} False{} True{} True{}:
      (hc, ({==}, under.eq(hc, Con{n, ha}, Con{n, hb}, xa, xb, Co.under.wide2(hc, Con{n, ha}, hb, n, Co.under.wide(hc, ha, hb, n, u)), pa, pb)))
    case False{} False{} True{} False{}:
      K.none.some(Nc.Holes(), Next(Nc.Op.holes.if(True{}, False{}, n, hc), xa, xb), xa, pa)
    case False{} False{} False{} True{}:
      (Con{n, hc}, ({==}, under.eq(Con{n, hc}, Con{n, ha}, Con{n, hb}, xa, xb, under.new(n, hc, Con{n, ha}, Con{n, hb}, Co.or.i(Nc.Holes.has(Con{n, ha}, n), Nc.Holes.has(Con{n, hb}, n), Co.has.first(n, ha)), Co.under.wide2(hc, Con{n, ha}, hb, n, Co.under.wide(hc, ha, hb, n, u))), pa, pb)))
    case False{} False{} False{} False{}:
      K.none.some(Nc.Holes(), Next(Nc.Op.holes.if(False{}, False{}, n, hc), xa, xb), xa, pa)

def test.cover(+a: Fl.Atom, +b: Fl.Atom, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: A.T(Co.Under(hc, ha, hb)), +p: A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha)), +q: A.T(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(b, hb))) ->
  A.T(Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(b, hc)):
  K.and.i(Nc.Atom.is_there(a, hc), Nc.Atom.is_there(b, hc), Co.atom.cover(a, ha, hb, hc, u, K.and.l(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(b, ha), p), K.and.l(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(b, hb), q)), Co.atom.cover(b, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(b, ha), p), K.and.r(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(b, hb), q)))

def at.cover(+a: Fl.Atom, +k: Fl.Atom, +i: Fl.Atom, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: A.T(Co.Under(hc, ha, hb)), +p: A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha)), +q: A.T(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb))) ->
  A.T(Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(k, hc) && Nc.Atom.is_there(i, hc)):
  K.and.i(Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(k, hc), Nc.Atom.is_there(i, hc), K.and.i(Nc.Atom.is_there(a, hc), Nc.Atom.is_there(k, hc), Co.atom.cover(a, ha, hb, hc, u, K.and.l(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(k, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha), Nc.Atom.is_there(i, ha), p)), K.and.l(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(k, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb), Nc.Atom.is_there(i, hb), q))), Co.atom.cover(k, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(k, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha), Nc.Atom.is_there(i, ha), p)), K.and.r(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(k, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb), Nc.Atom.is_there(i, hb), q)))), Co.atom.cover(i, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha), Nc.Atom.is_there(i, ha), p), K.and.r(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb), Nc.Atom.is_there(i, hb), q)))

def put.cover(+a: Fl.Atom, +k: Fl.Atom, +i: Fl.Atom, +x: Fl.Atom, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: A.T(Co.Under(hc, ha, hb)), +p: A.T(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha) && Nc.Atom.is_there(x, ha)), +q: A.T(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb) && Nc.Atom.is_there(x, hb))) ->
  A.T(Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(k, hc) && Nc.Atom.is_there(i, hc) && Nc.Atom.is_there(x, hc)):
  K.and.i(Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(k, hc) && Nc.Atom.is_there(i, hc), Nc.Atom.is_there(x, hc), K.and.i(Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(k, hc), Nc.Atom.is_there(i, hc), K.and.i(Nc.Atom.is_there(a, hc), Nc.Atom.is_there(k, hc), Co.atom.cover(a, ha, hb, hc, u, K.and.l(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(k, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha), Nc.Atom.is_there(i, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha), Nc.Atom.is_there(x, ha), p))), K.and.l(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(k, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb), Nc.Atom.is_there(i, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb), Nc.Atom.is_there(x, hb), q)))), Co.atom.cover(k, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(k, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha), Nc.Atom.is_there(i, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha), Nc.Atom.is_there(x, ha), p))), K.and.r(Nc.Atom.is_there(a, hb), Nc.Atom.is_there(k, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb), Nc.Atom.is_there(i, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb), Nc.Atom.is_there(x, hb), q))))), Co.atom.cover(i, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha), Nc.Atom.is_there(i, ha), K.and.l(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha), Nc.Atom.is_there(x, ha), p)), K.and.r(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb), Nc.Atom.is_there(i, hb), K.and.l(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb), Nc.Atom.is_there(x, hb), q)))), Co.atom.cover(x, ha, hb, hc, u, K.and.r(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha), Nc.Atom.is_there(x, ha), p), K.and.r(Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb), Nc.Atom.is_there(x, hb), q)))

# both walks go on after the instruction c: then the one with hc goes on, too
def holes.next(c: Fl.Code, +n: Nat, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: A.T(Co.Under(hc, ha, hb)), +xa: Nc.Holes(), +xb: Nc.Holes(), pa: {Nc.Code.holes(c, n, ha) == Some{xa} : Maybe<&2, Nc.Holes()>},
  pb: {Nc.Code.holes(c, n, hb) == Some{xb} : Maybe<&2, Nc.Holes()>}) -> Next(Nc.Code.holes(c, n, hc), xa, xb):
  match c:
    case Fl.Code.op{+o, _}:
      op.next(Nc.Op.is_there(o, ha), Nc.Op.is_there(o, hb), Nc.Op.is_there(o, hc), Nc.Op.is_cell(o), n, ha, hb, hc, u, xa, xb, p => q => Co.op.cover(o, ha, hb, hc, u, p, q), pa, pb)
    case Fl.Code.push{_, _, _}:
      (hc, ({==}, under.eq(hc, ha, hb, xa, xb, u, pa, pb)))
    case Fl.Code.open{+a, _}:
      when.next(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hb), Nc.Atom.is_there(a, hc), ha, hb, hc, u, xa, xb, p => q => Co.atom.cover(a, ha, hb, hc, u, p, q), pa, pb)
    case Fl.Code.split{_, +a, _}:
      when.next(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hb), Nc.Atom.is_there(a, hc), ha, hb, hc, u, xa, xb, p => q => Co.atom.cover(a, ha, hb, hc, u, p, q), pa, pb)
    case Fl.Code.unpair{+a, _}:
      when.next(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hb), Nc.Atom.is_there(a, hc), ha, hb, hc, u, xa, xb, p => q => Co.atom.cover(a, ha, hb, hc, u, p, q), pa, pb)
    case Fl.Code.pair{_, +a, _}:
      when.next(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hb), Nc.Atom.is_there(a, hc), ha, hb, hc, u, xa, xb, p => q => Co.atom.cover(a, ha, hb, hc, u, p, q), pa, pb)
    case Fl.Code.data{+a, _}:
      when.next(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hb), Nc.Atom.is_there(a, hc), ha, hb, hc, u, xa, xb, p => q => Co.atom.cover(a, ha, hb, hc, u, p, q), pa, pb)
    case Fl.Code.rfl{+a, _}:
      when.next(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hb), Nc.Atom.is_there(a, hc), ha, hb, hc, u, xa, xb, p => q => Co.atom.cover(a, ha, hb, hc, u, p, q), pa, pb)
    case Fl.Code.mat{+a, _, _, _}:
      when.next(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hb), Nc.Atom.is_there(a, hc), ha, hb, hc, u, xa, xb, p => q => Co.atom.cover(a, ha, hb, hc, u, p, q), pa, pb)
    case Fl.Code.norm{+a, _}:
      when.next(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hb), Nc.Atom.is_there(a, hc), ha, hb, hc, u, xa, xb, p => q => Co.atom.cover(a, ha, hb, hc, u, p, q), pa, pb)
    case Fl.Code.arm{+a, _, _, _, _, _}:
      when.next(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hb), Nc.Atom.is_there(a, hc), ha, hb, hc, u, xa, xb, p => q => Co.atom.cover(a, ha, hb, hc, u, p, q), pa, pb)
    case Fl.Code.more{+a, _, _}:
      when.next(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hb), Nc.Atom.is_there(a, hc), ha, hb, hc, u, xa, xb, p => q => Co.atom.cover(a, ha, hb, hc, u, p, q), pa, pb)
    case Fl.Code.num{_, +a, _, _}:
      when.next(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hb), Nc.Atom.is_there(a, hc), ha, hb, hc, u, xa, xb, p => q => Co.atom.cover(a, ha, hb, hc, u, p, q), pa, pb)
    case Fl.Code.test{_, +a, +b, _, _}:
      when.next(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(b, ha), Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(b, hb), Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(b, hc), ha, hb, hc, u, xa, xb, p => q => test.cover(a, b, ha, hb, hc, u, p, q), pa, pb)
    case Fl.Code.len{+a, _, _}:
      when.next(Nc.Atom.is_there(a, ha), Nc.Atom.is_there(a, hb), Nc.Atom.is_there(a, hc), ha, hb, hc, u, xa, xb, p => q => Co.atom.cover(a, ha, hb, hc, u, p, q), pa, pb)
    case Fl.Code.at{+a, +k, +i, _, _}:
      when.next(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha), Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb), Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(k, hc) && Nc.Atom.is_there(i, hc), ha, hb, hc, u, xa, xb, p => q => at.cover(a, k, i, ha, hb, hc, u, p, q), pa, pb)
    case Fl.Code.put{+a, +k, +i, +x, _, _}:
      when.next(Nc.Atom.is_there(a, ha) && Nc.Atom.is_there(k, ha) && Nc.Atom.is_there(i, ha) && Nc.Atom.is_there(x, ha), Nc.Atom.is_there(a, hb) && Nc.Atom.is_there(k, hb) && Nc.Atom.is_there(i, hb) && Nc.Atom.is_there(x, hb), Nc.Atom.is_there(a, hc) && Nc.Atom.is_there(k, hc) && Nc.Atom.is_there(i, hc) && Nc.Atom.is_there(x, hc), ha, hb, hc, u, xa, xb, p => q => put.cover(a, k, i, x, ha, hb, hc, u, p, q), pa, pb)
    case Fl.Code.ret{_}:
      K.none.some(Nc.Holes(), Next(None{}, xa, xb), xa, pa)
    case Fl.Code.eval{_}:
      K.none.some(Nc.Holes(), Next(None{}, xa, xb), xa, pa)
    case Fl.Code.app{_, _, _}:
      K.none.some(Nc.Holes(), Next(None{}, xa, xb), xa, pa)
    case Fl.Code.apply{_, _, _}:
      K.none.some(Nc.Holes(), Next(None{}, xa, xb), xa, pa)
    case Fl.Code.jump{_, _}:
      K.none.some(Nc.Holes(), Next(None{}, xa, xb), xa, pa)
    case Fl.Code.min{_, _}:
      K.none.some(Nc.Holes(), Next(None{}, xa, xb), xa, pa)
    case Fl.Code.stuck{}:
      K.none.some(Nc.Holes(), Next(None{}, xa, xb), xa, pa)

# The call that starts here
# -------------------------

def with.swap(ok: Bool, +ok2: Bool, m: A.MV(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +ha: Nc.Holes(), +hc: Nc.Holes(), +js: Ac.Fs(), h: A.T(Is(Nc.Beside.with(ok, m, g, as, d, e, ha, js))), f: A.T(ok) -> A.T(ok2)) ->
  A.T(Is(Nc.Beside.with(ok2, m, g, as, d, e, hc, js))):
  match ok m:
    case True{} Some{+ws}:
      %Equal.sym(Bool, ok2, True{}, f({==})) : A.T(Is(Nc.Beside.with(_, Some{ws}, g, as, d, e, hc, js)))
      {==}
    case True{} None{}:
      K.ff(A.T(Is(Nc.Beside.with(ok2, None{}, g, as, d, e, hc, js))), h)
    case False{} Some{+ws}:
      K.ff(A.T(Is(Nc.Beside.with(ok2, Some{ws}, g, as, d, e, hc, js))), h)
    case False{} None{}:
      K.ff(A.T(Is(Nc.Beside.with(ok2, None{}, g, as, d, e, hc, js))), h)

def with.ok(ok: Bool, m: A.MV(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +ha: Nc.Holes(), +js: Ac.Fs(), h: A.T(Is(Nc.Beside.with(ok, m, g, as, d, e, ha, js)))) -> A.T(ok):
  match ok m:
    case True{} _:
      {==}
    case False{} Some{_}:
      h
    case False{} None{}:
      h

def here.cover(c: Fl.Code, +e: Fl.Val, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +js: Ac.Fs(), +u: A.T(Co.Under(hc, ha, hb)), p: A.T(Is(Nc.Beside.here(c, e, ha, js))), q: A.T(Is(Nc.Beside.here(c, e, hb, js)))) ->
  A.T(Is(Nc.Beside.here(c, e, hc, js))):
  match c:
    case Fl.Code.push{+g, +as, +d}:
      with.swap(Nc.Reads.is_beside(Nc.Code.scan(d, Fl.Val.length(e), ha, Nil{})), Nc.Reads.is_beside(Nc.Code.scan(d, Fl.Val.length(e), hc, Nil{})), Fl.Atom.vals(e, as), g, as, d, e, ha, hc, js, p,
        a => Co.beside.cover(d, Fl.Val.length(e), ha, hb, hc, u, a, with.ok(Nc.Reads.is_beside(Nc.Code.scan(d, Fl.Val.length(e), hb, Nil{})), Fl.Atom.vals(e, as), g, as, d, e, hb, js, q)))
    case Fl.Code.op{_, _}:
      p
    case Fl.Code.open{_, _}:
      p
    case Fl.Code.split{_, _, _}:
      p
    case Fl.Code.unpair{_, _}:
      p
    case Fl.Code.pair{_, _, _}:
      p
    case Fl.Code.data{_, _}:
      p
    case Fl.Code.rfl{_, _}:
      p
    case Fl.Code.mat{_, _, _, _}:
      p
    case Fl.Code.norm{_, _}:
      p
    case Fl.Code.arm{_, _, _, _, _, _}:
      p
    case Fl.Code.more{_, _, _}:
      p
    case Fl.Code.num{_, _, _, _}:
      p
    case Fl.Code.test{_, _, _, _, _}:
      p
    case Fl.Code.len{_, _, _}:
      p
    case Fl.Code.at{_, _, _, _, _}:
      p
    case Fl.Code.put{_, _, _, _, _, _}:
      p
    case Fl.Code.ret{_}:
      p
    case Fl.Code.eval{_}:
      p
    case Fl.Code.app{_, _, _}:
      p
    case Fl.Code.apply{_, _, _}:
      p
    case Fl.Code.jump{_, _}:
      p
    case Fl.Code.min{_, _}:
      p
    case Fl.Code.stuck{}:
      p

# One step of the walk
# --------------------

# not found in the steps of m0, but in those of m1: then the walk goes on with some holes
def Went(+hs: Maybe<&2, Nc.Holes()>, -m0: Nc.Holes() -> Wa.MB(), -m1: Nc.Holes() -> Wa.MB()) -> Data:
  A.Ex(Nc.Holes(), x => K.P2({hs == Some{x} : Maybe<&2, Nc.Holes()>}, K.P2(A.F(Is(m0(x))), A.T(Is(m1(x))))))

def went(b: Wa.MB(), hs: Maybe<&2, Nc.Holes()>, -m0: Nc.Holes() -> Wa.MB(), -m1: Nc.Holes() -> Wa.MB(), n: A.F(Is(Nc.Beside.or(b, hs, m0))), f: A.T(Is(Nc.Beside.or(b, hs, m1)))) -> Went(hs, m0, m1):
  match b hs:
    case Some{_} Some{+x}:
      K.ft(Went(Some{x}, m0, m1), n)
    case Some{_} None{}:
      K.ft(Went(None{}, m0, m1), n)
    case None{} Some{+x}:
      (x, ({==}, (n, f)))
    case None{} None{}:
      K.ff(Went(None{}, m0, m1), f)

def or.here(b: Wa.MB(), hs: Maybe<&2, Nc.Holes()>, -more: Nc.Holes() -> Wa.MB(), h: A.T(Is(b))) -> A.T(Is(Nc.Beside.or(b, hs, more))):
  match b hs:
    case Some{_} Some{_}:
      {==}
    case Some{_} None{}:
      {==}
    case None{} Some{+x}:
      K.ff(A.T(Is(more(x))), h)
    case None{} None{}:
      h

def or.on(b: Wa.MB(), hs: Maybe<&2, Nc.Holes()>, -more: Nc.Holes() -> Wa.MB(), +x: Nc.Holes(), e: {hs == Some{x} : Maybe<&2, Nc.Holes()>}, h: A.T(Is(more(x)))) -> A.T(Is(Nc.Beside.or(b, hs, more))):
  match b hs:
    case Some{_} Some{_}:
      {==}
    case Some{_} None{}:
      {==}
    case None{} Some{+y}:
      %Equal.sym(Nc.Holes(), y, x, K.some.inj(Nc.Holes(), y, x, e)) : A.T(Is(more(_)))
      h
    case None{} None{}:
      K.none.some(Nc.Holes(), A.T(False{}), x, e)

def Way.on(-b: Wa.MB(), +hs: Maybe<&2, Nc.Holes()>, -more: Nc.Holes() -> Wa.MB()) -> Type:
  Either<A.T(Is(b)), A.Ex(Nc.Holes(), x => K.P2({hs == Some{x} : Maybe<&2, Nc.Holes()>}, A.T(Is(more(x)))))>

def or.split(b: Wa.MB(), hs: Maybe<&2, Nc.Holes()>, -more: Nc.Holes() -> Wa.MB(), h: A.T(Is(Nc.Beside.or(b, hs, more)))) -> Way.on(b, hs, more):
  match b hs:
    case Some{_} Some{_}:
      Inl{{==}}
    case Some{_} None{}:
      Inl{{==}}
    case None{} Some{+x}:
      Inr{(x, ({==}, h))}
    case None{} None{}:
      Inl{h}

def last.is(b: Wa.MB(), hs: Maybe<&2, Nc.Holes()>, h: A.T(Is(Nc.Beside.or(b, hs, x => None{})))) -> A.T(Is(b)):
  match b hs:
    case Some{_} _:
      {==}
    case None{} Some{_}:
      h
    case None{} None{}:
      h

# Fewer holes
# -----------

def Fewer(+m: Nat, +bs: List<&2, Fl.Block>) -> Type:
  @+s: Fl.Step -> @+ha: Nc.Holes() -> @+hc: Nc.Holes() -> A.T(Co.Under(hc, ha, ha)) -> A.T(Found(m, bs, s, ha)) -> A.T(Found(m, bs, s, hc))

def More(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +js: Ac.Fs()) -> Nc.Holes() -> Wa.MB():
  x => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), x)

def fewer.on(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +hc: Nc.Holes(), +xa: Nc.Holes(), r: Next(Nc.Code.holes(c, Fl.Val.length(e), hc), xa, xa), h: A.T(Is(More(m, bs, c, e, js)(xa))), ih: Fewer(m, bs)) ->
  A.T(Found(1n+m, bs, Wa.St(c, e, js), hc)):
  (+x, w) = r
  (q, u) = w
  or.on(Nc.Beside.here(c, e, hc, js), Nc.Code.holes(c, Fl.Val.length(e), hc), More(m, bs, c, e, js), x, q, ih(Fl.State.step(bs, Fl.State{c, e, js}), xa, x, u, h))

def fewer.go(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +ha: Nc.Holes(), +hc: Nc.Holes(), +u: A.T(Co.Under(hc, ha, ha)), w: Way.on(Nc.Beside.here(c, e, ha, js), Nc.Code.holes(c, Fl.Val.length(e), ha), More(m, bs, c, e, js)), ih: Fewer(m, bs)) ->
  A.T(Found(1n+m, bs, Wa.St(c, e, js), hc)):
  match w:
    case Inl{+p}:
      or.here(Nc.Beside.here(c, e, hc, js), Nc.Code.holes(c, Fl.Val.length(e), hc), More(m, bs, c, e, js), here.cover(c, e, ha, ha, hc, js, u, p, p))
    case Inr{y}:
      (+xa, z) = y
      (+q, h) = z
      fewer.on(m, bs, c, e, js, hc, xa, holes.next(c, Fl.Val.length(e), ha, ha, hc, u, xa, xa, q, q), h, ih)

# what is found with the holes ha is found with fewer of them, maybe before
def fewer(k: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step, +ha: Nc.Holes(), +hc: Nc.Holes(), u: A.T(Co.Under(hc, ha, ha)), h: A.T(Found(k, bs, s, ha))) -> A.T(Found(k, bs, s, hc)):
  match k s:
    case 0n _:
      K.ff(A.T(False{}), h)
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      fewer.go(m, bs, c, e, js, ha, hc, u, or.split(Nc.Beside.here(c, e, ha, js), Nc.Code.holes(c, Fl.Val.length(e), ha), More(m, bs, c, e, js), h), +s2 => +xa => +xc => v => g => fewer(m, bs, s2, xa, xc, v, g))
    case 1n+_ Fl.Step.done{_}:
      h
    case 1n+_ Fl.Step.stuck{}:
      h
    case 1n+_ Fl.Step.wrong{}:
      h

def flip(a: Bool, -b: Bool, h: A.F(b), f: A.T(a) -> A.T(b)) -> A.F(a):
  match a:
    case True{}:
      Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, f({==})), h)
    case False{}:
      {==}

# what is not found is not found with more holes
def more(+k: Nat, +bs: List<&2, Fl.Block>, +s: Fl.Step, +ha: Nc.Holes(), +hc: Nc.Holes(), +u: A.T(Co.Under(hc, ha, ha)), h: A.F(Found(k, bs, s, hc))) -> A.F(Found(k, bs, s, ha)):
  flip(Found(k, bs, s, ha), Found(k, bs, s, hc), h, g => fewer(k, bs, s, ha, hc, u, g))

# Covered holes
# -------------

def Cover(+m: Nat, +bs: List<&2, Fl.Block>) -> Type:
  @+s: Fl.Step -> @+ha: Nc.Holes() -> @+hb: Nc.Holes() -> @+hc: Nc.Holes() -> A.T(Co.Under(hc, ha, hb)) -> A.F(Found(m, bs, s, ha)) -> A.T(Found(1n+m, bs, s, ha)) -> A.F(Found(m, bs, s, hb)) -> A.T(Found(1n+m, bs, s, hb)) ->
    A.T(Found(1n+m, bs, s, hc))

def cover.on(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +hc: Nc.Holes(), +xa: Nc.Holes(), +xb: Nc.Holes(), r: Next(Nc.Code.holes(c, Fl.Val.length(e), hc), xa, xb),
  na: A.F(Is(More(m, bs, c, e, js)(xa))), fa: A.T(Is(More(1n+m, bs, c, e, js)(xa))), nb: A.F(Is(More(m, bs, c, e, js)(xb))), fb: A.T(Is(More(1n+m, bs, c, e, js)(xb))), ih: Cover(m, bs)) -> A.T(Found(2n+m, bs, Wa.St(c, e, js), hc)):
  (+x, w) = r
  (q, u) = w
  or.on(Nc.Beside.here(c, e, hc, js), Nc.Code.holes(c, Fl.Val.length(e), hc), More(1n+m, bs, c, e, js), x, q, ih(Fl.State.step(bs, Fl.State{c, e, js}), xa, xb, x, u, na, fa, nb, fb))

def cover.go(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: A.T(Co.Under(hc, ha, hb)), wa: Went(Nc.Code.holes(c, Fl.Val.length(e), ha), More(m, bs, c, e, js), More(1n+m, bs, c, e, js)),
  wb: Went(Nc.Code.holes(c, Fl.Val.length(e), hb), More(m, bs, c, e, js), More(1n+m, bs, c, e, js)), ih: Cover(m, bs)) -> A.T(Found(2n+m, bs, Wa.St(c, e, js), hc)):
  (+xa, (qa, (na, fa))) = wa
  (+xb, (qb, (nb, fb))) = wb
  cover.on(m, bs, c, e, js, hc, xa, xb, holes.next(c, Fl.Val.length(e), ha, hb, hc, u, xa, xb, qa, qb), na, fa, nb, fb, ih)

# the call after k steps is found with ha and with hb, and so it is with the holes under them
def cover(k: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step, +ha: Nc.Holes(), +hb: Nc.Holes(), +hc: Nc.Holes(), +u: A.T(Co.Under(hc, ha, hb)), na: A.F(Found(k, bs, s, ha)), fa: A.T(Found(1n+k, bs, s, ha)), nb: A.F(Found(k, bs, s, hb)), fb: A.T(Found(1n+k, bs, s, hb))) ->
  A.T(Found(1n+k, bs, s, hc)):
  match k s:
    case 0n Fl.Step.next{Fl.State{+c, +e, +js}}:
      or.here(Nc.Beside.here(c, e, hc, js), Nc.Code.holes(c, Fl.Val.length(e), hc), More(0n, bs, c, e, js),
        here.cover(c, e, ha, hb, hc, js, u, last.is(Nc.Beside.here(c, e, ha, js), Nc.Code.holes(c, Fl.Val.length(e), ha), fa), last.is(Nc.Beside.here(c, e, hb, js), Nc.Code.holes(c, Fl.Val.length(e), hb), fb)))
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      cover.go(m, bs, c, e, js, ha, hb, hc, u, went(Nc.Beside.here(c, e, ha, js), Nc.Code.holes(c, Fl.Val.length(e), ha), More(m, bs, c, e, js), More(1n+m, bs, c, e, js), na, fa),
        went(Nc.Beside.here(c, e, hb, js), Nc.Code.holes(c, Fl.Val.length(e), hb), More(m, bs, c, e, js), More(1n+m, bs, c, e, js), nb, fb),
        +s2 => +xa => +xb => +xc => v => n1 => f1 => n2 => f2 => cover(m, bs, s2, xa, xb, xc, v, n1, f1, n2, f2))
    case 0n Fl.Step.done{_}:
      fa
    case 0n Fl.Step.stuck{}:
      fa
    case 0n Fl.Step.wrong{}:
      fa
    case 1n+_ Fl.Step.done{_}:
      fa
    case 1n+_ Fl.Step.stuck{}:
      fa
    case 1n+_ Fl.Step.wrong{}:
      fa

# The state where the call starts
# -------------------------------

# s is the push of the frame of b, before the code of b
def At(s: Fl.Step, b: Nc.Beside) -> Data:
  match s b:
    case Fl.Step.next{Fl.State{Fl.Code.push{+g, +as, +d}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.P2({d == c : Fl.Code}, K.P2({e == u : Fl.Val}, K.P2({g == f : Nt.Fn}, K.P2({Fl.Atom.vals(e, as) == Some{vs} : A.MV()}, K.P2({gs == Nc.Holes.frame(as, hs) : Nc.Holes()}, {js == js2 : Ac.Fs()})))))
    case _ _:
      {False{} == True{} : Bool}

def with.at(ok: Bool, m: A.MV(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +b: Nc.Beside, p: {Fl.Atom.vals(e, as) == m : A.MV()}, h: {Nc.Beside.with(ok, m, g, as, d, e, hs, js) == Some{b} : Wa.MB()}) ->
  At(Wa.St(Fl.Code.push{g, as, d}, e, js), b):
  match ok m:
    case True{} Some{+ws}:
      %K.some.inj(Nc.Beside, Nc.Beside{d, e, hs, Fl.Frame{g, ws}, Nc.Holes.frame(as, hs), js}, b, h) : At(Wa.St(Fl.Code.push{g, as, d}, e, js), _)
      ({==}, ({==}, ({==}, (p, ({==}, {==})))))
    case True{} None{}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.push{g, as, d}, e, js), b), b, h)
    case False{} Some{_}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.push{g, as, d}, e, js), b), b, h)
    case False{} None{}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.push{g, as, d}, e, js), b), b, h)

def here.at(c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +b: Nc.Beside, h: {Nc.Beside.here(c, e, hs, js) == Some{b} : Wa.MB()}) -> At(Wa.St(c, e, js), b):
  match c:
    case Fl.Code.push{+g, +as, +d}:
      with.at(Nc.Reads.is_beside(Nc.Code.scan(d, Fl.Val.length(e), hs, Nil{})), Fl.Atom.vals(e, as), g, as, d, e, hs, js, b, {==}, h)
    case Fl.Code.op{+x0, +x1}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.op{x0, x1}, e, js), b), b, h)
    case Fl.Code.open{+x0, +x1}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.open{x0, x1}, e, js), b), b, h)
    case Fl.Code.split{+x0, +x1, +x2}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.split{x0, x1, x2}, e, js), b), b, h)
    case Fl.Code.unpair{+x0, +x1}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.unpair{x0, x1}, e, js), b), b, h)
    case Fl.Code.pair{+x0, +x1, +x2}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.pair{x0, x1, x2}, e, js), b), b, h)
    case Fl.Code.data{+x0, +x1}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.data{x0, x1}, e, js), b), b, h)
    case Fl.Code.rfl{+x0, +x1}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.rfl{x0, x1}, e, js), b), b, h)
    case Fl.Code.mat{+x0, +x1, +x2, +x3}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.mat{x0, x1, x2, x3}, e, js), b), b, h)
    case Fl.Code.norm{+x0, +x1}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.norm{x0, x1}, e, js), b), b, h)
    case Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.arm{x0, x1, x2, x3, x4, x5}, e, js), b), b, h)
    case Fl.Code.more{+x0, +x1, +x2}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.more{x0, x1, x2}, e, js), b), b, h)
    case Fl.Code.num{+x0, +x1, +x2, +x3}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.num{x0, x1, x2, x3}, e, js), b), b, h)
    case Fl.Code.test{+x0, +x1, +x2, +x3, +x4}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.test{x0, x1, x2, x3, x4}, e, js), b), b, h)
    case Fl.Code.len{+x0, +x1, +x2}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.len{x0, x1, x2}, e, js), b), b, h)
    case Fl.Code.at{+x0, +x1, +x2, +x3, +x4}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.at{x0, x1, x2, x3, x4}, e, js), b), b, h)
    case Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.put{x0, x1, x2, x3, x4, x5}, e, js), b), b, h)
    case Fl.Code.ret{+x0}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.ret{x0}, e, js), b), b, h)
    case Fl.Code.eval{+x0}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.eval{x0}, e, js), b), b, h)
    case Fl.Code.app{+x0, +x1, +x2}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.app{x0, x1, x2}, e, js), b), b, h)
    case Fl.Code.apply{+x0, +x1, +x2}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.apply{x0, x1, x2}, e, js), b), b, h)
    case Fl.Code.jump{+x0, +x1}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.jump{x0, x1}, e, js), b), b, h)
    case Fl.Code.min{+x0, +x1}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.min{x0, x1}, e, js), b), b, h)
    case Fl.Code.stuck{}:
      K.none.some(Nc.Beside, At(Wa.St(Fl.Code.stuck{}, e, js), b), b, h)

def last.eq(b: Wa.MB(), hs: Maybe<&2, Nc.Holes()>, +x: Nc.Beside, h: {Nc.Beside.or(b, hs, y => None{}) == Some{x} : Wa.MB()}) -> {b == Some{x} : Wa.MB()}:
  match b hs:
    case Some{_} Some{_}:
      h
    case Some{_} None{}:
      h
    case None{} Some{_}:
      h
    case None{} None{}:
      h

def Went.eq(-m0: Nc.Holes() -> Wa.MB(), -m1: Nc.Holes() -> Wa.MB(), +b: Nc.Beside) -> Data:
  A.Ex(Nc.Holes(), x => K.P2(A.F(Is(m0(x))), {m1(x) == Some{b} : Wa.MB()}))

def went.eq(a: Wa.MB(), hs: Maybe<&2, Nc.Holes()>, -m0: Nc.Holes() -> Wa.MB(), -m1: Nc.Holes() -> Wa.MB(), +b: Nc.Beside, n: A.F(Is(Nc.Beside.or(a, hs, m0))), f: {Nc.Beside.or(a, hs, m1) == Some{b} : Wa.MB()}) -> Went.eq(m0, m1, b):
  match a hs:
    case Some{_} Some{_}:
      K.ft(Went.eq(m0, m1, b), n)
    case Some{_} None{}:
      K.ft(Went.eq(m0, m1, b), n)
    case None{} Some{+x}:
      (x, (n, f))
    case None{} None{}:
      K.none.some(Nc.Beside, Went.eq(m0, m1, b), b, f)

def at.go(+m: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +b: Nc.Beside, w: Went.eq(More(m, bs, c, e, js), More(1n+m, bs, c, e, js), b),
  ih: @+s: Fl.Step -> @+x: Nc.Holes() -> A.F(Found(m, bs, s, x)) -> {Nc.Beside.find(1n+m, bs, s, x) == Some{b} : Wa.MB()} -> At(Fl.State.run(m, bs, s), b)) -> At(Fl.State.run(1n+m, bs, Wa.St(c, e, js)), b):
  (+x, (n, f)) = w
  ih(Fl.State.step(bs, Fl.State{c, e, js}), x, n, f)

# the call that is found after k steps, and not before, starts where the machine is after k steps
def at(k: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step, +hs: Nc.Holes(), +b: Nc.Beside, n: A.F(Found(k, bs, s, hs)), f: {Nc.Beside.find(1n+k, bs, s, hs) == Some{b} : Wa.MB()}) -> At(Fl.State.run(k, bs, s), b):
  match k s:
    case 0n Fl.Step.next{Fl.State{+c, +e, +js}}:
      here.at(c, e, hs, js, b, last.eq(Nc.Beside.here(c, e, hs, js), Nc.Code.holes(c, Fl.Val.length(e), hs), b, f))
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      at.go(m, bs, c, e, js, b, went.eq(Nc.Beside.here(c, e, hs, js), Nc.Code.holes(c, Fl.Val.length(e), hs), More(m, bs, c, e, js), More(1n+m, bs, c, e, js), b, n, f), +s2 => +x => n2 => f2 => at(m, bs, s2, x, b, n2, f2))
    case 0n Fl.Step.done{+v}:
      K.none.some(Nc.Beside, At(Fl.State.run(0n, bs, Fl.Step.done{v}), b), b, f)
    case 0n Fl.Step.stuck{}:
      K.none.some(Nc.Beside, At(Fl.State.run(0n, bs, Fl.Step.stuck{}), b), b, f)
    case 0n Fl.Step.wrong{}:
      K.none.some(Nc.Beside, At(Fl.State.run(0n, bs, Fl.Step.wrong{}), b), b, f)
    case 1n+(+m) Fl.Step.done{+v}:
      K.none.some(Nc.Beside, At(Fl.State.run(1n+m, bs, Fl.Step.done{v}), b), b, f)
    case 1n+(+m) Fl.Step.stuck{}:
      K.none.some(Nc.Beside, At(Fl.State.run(1n+m, bs, Fl.Step.stuck{}), b), b, f)
    case 1n+(+m) Fl.Step.wrong{}:
      K.none.some(Nc.Beside, At(Fl.State.run(1n+m, bs, Fl.Step.wrong{}), b), b, f)

def Runs(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{_}:
      True{}
    case _:
      False{}

# after one step more the machine still runs
def at.runs(-G: Type, s: Fl.Step, +bs: List<&2, Fl.Block>, b: Nc.Beside, h: At(s, b), w: {Fl.State.run(1n, bs, s) == Fl.Step.wrong{} : Fl.Step}) -> G:
  match s b:
    case Fl.Step.next{Fl.State{Fl.Code.push{+g, +as, +d}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      (_, (_, (_, (v, _)))) = h
      K.ft(G, Equal.cong(Fl.Step, Bool, x => Runs(x), Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, js}}}, Fl.Step.wrong{},
        (%v : {Fl.Step.with(_, xs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, xs}, js}}}) == Fl.Step.wrong{} : Fl.Step}; w)))
    case Fl.Step.next{Fl.State{Fl.Code.op{_, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.open{_, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.split{_, _, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.unpair{_, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.pair{_, _, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.data{_, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.rfl{_, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.mat{_, _, _, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.norm{_, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.arm{_, _, _, _, _, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.more{_, _, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.num{_, _, _, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.test{_, _, _, _, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.len{_, _, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.at{_, _, _, _, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.put{_, _, _, _, _, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.ret{_}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.eval{_}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.app{_, _, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.apply{_, _, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.jump{_, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.min{_, _}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.next{Fl.State{Fl.Code.stuck{}, _, _}} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.done{_} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.stuck{} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)
    case Fl.Step.wrong{} Nc.Beside{_, _, _, Fl.Frame{_, _}, _, _}:
      K.ff(G, h)

# b and r have the same code, values and frame
def Core(b: Nc.Beside, r: Nc.Beside) -> Data:
  match b r:
    case Nc.Beside{+c, +e, _, Fl.Frame{+g, +vs}, _, _} Nc.Beside{+d, +u, _, Fl.Frame{+h, +ws}, _, _}:
      K.P2({c == d : Fl.Code}, K.P2({e == u : Fl.Val}, K.P2({g == h : Nt.Fn}, {vs == ws : Fl.Val})))

def back(-X: Type, -a: X, -b: X, -c: X, p: {a == b : X}, q: {a == c : X}) -> {b == c : X}:
  Equal.trans(X, b, a, c, Equal.sym(X, a, b, p), q)

def at.core(s: Fl.Step, b: Nc.Beside, r: Nc.Beside, h: At(s, b), i: At(s, r)) -> Core(b, r):
  match s b r:
    case Fl.Step.next{Fl.State{Fl.Code.push{+g, +as, +d}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      (a1, (a2, (a3, (a4, _)))) = h
      (b1, (b2, (b3, (b4, _)))) = i
      (back(Fl.Code, d, c, c2, a1, b1), (back(Fl.Val, e, u, u2, a2, b2), (back(Nt.Fn, g, f, f2, a3, b3), K.some.inj(Fl.Val, vs, vs2, back(A.MV(), Fl.Atom.vals(e, as), Some{vs}, Some{vs2}, a4, b4)))))
    case Fl.Step.next{Fl.State{Fl.Code.op{_, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.open{_, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.split{_, _, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.unpair{_, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.pair{_, _, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.data{_, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.rfl{_, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.mat{_, _, _, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.norm{_, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.arm{_, _, _, _, _, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.more{_, _, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.num{_, _, _, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.test{_, _, _, _, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.len{_, _, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.at{_, _, _, _, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.put{_, _, _, _, _, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.ret{_}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.eval{_}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.app{_, _, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.apply{_, _, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.jump{_, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.min{_, _}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.next{Fl.State{Fl.Code.stuck{}, _, _}} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.done{_} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.stuck{} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)
    case Fl.Step.wrong{} Nc.Beside{+c, +e0, +hs, Fl.Frame{+f, +vs}, +gs, +js2} Nc.Beside{+c2, +u2, +hs2, Fl.Frame{+f2, +vs2}, +gs2, +js3}:
      K.ff(Core(Nc.Beside{c, e0, hs, Fl.Frame{f, vs}, gs, js2}, Nc.Beside{c2, u2, hs2, Fl.Frame{f2, vs2}, gs2, js3}), h)

# The holes of the frame of b
# ---------------------------

# each hole is a level up to n
def Range(hs: Nc.Holes(), +n: Nat) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{j, rest}:
      Nat.is_le(j, n) && Range(rest, n)

# the first value is a hole, and each hole is a value
def Fit(b: Nc.Beside) -> Data:
  match b:
    case Nc.Beside{_, _, _, Fl.Frame{_, +vs}, +gs, _}:
      K.P2(A.T(Nc.Holes.has(gs, 0n)), A.T(Range(gs, Fl.Val.length(vs))))

def Atoms.count(as: List<&2, Fl.Atom>) -> Nat:
  match as:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Atoms.count(rest)

def count.con(a: A.MV(), b: A.MV(), +n: Nat, +vs: Fl.Val, h: {Fl.Atom.vals.con(a, b) == Some{vs} : A.MV()}, ih: @+ws: Fl.Val -> {b == Some{ws} : A.MV()} -> {Fl.Val.length(ws) == n : Nat}) -> {Fl.Val.length(vs) == 1n+n : Nat}:
  match a b:
    case Some{+x} Some{+xs}:
      %K.some.inj(Fl.Val, Fl.Val.con{x, xs}, vs, h) : {Fl.Val.length(_) == 1n+n : Nat}
      Equal.cong(Nat, Nat, i => 1n+i, Fl.Val.length(xs), n, ih(xs, {==}))
    case Some{_} None{}:
      K.none.some(Fl.Val, {Fl.Val.length(vs) == 1n+n : Nat}, vs, h)
    case None{} Some{_}:
      K.none.some(Fl.Val, {Fl.Val.length(vs) == 1n+n : Nat}, vs, h)
    case None{} None{}:
      K.none.some(Fl.Val, {Fl.Val.length(vs) == 1n+n : Nat}, vs, h)

def vals.count(as: List<&2, Fl.Atom>, +e: Fl.Val, +vs: Fl.Val, h: {Fl.Atom.vals(e, as) == Some{vs} : A.MV()}) -> {Fl.Val.length(vs) == Atoms.count(as) : Nat}:
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, h) : {Fl.Val.length(_) == 0n : Nat}
      {==}
    case Con{+a, +rest}:
      count.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), Atoms.count(rest), vs, h, +ws => g => vals.count(rest, e, ws, g))

def range.add(b: Bool, +j: Nat, +hs: Nc.Holes(), +n: Nat, l: A.T(Nat.is_le(j, n)), r: A.T(Range(hs, n))) -> A.T(Range(Nc.Holes.add(b, j, hs), n)):
  match b:
    case True{}:
      r
    case False{}:
      K.and.i(Nat.is_le(j, n), Range(hs, n), l, r)

def kept.range(as: List<&2, Fl.Atom>, +i: Nat, +hs: Nc.Holes()) -> A.T(Range(Nc.Holes.kept(as, 1n+i, hs), Nat.add(i, Atoms.count(as)))):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +n = Atoms.count(rest)
      %Equal.sym(Nat, Nat.add(i, 1n+n), 1n+Nat.add(i, n), K.add.succ(i, n)) : A.T(Range(Nc.Holes.add(Nc.Atom.is_there(a, hs), 1n+i, Nc.Holes.kept(rest, 2n+i, hs)), _))
      range.add(Nc.Atom.is_there(a, hs), 1n+i, Nc.Holes.kept(rest, 2n+i, hs), 1n+Nat.add(i, n), K.le.both(i, Nat.add(i, n), K.le.add(i, n)), kept.range(rest, 1n+i, hs))

def frame.range(+as: List<&2, Fl.Atom>, +hs: Nc.Holes(), +n: Nat, e: {n == Atoms.count(as) : Nat}) -> A.T(Range(Nc.Holes.frame(as, hs), n)):
  %Equal.sym(Nat, n, Atoms.count(as), e) : A.T(Range(Nc.Holes.frame(as, hs), _))
  K.and.i(Nat.is_le(0n, Atoms.count(as)), Range(Nc.Holes.kept(as, 1n, hs), Atoms.count(as)), K.le.of_zero(Atoms.count(as)), kept.range(as, 0n, hs))

def at.fit(s: Fl.Step, b: Nc.Beside, h: At(s, b)) -> Fit(b):
  match s b:
    case Fl.Step.next{Fl.State{Fl.Code.push{+g, +as, +d}, +e, +js}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      (_, (_, (_, (v, (q, _))))) = h
      %Equal.sym(Nc.Holes(), gs, Nc.Holes.frame(as, hs), q) : K.P2(A.T(Nc.Holes.has(_, 0n)), A.T(Range(_, Fl.Val.length(vs))))
      ({==}, frame.range(as, hs, Fl.Val.length(vs), vals.count(as, e, vs, v)))
    case Fl.Step.next{Fl.State{Fl.Code.op{_, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.open{_, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.split{_, _, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.unpair{_, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.pair{_, _, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.data{_, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.rfl{_, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.mat{_, _, _, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.norm{_, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.arm{_, _, _, _, _, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.more{_, _, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.num{_, _, _, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.test{_, _, _, _, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.len{_, _, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.at{_, _, _, _, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.put{_, _, _, _, _, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.ret{_}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.eval{_}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.app{_, _, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.apply{_, _, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.jump{_, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.min{_, _}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.next{Fl.State{Fl.Code.stuck{}, _, _}} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.done{_} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.stuck{} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)
    case Fl.Step.wrong{} Nc.Beside{+c, +u, +hs, Fl.Frame{+f, +vs}, +gs, +js2}:
      K.ff(Fit(Nc.Beside{c, u, hs, Fl.Frame{f, vs}, gs, js2}), h)

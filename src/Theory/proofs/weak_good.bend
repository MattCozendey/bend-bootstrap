import Base
import ../../Book/impl.bend as Bk
import ../../Shared/shared.bend as Sd
import ../../Solver/spec.bend as D
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ../../Compiler/Prims/proofs/kit.bend as Nr
import ./weak_rel.bend as W
import ../../Shared/proofs/split.bend as By
import ../../Solver/Core/proofs/terms.bend as Te

# Two good parts make one
# =======================
#
# join: when each def of keep(ds, ks) is good in that part, and each def of keep(ds, js) in that one, each def
# of the part with the names of both is good in it. So the proofs of some names are one proof of them all.

def Name() -> Data:
  List<&2, Word(8n)>

def has_in(ks: W.Names(), +js: W.Names(), +k: Name(), +h: K.Yes(Th.Names.within(ks, js)), e: K.Yes(Th.Names.has(ks, k))) -> K.Yes(Th.Names.has(js, k)):
  match ks:
    case Nil{}:
      K.ff(K.Yes(Th.Names.has(js, k)), e)
    case Con{+j, +more}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @e2: K.Yes(Te.or.of2(b, more, k)) -> K.Yes(Th.Names.has(js, k)), +eb => e2 => (%Nr.name.eq(j, k, eb) : K.Yes(Th.Names.has(js, _)); K.and.l(Th.Names.has(js, j), Th.Names.within(more, js), h)), eb => e2 => has_in(more, js, k, K.and.r(Th.Names.has(js, j), Th.Names.within(more, js), h), e2))(e)

# the part of a part
def keep_in(ds: W.Defs(), +ks: W.Names(), +js: W.Names(), +h: K.Yes(Th.Names.within(ks, js))) -> {Te.keep.keep(ds, js, ks) == D.Defs.keep(ds, ks) : W.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      -t3 = Te.keep.keep(r, js, ks)
      -t2 = D.Defs.keep(r, ks)
      -t1: Bk.Def = Bk.Def{n, T, v, o}
      By.bool.of(Th.Names.has(ks, n), b => {D.Defs.keep(Te.if.has(js, n, T, v, o, r), ks) == Te.if.Def(b, n, T, v, o, r, ks) : W.Defs()}, +eb => (%Equal.sym(Bool, Th.Names.has(js, n), True{}, has_in(ks, js, n, h, eb)) : {D.Defs.keep(D.Defs.keep.if(_, t1, D.Defs.keep(r, js)), ks) == Con{t1, t2} : W.Defs()}; %Equal.sym(Bool, Th.Names.has(ks, n), True{}, eb) : {D.Defs.keep.if(_, t1, t3) == Con{t1, t2} : W.Defs()}; %keep_in(r, ks, js, h) : {Con{t1, t3} == Con{t1, _} : W.Defs()}; {==}), eb => By.bool(Th.Names.has(js, n), b2 => {D.Defs.keep(Te.if.Def(b2, n, T, v, o, r, js), ks) == t2 : W.Defs()}, (%Equal.sym(Bool, Th.Names.has(ks, n), False{}, eb) : {D.Defs.keep.if(_, t1, t3) == t2 : W.Defs()}; keep_in(r, ks, js, h)), keep_in(r, ks, js, h)))

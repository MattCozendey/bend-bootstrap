import Base
import ../../Book/impl.bend as Bk
import ../../Shared/shared.bend as Sd
import ../../Solver/spec.bend as D
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ../../Compiler/Prims/proofs/kit.bend as Nr
import ./weak_rel.bend as W
import ../../Shared/proofs/split.bend as By

# Two good parts make one
# =======================
#
# join: when each def of keep(ds, ks) is good in that part, and each def of keep(ds, js) in that one, each def
# of the part with the names of both is good in it. So the proofs of some names are one proof of them all.

def Name() -> Data:
  List<&2, Word(8n)>

def has_in(ks: W.Names(), +js: W.Names(), +k: Name(), +h: {Th.Names.within(ks, js) == True{} : Bool}, e: {Th.Names.has(ks, k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match ks:
    case Nil{}:
      K.ff({Th.Names.has(js, k) == True{} : Bool}, e)
    case Con{+j, +more}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @e2: {Bool.or(b, Th.Names.has(more, k)) == True{} : Bool} -> {Th.Names.has(js, k) == True{} : Bool}, +eb => e2 => (%Nr.name.eq(j, k, eb) : {Th.Names.has(js, _) == True{} : Bool}; K.and.l(Th.Names.has(js, j), Th.Names.within(more, js), h)), +eb => e2 => has_in(more, js, k, K.and.r(Th.Names.has(js, j), Th.Names.within(more, js), h), e2))(e)

# the part of a part
def keep_in(ds: W.Defs(), +ks: W.Names(), +js: W.Names(), +h: {Th.Names.within(ks, js) == True{} : Bool}) -> {D.Defs.keep(D.Defs.keep(ds, js), ks) == D.Defs.keep(ds, ks) : W.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      By.bool.of(Th.Names.has(ks, n), b => {D.Defs.keep(D.Defs.keep.if(Th.Names.has(js, n), Bk.Def{n, T, v, o}, D.Defs.keep(r, js)), ks) == D.Defs.keep.if(b, Bk.Def{n, T, v, o}, D.Defs.keep(r, ks)) : W.Defs()}, +eb => (%Equal.sym(Bool, Th.Names.has(js, n), True{}, has_in(ks, js, n, h, eb)) : {D.Defs.keep(D.Defs.keep.if(_, Bk.Def{n, T, v, o}, D.Defs.keep(r, js)), ks) == Con{Bk.Def{n, T, v, o}, D.Defs.keep(r, ks)} : W.Defs()}; %Equal.sym(Bool, Th.Names.has(ks, n), True{}, eb) : {D.Defs.keep.if(_, Bk.Def{n, T, v, o}, D.Defs.keep(D.Defs.keep(r, js), ks)) == Con{Bk.Def{n, T, v, o}, D.Defs.keep(r, ks)} : W.Defs()}; %keep_in(r, ks, js, h) : {Con{Bk.Def{n, T, v, o}, D.Defs.keep(D.Defs.keep(r, js), ks)} == Con{Bk.Def{n, T, v, o}, _} : W.Defs()}; {==}), +eb => By.bool(Th.Names.has(js, n), b2 => {D.Defs.keep(D.Defs.keep.if(b2, Bk.Def{n, T, v, o}, D.Defs.keep(r, js)), ks) == D.Defs.keep(r, ks) : W.Defs()}, (%Equal.sym(Bool, Th.Names.has(ks, n), False{}, eb) : {D.Defs.keep.if(_, Bk.Def{n, T, v, o}, D.Defs.keep(D.Defs.keep(r, js), ks)) == D.Defs.keep(r, ks) : W.Defs()}; keep_in(r, ks, js, h)), keep_in(r, ks, js, h)))

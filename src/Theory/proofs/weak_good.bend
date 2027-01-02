import Base
import ../../Book/impl.bend as Bk
import ../../Shared/shared.bend as Sd
import ../../Solver/spec.bend as D
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ../../Compiler/Prims/proofs/kit.bend as Nr
import ./weak_rel.bend as W

# Two good parts make one
# =======================
#
# join: when each def of keep(ds, ks) is good in that part, and each def of keep(ds, js) in that one, each def
# of the part with the names of both is good in it. So the proofs of some names are one proof of them all.

def Name() -> Data:
  List<&2, Word(8n)>

# A good part names only its defs
# -------------------------------

# The good defs of a book
# -----------------------

# The join
# --------

def keep_not(b: Bool, +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: W.Defs(), -r2: W.Defs(), +ks: W.Names(), eb: {Th.Names.has(ks, n) == False{} : Bool}, e: {D.Defs.keep(r, ks) == r2 : W.Defs()}) -> {D.Defs.keep(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, r), ks) == r2 : W.Defs()}:
  match b:
    case True{}:
      %Equal.sym(Bool, Th.Names.has(ks, n), False{}, eb) : {D.Defs.keep.if(_, Bk.Def{n, T, v, o}, D.Defs.keep(r, ks)) == r2 : W.Defs()}
      e
    case False{}:
      e

def has_in_if(b: Bool, -more: W.Names(), +js: W.Names(), +j: Name(), +k: Name(), +eb: {Sd.Name.is_eq(j, k) == b : Bool}, hj: {Th.Names.has(js, j) == True{} : Bool}, e: {Bool.or(b, Th.Names.has(more, k)) == True{} : Bool},
  go: {Th.Names.has(more, k) == True{} : Bool} -> {Th.Names.has(js, k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match b:
    case True{}:
      %Nr.name.eq(j, k, eb) : {Th.Names.has(js, _) == b : Bool}
      hj
    case False{}:
      go(e)

def has_in(ks: W.Names(), +js: W.Names(), +k: Name(), +h: {Th.Names.within(ks, js) == True{} : Bool}, e: {Th.Names.has(ks, k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match ks:
    case Nil{}:
      K.ff({Th.Names.has(js, k) == True{} : Bool}, e)
    case Con{+j, +more}:
      has_in_if(Sd.Name.is_eq(j, k), more, js, j, k, {==}, K.and.l(Th.Names.has(js, j), Th.Names.within(more, js), h), e, y => has_in(more, js, k, K.and.r(Th.Names.has(js, j), Th.Names.within(more, js), h), y))

def keep_if(b: Bool, +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: W.Defs(), +ks: W.Names(), +js: W.Names(), +h: {Th.Names.within(ks, js) == True{} : Bool}, +eb: {Th.Names.has(ks, n) == b : Bool}, e: {D.Defs.keep(D.Defs.keep(r, js), ks) == D.Defs.keep(r, ks) : W.Defs()})
  -> {D.Defs.keep(D.Defs.keep.if(Th.Names.has(js, n), Bk.Def{n, T, v, o}, D.Defs.keep(r, js)), ks) == D.Defs.keep.if(b, Bk.Def{n, T, v, o}, D.Defs.keep(r, ks)) : W.Defs()}:
  match b:
    case True{}:
      %Equal.sym(Bool, Th.Names.has(js, n), b, has_in(ks, js, n, h, eb)) : {D.Defs.keep(D.Defs.keep.if(_, Bk.Def{n, T, v, o}, D.Defs.keep(r, js)), ks) == Con{Bk.Def{n, T, v, o}, D.Defs.keep(r, ks)} : W.Defs()}
      %Equal.sym(Bool, Th.Names.has(ks, n), b, eb) : {D.Defs.keep.if(_, Bk.Def{n, T, v, o}, D.Defs.keep(D.Defs.keep(r, js), ks)) == Con{Bk.Def{n, T, v, o}, D.Defs.keep(r, ks)} : W.Defs()}
      %e : {Con{Bk.Def{n, T, v, o}, D.Defs.keep(D.Defs.keep(r, js), ks)} == Con{Bk.Def{n, T, v, o}, _} : W.Defs()}
      {==}
    case False{}:
      keep_not(Th.Names.has(js, n), n, T, v, o, D.Defs.keep(r, js), D.Defs.keep(r, ks), ks, eb, e)

# the part of a part
def keep_in(ds: W.Defs(), +ks: W.Names(), +js: W.Names(), +h: {Th.Names.within(ks, js) == True{} : Bool}) -> {D.Defs.keep(D.Defs.keep(ds, js), ks) == D.Defs.keep(ds, ks) : W.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      keep_if(Th.Names.has(ks, n), n, T, v, o, r, ks, js, h, {==}, keep_in(r, ks, js, h))

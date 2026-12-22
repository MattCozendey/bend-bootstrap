# Drive: a constant of Flow
# =========================

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Prims/impl.bend as Pm
import ../../Build/impl.bend as Bd
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as S
import ./val_kit.bend as K
import ./call_defs.bend as Df

# Functions
# ---------

# what K finds for the name k is the function j, whose first argument is dead (d) or not
def Flags(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -j: List<&2, Word(8n)>, -d: Bool) -> Data:
  Sigma<&2, &2, List<&2, Bool>, rest => R.P2({k == j : List<&2, Word(8n)>}, {Fc.Info.args(D.Info.of(ds, k)) == Con{d, rest} : List<&2, Bool>})>

def fun.flags(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +d: Bool, +c: Cd.Code, h: {Cd.Def.find(Nv.Book.code(ds), k) == Some{Cd.Def.fun{j, d, c}} : Maybe<&2, Cd.Def>}) -> Flags(ds, k, j, d):
  ?TODO

# a def that is a function, as a value
def glo.use(m: Maybe<&2, Cd.Def>, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(Cd.Val.glo(m), x),
  f: @+j: List<&2, Word(8n)> -> @+d: Bool -> @+c: Cd.Code -> @+e: {m == Some{Cd.Def.fun{j, d, c}} : Maybe<&2, Cd.Def>} -> G(Cd.Val.pap{j, d, Cd.Val.nil{}})) -> G(x):
  match m:
    case Some{Cd.Def.fun{+j, +d, +c}}:
      K.is.use(Cd.Val.pap{j, d, Cd.Val.nil{}}, G, x, h, f(j, d, c, {==}))
    case Some{Cd.Def.run{_, _}}:
      K.no.use(G(x), x, h)
    case None{}:
      K.no.use(G(x), x, h)

# the function that the def k is on no arguments
def part.den(lists: Bool, d: Bool, +k: List<&2, Word(8n)>, +rest: List<&2, Bool>, +kd: List<&2, Cd.Def>) ->
  R.Is(D.Fun.den(Some{Dr.Def.part(k, d, 0n, Con{d, rest})}, kd, lists, Fl.Val.nil{}, Some{Cd.Val.nil{}}), Cd.Val.pap{k, d, Cd.Val.nil{}}):
  match lists d:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def glo.den(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, -j: List<&2, Word(8n)>, +d: Bool, h: Flags(ds, k, j, d)) ->
  S.Is(D.Env{ds, ts}, Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, k, 0n}, Fl.Val.nil{}}, Cd.Val.pap{j, d, Cd.Val.nil{}}):
  (+rest, e, g) = h
  %e : S.Is(D.Env{ds, ts}, Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, k, 0n}, Fl.Val.nil{}}, Cd.Val.pap{_, d, Cd.Val.nil{}})
  %Equal.sym(List<&2, Bool>, Fc.Info.args(D.Info.of(ds, k)), Con{d, rest}, g) :
    R.Is(D.Fun.den(D.Tpl.or(D.Value.tpl(_, k, 0n), z => D.Spec.find(ts, Nt.Fn.def{Nt.Side.value{}, k, 0n})), D.Env.defs(D.Env{ds, ts}), D.Fn.gets_lists(D.Env{ds, ts}, Nt.Fn.def{Nt.Side.value{}, k, 0n}),
      Fl.Val.nil{}, Some{Cd.Val.nil{}}), Cd.Val.pap{k, d, Cd.Val.nil{}})
  part.den(D.Fn.gets_lists(D.Env{ds, ts}, Nt.Fn.def{Nt.Side.value{}, k, 0n}), d, k, rest, D.Env.defs(D.Env{ds, ts}))

# Thunks
# ------

def thunk.den(u: Nat, -ds: List<&2, Bk.Def>, -ts: List<&2, D.Spec>, -x: Cd.Val, h: R.Is(D.Thunk.den(u), x)) -> S.Is(D.Env{ds, ts}, Fl.Val.exp{Nt.Fn.rt{u}, Fl.Val.nil{}}, x):
  match u:
    case 7n:
      h
    case 0n:
      K.no.use(S.Is(D.Env{ds, ts}, Fl.Val.exp{Nt.Fn.rt{0n}, Fl.Val.nil{}}, x), x, h)
    case 1n:
      K.no.use(S.Is(D.Env{ds, ts}, Fl.Val.exp{Nt.Fn.rt{1n}, Fl.Val.nil{}}, x), x, h)
    case 2n:
      K.no.use(S.Is(D.Env{ds, ts}, Fl.Val.exp{Nt.Fn.rt{2n}, Fl.Val.nil{}}, x), x, h)
    case 3n:
      K.no.use(S.Is(D.Env{ds, ts}, Fl.Val.exp{Nt.Fn.rt{3n}, Fl.Val.nil{}}, x), x, h)
    case 4n:
      K.no.use(S.Is(D.Env{ds, ts}, Fl.Val.exp{Nt.Fn.rt{4n}, Fl.Val.nil{}}, x), x, h)
    case 5n:
      K.no.use(S.Is(D.Env{ds, ts}, Fl.Val.exp{Nt.Fn.rt{5n}, Fl.Val.nil{}}, x), x, h)
    case 6n:
      K.no.use(S.Is(D.Env{ds, ts}, Fl.Val.exp{Nt.Fn.rt{6n}, Fl.Val.nil{}}, x), x, h)
    case 8n+(+p):
      K.no.use(S.Is(D.Env{ds, ts}, Fl.Val.exp{Nt.Fn.rt{8n+p}, Fl.Val.nil{}}, x), x, h)

# Constants
# ---------

def S.val.imm(E, v, x, h):
  match E v:
    case D.Env{+ds, +ts} Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +k, 0n}, Fl.Val.nil{}}:
      glo.use(Cd.Def.find(Nv.Book.code(ds), k), z => S.Is(D.Env{ds, ts}, Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, k, 0n}, Fl.Val.nil{}}, z), x, h, +j => +d => +c => e => glo.den(ds, ts, k, j, d, fun.flags(ds, k, j, d, c, e)))
    case D.Env{+ds, +ts} Fl.Val.exp{Nt.Fn.rt{+u}, Fl.Val.nil{}}:
      thunk.den(u, ds, ts, x, h)
    case D.Env{_, _} Fl.Val.ctor{_, Fl.Val.nil{}}:
      h
    case D.Env{+ds, +ts} Fl.Val.ctor{+k, Fl.Val.lab{_}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{+ds, +ts} Fl.Val.ctor{+k, Fl.Val.rfl{}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{+ds, +ts} Fl.Val.ctor{+k, Fl.Val.opq{}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{+ds, +ts} Fl.Val.ctor{+k, Fl.Val.tup{_, _, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{+ds, +ts} Fl.Val.ctor{+k, Fl.Val.ctor{_, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{+ds, +ts} Fl.Val.ctor{+k, Fl.Val.nat{_}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{+ds, +ts} Fl.Val.ctor{+k, Fl.Val.u32{_}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{+ds, +ts} Fl.Val.ctor{+k, Fl.Val.word{_, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{+ds, +ts} Fl.Val.ctor{+k, Fl.Val.odd{_}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{+ds, +ts} Fl.Val.ctor{+k, Fl.Val.fun{_, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{+ds, +ts} Fl.Val.ctor{+k, Fl.Val.exp{_, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{+ds, +ts} Fl.Val.ctor{+k, Fl.Val.con{_, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.lab{_}:
      h
    case D.Env{_, _} Fl.Val.rfl{}:
      h
    case D.Env{_, _} Fl.Val.opq{}:
      h
    case D.Env{_, _} Fl.Val.nat{_}:
      h
    case D.Env{_, _} Fl.Val.u32{_}:
      h
    case D.Env{_, _} Fl.Val.word{_, _}:
      h
    case D.Env{_, _} Fl.Val.nil{}:
      h
    case D.Env{_, _} Fl.Val.tup{_, _, _}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.odd{_}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.con{_, _}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.fun{Nt.Fn.rt{_}, _}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.fun{Nt.Fn.def{Nt.Side.call{}, _, _}, _}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.fun{Nt.Fn.def{Nt.Side.tree{}, _, _}, _}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 1n+_}, _}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.lab{_}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.rfl{}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.opq{}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.tup{_, _, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.ctor{_, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.nat{_}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.u32{_}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.word{_, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.odd{_}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.fun{_, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.exp{_, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, _, 0n}, Fl.Val.con{_, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.exp{Nt.Fn.def{_, _, _}, _}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.lab{_}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.rfl{}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.opq{}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.tup{_, _, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.ctor{_, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.nat{_}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.u32{_}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.word{_, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.odd{_}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.fun{_, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.exp{_, _}}:
      K.no.use(S.Is(E, v, x), x, h)
    case D.Env{_, _} Fl.Val.exp{Nt.Fn.rt{_}, Fl.Val.con{_, _}}:
      K.no.use(S.Is(E, v, x), x, h)

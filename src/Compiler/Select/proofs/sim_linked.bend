# selection: the runtime's functions are in each program
# ======================================================
#
# Each function of the runtime has a name of its own (Funs.rise), so a program that begins with
# them finds each one. The fact is proven for any list of functions: with the runtime itself
# in the goal, Bend writes the rest of its code once for each function.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./raw_spec.bend as Raw
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./spec.bend as Sp
import ./find.bend as F

# whether no function of fs has the name f
def Funs.lack(fs: List<&2, Nt.Fun>, +f: Nt.Fn) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Nt.Fun{g, _, _}, rest}:
      Bool.and(Bool.not(Nt.Fn.is_eq(f, g)), Funs.lack(rest, f))

# whether the functions of ds are those of the runtime with the numbers from lo on, each number
# larger than the one before: so their names differ, with one comparison for each function
def Funs.rise(ds: List<&2, Nt.Fun>, +lo: Nat) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Nt.Fun{Nt.Fn.rt{+i}, _, _}, rest}:
      Bool.and(Nat.is_le(lo, i), Funs.rise(rest, 1n+i))
    case Con{Nt.Fun{Nt.Fn.def{_, _, _}, _, _}, _}:
      False{}

def rise.lack(ds: List<&2, Nt.Fun>, +i: Nat, +lo: Nat, +lt: {Nat.is_le(1n+i, lo) == True{} : Bool}, +h: {Funs.rise(ds, lo) == True{} : Bool}) -> {Funs.lack(ds, Nt.Fn.rt{i}) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Nt.Fun{Nt.Fn.rt{+j}, _, _}, +rest}:
      +ij = K.le.trans(1n+i, lo, j, lt, K.and.l(Nat.is_le(lo, j), Funs.rise(rest, 1n+j), h))
      %Equal.sym(Bool, Nat.is_eq(i, j), False{}, K.lt.ne(i, j, K.le.lt(i, j, ij))) : {Bool.and(Bool.not(_), Funs.lack(rest, Nt.Fn.rt{i})) == True{} : Bool}
      rise.lack(rest, i, 1n+j, K.le.succ(1n+i, j, ij), K.and.r(Nat.is_le(lo, j), Funs.rise(rest, 1n+j), h))
    case Con{Nt.Fun{Nt.Fn.def{_, _, _}, _, _}, _}:
      K.ff({Funs.lack(ds, Nt.Fn.rt{i}) == True{} : Bool}, h)

# a function before the program gs that has another name than those of xs hides none of them
def in.more(xs: List<&2, Nt.Fun>, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +gs: List<&2, Nt.Fun>, +l: {Funs.lack(xs, f) == True{} : Bool}, h: Gc.Funs.in(xs, gs)) -> Gc.Funs.in(xs, Con{Nt.Fun{f, n, c}, gs}):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{+g, +m, +b}, +rest} Tuple{e, more}:
      ((%Equal.sym(Bool, Nt.Fn.is_eq(f, g), False{}, K.not.t(Nt.Fn.is_eq(f, g), K.and.l(Bool.not(Nt.Fn.is_eq(f, g)), Funs.lack(rest, f), l))) : {Nt.Fun.find.if(_, Nt.Fun{f, n, c}, u => Nt.Fun.find(gs, g)) == Some{Nt.Fun{g, m, b}} : Maybe<&2, Nt.Fun>}; e),
        in.more(rest, f, n, c, gs, K.and.r(Bool.not(Nt.Fn.is_eq(f, g)), Funs.lack(rest, f), l), more))

# functions with rising numbers are in each program that begins with them
def in.first(ds: List<&2, Nt.Fun>, +more: List<&2, Nt.Fun>, +lo: Nat, +t: {Funs.rise(ds, lo) == True{} : Bool}) -> Gc.Funs.in(ds, List.append(&2, Nt.Fun, ds, more)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{Nt.Fn.rt{+i}, +n, +c}, +rest}:
      +r = K.and.r(Nat.is_le(lo, i), Funs.rise(rest, 1n+i), t)
      ((%Equal.sym(Bool, Nt.Fn.is_eq(Nt.Fn.rt{i}, Nt.Fn.rt{i}), True{}, K.eq.refl(i)) : {Nt.Fun.find.if(_, Nt.Fun{Nt.Fn.rt{i}, n, c}, u => Nt.Fun.find(List.append(&2, Nt.Fun, rest, more), Nt.Fn.rt{i})) == Some{Nt.Fun{Nt.Fn.rt{i}, n, c}} : Maybe<&2, Nt.Fun>}; {==}),
        in.more(rest, Nt.Fn.rt{i}, n, c, List.append(&2, Nt.Fun, rest, more), rise.lack(rest, i, 1n+i, K.le.refl(1n+i), r), in.first(rest, more, 1n+i, r)))
    case Con{Nt.Fun{Nt.Fn.def{_, _, _}, _, _}, _}:
      K.ff(Gc.Funs.in(ds, List.append(&2, Nt.Fun, ds, more)), t)

def whole(+ds: List<&2, Nt.Fun>, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +t: {Funs.rise(ds, 0n) == True{} : Bool}) -> Gc.Funs.in(ds, F.Prog.whole(ds, st, ps)):
  %Equal.sym(List<&2, Nt.Fun>, List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, ds, Sl.Blocks.sel(st)), Nt.Parts.funs(Raw.Parts.sel(ps))), List.append(&2, Nt.Fun, ds, List.append(&2, Nt.Fun, Sl.Blocks.sel(st), Nt.Parts.funs(Raw.Parts.sel(ps)))), K.app.assoc(Nt.Fun, ds, Sl.Blocks.sel(st), Nt.Parts.funs(Raw.Parts.sel(ps)))) : Gc.Funs.in(ds, _)
  in.first(ds, List.append(&2, Nt.Fun, Sl.Blocks.sel(st), Nt.Parts.funs(Raw.Parts.sel(ps))), 0n, t)

def linked(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Gc.Funs.in(Rt.Runtime.funs.of(y), F.Prog.funs(y, st, ps)):
  %K.heads.eq(Nt.Fun, F.Prog.whole(Rt.Runtime.funs.of(y), st, ps), F.Prog.funs(y, st, ps), {==}) : Gc.Funs.in(Rt.Runtime.funs.of(y), _)
  whole(Rt.Runtime.funs.of(y), st, ps, {==})

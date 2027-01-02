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

def rise.lack(ds: List<&2, Nt.Fun>, +i: Nat, +lo: Nat, +lt: K.Yes(Nat.is_le(1n+i, lo)), +h: K.Yes(Funs.rise(ds, lo))) -> K.Yes(Funs.lack(ds, Nt.Fn.rt{i})):
  match ds:
    case Nil{}:
      {==}
    case Con{Nt.Fun{Nt.Fn.rt{+j}, _, _}, +rest}:
      +ij = K.le.trans(1n+i, lo, j, lt, K.and.l(Nat.is_le(lo, j), Funs.rise(rest, 1n+j), h))
      %Equal.sym(Bool, Nat.is_eq(i, j), False{}, K.lt.ne(i, j, K.le.lt(i, j, ij))) : K.Yes(Bool.and(Bool.not(_), Funs.lack(rest, Nt.Fn.rt{i})))
      rise.lack(rest, i, 1n+j, K.le.succ(1n+i, j, ij), K.and.r(Nat.is_le(lo, j), Funs.rise(rest, 1n+j), h))
    case Con{Nt.Fun{Nt.Fn.def{_, _, _}, _, _}, _}:
      K.ff(K.Yes(Funs.lack(ds, Nt.Fn.rt{i})), h)

# a function before the program gs that has another name than those of xs hides none of them
def in.more(xs: List<&2, Nt.Fun>, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +gs: List<&2, Nt.Fun>, +l: K.Yes(Funs.lack(xs, f)), h: Gc.Funs.in(xs, gs)) -> Gc.Funs.in(xs, Con{Nt.Fun{f, n, c}, gs}):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{+g, +m, +b}, +rest} Tuple{e, more}:
      +t1 = Nt.Fn.is_eq(f, g)
      ((%Equal.sym(Bool, t1, False{}, K.not.t(t1, K.and.l(Bool.not(t1), Funs.lack(rest, f), l))) : {Nt.Fun.find.if(_, Nt.Fun{f, n, c}, u => Nt.Fun.find(gs, g)) == Some{Nt.Fun{g, m, b}} : Maybe<&2, Nt.Fun>}; e),
        in.more(rest, f, n, c, gs, K.and.r(Bool.not(t1), Funs.lack(rest, f), l), more))

# functions with rising numbers are in each program that begins with them
def in.first(ds: List<&2, Nt.Fun>, +more: List<&2, Nt.Fun>, +lo: Nat, +t: K.Yes(Funs.rise(ds, lo))) -> Gc.Funs.in(ds, List.append(&2, Nt.Fun, ds, more)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{Nt.Fn.rt{+i}, +n, +c}, +rest}:
      +r = K.and.r(Nat.is_le(lo, i), Funs.rise(rest, 1n+i), t)
      ((%Equal.sym(Bool, Nt.Fn.is_eq(Nt.Fn.rt{i}, Nt.Fn.rt{i}), True{}, K.eq.refl(i)) : {Nt.Fun.find.if(_, Nt.Fun{Nt.Fn.rt{i}, n, c}, u => Nt.Fun.find(List.append(&2, Nt.Fun, rest, more), Nt.Fn.rt{i})) == Some{Nt.Fun{Nt.Fn.rt{i}, n, c}} : Maybe<&2, Nt.Fun>}; {==}),
        in.more(rest, Nt.Fn.rt{i}, n, c, List.append(&2, Nt.Fun, rest, more), rise.lack(rest, i, 1n+i, K.le.refl(1n+i), r), in.first(rest, more, 1n+i, r)))
    case Con{Nt.Fun{Nt.Fn.def{_, _, _}, _, _}, _}:
      K.ff(Gc.Funs.in(ds, List.append(&2, Nt.Fun, ds, more)), t)

def linked(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Gc.Funs.in(Rt.Runtime.funs.of(y), F.Prog.funs(y, st, ps)):
  +t3 = Raw.funs.sel(ps)
  +t2 = Sl.Blocks.sel(st)
  +t1 = Rt.Runtime.funs.of(y)
  %K.heads.eq(Nt.Fun, F.Prog.whole(t1, st, ps), F.Prog.funs(y, st, ps), {==}) : Gc.Funs.in(t1, _)
  %Equal.sym(List<&2, Nt.Fun>, List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, t1, t2), t3), List.append(&2, Nt.Fun, t1, List.append(&2, Nt.Fun, t2, t3)), K.app.assoc(Nt.Fun, t1, t2, t3)) : Gc.Funs.in(t1, _)
  in.first(t1, List.append(&2, Nt.Fun, t2, t3), 0n, {==})

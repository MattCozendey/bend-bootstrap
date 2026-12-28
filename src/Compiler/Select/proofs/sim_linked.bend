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
    case Con{Nt.Fun{Nt.Fn.def{+s, +k, +j}, +n, +c}, +rest}:
      K.ff({Funs.lack(Con{Nt.Fun{Nt.Fn.def{s, k, j}, n, c}, rest}, Nt.Fn.rt{i}) == True{} : Bool}, h)

def hit.no(-f: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Nt.Ins, +gs: List<&2, Nt.Fun>, -d: Nt.Fun, e: {Nt.Fn.is_eq(f, g) == False{} : Bool}, h: {Nt.Fun.find(gs, g) == Some{d} : Maybe<&2, Nt.Fun>}) ->
  {Nt.Fun.find(Con{Nt.Fun{f, n, c}, gs}, g) == Some{d} : Maybe<&2, Nt.Fun>}:
  %Equal.sym(Bool, Nt.Fn.is_eq(f, g), False{}, e) : {Nt.Fun.find.if(_, Nt.Fun{f, n, c}, u => Nt.Fun.find(gs, g)) == Some{d} : Maybe<&2, Nt.Fun>}
  h

def hit.yes(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +gs: List<&2, Nt.Fun>, e: {Nt.Fn.is_eq(f, f) == True{} : Bool}) -> {Nt.Fun.find(Con{Nt.Fun{f, n, c}, gs}, f) == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>}:
  %Equal.sym(Bool, Nt.Fn.is_eq(f, f), True{}, e) : {Nt.Fun.find.if(_, Nt.Fun{f, n, c}, u => Nt.Fun.find(gs, f)) == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>}
  {==}

# a function before the program gs that has another name than those of xs hides none of them
def in.more(xs: List<&2, Nt.Fun>, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +gs: List<&2, Nt.Fun>, +l: {Funs.lack(xs, f) == True{} : Bool}, h: Gc.Funs.in(xs, gs)) -> Gc.Funs.in(xs, Con{Nt.Fun{f, n, c}, gs}):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{+g, +m, +b}, +rest} Tuple{e, more}:
      (hit.no(f, g, n, c, gs, Nt.Fun{g, m, b}, K.not.t(Nt.Fn.is_eq(f, g), K.and.l(Bool.not(Nt.Fn.is_eq(f, g)), Funs.lack(rest, f), l)), e),
        in.more(rest, f, n, c, gs, K.and.r(Bool.not(Nt.Fn.is_eq(f, g)), Funs.lack(rest, f), l), more))

# functions with rising numbers are in each program that begins with them
def in.first(ds: List<&2, Nt.Fun>, +more: List<&2, Nt.Fun>, +lo: Nat, +t: {Funs.rise(ds, lo) == True{} : Bool}) -> Gc.Funs.in(ds, List.append(&2, Nt.Fun, ds, more)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{Nt.Fn.rt{+i}, +n, +c}, +rest}:
      +r = K.and.r(Nat.is_le(lo, i), Funs.rise(rest, 1n+i), t)
      (hit.yes(Nt.Fn.rt{i}, n, c, List.append(&2, Nt.Fun, rest, more), K.eq.refl(i)),
        in.more(rest, Nt.Fn.rt{i}, n, c, List.append(&2, Nt.Fun, rest, more), rise.lack(rest, i, 1n+i, K.le.refl(1n+i), r), in.first(rest, more, 1n+i, r)))
    case Con{Nt.Fun{Nt.Fn.def{+s, +k, +j}, +n, +c}, +rest}:
      K.ff(Gc.Funs.in(Con{Nt.Fun{Nt.Fn.def{s, k, j}, n, c}, rest}, List.append(&2, Nt.Fun, Con{Nt.Fun{Nt.Fn.def{s, k, j}, n, c}, rest}, more)), t)

# the same for a program in three parts
def in.program(+ds: List<&2, Nt.Fun>, +bs: List<&2, Nt.Fun>, +cs: List<&2, Nt.Fun>, +t: {Funs.rise(ds, 0n) == True{} : Bool}) ->
  Gc.Funs.in(ds, List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, ds, bs), cs)):
  %Equal.sym(List<&2, Nt.Fun>, List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, ds, bs), cs), List.append(&2, Nt.Fun, ds, List.append(&2, Nt.Fun, bs, cs)), K.app.assoc(Nt.Fun, ds, bs, cs)) : Gc.Funs.in(ds, _)
  in.first(ds, List.append(&2, Nt.Fun, bs, cs), 0n, t)

def whole(+ds: List<&2, Nt.Fun>, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +t: {Funs.rise(ds, 0n) == True{} : Bool}) -> Gc.Funs.in(ds, F.Prog.whole(ds, st, ps)):
  in.program(ds, Sl.Blocks.sel(st), Nt.Parts.funs(Raw.Parts.sel(ps)), t)

def linked(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Gc.Funs.in(Rt.Runtime.funs.of(y), F.Prog.funs(y, st, ps)):
  %K.heads.eq(Nt.Fun, F.Prog.whole(Rt.Runtime.funs.of(y), st, ps), F.Prog.funs(y, st, ps), {==}) : Gc.Funs.in(Rt.Runtime.funs.of(y), _)
  whole(Rt.Runtime.funs.of(y), st, ps, {==})

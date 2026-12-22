# selection: the runtime's functions are in each program
# ======================================================
#
# Each function of the runtime has a name of its own (alone), so a program that begins with
# them finds each one. The fact is proven for any list of functions: with the runtime itself
# in the goal, Bend writes the rest of its code once for each function.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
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

# whether the functions of ds have different names
def Funs.differ(ds: List<&2, Nt.Fun>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Nt.Fun{+f, _, _}, +rest}:
      Bool.and(Funs.lack(rest, f), Funs.differ(rest))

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

# whether each function of ds has a name that is equal to itself
def Funs.know(ds: List<&2, Nt.Fun>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Nt.Fun{+f, _, _}, rest}:
      Bool.and(Nt.Fn.is_eq(f, f), Funs.know(rest))

# functions with different names are in each program that begins with them
def in.first(ds: List<&2, Nt.Fun>, +more: List<&2, Nt.Fun>, +t: {Funs.differ(ds) == True{} : Bool}, +k: {Funs.know(ds) == True{} : Bool}) -> Gc.Funs.in(ds, List.append(&2, Nt.Fun, ds, more)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{+f, +n, +c}, +rest}:
      (hit.yes(f, n, c, List.append(&2, Nt.Fun, rest, more), K.and.l(Nt.Fn.is_eq(f, f), Funs.know(rest), k)),
        in.more(rest, f, n, c, List.append(&2, Nt.Fun, rest, more), K.and.l(Funs.lack(rest, f), Funs.differ(rest), t),
          in.first(rest, more, K.and.r(Funs.lack(rest, f), Funs.differ(rest), t), K.and.r(Nt.Fn.is_eq(f, f), Funs.know(rest), k))))

# the same for a program in three parts
def in.program(+ds: List<&2, Nt.Fun>, +bs: List<&2, Nt.Fun>, +cs: List<&2, Nt.Fun>, +t: {Funs.differ(ds) == True{} : Bool}, +k: {Funs.know(ds) == True{} : Bool}) ->
  Gc.Funs.in(ds, List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, ds, bs), cs)):
  %Equal.sym(List<&2, Nt.Fun>, List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, ds, bs), cs), List.append(&2, Nt.Fun, ds, List.append(&2, Nt.Fun, bs, cs)), K.app.assoc(Nt.Fun, ds, bs, cs)) : Gc.Funs.in(ds, _)
  in.first(ds, List.append(&2, Nt.Fun, bs, cs), t, k)

def linked(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Gc.Funs.in(Rt.Runtime.funs.of(y), F.Prog.funs(y, st, ps)):
  in.program(Rt.Runtime.funs.of(y), Sl.Blocks.funs(st), Nt.Parts.funs(Sp.Parts.native(ps)), {==}, {==})

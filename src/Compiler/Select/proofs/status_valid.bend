# selection: the module that only says a status is valid
# ======================================================
#
# Its program is the runtime and one function. Whether code is valid rests on the names of the
# functions of its program and on the numbers of their words only. So the functions of the
# runtime are valid here, as they are in a program of Flow with one block of this name.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/head.bend as Nh
import ../../Flow/impl.bend as Fl
import ../../Runtime/impl.bend as Rt
import ./spec.bend as Sp
import ./source.bend as So
import ./find.bend as F
import ./valid.bend as V
import ./valid_fun.bend as U
import ./valid_rt.bend as R
import ./valid_all.bend as A
import ../../Runtime/program.bend as Rup
import ../../../Shared/proofs/split.bend as By

# Names
# -----

# the functions fs with no code
def Names(fs: List<&2, Nt.Fun>) -> List<&2, Nt.Fun>:
  match fs:
    case Nil{}:
      fs
    case Con{Nt.Fun{f, n, _}, rest}:
      Con{Nt.Fun{f, n, Nt.Ins.trap{}}, Names(rest)}

def names.in(fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n: Nat) -> {Nt.Fun.is_in(fs, f, n) == Nt.Fun.is_in(Names(fs), f, n) : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{Nt.Fun{+g, +m, +c}, +rest}:
      By.bool(Nt.Fn.is_eq(g, f), hit => {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(hit, Nt.Fun{g, m, c}, u => Nt.Fun.find(rest, f)), n)) == Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(hit, Nt.Fun{g, m, Nt.Ins.trap{}}, u => Nt.Fun.find(Names(rest), f)), n)) : Bool}, By.bool(Nat.is_eq(m, n), ok => {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(ok, c)) == Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(ok, Nt.Ins.trap{})) : Bool}, {==}, {==}), names.in(rest, f, n))

def names.takes(fs: List<&2, Nt.Fun>, +n: Nat) -> {Nt.Fun.any_takes(fs, n) == Nt.Fun.any_takes(Names(fs), n) : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{Nt.Fun{_, +m, _}, +rest}:
      Equal.cong(Bool, Bool, b => Bool.or(Nat.is_le(n, m), b), Nt.Fun.any_takes(rest, n), Nt.Fun.any_takes(Names(rest), n), names.takes(rest, n))

def names.call(+u: Nat, +n: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat) -> {Nt.Call.is_valid(u, n, fs, ds, d) == Nt.Call.is_valid(u, n, Names(fs), ds, d) : Bool}:
  Equal.cong(Bool, Bool, b => Bool.and(b, Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d)), Nt.Fun.is_in(fs, Nt.Fn.rt{u}, n), Nt.Fun.is_in(Names(fs), Nt.Fn.rt{u}, n), names.in(fs, Nt.Fn.rt{u}, n))

# LAW: whether code is valid rests on the names and the numbers of words
def ins.names(c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat) -> {Nt.Ins.is_valid(c, n, fs, ds, d) == Nt.Ins.is_valid(c, n, Names(fs), ds, d) : Bool}:
  match c:
    case Nt.Ins.let{+e, +c2}:
      %ins.names(c2, 1n+n, fs, ds, d) : {Nt.Ins.is_valid(c, n, fs, ds, d) == (Nt.Exp.is_valid(e, n) && _) : Bool}
      {==}
    case Nt.Ins.if{+o, +x, +y, +h, +m}:
      +t = Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n)
      %ins.names(h, n, fs, ds, d) : {Nt.Ins.is_valid(c, n, fs, ds, d) == (t && _ && Nt.Ins.is_valid(m, n, Names(fs), ds, d)) : Bool}
      %ins.names(m, n, fs, ds, d) : {Nt.Ins.is_valid(c, n, fs, ds, d) == (t && Nt.Ins.is_valid(h, n, fs, ds, d) && _) : Bool}
      {==}
    case Nt.Ins.cell{+t, +es, +c2}:
      %ins.names(c2, 1n+n, fs, ds, d) : {Nt.Ins.is_valid(Nt.Ins.cell{t, es, c2}, n, fs, ds, d) == (Nt.Exp.all_valid(es, n) && _) : Bool}
      {==}
    case Nt.Ins.call{+u, +es, +c2}:
      +k = List.length(&2, Nt.Exp, es)
      %names.call(u, k, fs, ds, d) : {Nt.Ins.is_valid(c, n, fs, ds, d) == (Nt.Exp.all_valid(es, n) && _ && Nt.Ins.is_valid(c2, 1n+n, Names(fs), ds, d)) : Bool}
      %ins.names(c2, 1n+n, fs, ds, d) : {Nt.Ins.is_valid(c, n, fs, ds, d) == (Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, k, fs, ds, d) && _) : Bool}
      {==}
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c2}:
      +k = List.length(&2, Nt.Exp, es)
      +t = Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n)
      %names.call(u, k, fs, ds, d) : {Nt.Ins.is_valid(c, n, fs, ds, d) == (t && _ && Nt.Ins.is_valid(c2, 1n+n, Names(fs), ds, d)) : Bool}
      %ins.names(c2, 1n+n, fs, ds, d) : {Nt.Ins.is_valid(c, n, fs, ds, d) == (t && Nt.Call.is_valid(u, k, fs, ds, d) && _) : Bool}
      {==}
    case Nt.Ins.store{+a, _, +e, +c2}:
      %ins.names(c2, n, fs, ds, d) : {Nt.Ins.is_valid(c, n, fs, ds, d) == (Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n) && _) : Bool}
      {==}
    case Nt.Ins.set{+i, +e, +c2}:
      %ins.names(c2, n, fs, ds, d) : {Nt.Ins.is_valid(c, n, fs, ds, d) == (Nat.is_lt(i, 8n) && Nt.Exp.is_valid(e, n) && _) : Bool}
      {==}
    case Nt.Ins.put{+a, +x, +e, +c2}:
      %ins.names(c2, n, fs, ds, d) : {Nt.Ins.is_valid(c, n, fs, ds, d) == (Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n) && _) : Bool}
      {==}
    case Nt.Ins.grow{+e, +c2}:
      %ins.names(c2, 1n+n, fs, ds, d) : {Nt.Ins.is_valid(c, n, fs, ds, d) == (Nt.Exp.is_valid(e, n) && _) : Bool}
      {==}
    case Nt.Ins.flat_get{+e, +c2}:
      %ins.names(c2, 1n+n, fs, ds, d) : {Nt.Ins.is_valid(c, n, fs, ds, d) == (Nt.Exp.is_valid(e, n) && _) : Bool}
      {==}
    case Nt.Ins.flat_set{+a, +e, +c2}:
      %ins.names(c2, n, fs, ds, d) : {Nt.Ins.is_valid(c, n, fs, ds, d) == (Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n) && _) : Bool}
      {==}
    case Nt.Ins.flat_grow{+e, +c2}:
      %ins.names(c2, 1n+n, fs, ds, d) : {Nt.Ins.is_valid(c, n, fs, ds, d) == (Nt.Exp.is_valid(e, n) && _) : Bool}
      {==}
    case Nt.Ins.jump{+f, +es}:
      %names.in(fs, f, List.length(&2, Nt.Exp, es)) : {Nt.Ins.is_valid(c, n, fs, ds, d) == (Nt.Exp.all_valid(es, n) && _ && Nat.is_le(Nt.Fn.depth(f, ds), d)) : Bool}
      {==}
    case Nt.Ins.goto{+e, +es}:
      %names.takes(fs, List.length(&2, Nt.Exp, es)) : {Nt.Ins.is_valid(c, n, fs, ds, d) == (Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n) && _ && Nat.is_le(Nt.Call.limit(), d)) : Bool}
      {==}
    case Nt.Ins.ret{_}:
      {==}
    case Nt.Ins.trap{}:
      {==}

def all.names(cs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>) -> {Nt.Fun.all_valid(cs, fs, ds) == Nt.Fun.all_valid(cs, Names(fs), ds) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{Nt.Fun{+f, +n, +c}, +rest}:
      +d = Nt.Fn.depth(f, ds)
      %Equal.sym(Bool, Nt.Fun.all_valid(cs, Names(fs), ds), Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, Names(fs), ds, d) && Nt.Fun.all_valid(rest, Names(fs), ds), Nh.all.con(f, n, c, rest, Names(fs), ds)) :
        {Nt.Fun.all_valid(cs, fs, ds) == _ : Bool}
      %ins.names(c, n, fs, ds, d) : {Nt.Fun.all_valid(cs, fs, ds) == (Nat.is_lt(n, Nt.Fun.limit()) && _ && Nt.Fun.all_valid(rest, Names(fs), ds)) : Bool}
      %all.names(rest, fs, ds) : {Nt.Fun.all_valid(cs, fs, ds) == (Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, fs, ds, d) && _) : Bool}
      Nh.all.con(f, n, c, rest, fs, ds)

# The program
# -----------

# its one function
def Status.fun(+none: Bool) -> Nt.Fun:
  Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Sp.Status.word(none)}}}

# the block of Flow with its name and its number of words
def Status.block() -> Fl.Block:
  Fl.Block{Nt.Fn.rt{Rt.Rt.start()}, Fl.Way.run{}, 1n, Fl.Code.stuck{}}

# all functions of the program
def Status.funs(+y: Rt.Layout, +none: Bool) -> List<&2, Nt.Fun>:
  List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), [Status.fun(none)]), Nil{})

# LAW: the program is valid for any layout y whose sums have 32 bits
def valid.of(+y: Rt.Layout, +fits: V.T(R.Layout.fits(y)), +none: Bool) -> {Nt.Program.is_valid(Rup.Source.program(Rup.Source{Rt.Runtime.funs.of(y), [Status.fun(none)], Nil{}}), V.Depths()) == True{} : Bool}:
  +fs = Status.funs(y, none)
  +rs = List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), [Status.fun(none)])
  +as = List.append(&2, Nt.Fun, rs, Nil{})
  A.program.of(Rt.Runtime.funs.of(y), [Status.fun(none)], Nil{}, V.Depths(), {==}, {==}, {==},
    (%{{==} : {Nil{} == Nt.Parts.funs(Nil{}) : List<&2, Nt.Fun>}} : V.T(Nt.Fun.all_valid(List.append(&2, Nt.Fun, rs, _), List.append(&2, Nt.Fun, rs, _), V.Depths()));
     %K.heads.eq(Nt.Fun, fs, as, {==}) : V.T(Nt.Fun.all_valid(as, _, V.Depths()));
     U.all.app(List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), [Status.fun(none)]), Nil{}, fs, U.all.app(Rt.Runtime.funs.of(y), [Status.fun(none)], fs, (+fs2 = F.Prog.funs(y, [Status.block()], Nil{}); %Equal.sym(Bool, Nt.Fun.all_valid(Rt.Runtime.funs.of(y), Status.funs(y, none), V.Depths()), Nt.Fun.all_valid(Rt.Runtime.funs.of(y), Names(Status.funs(y, none)), V.Depths()), all.names(Rt.Runtime.funs.of(y), Status.funs(y, none), V.Depths())) : V.T(_); %{{==} : {Names(F.Prog.funs(y, [Status.block()], Nil{})) == Names(Status.funs(y, none)) : List<&2, Nt.Fun>}} : V.T(Nt.Fun.all_valid(Rt.Runtime.funs.of(y), _, V.Depths())); %all.names(Rt.Runtime.funs.of(y), fs2, V.Depths()) : V.T(_); R.funs.valid(Rt.Runtime.funs.of(y), fs2, R.rt.ok(y, fits, [Status.block()], Nil{}, ({==}, {==}), {==}))), By.bool(none, none2 => V.T(Nt.Fun.all_valid([Status.fun(none2)], Status.funs(y, none2), V.Depths())), {==}, {==})), {==})))

def status.eq(+none: Bool) -> {Sp.Status.source(none) == Rup.Source{Rt.Runtime.funs.of(Rt.Layout.main()), [Status.fun(none)], Nil{}} : Rup.Source}:
  So.source.same(Sp.Status.source(none), Rup.Source{Rt.Runtime.funs.of(Rt.Layout.main()), [Status.fun(none)], Nil{}}, (So.runtime.eq(), ({==}, {==})))

def Sp.a_status_is_valid(none):
  (V.Depths(), (%Equal.sym(Rup.Source, Sp.Status.source(none), Rup.Source{Rt.Runtime.funs.of(Rt.Layout.main()), [Status.fun(none)], Nil{}}, status.eq(none)) : {Nt.Program.is_valid(Rup.Source.program(_), V.Depths()) == True{} : Bool};
    valid.of(Rt.Layout.main(), R.main.fits(), none) : {Nt.Program.is_valid(Rup.Source.program(Sp.Status.source(none)), V.Depths()) == True{} : Bool}))

# selection: the module that only says a status is valid
# ======================================================
#
# Its program is the runtime and one function. Whether code is valid rests on the names of the
# functions of its program and on the numbers of their words only. So the functions of the
# runtime are valid here, as they are in a program of Flow with one block of this name.

import Base
import ./layout.bend as Lm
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

# Names
# -----

# the functions fs with no code
def Names(fs: List<&2, Nt.Fun>) -> List<&2, Nt.Fun>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Nt.Fun{f, n, _}, rest}:
      Con{Nt.Fun{f, n, Nt.Ins.trap{}}, Names(rest)}

def code.any(ok: Bool, -c: Nt.Ins, -d: Nt.Ins) -> {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(ok, c)) == Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(ok, d)) : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def in.if(hit: Bool, +g: Nt.Fn, +m: Nat, +c: Nt.Ins, +rest: List<&2, Nt.Fun>, +f: Nt.Fn, +n: Nat, e: {Nt.Fun.is_in(rest, f, n) == Nt.Fun.is_in(Names(rest), f, n) : Bool}) ->
  {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(hit, Nt.Fun{g, m, c}, u => Nt.Fun.find(rest, f)), n)) ==
    Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(hit, Nt.Fun{g, m, Nt.Ins.trap{}}, u => Nt.Fun.find(Names(rest), f)), n)) : Bool}:
  match hit:
    case True{}:
      code.any(Nat.is_eq(m, n), c, Nt.Ins.trap{})
    case False{}:
      e

def names.in(fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n: Nat) -> {Nt.Fun.is_in(fs, f, n) == Nt.Fun.is_in(Names(fs), f, n) : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{Nt.Fun{+g, +m, +c}, +rest}:
      in.if(Nt.Fn.is_eq(g, f), g, m, c, rest, f, n, names.in(rest, f, n))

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
      %ins.names(c2, 1n+n, fs, ds, d) : {Nt.Ins.is_valid(Nt.Ins.let{e, c2}, n, fs, ds, d) == (Nt.Exp.is_valid(e, n) && _) : Bool}
      {==}
    case Nt.Ins.if{+o, +x, +y, +h, +m}:
      +t = Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n)
      %ins.names(h, n, fs, ds, d) : {Nt.Ins.is_valid(Nt.Ins.if{o, x, y, h, m}, n, fs, ds, d) == (t && _ && Nt.Ins.is_valid(m, n, Names(fs), ds, d)) : Bool}
      %ins.names(m, n, fs, ds, d) : {Nt.Ins.is_valid(Nt.Ins.if{o, x, y, h, m}, n, fs, ds, d) == (t && Nt.Ins.is_valid(h, n, fs, ds, d) && _) : Bool}
      {==}
    case Nt.Ins.cell{+t, +es, +c2}:
      %ins.names(c2, 1n+n, fs, ds, d) : {Nt.Ins.is_valid(Nt.Ins.cell{t, es, c2}, n, fs, ds, d) == (Nt.Exp.all_valid(es, n) && _) : Bool}
      {==}
    case Nt.Ins.call{+u, +es, +c2}:
      +k = List.length(&2, Nt.Exp, es)
      %names.call(u, k, fs, ds, d) : {Nt.Ins.is_valid(Nt.Ins.call{u, es, c2}, n, fs, ds, d) == (Nt.Exp.all_valid(es, n) && _ && Nt.Ins.is_valid(c2, 1n+n, Names(fs), ds, d)) : Bool}
      %ins.names(c2, 1n+n, fs, ds, d) : {Nt.Ins.is_valid(Nt.Ins.call{u, es, c2}, n, fs, ds, d) == (Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, k, fs, ds, d) && _) : Bool}
      {==}
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c2}:
      +k = List.length(&2, Nt.Exp, es)
      +t = Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n)
      %names.call(u, k, fs, ds, d) : {Nt.Ins.is_valid(Nt.Ins.fix{o, x, y, a, u, es, c2}, n, fs, ds, d) == (t && _ && Nt.Ins.is_valid(c2, 1n+n, Names(fs), ds, d)) : Bool}
      %ins.names(c2, 1n+n, fs, ds, d) : {Nt.Ins.is_valid(Nt.Ins.fix{o, x, y, a, u, es, c2}, n, fs, ds, d) == (t && Nt.Call.is_valid(u, k, fs, ds, d) && _) : Bool}
      {==}
    case Nt.Ins.store{+a, +i, +e, +c2}:
      %ins.names(c2, n, fs, ds, d) : {Nt.Ins.is_valid(Nt.Ins.store{a, i, e, c2}, n, fs, ds, d) == (Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n) && _) : Bool}
      {==}
    case Nt.Ins.set{+i, +e, +c2}:
      %ins.names(c2, n, fs, ds, d) : {Nt.Ins.is_valid(Nt.Ins.set{i, e, c2}, n, fs, ds, d) == (Nat.is_lt(i, 8n) && Nt.Exp.is_valid(e, n) && _) : Bool}
      {==}
    case Nt.Ins.put{+a, +x, +e, +c2}:
      %ins.names(c2, n, fs, ds, d) : {Nt.Ins.is_valid(Nt.Ins.put{a, x, e, c2}, n, fs, ds, d) == (Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n) && _) : Bool}
      {==}
    case Nt.Ins.grow{+e, +c2}:
      %ins.names(c2, 1n+n, fs, ds, d) : {Nt.Ins.is_valid(Nt.Ins.grow{e, c2}, n, fs, ds, d) == (Nt.Exp.is_valid(e, n) && _) : Bool}
      {==}
    case Nt.Ins.flat_get{+e, +c2}:
      %ins.names(c2, 1n+n, fs, ds, d) : {Nt.Ins.is_valid(Nt.Ins.flat_get{e, c2}, n, fs, ds, d) == (Nt.Exp.is_valid(e, n) && _) : Bool}
      {==}
    case Nt.Ins.flat_set{+a, +e, +c2}:
      %ins.names(c2, n, fs, ds, d) : {Nt.Ins.is_valid(Nt.Ins.flat_set{a, e, c2}, n, fs, ds, d) == (Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n) && _) : Bool}
      {==}
    case Nt.Ins.flat_grow{+e, +c2}:
      %ins.names(c2, 1n+n, fs, ds, d) : {Nt.Ins.is_valid(Nt.Ins.flat_grow{e, c2}, n, fs, ds, d) == (Nt.Exp.is_valid(e, n) && _) : Bool}
      {==}
    case Nt.Ins.jump{+f, +es}:
      %names.in(fs, f, List.length(&2, Nt.Exp, es)) : {Nt.Ins.is_valid(Nt.Ins.jump{f, es}, n, fs, ds, d) == (Nt.Exp.all_valid(es, n) && _ && Nat.is_le(Nt.Fn.depth(f, ds), d)) : Bool}
      {==}
    case Nt.Ins.goto{+e, +es}:
      %names.takes(fs, List.length(&2, Nt.Exp, es)) : {Nt.Ins.is_valid(Nt.Ins.goto{e, es}, n, fs, ds, d) == (Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n) && _ && Nat.is_le(Nt.Call.limit(), d)) : Bool}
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
      %Equal.sym(Bool, Nt.Fun.all_valid(Con{Nt.Fun{f, n, c}, rest}, Names(fs), ds), Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, Names(fs), ds, d) && Nt.Fun.all_valid(rest, Names(fs), ds), Nh.all.con(f, n, c, rest, Names(fs), ds)) :
        {Nt.Fun.all_valid(Con{Nt.Fun{f, n, c}, rest}, fs, ds) == _ : Bool}
      %ins.names(c, n, fs, ds, d) : {Nt.Fun.all_valid(Con{Nt.Fun{f, n, c}, rest}, fs, ds) == (Nat.is_lt(n, Nt.Fun.limit()) && _ && Nt.Fun.all_valid(rest, Names(fs), ds)) : Bool}
      %all.names(rest, fs, ds) : {Nt.Fun.all_valid(Con{Nt.Fun{f, n, c}, rest}, fs, ds) == (Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, fs, ds, d) && _) : Bool}
      Nh.all.con(f, n, c, rest, fs, ds)

# the functions cs are valid among gs when they are among fs, with the same names
def all.same(+cs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, e: {Names(fs) == Names(gs) : List<&2, Nt.Fun>}, h: V.T(Nt.Fun.all_valid(cs, fs, ds))) -> V.T(Nt.Fun.all_valid(cs, gs, ds)):
  %Equal.sym(Bool, Nt.Fun.all_valid(cs, gs, ds), Nt.Fun.all_valid(cs, Names(gs), ds), all.names(cs, gs, ds)) : V.T(_)
  %e : V.T(Nt.Fun.all_valid(cs, _, ds))
  %all.names(cs, fs, ds) : V.T(_)
  h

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

def names.same(+y: Rt.Layout, +none: Bool) -> {Names(F.Prog.funs(y, [Status.block()], Nil{})) == Names(Status.funs(y, none)) : List<&2, Nt.Fun>}:
  {==}

def rt.valid(+y: Rt.Layout, +fits: V.T(Lm.Layout.fits(y)), +none: Bool) -> V.T(Nt.Fun.all_valid(Rt.Runtime.funs.of(y), Status.funs(y, none), V.Depths())):
  +fs = F.Prog.funs(y, [Status.block()], Nil{})
  all.same(Rt.Runtime.funs.of(y), fs, Status.funs(y, none), V.Depths(), names.same(y, none), R.funs.valid(Rt.Runtime.funs.of(y), fs, R.rt.ok(y, fits, [Status.block()], Nil{}, ({==}, {==}), {==})))

def word.valid(none: Bool, +y: Rt.Layout) -> V.T(Nt.Fun.all_valid([Status.fun(none)], Status.funs(y, none), V.Depths())):
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: the program is valid for any layout y whose sums have 32 bits
def valid.of(~memory: Rt.Layout, +y: Rt.Layout, +fits: V.T(Lm.Layout.fits(y)), +none: Bool) -> {Nt.Program.is_valid(Rup.Source.program(~memory, Rup.Source{Rt.Runtime.funs.of(y), [Status.fun(none)], Nil{}}), V.Depths()) == True{} : Bool}:
  +fs = Status.funs(y, none)
  +rs = List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), [Status.fun(none)])
  +as = List.append(&2, Nt.Fun, rs, Nil{})
  A.program.of(~memory, Rt.Runtime.funs.of(y), [Status.fun(none)], Nil{}, V.Depths(), {==}, {==}, {==},
    (%{{==} : {Nil{} == Nt.Parts.funs(Nil{}) : List<&2, Nt.Fun>}} : V.T(Nt.Fun.all_valid(List.append(&2, Nt.Fun, rs, _), List.append(&2, Nt.Fun, rs, _), V.Depths()));
     %K.heads.eq(Nt.Fun, fs, as, {==}) : V.T(Nt.Fun.all_valid(as, _, V.Depths()));
     U.all.app(List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), [Status.fun(none)]), Nil{}, fs, U.all.app(Rt.Runtime.funs.of(y), [Status.fun(none)], fs, rt.valid(y, fits, none), word.valid(none, y)), {==})))

def status.eq(~memory: Rt.Layout, +none: Bool) -> {Sp.Status.source(~memory, none) == Rup.Source{Rt.Runtime.funs.of(memory), [Status.fun(none)], Nil{}} : Rup.Source}:
  So.source.same(Sp.Status.source(~memory, none), Rup.Source{Rt.Runtime.funs.of(memory), [Status.fun(none)], Nil{}}, (So.runtime.eq(~memory), ({==}, {==})))

# the same for a layout y in another spelling. A checker then compares two layouts, and not two runtimes
def status.eq.at(~memory: Rt.Layout, +y: Rt.Layout, ey: {memory == y : Rt.Layout}, +none: Bool) -> {Sp.Status.source(~memory, none) == Rup.Source{Rt.Runtime.funs.of(y), [Status.fun(none)], Nil{}} : Rup.Source}:
  %ey : {Sp.Status.source(~memory, none) == Rup.Source{Rt.Runtime.funs.of(_), [Status.fun(none)], Nil{}} : Rup.Source}
  status.eq(~memory, none)

def Sp.a_status_is_valid(memory, none):
  (V.Depths(), (%Equal.sym(Rup.Source, Sp.Status.source(~Lm.Memory.layout(memory(Unit{})), none), Rup.Source{Rt.Runtime.funs.of(Lm.Memory.layout(memory(Unit{}))), [Status.fun(none)], Nil{}}, status.eq.at(~Lm.Memory.layout(memory(Unit{})), Lm.Memory.layout(memory(Unit{})), {==}, none)) : {Nt.Program.is_valid(Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), _), V.Depths()) == True{} : Bool};
    valid.of(~Lm.Memory.layout(memory(Unit{})), Lm.Memory.layout(memory(Unit{})), Lm.Memory.fits(memory(Unit{})), none) : {Nt.Program.is_valid(Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Sp.Status.source(~Lm.Memory.layout(memory(Unit{})), none)), V.Depths()) == True{} : Bool}))

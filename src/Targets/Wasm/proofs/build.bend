# compiler: the module that a compile gives
# =========================================
#
# Build gives the module of the book's program, or that of its plain code, or one that ends
# at once with a status. Here are the cases, once for all laws of modules.bend.

import Base
import ../tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as Wk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Select/proofs/spec.bend as Ss
import ../Link/spec.bend as Ls
import ../../../Compiler/Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Pr
import ../Build/proofs/walk_prog.bend as Wp
import ../../shared/proofs/build.bend as Sbu
import ./modules.bend as Mo
import ../Build/program.bend as Bup
import ../Build/impl.bend as Bui

# Cases
# -----

# Bend would compile a book to compare two forms of a claim on its module: so the claims
# below name it in one form only, Bd.Book.module(..).

# P holds of the module of each program of the book ds
def Progs(+ds: List<&2, Bk.Def>, -P: Mo.Bytes() -> Type) -> Type:
  @+n: Nat -> @+hs: List<&2, Nt.Home> -> @+hs.ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs) -> @+w: Mo.Bytes() -> @+made: {Ls.Source.module(Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Pr.Book.prog(~Tune.limits(), n, ds, hs))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>} -> P(w)

def with.homes(+ds: List<&2, Bk.Def>, -P: Mo.Bytes() -> Type, +n: Nat, +w: Mo.Bytes(), h: Bup.Module.of(n, ds, w), progs: Progs(ds, P)) -> P(w):
  (+hs, (+a, +b)) = h
  progs(n, hs, a, w, b)

def book.all(+ds: List<&2, Bk.Def>, -P: Mo.Bytes() -> Type, +n: Nat, -q: Mo.Bytes(), progs: Progs(ds, P), quick: @no: {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)) == None{} : Maybe<&2, List<&2, Word(8n)>>} -> P(q)) ->
  P(Bd.Module.first(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), u => Bd.Module.first(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), v => q))):
  Sbu.ladder(P, Progs(ds, P), progs, Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), q,
    +w => e => ps => with.homes(ds, P, n, w, Bup.module.prog(n, ds, w, e), ps),
    +w => e => ps => with.homes(ds, P, 0n, w, Bup.module.prog(0n, ds, w, e), ps),
    quick)

# The forms of a compile
# ----------------------
#
# o stands for the runtime: with a variable o the two forms are equal by the definitions
# of Build alone.

def form.build(+n: Nat, +p: Mo.Bytes()) -> {Bui.Bytes.build.of(Bd.Own{}, Bd.Bytes.are_few(p, 0), n, Bk.Book.read(p)) == Bui.Bytes.build(n, p) : List<&2, Word(8n)>}:
  Sbu.form.read(~Tune.limits(), ~Bd.Own, ~Ob.Obj, ~Bui.Own.runtime, ~Bui.Book.module, ~Bui.Book.module, ~Bui.Status.module,
    Bd.Own{}, Bd.Bytes.are_few(p, 0), n, p)

# Two names are exchanged first, each alone: the kernel in Lean compares two modules as they
# are written, or goes through the linker
def form.rt(+o: Bd.Own) -> {Bui.Own.runtime(o) == Ob.Obj.of(Bd.Own.funs(~Tune.layout(), o)) : Ob.Obj}:
  {==}

def form.big(+o: Bd.Own, +n: Nat, -r: Maybe<List<&2, Bk.Def>>) -> {Bui.Status.module(Ob.Obj.of(Bd.Own.funs(~Tune.layout(), o)), Nt.Status.memory()) == Bui.Bytes.build.of(o, False{}, n, r) : List<&2, Word(8n)>}:
  %form.rt(o) : {Bui.Status.module(_, Nt.Status.memory()) == Bui.Bytes.build.of(o, False{}, n, r) : List<&2, Word(8n)>}
  {==}

def form.none(+o: Bd.Own, +n: Nat) -> {Bui.Status.module(Ob.Obj.of(Bd.Own.funs(~Tune.layout(), o)), Nt.Status.none()) == Bui.Bytes.build.of(o, True{}, n, None{}) : List<&2, Word(8n)>}:
  %form.rt(o) : {Bui.Status.module(_, Nt.Status.none()) == Bui.Bytes.build.of(o, True{}, n, None{}) : List<&2, Word(8n)>}
  Wk.heads.eq(Word(8n), Bui.Status.module(Bui.Own.runtime(o), Nt.Status.none()), Bui.Bytes.build.of(o, True{}, n, None{}), {==})

def form.book(+o: Bd.Own, +n: Nat, +ds: List<&2, Bk.Def>) ->
  {Bd.Module.first(Bui.Book.module(Ob.Obj.of(Bd.Own.funs(~Tune.layout(), o)), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), u => Bd.Module.first(Bui.Book.module(Ob.Obj.of(Bd.Own.funs(~Tune.layout(), o)), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), v => Bui.Status.module(Ob.Obj.of(Bd.Own.funs(~Tune.layout(), o)), Nt.Status.memory()))) ==
    Bui.Bytes.build.of(o, True{}, n, Some{ds}) : List<&2, Word(8n)>}:
  %form.rt(o) :
    {Bd.Module.first(Bui.Book.module(_, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), u => Bd.Module.first(Bui.Book.module(_, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), v => Bui.Status.module(_, Nt.Status.memory()))) == Bui.Bytes.build.of(o, True{}, n, Some{ds}) : List<&2, Word(8n)>}
  %Sbu.form.plain(~Tune.limits(), n, ds) :
    {Bd.Module.first(Bui.Book.module(Bui.Own.runtime(o), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), u => Bd.Module.first(Bui.Book.module(Bui.Own.runtime(o), Bd.Defs.of(ds), _), v => Bui.Status.module(Bui.Own.runtime(o), Nt.Status.memory()))) == Bui.Bytes.build.of(o, True{}, n, Some{ds}) : List<&2, Word(8n)>}
  {==}

# Compiles
# --------
#
# P holds of the module that a compile gives, when it holds of the modules of its case.

# the book has 2^26 bytes or more
def case.big(-P: Mo.Bytes() -> Type, +n: Nat, -r: Maybe<List<&2, Bk.Def>>, h: P(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Ss.Status.word(False{})))) -> P(Bui.Bytes.build.of(Bd.Own{}, False{}, n, r)):
  %form.big(Bd.Own{}, n, r) : P(_)
  %Sbu.own.is(~Tune.layout()) : P(Bui.Status.module(Ob.Obj.of(_), Nt.Status.memory()))
  %Sbu.status.big() : P(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), _))
  h

# the bytes are no book
def case.none(-P: Mo.Bytes() -> Type, +n: Nat, h: P(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Ss.Status.word(True{})))) -> P(Bui.Bytes.build.of(Bd.Own{}, True{}, n, None{})):
  %form.none(Bd.Own{}, n) : P(_)
  %Sbu.own.is(~Tune.layout()) : P(Bui.Status.module(Ob.Obj.of(_), Nt.Status.none()))
  %Sbu.status.none() : P(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), _))
  h

# the book ds
def case.book(-P: Mo.Bytes() -> Type, +n: Nat, +ds: List<&2, Bk.Def>, progs: Progs(ds, P),
  quick: @no: {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)) == None{} : Maybe<&2, List<&2, Word(8n)>>} -> P(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Ss.Status.word(False{})))) -> P(Bui.Bytes.build.of(Bd.Own{}, True{}, n, Some{ds})):
  %form.book(Bd.Own{}, n, ds) : P(_)
  %Sbu.own.is(~Tune.layout()) : P(Bd.Module.first(Bui.Book.module(Ob.Obj.of(_), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), u => Bd.Module.first(Bui.Book.module(Ob.Obj.of(_), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), v => Bui.Status.module(Ob.Obj.of(_), Nt.Status.memory()))))
  %Sbu.status.big() : P(Bd.Module.first(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), u => Bd.Module.first(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)), v => Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), _))))
  book.all(ds, P, n, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs(~Tune.layout())), Ss.Status.word(False{})), progs, no => quick(no))

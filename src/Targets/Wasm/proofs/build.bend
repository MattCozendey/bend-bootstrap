# compiler: the module that a compile gives
# =========================================
#
# Build gives the module of the book's program, or that of its plain code, or one that ends
# at once with a status. Here are the cases, once for all laws of modules.bend.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../../Compiler/Naive/proofs/kit.bend as K
import ../../../Shared/proofs/kit.bend as Wk
import ../../../Compiler/Naive/proofs/lin.bend as Li
import ../../../Compiler/Naive/proofs/size.bend as Si
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../Compiler/Select/proofs/source.bend as So
import ../Link/spec.bend as Ls
import ../../../Compiler/Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Pr
import ../Build/proofs/walk_prog.bend as Wp
import ../../../Compiler/Runtime/proofs/gc_num.bend as Nm
import ../../../Compiler/proofs/reader_spec.bend as Rd
import ../../../Compiler/proofs/core.bend as Co
import ./modules.bend as Mo
import ../Build/program.bend as Bup
import ../Build/impl.bend as Bui

# Cases
# -----

# Bend would compile a book to compare two forms of a claim on its module: so the claims
# below name it in one form only, Bd.Book.module(..).

# P holds of the module of each program of the book ds
def Progs(+ds: List<&2, Bk.Def>, -P: Mo.Bytes() -> Type) -> Type:
  @+n: Nat -> @+hs: List<&2, Nt.Home> -> @+hs.ok: Pr.Homes.are_ok(n, ds, hs) -> @+w: Mo.Bytes() -> @+made: {Ls.Source.module(Ss.Prog.source(Pr.Book.prog(n, ds, hs))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>} -> P(w)

def with.homes(+ds: List<&2, Bk.Def>, -P: Mo.Bytes() -> Type, +n: Nat, +w: Mo.Bytes(), h: Bup.Module.of(n, ds, w), progs: Progs(ds, P)) -> P(w):
  (+hs, (+a, +b)) = h
  progs(n, hs, a, w, b)

# Bend compiles the runtime to compare two forms of the module with a status: so it is a
# variable q here
def first.none(-P: Mo.Bytes() -> Type, -q: Mo.Bytes(), h: P(q)) -> P(Bd.Module.first(None{}, v => q)):
  h

# the plain code, or the status memory. q: the module with this status
def book.plain(+ds: List<&2, Bk.Def>, -P: Mo.Bytes() -> Type, m: Maybe<&2, Mo.Bytes()>, -q: Mo.Bytes(), e: {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == m : Maybe<&2, List<&2, Word(8n)>>}, progs: Progs(ds, P), quick: @no: {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == None{} : Maybe<&2, List<&2, Word(8n)>>} -> P(q)) ->
  P(Bd.Module.first(m, v => q)):
  match m:
    case Some{+w}:
      with.homes(ds, P, 0n, w, Bup.module.prog(0n, ds, w, e), progs)
    case None{}:
      first.none(P, q, quick(e))

# P holds of the module that Book.build gives for the book ds with the fuel n, when it holds
# of the module of each program of ds, and of the status memory when the plain code is too large
def book.build(+ds: List<&2, Bk.Def>, -P: Mo.Bytes() -> Type, +n: Nat, m: Maybe<&2, Mo.Bytes()>, -r: Mo.Bytes(), e: {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(n, ds)) == m : Maybe<&2, List<&2, Word(8n)>>}, progs: Progs(ds, P), rest: @progs: Progs(ds, P) -> P(r)) ->
  P(Bd.Module.first(m, u => r)):
  match m:
    case Some{+w}:
      with.homes(ds, P, n, w, Bup.module.prog(n, ds, w, e), progs)
    case None{}:
      first.none(P, r, rest(progs))

def book.all(+ds: List<&2, Bk.Def>, -P: Mo.Bytes() -> Type, +n: Nat, -q: Mo.Bytes(), progs: Progs(ds, P), quick: @no: {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == None{} : Maybe<&2, List<&2, Word(8n)>>} -> P(q)) ->
  P(Bd.Module.first(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => q))):
  book.build(ds, P, n, Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(n, ds)), Bd.Module.first(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => q), {==}, progs,
    ps => book.plain(ds, P, Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), q, {==}, ps, quick))

# The forms of a compile
# ----------------------
#
# o stands for the runtime: with a variable o the two forms are equal by the definitions
# of Build alone.

def form.build(+n: Nat, +p: Mo.Bytes()) -> {Bui.Bytes.build.of(Bd.Own{}, Bd.Bytes.are_few(p, 0), n, Bk.Book.read(p)) == Bui.Bytes.build(n, p) : List<&2, Word(8n)>}:
  {==}

# Two names are exchanged first, each alone: the kernel in Lean compares two modules as they
# are written, or goes through the linker
def form.rt(+o: Bd.Own) -> {Bui.Own.runtime(o) == Ob.Obj.of(Bd.Own.funs(o)) : Ob.Obj}:
  {==}

def form.plain(+n: Nat, +ds: List<&2, Bk.Def>) -> {Bd.Known.plain(Bd.Known.of(n, ds)) == Bd.Known.of(0n, ds) : Bd.Known}:
  {==}

def form.big(+o: Bd.Own, +n: Nat, -r: Maybe<List<&2, Bk.Def>>) -> {Bui.Status.module(Ob.Obj.of(Bd.Own.funs(o)), Nt.Status.memory()) == Bui.Bytes.build.of(o, False{}, n, r) : List<&2, Word(8n)>}:
  %form.rt(o) : {Bui.Status.module(_, Nt.Status.memory()) == Bui.Bytes.build.of(o, False{}, n, r) : List<&2, Word(8n)>}
  {==}

def form.none(+o: Bd.Own, +n: Nat) -> {Bui.Status.module(Ob.Obj.of(Bd.Own.funs(o)), Nt.Status.none()) == Bui.Bytes.build.of(o, True{}, n, None{}) : List<&2, Word(8n)>}:
  %form.rt(o) : {Bui.Status.module(_, Nt.Status.none()) == Bui.Bytes.build.of(o, True{}, n, None{}) : List<&2, Word(8n)>}
  Wk.heads.eq(Word(8n), Bui.Status.module(Bui.Own.runtime(o), Nt.Status.none()), Bui.Bytes.build.of(o, True{}, n, None{}), {==})

def form.book(+o: Bd.Own, +n: Nat, +ds: List<&2, Bk.Def>) ->
  {Bd.Module.first(Bui.Book.module(Ob.Obj.of(Bd.Own.funs(o)), Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(Ob.Obj.of(Bd.Own.funs(o)), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => Bui.Status.module(Ob.Obj.of(Bd.Own.funs(o)), Nt.Status.memory()))) ==
    Bui.Bytes.build.of(o, True{}, n, Some{ds}) : List<&2, Word(8n)>}:
  %form.rt(o) :
    {Bd.Module.first(Bui.Book.module(_, Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(_, Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => Bui.Status.module(_, Nt.Status.memory()))) == Bui.Bytes.build.of(o, True{}, n, Some{ds}) : List<&2, Word(8n)>}
  %form.plain(n, ds) :
    {Bd.Module.first(Bui.Book.module(Bui.Own.runtime(o), Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(Bui.Own.runtime(o), Bd.Defs.of(ds), _), v => Bui.Status.module(Bui.Own.runtime(o), Nt.Status.memory()))) == Bui.Bytes.build.of(o, True{}, n, Some{ds}) : List<&2, Word(8n)>}
  {==}

# The runtime
# -----------
#
# Its functions are compared one by one, where Bend finds that they are written alike; it
# would evaluate them all else.

def own.same() -> So.Same(Rt.Runtime.funs(), Bd.Own.funs(Bd.Own{})):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def own.is() -> {Rt.Runtime.funs() == Bd.Own.funs(Bd.Own{}) : List<&2, Nt.Fun>}:
  So.same.eq(Rt.Runtime.funs(), Bd.Own.funs(Bd.Own{}), own.same())

# Compiles
# --------
#
# P holds of the module that a compile gives, when it holds of the modules of its case.

def status.big() -> {Ss.Status.word(False{}) == Nt.Status.memory() : Nt.Wd}:
  {==}

def status.none() -> {Ss.Status.word(True{}) == Nt.Status.none() : Nt.Wd}:
  {==}

# the book has 2^26 bytes or more
def case.big(-P: Mo.Bytes() -> Type, +n: Nat, -r: Maybe<List<&2, Bk.Def>>, h: P(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{})))) -> P(Bui.Bytes.build.of(Bd.Own{}, False{}, n, r)):
  %form.big(Bd.Own{}, n, r) : P(_)
  %own.is() : P(Bui.Status.module(Ob.Obj.of(_), Nt.Status.memory()))
  %status.big() : P(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), _))
  h

# the bytes are no book
def case.none(-P: Mo.Bytes() -> Type, +n: Nat, h: P(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(True{})))) -> P(Bui.Bytes.build.of(Bd.Own{}, True{}, n, None{})):
  %form.none(Bd.Own{}, n) : P(_)
  %own.is() : P(Bui.Status.module(Ob.Obj.of(_), Nt.Status.none()))
  %status.none() : P(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), _))
  h

# the book ds
def case.book(-P: Mo.Bytes() -> Type, +n: Nat, +ds: List<&2, Bk.Def>, progs: Progs(ds, P),
  quick: @no: {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == None{} : Maybe<&2, List<&2, Word(8n)>>} -> P(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{})))) -> P(Bui.Bytes.build.of(Bd.Own{}, True{}, n, Some{ds})):
  %form.book(Bd.Own{}, n, ds) : P(_)
  %own.is() : P(Bd.Module.first(Bui.Book.module(Ob.Obj.of(_), Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(Ob.Obj.of(_), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => Bui.Status.module(Ob.Obj.of(_), Nt.Status.memory()))))
  %status.big() : P(Bd.Module.first(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), _))))
  book.all(ds, P, n, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{})), progs, no => quick(no))

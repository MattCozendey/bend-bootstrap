# compiler: the module that a compile gives
# =========================================
#
# Build gives the module of the book's program, or that of its plain code, or one that ends
# at once with a status. Here are the cases, once for all laws of modules.bend.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../Naive/proofs/kit.bend as K
import ../../../Shared/proofs/kit.bend as Wk
import ../../../Shared/proofs/lin.bend as L
import ../../Naive/proofs/size.bend as Si
import ../../Native/impl.bend as Nt
import ../../Flow/spec.bend as Fs
import ../../Select/proofs/spec.bend as Ss
import ../../Select/proofs/source.bend as So
import ../Link/spec.bend as Ls
import ../../Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Pr
import ../Build/proofs/walk_prog.bend as Wp
import ../../Runtime/proofs/gc_num.bend as Nm
import ../../proofs/reader_spec.bend as Rd
import ../../proofs/core.bend as Co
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

def book.all(+ds: List<&2, Bk.Def>, -P: Mo.Bytes() -> Type, +n: Nat, -q: Mo.Bytes(), progs: Progs(ds, P), quick: @no: {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == None{} : Maybe<&2, List<&2, Word(8n)>>} -> P(q)) ->
  P(Bd.Module.first(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => q))):
  {\{Some: +w2 => e3 => with.homes(ds, P, n, w2, Bup.module.prog(n, ds, w2, e3), progs); \{None: e3 => first.none(P, Bd.Module.first(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => q), {\{Some: +w => e2 => with.homes(ds, P, 0n, w, Bup.module.prog(0n, ds, w, e2), progs); \{None: e2 => first.none(P, q, quick(e2)); \{}}} : @m2: Maybe<&2, Mo.Bytes()> -> @e2: {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == m2 : Maybe<&2, List<&2, Word(8n)>>} -> P(Bd.Module.first(m2, v3 => q))}(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), {==})); \{}}} : @m3: Maybe<&2, Mo.Bytes()> -> @e3: {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(n, ds)) == m3 : Maybe<&2, List<&2, Word(8n)>>} -> P(Bd.Module.first(m3, u3 => Bd.Module.first(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => q)))}(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(n, ds)), {==})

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

def form.book(+o: Bd.Own, +n: Nat, +ds: List<&2, Bk.Def>) ->
  {Bd.Module.first(Bui.Book.module(Ob.Obj.of(Bd.Own.funs(o)), Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(Ob.Obj.of(Bd.Own.funs(o)), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => Bui.Status.module(Ob.Obj.of(Bd.Own.funs(o)), Nt.Status.memory()))) ==
    Bui.Bytes.build.of(o, True{}, n, Some{ds}) : List<&2, Word(8n)>}:
  %form.rt(o) :
    {Bd.Module.first(Bui.Book.module(_, Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(_, Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => Bui.Status.module(_, Nt.Status.memory()))) == Bui.Bytes.build.of(o, True{}, n, Some{ds}) : List<&2, Word(8n)>}
  %form.plain(n, ds) :
    {Bd.Module.first(Bui.Book.module(Bui.Own.runtime(o), Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(Bui.Own.runtime(o), Bd.Defs.of(ds), _), v => Bui.Status.module(Bui.Own.runtime(o), Nt.Status.memory()))) == Bui.Bytes.build.of(o, True{}, n, Some{ds}) : List<&2, Word(8n)>}
  {==}

def own.is() -> {Rt.Runtime.funs() == Bd.Own.funs(Bd.Own{}) : List<&2, Nt.Fun>}:
  So.same.eq(Rt.Runtime.funs(), Bd.Own.funs(Bd.Own{}), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

# Compiles
# --------
#
# P holds of the module that a compile gives, when it holds of the modules of its case.

def status.big() -> {Ss.Status.word(False{}) == Nt.Status.memory() : Nt.Wd}:
  {==}

# the book has 2^26 bytes or more
def case.big(-P: Mo.Bytes() -> Type, +n: Nat, -r: Maybe<List<&2, Bk.Def>>, h: P(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{})))) -> P(Bui.Bytes.build.of(Bd.Own{}, False{}, n, r)):
  %{(%form.rt(Bd.Own{}) : {Bui.Status.module(_, Nt.Status.memory()) == Bui.Bytes.build.of(Bd.Own{}, False{}, n, r) : List<&2, Word(8n)>}; {==}) : {Bui.Status.module(Ob.Obj.of(Bd.Own.funs(Bd.Own{})), Nt.Status.memory()) == Bui.Bytes.build.of(Bd.Own{}, False{}, n, r) : List<&2, Word(8n)>}} : P(_)
  %own.is() : P(Bui.Status.module(Ob.Obj.of(_), Nt.Status.memory()))
  %status.big() : P(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), _))
  h

# the bytes are no book
def case.none(-P: Mo.Bytes() -> Type, +n: Nat, h: P(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(True{})))) -> P(Bui.Bytes.build.of(Bd.Own{}, True{}, n, None{})):
  %{(%form.rt(Bd.Own{}) : {Bui.Status.module(_, Nt.Status.none()) == Bui.Bytes.build.of(Bd.Own{}, True{}, n, None{}) : List<&2, Word(8n)>}; Wk.heads.eq(Word(8n), Bui.Status.module(Bui.Own.runtime(Bd.Own{}), Nt.Status.none()), Bui.Bytes.build.of(Bd.Own{}, True{}, n, None{}), {==})) : {Bui.Status.module(Ob.Obj.of(Bd.Own.funs(Bd.Own{})), Nt.Status.none()) == Bui.Bytes.build.of(Bd.Own{}, True{}, n, None{}) : List<&2, Word(8n)>}} : P(_)
  %own.is() : P(Bui.Status.module(Ob.Obj.of(_), Nt.Status.none()))
  %{{==} : {Ss.Status.word(True{}) == Nt.Status.none() : Nt.Wd}} : P(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), _))
  h

# the book ds
def case.book(-P: Mo.Bytes() -> Type, +n: Nat, +ds: List<&2, Bk.Def>, progs: Progs(ds, P),
  quick: @no: {Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == None{} : Maybe<&2, List<&2, Word(8n)>>} -> P(Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{})))) -> P(Bui.Bytes.build.of(Bd.Own{}, True{}, n, Some{ds})):
  %form.book(Bd.Own{}, n, ds) : P(_)
  %own.is() : P(Bd.Module.first(Bui.Book.module(Ob.Obj.of(_), Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(Ob.Obj.of(_), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => Bui.Status.module(Ob.Obj.of(_), Nt.Status.memory()))))
  %status.big() : P(Bd.Module.first(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(n, ds)), u => Bd.Module.first(Bui.Book.module(Ob.Obj.of(Rt.Runtime.funs()), Bd.Defs.of(ds), Bd.Known.of(0n, ds)), v => Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), _))))
  book.all(ds, P, n, Bui.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{})), progs, no => quick(no))

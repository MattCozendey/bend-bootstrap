# compiler: the module that a compile gives
# =========================================
#
# Build gives the module of the book's program, or that of its plain code, or one that ends
# at once with a status. Here are the cases, once for all laws of modules.bend.

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Sn
import ../Naive/proofs/kit.bend as K
import ../Naive/proofs/lin.bend as Li
import ../Naive/proofs/size.bend as Si
import ../Native/impl.bend as Nt
import ../Flow/spec.bend as Fs
import ../Select/proofs/spec.bend as Ss
import ../Link/spec.bend as Ls
import ../Build/impl.bend as Bd
import ../Build/program.bend as Pr
import ../Runtime/proofs/gc_num.bend as Nm
import ./reader_spec.bend as Rd
import ./core.bend as Co
import ./modules.bend as Mo

# Cases
# -----

# Bend would compile a book to compare two forms of a claim on its module: so the claims
# below name it in one form only, Bd.Book.module(..).

# P holds of the module of each program of the book ds
def Progs(+ds: List<&2, Bk.Def>, -P: Mo.Bytes() -> Type) -> Type:
  @+n: Nat -> @+hs: List<&2, Nt.Home> -> @+hs.ok: Pr.Homes.are_ok(n, ds, hs) -> @+w: Mo.Bytes() -> @+made: Mo.Made(w, Pr.Book.prog(n, ds, hs)) -> P(w)

def with.homes(+ds: List<&2, Bk.Def>, -P: Mo.Bytes() -> Type, +n: Nat, +w: Mo.Bytes(), h: Pr.Module.of(n, ds, w), progs: Progs(ds, P)) -> P(w):
  (+hs, (+a, +b)) = h
  progs(n, hs, a, w, b)

# Bend compiles the runtime to compare two forms of the module with a status: so it is a
# variable q here
def first.none(-P: Mo.Bytes() -> Type, -q: Mo.Bytes(), h: P(q)) -> P(Bd.Module.first(None{}, v => q)):
  h

# the plain code, or the status memory. q: the module with this status
def book.plain(+ds: List<&2, Bk.Def>, -P: Mo.Bytes() -> Type, m: Maybe<&2, Mo.Bytes()>, -q: Mo.Bytes(), e: {Bd.Book.module(Bd.Runtime.obj(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == m : Maybe<&2, Mo.Bytes()>}, progs: Progs(ds, P), quick: @no: {Bd.Book.module(Bd.Runtime.obj(), Bd.Defs.of(ds), Bd.Known.of(0n, ds)) == None{} : Maybe<&2, Mo.Bytes()>} -> P(q)) ->
  P(Bd.Module.first(m, v => q)):
  match m:
    case Some{+w}:
      with.homes(ds, P, 0n, w, Pr.module.prog(0n, ds, w, e), progs)
    case None{}:
      first.none(P, q, quick(e))

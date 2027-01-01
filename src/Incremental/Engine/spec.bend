# engine: the incremental law
# ===========================
#
# The host of an engine has the module that a fresh compile gives: what the engine held
# before, the edits and their order never show in the bytes. The law says nothing of how
# much work an edit does, or how much it sends: that is measured.

import Base
import ../../Session/pieces.bend as H
import ../../Book/impl.bend as Bk
import ./steps.bend as St
import ../../Targets/Wasm/Link/impl.bend as Lk
import ../../Compiler/Build/impl.bend as Bd
import ./impl.bend as En
import ../../Targets/Wasm/Build/impl.bend as Bui

# Steps
# -----

def Step() -> Data:
  St.Step

def Book.steps(xs: List<&2, Step>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  St.Book.steps(xs, ds)

def Book.names(ds: List<&2, Bk.Def>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  St.Book.names(ds, ks)

def Books.agree(ks: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>) -> Data:
  St.Books.agree(ks, ds, es)

def Books.same(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>) -> Data:
  St.Books.same(ds, es)

# The host
# --------
#
# What the host does with the patches of a compile: it keeps their pieces, each one in
# place of the older one with the same kind and index. The module is the pieces of a kind
# in the order of their indexes, one kind after the other. Nothing else is asked of the
# host.

# whether p is of the kind k and has the index i
def Piece.is(p: Lk.Piece, k: U32, i: U32) -> Bool:
  H.Piece.is(p, k, i)

def Piece.bytes(p: Lk.Piece) -> List<&2, Word(8n)>:
  H.Piece.bytes(p)

def Host.at.if(it: Bool, p: Lk.Piece, rest: Unit -> List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  H.Host.at.if(it, p, rest)

# the bytes of the piece of the kind k with the index i. ps: what came, the newest first
def Host.at(ps: List<&2, Lk.Piece>, +k: U32, +i: U32) -> List<&2, Word(8n)>:
  H.Host.at(ps, k, i)

def Host.count.if(it: Bool, i: U32, rest: Unit -> U32) -> U32:
  H.Host.count.if(it, i, rest)

# the index of the newest piece of the kind k
def Host.count(ps: List<&2, Lk.Piece>, +k: U32) -> U32:
  H.Host.count(ps, k)

# the n pieces of the kind k from the index i on, then r
def Host.row(n: Nat, +ps: List<&2, Lk.Piece>, +k: U32, +i: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  H.Host.row(n, ps, k, i, r)

# the module: the kinds are A, T, E, X, C, F, H and M. N says how many pieces of the kind F
# there are, and P how many of the kinds T, X and M
def Host.join(+ps: List<&2, Lk.Piece>) -> List<&2, Word(8n)>:
  +n = U32.to_nat(Host.count(ps, 78))
  +p = U32.to_nat(Host.count(ps, 80))
  Host.row(1n, ps, 65, 0, Host.row(p, ps, 84, 0,
    Host.row(1n, ps, 69, 0, Host.row(p, ps, 88, 0,
      Host.row(1n, ps, 67, 0, Host.row(n, ps, 70, 0,
        Host.row(1n, ps, 72, 0, Host.row(p, ps, 77, 0, Nil{}))))))))

def Host.pieces(qs: List<&2, Lk.Piece>, ps: List<&2, Lk.Piece>) -> List<&2, Lk.Piece>:
  H.Host.pieces(qs, ps)

def Host.patches(qs: List<&2, Lk.Patch>, ps: List<&2, Lk.Piece>) -> List<&2, Lk.Piece>:
  match qs:
    case Nil{}:
      ps
    case Con{q, rest}:
      Host.patches(rest, Host.pieces(Lk.Patch.pieces(q), ps))

# Sessions
# --------

# an engine and its host, which has the pieces ps
type Session is Data:
  Session{st: En.Engine, ps: List<&2, Lk.Piece>}

def Session.compiled(c: En.Compiled, ps: List<&2, Lk.Piece>) -> Session:
  match c:
    case En.Compiled{qs, st, _}:
      Session{st, Host.patches(qs, ps)}

def Session.steps(xs: List<&2, Step>, s: Session) -> Session:
  match xs s:
    case Nil{} s0:
      s0
    case Con{St.Step.load{ds}, rest} Session{st, ps}:
      Session.steps(rest, Session{En.Engine.load(ds, st), ps})
    case Con{St.Step.edit{es}, rest} Session{st, ps}:
      Session.steps(rest, Session{En.Engine.edit(es, st), ps})
    case Con{St.Step.compile{}, rest} Session{st, ps}:
      Session.steps(rest, Session.compiled(En.Engine.compile(st), ps))

def Session.pieces(s: Session) -> List<&2, Lk.Piece>:
  match s:
    case Session{_, ps}:
      ps

# what the host has after one compile more
def Session.module(s: Session) -> List<&2, Word(8n)>:
  match s:
    case Session{st, ps}:
      Host.join(Session.pieces(Session.compiled(En.Engine.compile(st), ps)))

# LAW, incremental equals fresh: after any steps xs and a compile, the pieces of the host
# are exactly the module that a fresh compile with the same fuel n gives of the final
# book; or of any book ds that has the same defs as the final one, in whatever order. o:
# the runtime of the compiler, of which there is one
law incremental_equals_fresh:
  for +o: Bd.Own
  for +n: Nat
  for +xs: List<&2, Step>
  for +ds: List<&2, Bk.Def>
  for +same: Books.same(ds, Book.steps(xs, Nil{}))
  {Session.module(Session.steps(xs, Session{En.Engine.open(Bui.Own.runtime(o), n), Nil{}})) == Bui.Book.build(Bui.Own.runtime(o), n, ds) : List<&2, Word(8n)>}

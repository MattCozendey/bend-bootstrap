import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../rest.bend as Y
import ./solver_closed.bend as Cl
import ./solver_check.bend as Ck
import ./solver_every.bend as E
import ./solver_hints.bend as H
import ./solver_names.bend as N
import ./solver_out.bend as O
import ../../../Shared/proofs/split.bend as By

# What some defs rest on
# ======================
#
# The passes of rest.bend, with a list of names in place of each set of them. In(a, b): b has each name of a.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def In(a: Names(), b: Names()) -> Data:
  O.In(a, b)

def Has(a: Names(), k: Name()) -> Data:
  {Th.Names.has(a, k) == True{} : Bool}

# the names in the term, and then l
def Term.refs(t: Bk.Term, l: Names()) -> Names():
  match t:
    case Bk.Term.Ref{+k}:
      Con{k, l}
    case Bk.Term.Ann{+x0, +T0}:
      Term.refs(x0, Term.refs(T0, l))
    case Bk.Term.Let{_, +x0, +f0}:
      Term.refs(x0, Term.refs(f0, l))
    case Bk.Term.Typ{+q0}:
      Term.refs(q0, l)
    case Bk.Term.Min{+a0, +b0}:
      Term.refs(a0, Term.refs(b0, l))
    case Bk.Term.All{_, +A0, +B0}:
      Term.refs(A0, Term.refs(B0, l))
    case Bk.Term.Lam{_, +f0}:
      Term.refs(f0, l)
    case Bk.Term.App{_, +f0, +x0}:
      Term.refs(f0, Term.refs(x0, l))
    case Bk.Term.Sig{_, +A0, +B0}:
      Term.refs(A0, Term.refs(B0, l))
    case Bk.Term.Tup{_, +a0, +b0}:
      Term.refs(a0, Term.refs(b0, l))
    case Bk.Term.Prj{+h0}:
      Term.refs(h0, l)
    case Bk.Term.Mat{_, +h0, +m0}:
      Term.refs(h0, Term.refs(m0, l))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      Term.refs(a0, Term.refs(b0, Term.refs(T0, l)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      Term.refs(e0, Term.refs(P0, Term.refs(f0, l)))
    case _:
      l

def mark_refs(t: Bk.Term, +l: Names()) -> {Y.Term.mark(t, V.Marks.of(l)) == V.Marks.of(Term.refs(t, l)) : Nm.Trie<Bool>}:
  match t:
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x0, +T0}:
      %Equal.sym(Nm.Trie<Bool>, Y.Term.mark(T0, V.Marks.of(l)), V.Marks.of(Term.refs(T0, l)), mark_refs(T0, l)) : {Y.Term.mark(x0, _) == V.Marks.of(Term.refs(x0, Term.refs(T0, l))) : Nm.Trie<Bool>}
      mark_refs(x0, Term.refs(T0, l))
    case Bk.Term.Let{_, +x0, +f0}:
      %Equal.sym(Nm.Trie<Bool>, Y.Term.mark(f0, V.Marks.of(l)), V.Marks.of(Term.refs(f0, l)), mark_refs(f0, l)) : {Y.Term.mark(x0, _) == V.Marks.of(Term.refs(x0, Term.refs(f0, l))) : Nm.Trie<Bool>}
      mark_refs(x0, Term.refs(f0, l))
    case Bk.Term.Typ{+q0}:
      mark_refs(q0, l)
    case Bk.Term.Min{+a0, +b0}:
      %Equal.sym(Nm.Trie<Bool>, Y.Term.mark(b0, V.Marks.of(l)), V.Marks.of(Term.refs(b0, l)), mark_refs(b0, l)) : {Y.Term.mark(a0, _) == V.Marks.of(Term.refs(a0, Term.refs(b0, l))) : Nm.Trie<Bool>}
      mark_refs(a0, Term.refs(b0, l))
    case Bk.Term.All{_, +A0, +B0}:
      %Equal.sym(Nm.Trie<Bool>, Y.Term.mark(B0, V.Marks.of(l)), V.Marks.of(Term.refs(B0, l)), mark_refs(B0, l)) : {Y.Term.mark(A0, _) == V.Marks.of(Term.refs(A0, Term.refs(B0, l))) : Nm.Trie<Bool>}
      mark_refs(A0, Term.refs(B0, l))
    case Bk.Term.Lam{_, +f0}:
      mark_refs(f0, l)
    case Bk.Term.App{_, +f0, +x0}:
      %Equal.sym(Nm.Trie<Bool>, Y.Term.mark(x0, V.Marks.of(l)), V.Marks.of(Term.refs(x0, l)), mark_refs(x0, l)) : {Y.Term.mark(f0, _) == V.Marks.of(Term.refs(f0, Term.refs(x0, l))) : Nm.Trie<Bool>}
      mark_refs(f0, Term.refs(x0, l))
    case Bk.Term.Sig{_, +A0, +B0}:
      %Equal.sym(Nm.Trie<Bool>, Y.Term.mark(B0, V.Marks.of(l)), V.Marks.of(Term.refs(B0, l)), mark_refs(B0, l)) : {Y.Term.mark(A0, _) == V.Marks.of(Term.refs(A0, Term.refs(B0, l))) : Nm.Trie<Bool>}
      mark_refs(A0, Term.refs(B0, l))
    case Bk.Term.Tup{_, +a0, +b0}:
      %Equal.sym(Nm.Trie<Bool>, Y.Term.mark(b0, V.Marks.of(l)), V.Marks.of(Term.refs(b0, l)), mark_refs(b0, l)) : {Y.Term.mark(a0, _) == V.Marks.of(Term.refs(a0, Term.refs(b0, l))) : Nm.Trie<Bool>}
      mark_refs(a0, Term.refs(b0, l))
    case Bk.Term.Prj{+h0}:
      mark_refs(h0, l)
    case Bk.Term.Mat{_, +h0, +m0}:
      %Equal.sym(Nm.Trie<Bool>, Y.Term.mark(m0, V.Marks.of(l)), V.Marks.of(Term.refs(m0, l)), mark_refs(m0, l)) : {Y.Term.mark(h0, _) == V.Marks.of(Term.refs(h0, Term.refs(m0, l))) : Nm.Trie<Bool>}
      mark_refs(h0, Term.refs(m0, l))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      %Equal.sym(Nm.Trie<Bool>, Y.Term.mark(T0, V.Marks.of(l)), V.Marks.of(Term.refs(T0, l)), mark_refs(T0, l)) : {Y.Term.mark(a0, Y.Term.mark(b0, _)) == V.Marks.of(Term.refs(a0, Term.refs(b0, Term.refs(T0, l)))) : Nm.Trie<Bool>}
      %Equal.sym(Nm.Trie<Bool>, Y.Term.mark(b0, V.Marks.of(Term.refs(T0, l))), V.Marks.of(Term.refs(b0, Term.refs(T0, l))), mark_refs(b0, Term.refs(T0, l))) : {Y.Term.mark(a0, _) == V.Marks.of(Term.refs(a0, Term.refs(b0, Term.refs(T0, l)))) : Nm.Trie<Bool>}
      mark_refs(a0, Term.refs(b0, Term.refs(T0, l)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      %Equal.sym(Nm.Trie<Bool>, Y.Term.mark(f0, V.Marks.of(l)), V.Marks.of(Term.refs(f0, l)), mark_refs(f0, l)) : {Y.Term.mark(e0, Y.Term.mark(P0, _)) == V.Marks.of(Term.refs(e0, Term.refs(P0, Term.refs(f0, l)))) : Nm.Trie<Bool>}
      %Equal.sym(Nm.Trie<Bool>, Y.Term.mark(P0, V.Marks.of(Term.refs(f0, l))), V.Marks.of(Term.refs(P0, Term.refs(f0, l))), mark_refs(P0, Term.refs(f0, l))) : {Y.Term.mark(e0, _) == V.Marks.of(Term.refs(e0, Term.refs(P0, Term.refs(f0, l)))) : Nm.Trie<Bool>}
      mark_refs(e0, Term.refs(P0, Term.refs(f0, l)))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

# Lists that hold lists
# ---------------------

def in_trans(a: Names(), +b: Names(), +c: Names(), +h: In(a, b), +g: In(b, c)) -> In(a, c):
  match a:
    case Nil{}:
      {==}
    case Con{+k, +more}:
      K.and.i(Th.Names.has(c, k), Th.Names.within(more, c), O.has_in(b, c, k, g, K.and.l(Th.Names.has(b, k), Th.Names.within(more, b), h)), in_trans(more, b, c, K.and.r(Th.Names.has(b, k), Th.Names.within(more, b), h), g))

# js has the names of l and of the term, so it has all
def refs_in(t: Bk.Term, +l: Names(), +js: Names(), +w: {Sl.Term.within(t, js) == True{} : Bool}, +h: In(l, js)) -> In(Term.refs(t, l), js):
  match t:
    case Bk.Term.Ref{+k}:
      K.and.i(Th.Names.has(js, k), Th.Names.within(l, js), w, h)
    case Bk.Term.Ann{+x0, +T0}:
      refs_in(x0, Term.refs(T0, l), js, K.and.l(Sl.Term.within(x0, js), Sl.Term.within(T0, js), w), refs_in(T0, l, js, K.and.r(Sl.Term.within(x0, js), Sl.Term.within(T0, js), w), h))
    case Bk.Term.Let{_, +x0, +f0}:
      refs_in(x0, Term.refs(f0, l), js, K.and.l(Sl.Term.within(x0, js), Sl.Term.within(f0, js), w), refs_in(f0, l, js, K.and.r(Sl.Term.within(x0, js), Sl.Term.within(f0, js), w), h))
    case Bk.Term.Typ{+q0}:
      refs_in(q0, l, js, w, h)
    case Bk.Term.Min{+a0, +b0}:
      refs_in(a0, Term.refs(b0, l), js, K.and.l(Sl.Term.within(a0, js), Sl.Term.within(b0, js), w), refs_in(b0, l, js, K.and.r(Sl.Term.within(a0, js), Sl.Term.within(b0, js), w), h))
    case Bk.Term.All{_, +A0, +B0}:
      refs_in(A0, Term.refs(B0, l), js, K.and.l(Sl.Term.within(A0, js), Sl.Term.within(B0, js), w), refs_in(B0, l, js, K.and.r(Sl.Term.within(A0, js), Sl.Term.within(B0, js), w), h))
    case Bk.Term.Lam{_, +f0}:
      refs_in(f0, l, js, w, h)
    case Bk.Term.App{_, +f0, +x0}:
      refs_in(f0, Term.refs(x0, l), js, K.and.l(Sl.Term.within(f0, js), Sl.Term.within(x0, js), w), refs_in(x0, l, js, K.and.r(Sl.Term.within(f0, js), Sl.Term.within(x0, js), w), h))
    case Bk.Term.Sig{_, +A0, +B0}:
      refs_in(A0, Term.refs(B0, l), js, K.and.l(Sl.Term.within(A0, js), Sl.Term.within(B0, js), w), refs_in(B0, l, js, K.and.r(Sl.Term.within(A0, js), Sl.Term.within(B0, js), w), h))
    case Bk.Term.Tup{_, +a0, +b0}:
      refs_in(a0, Term.refs(b0, l), js, K.and.l(Sl.Term.within(a0, js), Sl.Term.within(b0, js), w), refs_in(b0, l, js, K.and.r(Sl.Term.within(a0, js), Sl.Term.within(b0, js), w), h))
    case Bk.Term.Prj{+h0}:
      refs_in(h0, l, js, w, h)
    case Bk.Term.Mat{_, +h0, +m0}:
      refs_in(h0, Term.refs(m0, l), js, K.and.l(Sl.Term.within(h0, js), Sl.Term.within(m0, js), w), refs_in(m0, l, js, K.and.r(Sl.Term.within(h0, js), Sl.Term.within(m0, js), w), h))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      refs_in(a0, Term.refs(b0, Term.refs(T0, l)), js, K.and.l(Sl.Term.within(a0, js), Sl.Term.within(b0, js), K.and.l(Bool.and(Sl.Term.within(a0, js), Sl.Term.within(b0, js)), Sl.Term.within(T0, js), w)), refs_in(b0, Term.refs(T0, l), js, K.and.r(Sl.Term.within(a0, js), Sl.Term.within(b0, js), K.and.l(Bool.and(Sl.Term.within(a0, js), Sl.Term.within(b0, js)), Sl.Term.within(T0, js), w)), refs_in(T0, l, js, K.and.r(Bool.and(Sl.Term.within(a0, js), Sl.Term.within(b0, js)), Sl.Term.within(T0, js), w), h)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      refs_in(e0, Term.refs(P0, Term.refs(f0, l)), js, K.and.l(Sl.Term.within(e0, js), Sl.Term.within(P0, js), K.and.l(Bool.and(Sl.Term.within(e0, js), Sl.Term.within(P0, js)), Sl.Term.within(f0, js), w)), refs_in(P0, Term.refs(f0, l), js, K.and.r(Sl.Term.within(e0, js), Sl.Term.within(P0, js), K.and.l(Bool.and(Sl.Term.within(e0, js), Sl.Term.within(P0, js)), Sl.Term.within(f0, js), w)), refs_in(f0, l, js, K.and.r(Bool.and(Sl.Term.within(e0, js), Sl.Term.within(P0, js)), Sl.Term.within(f0, js), w), h)))
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.Lab{_}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Rfl{}:
      h

def refs_tail(t: Bk.Term, +l: Names(), +js: Names(), h: In(Term.refs(t, l), js)) -> In(l, js):
  match t:
    case Bk.Term.Ref{+k}:
      K.and.r(Th.Names.has(js, k), Th.Names.within(l, js), h)
    case Bk.Term.Ann{+x0, +T0}:
      refs_tail(T0, l, js, refs_tail(x0, Term.refs(T0, l), js, h))
    case Bk.Term.Let{_, +x0, +f0}:
      refs_tail(f0, l, js, refs_tail(x0, Term.refs(f0, l), js, h))
    case Bk.Term.Typ{+q0}:
      refs_tail(q0, l, js, h)
    case Bk.Term.Min{+a0, +b0}:
      refs_tail(b0, l, js, refs_tail(a0, Term.refs(b0, l), js, h))
    case Bk.Term.All{_, +A0, +B0}:
      refs_tail(B0, l, js, refs_tail(A0, Term.refs(B0, l), js, h))
    case Bk.Term.Lam{_, +f0}:
      refs_tail(f0, l, js, h)
    case Bk.Term.App{_, +f0, +x0}:
      refs_tail(x0, l, js, refs_tail(f0, Term.refs(x0, l), js, h))
    case Bk.Term.Sig{_, +A0, +B0}:
      refs_tail(B0, l, js, refs_tail(A0, Term.refs(B0, l), js, h))
    case Bk.Term.Tup{_, +a0, +b0}:
      refs_tail(b0, l, js, refs_tail(a0, Term.refs(b0, l), js, h))
    case Bk.Term.Prj{+h0}:
      refs_tail(h0, l, js, h)
    case Bk.Term.Mat{_, +h0, +m0}:
      refs_tail(m0, l, js, refs_tail(h0, Term.refs(m0, l), js, h))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      refs_tail(T0, l, js, refs_tail(b0, Term.refs(T0, l), js, refs_tail(a0, Term.refs(b0, Term.refs(T0, l)), js, h)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      refs_tail(f0, l, js, refs_tail(P0, Term.refs(f0, l), js, refs_tail(e0, Term.refs(P0, Term.refs(f0, l)), js, h)))
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.Lab{_}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Rfl{}:
      h

def refs_within(t: Bk.Term, +l: Names(), +js: Names(), +h: In(Term.refs(t, l), js)) -> {Sl.Term.within(t, js) == True{} : Bool}:
  match t:
    case Bk.Term.Ref{+k}:
      K.and.l(Th.Names.has(js, k), Th.Names.within(l, js), h)
    case Bk.Term.Ann{+x0, +T0}:
      K.and.i(Sl.Term.within(x0, js), Sl.Term.within(T0, js), refs_within(x0, Term.refs(T0, l), js, h), refs_within(T0, l, js, refs_tail(x0, Term.refs(T0, l), js, h)))
    case Bk.Term.Let{_, +x0, +f0}:
      K.and.i(Sl.Term.within(x0, js), Sl.Term.within(f0, js), refs_within(x0, Term.refs(f0, l), js, h), refs_within(f0, l, js, refs_tail(x0, Term.refs(f0, l), js, h)))
    case Bk.Term.Typ{+q0}:
      refs_within(q0, l, js, h)
    case Bk.Term.Min{+a0, +b0}:
      K.and.i(Sl.Term.within(a0, js), Sl.Term.within(b0, js), refs_within(a0, Term.refs(b0, l), js, h), refs_within(b0, l, js, refs_tail(a0, Term.refs(b0, l), js, h)))
    case Bk.Term.All{_, +A0, +B0}:
      K.and.i(Sl.Term.within(A0, js), Sl.Term.within(B0, js), refs_within(A0, Term.refs(B0, l), js, h), refs_within(B0, l, js, refs_tail(A0, Term.refs(B0, l), js, h)))
    case Bk.Term.Lam{_, +f0}:
      refs_within(f0, l, js, h)
    case Bk.Term.App{_, +f0, +x0}:
      K.and.i(Sl.Term.within(f0, js), Sl.Term.within(x0, js), refs_within(f0, Term.refs(x0, l), js, h), refs_within(x0, l, js, refs_tail(f0, Term.refs(x0, l), js, h)))
    case Bk.Term.Sig{_, +A0, +B0}:
      K.and.i(Sl.Term.within(A0, js), Sl.Term.within(B0, js), refs_within(A0, Term.refs(B0, l), js, h), refs_within(B0, l, js, refs_tail(A0, Term.refs(B0, l), js, h)))
    case Bk.Term.Tup{_, +a0, +b0}:
      K.and.i(Sl.Term.within(a0, js), Sl.Term.within(b0, js), refs_within(a0, Term.refs(b0, l), js, h), refs_within(b0, l, js, refs_tail(a0, Term.refs(b0, l), js, h)))
    case Bk.Term.Prj{+h0}:
      refs_within(h0, l, js, h)
    case Bk.Term.Mat{_, +h0, +m0}:
      K.and.i(Sl.Term.within(h0, js), Sl.Term.within(m0, js), refs_within(h0, Term.refs(m0, l), js, h), refs_within(m0, l, js, refs_tail(h0, Term.refs(m0, l), js, h)))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      K.and.i(Bool.and(Sl.Term.within(a0, js), Sl.Term.within(b0, js)), Sl.Term.within(T0, js), K.and.i(Sl.Term.within(a0, js), Sl.Term.within(b0, js), refs_within(a0, Term.refs(b0, Term.refs(T0, l)), js, h), refs_within(b0, Term.refs(T0, l), js, refs_tail(a0, Term.refs(b0, Term.refs(T0, l)), js, h))), refs_within(T0, l, js, refs_tail(b0, Term.refs(T0, l), js, refs_tail(a0, Term.refs(b0, Term.refs(T0, l)), js, h))))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      K.and.i(Bool.and(Sl.Term.within(e0, js), Sl.Term.within(P0, js)), Sl.Term.within(f0, js), K.and.i(Sl.Term.within(e0, js), Sl.Term.within(P0, js), refs_within(e0, Term.refs(P0, Term.refs(f0, l)), js, h), refs_within(P0, Term.refs(f0, l), js, refs_tail(e0, Term.refs(P0, Term.refs(f0, l)), js, h))), refs_within(f0, l, js, refs_tail(P0, Term.refs(f0, l), js, refs_tail(e0, Term.refs(P0, Term.refs(f0, l)), js, h))))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

# One pass
# --------

# the def is in, so its names come to l
def Next(is_in: Bool, T: Bk.Term, v: Bk.Term, l: Names()) -> Names():
  match is_in:
    case True{}:
      Term.refs(T, Term.refs(v, l))
    case False{}:
      l

def Pass(ds: Defs(), +l: Names()) -> Names():
  match ds:
    case Nil{}:
      l
    case Con{Bk.Def{k, T, v, _}, rest}:
      Pass(rest, Next(Th.Names.has(l, k), T, v, l))

def Put(is_in: Bool, k: Name(), ks: Names()) -> Names():
  match is_in:
    case True{}:
      Con{k, ks}
    case False{}:
      ks

# the names of the defs that are in, and then ks
def Kept(ds: Defs(), +l: Names(), ks: Names()) -> Names():
  match ds:
    case Nil{}:
      ks
    case Con{Bk.Def{+k, T, v, _}, rest}:
      +b = Th.Names.has(l, k)
      Kept(rest, Next(b, T, v, l), Put(b, k, ks))

def More(is_in: Bool, n: Nat) -> Nat:
  match is_in:
    case True{}:
      1n+n
    case False{}:
      n

def Count(ds: Defs(), +l: Names()) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{Bk.Def{+k, T, v, _}, rest}:
      +b = Th.Names.has(l, k)
      More(b, Count(rest, Next(b, T, v, l)))

def go_is(ds: Defs(), +l: Names(), +ks: Names()) -> {Y.Rest.go(ds, Y.Rest{ks, V.Marks.of(l)}) == Y.Rest{Kept(ds, l, ks), V.Marks.of(Pass(ds, l))} : Y.Rest}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(l)), Th.Names.has(l, k), Ck.marks(l, k)) : {Y.Rest.go(rest, Y.Rest.if(_, k, T, v, Y.Rest{ks, V.Marks.of(l)})) == Y.Rest{Kept(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks)), V.Marks.of(Pass(rest, Next(Th.Names.has(l, k), T, v, l)))} : Y.Rest}
      %Equal.sym(Y.Rest, Y.Rest.if(Th.Names.has(l, k), k, T, v, Y.Rest{ks, V.Marks.of(l)}), Y.Rest{Put(Th.Names.has(l, k), k, ks), V.Marks.of(Next(Th.Names.has(l, k), T, v, l))}, By.bool(Th.Names.has(l, k), b => {Y.Rest.if(b, k, T, v, Y.Rest{ks, V.Marks.of(l)}) == Y.Rest{Put(b, k, ks), V.Marks.of(Next(b, T, v, l))} : Y.Rest}, (%mark_refs(T, Term.refs(v, l)) : {Y.Rest{Con{k, ks}, Y.Term.mark(T, Y.Term.mark(v, V.Marks.of(l)))} == Y.Rest{Con{k, ks}, _} : Y.Rest}; %mark_refs(v, l) : {Y.Rest{Con{k, ks}, Y.Term.mark(T, Y.Term.mark(v, V.Marks.of(l)))} == Y.Rest{Con{k, ks}, Y.Term.mark(T, _)} : Y.Rest}; {==}), {==})) :
        {Y.Rest.go(rest, _) == Y.Rest{Kept(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks)), V.Marks.of(Pass(rest, Next(Th.Names.has(l, k), T, v, l)))} : Y.Rest}
      go_is(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks))

def kept_len(ds: Defs(), +l: Names(), +ks: Names()) -> {List.length(&2, Name(), Kept(ds, l, ks)) == Nat.add(Count(ds, l), List.length(&2, Name(), ks)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      Equal.trans(Nat, List.length(&2, Name(), Kept(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks))), Nat.add(Count(rest, Next(Th.Names.has(l, k), T, v, l)), List.length(&2, Name(), Put(Th.Names.has(l, k), k, ks))),
        Nat.add(More(Th.Names.has(l, k), Count(rest, Next(Th.Names.has(l, k), T, v, l))), List.length(&2, Name(), ks)),
        kept_len(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks)), By.bool(Th.Names.has(l, k), b => {Nat.add(Count(rest, Next(Th.Names.has(l, k), T, v, l)), List.length(&2, Name(), Put(b, k, ks))) == Nat.add(More(b, Count(rest, Next(Th.Names.has(l, k), T, v, l))), List.length(&2, Name(), ks)) : Nat}, K.add.succ(Count(rest, Next(Th.Names.has(l, k), T, v, l)), List.length(&2, Name(), ks)), {==}))

# A pass from more names finds more
# ---------------------------------

def next_low(b: Bool, +T: Bk.Term, +v: Bk.Term, +l: Names(), +js: Names(), +h: In(Next(b, T, v, l), js)) -> In(l, js):
  match b:
    case True{}:
      refs_tail(v, l, js, refs_tail(T, Term.refs(v, l), js, h))
    case False{}:
      h

def pass_low(ds: Defs(), +l: Names(), +js: Names(), +h: In(Pass(ds, l), js)) -> In(l, js):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      next_low(Th.Names.has(l, k), T, v, l, js, pass_low(rest, Next(Th.Names.has(l, k), T, v, l), js, h))

# the names of the def that is in come from any other list with the def in
def refs_both(+T: Bk.Term, +v: Bk.Term, +a: Names(), +b: Names(), +js: Names(), +ha: In(a, js), +hb: In(Term.refs(T, Term.refs(v, b)), js)) -> In(Term.refs(T, Term.refs(v, a)), js):
  refs_in(T, Term.refs(v, a), js, refs_within(T, Term.refs(v, b), js, hb), refs_in(v, a, js, refs_within(v, b, js, refs_tail(T, Term.refs(v, b), js, hb)), ha))

def next_in(+k: Name(), +T: Bk.Term, +v: Bk.Term, +a: Names(), +b: Names(), +h: In(a, b)) -> In(Next(Th.Names.has(a, k), T, v, a), Next(Th.Names.has(b, k), T, v, b)):
  {\{True: \{True: pq2 => (+js = Term.refs(T, Term.refs(v, b)); refs_both(T, v, a, b, js, in_trans(a, b, js, h, next_low(True{}, T, v, b, js, O.in_self(js))), O.in_self(js))); \{False: pq2 => K.ff(In(Term.refs(T, Term.refs(v, a)), b), pq2({==})); \{}}}; \{False: \{True: pq2 => in_trans(a, b, Term.refs(T, Term.refs(v, b)), h, next_low(True{}, T, v, b, Term.refs(T, Term.refs(v, b)), O.in_self(Term.refs(T, Term.refs(v, b))))); \{False: pq2 => h; \{}}}; \{}}} : @p2: Bool -> @q2: Bool -> @pq2: ({p2 == True{} : Bool} -> {q2 == True{} : Bool}) -> In(Next(p2, T, v, a), Next(q2, T, v, b))}(Th.Names.has(a, k), Th.Names.has(b, k), y => O.has_in(a, b, k, h, y))

def more_le(p: Bool, q: Bool, +a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, pq: {p == True{} : Bool} -> {q == True{} : Bool}) -> {Nat.is_le(More(p, a), More(q, b)) == True{} : Bool}:
  match p q:
    case True{} True{}:
      h
    case True{} False{}:
      K.ff({Nat.is_le(1n+a, b) == p : Bool}, pq({==}))
    case False{} True{}:
      K.le.succ(a, b, h)
    case False{} False{}:
      h

def count_le(ds: Defs(), +a: Names(), +b: Names(), +h: In(a, b)) -> {Nat.is_le(Count(ds, a), Count(ds, b)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      more_le(Th.Names.has(a, k), Th.Names.has(b, k), Count(rest, Next(Th.Names.has(a, k), T, v, a)), Count(rest, Next(Th.Names.has(b, k), T, v, b)),
        count_le(rest, Next(Th.Names.has(a, k), T, v, a), Next(Th.Names.has(b, k), T, v, b), next_in(k, T, v, a, b, h)), y => O.has_in(a, b, k, h, y))

def no_less(a: Nat, h: {Nat.is_le(1n+a, a) == True{} : Bool}, -A: Type) -> A:
  match a:
    case 0n:
      K.ff(A, h)
    case 1n++p:
      no_less(p, h, A)

# more defs are in from b than from a, but not when the counts are the same
def equal_if(p: Bool, q: Bool, +T: Bk.Term, +v: Bk.Term, +a: Names(), +b: Names(), +js: Names(), +ca: Nat, +cb: Nat, pq: {p == True{} : Bool} -> {q == True{} : Bool}, le: {Nat.is_le(ca, cb) == True{} : Bool}, +e: {More(p, ca) == More(q, cb) : Nat},
  +hb: In(b, js), ha: In(Next(p, T, v, a), js)) -> Sp.And<{ca == cb : Nat}, In(Next(q, T, v, b), js)>:
  match p q:
    case True{} True{}:
      Sp.And{Equal.cong(Nat, Nat, n => By.nat(n, n2 => Nat, 0n, p2 => p2), 1n+ca, 1n+cb, e), refs_both(T, v, b, a, js, hb, ha)}
    case True{} False{}:
      K.ff(Sp.And<{ca == cb : Nat}, In(b, js)>, pq({==}))
    case False{} True{}:
      no_less(cb, (%e : {Nat.is_le(_, cb) == q : Bool}; le), Sp.And<{ca == cb : Nat}, In(Term.refs(T, Term.refs(v, b)), js)>)
    case False{} False{}:
      Sp.And{e, hb}

def pass_equal(ds: Defs(), +a: Names(), +b: Names(), +js: Names(), +h: In(a, b), +hb: In(b, js), +ha: In(Pass(ds, a), js), e: {Count(ds, a) == Count(ds, b) : Nat}) -> In(Pass(ds, b), js):
  match ds:
    case Nil{}:
      hb
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      {\{Sp.And: e3 => h3 => pass_equal(rest, Next(Th.Names.has(a, k), T, v, a), Next(Th.Names.has(b, k), T, v, b), js, next_in(k, T, v, a, b, h), h3, ha, e3); \{}} : @x2: Sp.And<{Count(rest, Next(Th.Names.has(a, k), T, v, a)) == Count(rest, Next(Th.Names.has(b, k), T, v, b)) : Nat}, In(Next(Th.Names.has(b, k), T, v, b), js)> -> In(Pass(rest, Next(Th.Names.has(b, k), T, v, b)), js)}(equal_if(Th.Names.has(a, k), Th.Names.has(b, k), T, v, a, b, js, Count(rest, Next(Th.Names.has(a, k), T, v, a)), Count(rest, Next(Th.Names.has(b, k), T, v, b)), y => O.has_in(a, b, k, h, y), count_le(rest, Next(Th.Names.has(a, k), T, v, a), Next(Th.Names.has(b, k), T, v, b), next_in(k, T, v, a, b, h)), e, hb, pass_low(rest, Next(Th.Names.has(a, k), T, v, a), js, ha)))

def none_if(q: Bool, +T: Bk.Term, +v: Bk.Term, +b: Names(), +cb: Nat, e: {More(q, cb) == 0n : Nat}) -> Sp.And<{cb == 0n : Nat}, {Next(q, T, v, b) == b : Names()}>:
  match q:
    case True{}:
      K.ff(Sp.And<{cb == 0n : Nat}, {Term.refs(T, Term.refs(v, b)) == b : Names()}>, Equal.cong(Nat, Bool, n => By.nat(n, n2 => Bool, True{}, _ => False{}), 1n+cb, 0n, e))
    case False{}:
      Sp.And{e, {==}}

# no def is in, so no name comes
def pass_none(ds: Defs(), +b: Names(), e: {Count(ds, b) == 0n : Nat}) -> {Pass(ds, b) == b : Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      {\{Sp.And: e2 => +n => (%Equal.sym(Names(), Next(Th.Names.has(b, k), T, v, b), b, n) : {Pass(rest, _) == b : Names()}; pass_none(rest, b, (%n : {Count(rest, _) == 0n : Nat}; e2))); \{}} : @x2: Sp.And<{Count(rest, Next(Th.Names.has(b, k), T, v, b)) == 0n : Nat}, {Next(Th.Names.has(b, k), T, v, b) == b : Names()}> -> {Pass(rest, Next(Th.Names.has(b, k), T, v, b)) == b : Names()}}(none_if(Th.Names.has(b, k), T, v, b, Count(rest, Next(Th.Names.has(b, k), T, v, b)), e))

def kept_low(ds: Defs(), +l: Names(), +ks: Names(), +n: Name(), +h: Has(ks, n)) -> Has(Kept(ds, l, ks), n):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      kept_low(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks), n, By.bool(Th.Names.has(l, k), b => Has(Put(b, k, ks), n), O.or_right(Sd.Name.is_eq(k, n), Th.Names.has(ks, n), h), h))

def kept_here(b: Bool, +ds: Defs(), +l: Names(), +ks: Names(), +k: Name(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +eb: {Sd.Name.is_eq(k, n) == b : Bool}, e: Has(l, k), hn: {Bool.or(b, Th.Names.has(Sl.Defs.names(ds), n)) == True{} : Bool},
  go: Has(Sl.Defs.names(ds), n) -> Has(Kept(ds, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks)), n)) -> Has(Kept(ds, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks)), n):
  match b:
    case True{}:
      kept_low(ds, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks), n, (%Np.name.eq(k, n, eb) : Has(Put(Th.Names.has(l, k), k, ks), _); By.bool(Th.Names.has(l, k), b2 => @h: {b2 == True{} : Bool} -> Has(Put(b2, k, ks), k), h => N.or.l(Sd.Name.is_eq(k, k), Th.Names.has(ks, k), Np.name.refl(k)), h => K.ff(Has(ks, k), h))(e)))
    case False{}:
      go(hn)

# a def with a name in l is kept
def kept_has(ds: Defs(), +l: Names(), +ks: Names(), +n: Name(), +hl: Has(l, n), hn: Has(Sl.Defs.names(ds), n)) -> Has(Kept(ds, l, ks), n):
  match ds:
    case Nil{}:
      K.ff(Has(ks, n), hn)
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      By.bool.of(Sd.Name.is_eq(k, n), b => @hn2: {Bool.or(b, Th.Names.has(Sl.Defs.names(rest), n)) == True{} : Bool} -> Has(Kept(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks)), n), +eb => hn2 => kept_here(True{}, rest, l, ks, k, n, T, v, eb, (%Equal.sym(Name(), k, n, Np.name.eq(k, n, eb)) : Has(l, _); hl), hn2, y => kept_has(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks), n, O.has_in(l, Next(Th.Names.has(l, k), T, v, l), n, next_low(Th.Names.has(l, k), T, v, l, Next(Th.Names.has(l, k), T, v, l), O.in_self(Next(Th.Names.has(l, k), T, v, l))), hl), y)), +eb => hn2 => kept_has(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks), n, O.has_in(l, Next(Th.Names.has(l, k), T, v, l), n, next_low(Th.Names.has(l, k), T, v, l, Next(Th.Names.has(l, k), T, v, l), O.in_self(Next(Th.Names.has(l, k), T, v, l))), hl), hn2))(hn)

def put_in(b: Bool, +k: Name(), +ks: Names(), +js: Names(), hk: In(ks, js), h: {b == True{} : Bool} -> Has(js, k)) -> In(Put(b, k, ks), js):
  match b:
    case True{}:
      K.and.i(Th.Names.has(js, k), Th.Names.within(ks, js), h({==}), hk)
    case False{}:
      hk

# only names in l come in
def kept_in(ds: Defs(), +l: Names(), +ks: Names(), +js: Names(), +h: In(Pass(ds, l), js), +hk: In(ks, js)) -> In(Kept(ds, l, ks), js):
  match ds:
    case Nil{}:
      hk
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      kept_in(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks), js, h,
        put_in(Th.Names.has(l, k), k, ks, js, hk, y => O.has_in(l, js, k, next_low(Th.Names.has(l, k), T, v, l, js, pass_low(rest, Next(Th.Names.has(l, k), T, v, l), js, h)), y)))

# The names of the defs with a name in b are in js
# ------------------------------------------------

def Closed(ds: Defs(), +b: Names(), +js: Names()) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{k, T, v, _}, rest}:
      Bool.and(Bool.or(Bool.not(Th.Names.has(b, k)), Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js))), Closed(rest, b, js))

def closed_if(p: Bool, q: Bool, +T: Bk.Term, +v: Bk.Term, +l: Names(), +js: Names(), pq: {p == True{} : Bool} -> {q == True{} : Bool}, +h: In(Next(q, T, v, l), js)) -> {Bool.or(Bool.not(p), Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js))) == True{} : Bool}:
  match p q:
    case False{} _:
      {==}
    case True{} False{}:
      K.ff({Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)) == p : Bool}, pq({==}))
    case True{} True{}:
      K.and.i(Sl.Term.within(T, js), Sl.Term.within(v, js), refs_within(T, Term.refs(v, l), js, h), refs_within(v, l, js, refs_tail(T, Term.refs(v, l), js, h)))

def pass_closed(ds: Defs(), +l: Names(), +b: Names(), +js: Names(), +hb: In(b, l), +h: In(Pass(ds, l), js)) -> {Closed(ds, b, js) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      +l2 = Next(Th.Names.has(l, k), T, v, l)
      K.and.i(Bool.or(Bool.not(Th.Names.has(b, k)), Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js))), Closed(rest, b, js),
        closed_if(Th.Names.has(b, k), Th.Names.has(l, k), T, v, l, js, y => O.has_in(b, l, k, hb, y), pass_low(rest, l2, js, h)),
        pass_closed(rest, l2, b, js, in_trans(b, l, l2, hb, next_low(Th.Names.has(l, k), T, v, l, l2, O.in_self(l2))), h))

def count_most(ds: Defs(), +l: Names()) -> {Nat.is_le(Count(ds, l), List.length(&2, Bk.Def, ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      By.bool(Th.Names.has(l, k), b => {Nat.is_le(More(b, Count(rest, Next(Th.Names.has(l, k), T, v, l))), 1n+List.length(&2, Bk.Def, rest)) == True{} : Bool}, count_most(rest, Next(Th.Names.has(l, k), T, v, l)), K.le.succ(Count(rest, Next(Th.Names.has(l, k), T, v, l)), List.length(&2, Bk.Def, rest), count_most(rest, Next(Th.Names.has(l, k), T, v, l))))

def all_if(b: Bool, +c: Nat, +m: Nat, le: {Nat.is_le(c, m) == True{} : Bool}, h: {Nat.is_le(1n+m, More(b, c)) == True{} : Bool}) -> Sp.And<{b == True{} : Bool}, {Nat.is_le(m, c) == True{} : Bool}>:
  match b:
    case True{}:
      Sp.And{{==}, h}
    case False{}:
      no_less(m, K.le.trans(1n+m, c, m, h, le), Sp.And<{b == True{} : Bool}, {Nat.is_le(m, c) == True{} : Bool}>)

def Full(ds: Defs(), +l: Names()) -> Data:
  {Nat.is_le(List.length(&2, Bk.Def, ds), Count(ds, l)) == True{} : Bool}

def full_next(+k: Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +rest: Defs(), +l: Names(), n: Full(Con{Bk.Def{k, T, v, o}, rest}, l)) -> Sp.And<Has(l, k), Full(rest, Next(Th.Names.has(l, k), T, v, l))>:
  all_if(Th.Names.has(l, k), Count(rest, Next(Th.Names.has(l, k), T, v, l)), List.length(&2, Bk.Def, rest), count_most(rest, Next(Th.Names.has(l, k), T, v, l)), n)

# so the names of each def are in the list
def all_closed(ds: Defs(), +l: Names(), +b: Names(), +js: Names(), +h: In(Pass(ds, l), js), +n: Full(ds, l)) -> {Closed(ds, b, js) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +l2 = Next(Th.Names.has(l, k), T, v, l)
      K.and.i(Bool.or(Bool.not(Th.Names.has(b, k)), Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js))), Closed(rest, b, js),
        closed_if(Th.Names.has(b, k), Th.Names.has(l, k), T, v, l, js, y => E.And.l(Has(l, k), Full(rest, l2), full_next(k, T, v, o, rest, l, n)), pass_low(rest, l2, js, h)),
        all_closed(rest, l2, b, js, h, E.And.r(Has(l, k), Full(rest, l2), full_next(k, T, v, o, rest, l, n))))

# and each def is kept
def all_kept(ds: Defs(), +l: Names(), +ks: Names(), +m: Name(), +n: Full(ds, l), hn: Has(Sl.Defs.names(ds), m)) -> Has(Kept(ds, l, ks), m):
  match ds:
    case Nil{}:
      K.ff(Has(ks, m), hn)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +l2 = Next(Th.Names.has(l, k), T, v, l)
      kept_here(Sd.Name.is_eq(k, m), rest, l, ks, k, m, T, v, {==}, E.And.l(Has(l, k), Full(rest, l2), full_next(k, T, v, o, rest, l, n)), hn,
        y => all_kept(rest, l2, Put(Th.Names.has(l, k), k, ks), m, E.And.r(Has(l, k), Full(rest, l2), full_next(k, T, v, o, rest, l, n)), y))

# The names of js that a def has are in r
# --------------------------------------

def Cover.one(+k: Name(), r: Names(), ns: Names()) -> Bool:
  Bool.or(Th.Names.has(r, k), Bool.not(Th.Names.has(ns, k)))

def Cover(js: Names(), +r: Names(), +ns: Names()) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.and(Cover.one(k, r, ns), Cover(rest, r, ns))

def cover_if(b: Bool, +k: Name(), +r: Names(), +ns: Names(), +e: {Th.Names.has(ns, k) == b : Bool}, go: Has(ns, k) -> Has(r, k)) -> {Bool.or(Th.Names.has(r, k), Bool.not(b)) == True{} : Bool}:
  match b:
    case True{}:
      N.or.l(Th.Names.has(r, k), False{}, go(e))
    case False{}:
      O.or_right(Th.Names.has(r, k), True{}, {==})

def cover_has(js: Names(), +ds: Defs(), +l: Names(), +h: In(js, l)) -> {Cover(js, Kept(ds, l, Nil{}), Sl.Defs.names(ds)) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Cover.one(k, Kept(ds, l, Nil{}), Sl.Defs.names(ds)), Cover(rest, Kept(ds, l, Nil{}), Sl.Defs.names(ds)),
        cover_if(Th.Names.has(Sl.Defs.names(ds), k), k, Kept(ds, l, Nil{}), Sl.Defs.names(ds), {==}, y => kept_has(ds, l, Nil{}, k, K.and.l(Th.Names.has(l, k), Th.Names.within(rest, l), h), y)),
        cover_has(rest, ds, l, K.and.r(Th.Names.has(l, k), Th.Names.within(rest, l), h)))

def cover_all(js: Names(), +ds: Defs(), +l: Names(), +n: Full(ds, l)) -> {Cover(js, Kept(ds, l, Nil{}), Sl.Defs.names(ds)) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Cover.one(k, Kept(ds, l, Nil{}), Sl.Defs.names(ds)), Cover(rest, Kept(ds, l, Nil{}), Sl.Defs.names(ds)),
        cover_if(Th.Names.has(Sl.Defs.names(ds), k), k, Kept(ds, l, Nil{}), Sl.Defs.names(ds), {==}, y => all_kept(ds, l, Nil{}, k, n, y)),
        cover_all(rest, ds, l, n))

def cover_at(js: Names(), +r: Names(), +ns: Names(), +k: Name(), +c: {Cover(js, r, ns) == True{} : Bool}, h: Has(js, k)) -> {Cover.one(k, r, ns) == True{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Cover.one(k, r, ns) == True{} : Bool}, h)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @h2: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool} -> {Cover.one(k, r, ns) == True{} : Bool}, +e => h2 => (%Np.name.eq(j, k, e) : {Cover.one(_, r, ns) == True{} : Bool}; K.and.l(Cover.one(j, r, ns), Cover(rest, r, ns), c)), +e => h2 => cover_at(rest, r, ns, k, K.and.r(Cover.one(j, r, ns), Cover(rest, r, ns), c), h2))(h)

def cover_out(a: Bool, b: Bool, c: {Bool.or(a, Bool.not(b)) == True{} : Bool}, h: {b == True{} : Bool}) -> {a == True{} : Bool}:
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      c
    case False{} False{}:
      h

def cover_in(+k: Name(), +r: Names(), +ns: Names(), c: {Cover.one(k, r, ns) == True{} : Bool}, h: Has(ns, k)) -> Has(r, k):
  cover_out(Th.Names.has(r, k), Th.Names.has(ns, k), c, h)

# All passes
# ----------

# js: the names that the defs r and the names ks have
type Shut<-ks: Names(), -ds: Defs(), -r: Names()> is Data:
  Shut{js: Names(), asked: In(ks, js), closed: {Closed(ds, r, js) == True{} : Bool}, cover: {Cover(js, r, Sl.Defs.names(ds)) == True{} : Bool}}

def stop_shut(+ks: Names(), +ds: Defs(), +l: Names(), hk: In(ks, l), +h: In(Pass(ds, l), l)) -> Shut<ks, ds, Kept(ds, l, Nil{})>:
  Shut{l, hk, pass_closed(ds, l, Kept(ds, l, Nil{}), l, kept_in(ds, l, Nil{}, l, h, {==}), h), cover_has(l, ds, l, O.in_self(l))}

def last_shut(+ks: Names(), +ds: Defs(), +l: Names(), hk: In(ks, l), +n: Full(ds, l)) -> Shut<ks, ds, Kept(ds, l, Nil{})>:
  +js = Pass(ds, l)
  Shut{js, in_trans(ks, l, js, hk, pass_low(ds, l, js, O.in_self(js))), all_closed(ds, l, Kept(ds, l, Nil{}), js, O.in_self(js), n), cover_all(js, ds, l, n)}

def len_is(+ds: Defs(), +l: Names()) -> {List.length(&2, Name(), Kept(ds, l, Nil{})) == Count(ds, l) : Nat}:
  Equal.trans(Nat, List.length(&2, Name(), Kept(ds, l, Nil{})), Nat.add(Count(ds, l), 0n), Count(ds, l), kept_len(ds, l, Nil{}), K.add.zero(Count(ds, l)))

def At(+ds: Defs(), +l: Names()) -> Y.Rest:
  Y.Rest{Kept(ds, l, Nil{}), V.Marks.of(Pass(ds, l))}

def less(m: Nat, c: Nat, h: {Nat.is_le(m, c) == True{} : Bool}, e: {Nat.is_eq(c, m) == False{} : Bool}) -> {Nat.is_le(1n+m, c) == True{} : Bool}:
  match m c:
    case 0n 0n:
      K.ft({Nat.is_le(1n, 0n) == True{} : Bool}, e)
    case 0n 1n+q:
      K.le.of_zero(q)
    case 1n+p 0n:
      h
    case 1n+p 1n+q:
      less(p, q, h, e)

def room(+d: Nat, +m: Nat, +p: Nat, +c: Nat, +h: {Nat.is_le(1n+m, c) == True{} : Bool}, +size: {Nat.is_le(d, Nat.add(m, 1n+p)) == True{} : Bool}) -> {Nat.is_le(d, Nat.add(c, p)) == True{} : Bool}:
  K.le.trans(d, Nat.add(m, 1n+p), Nat.add(c, p), size,
    (%Equal.sym(Nat, Nat.add(m, 1n+p), Nat.add(p, 1n+m), Equal.trans(Nat, Nat.add(m, 1n+p), 1n+Nat.add(m, p), Nat.add(p, 1n+m), K.add.succ(m, p), K.add.comm(1n+m, p))) : {Nat.is_le(_, Nat.add(c, p)) == True{} : Bool};
     %K.add.comm(p, c) : {Nat.is_le(Nat.add(p, 1n+m), _) == True{} : Bool};
     K.le.mono(p, 1n+m, c, h)))

def then_if(-A: Names() -> Data, b: Bool, -ks: Names(), +c: Nat, +m: Nat, +e: {Nat.is_eq(c, m) == b : Bool}, -go: Unit -> Names(), done: {c == m : Nat} -> A(ks), more: {Nat.is_eq(c, m) == False{} : Bool} -> A(go(Unit{}))) -> A(Y.Rest.then(b, ks, go)):
  match b:
    case True{}:
      done(K.eq.nat(c, m, e))
    case False{}:
      more(e)

def more_shut(n: Nat, +m: Nat, +ds: Defs(), +ks: Names(), +l: Names(), +hk: In(ks, l), +le: {Nat.is_le(m, Count(ds, l)) == True{} : Bool}, same: {Count(ds, l) == m : Nat} -> In(Pass(ds, l), l), +size: {Nat.is_le(List.length(&2, Bk.Def, ds), Nat.add(m, n)) == True{} : Bool}) ->
  Shut<ks, ds, Y.Rest.more(n, m, ds, At(ds, l))>:
  match n:
    case 0n:
      last_shut(ks, ds, l, hk, K.le.trans(List.length(&2, Bk.Def, ds), m, Count(ds, l), (%K.add.zero(m) : {Nat.is_le(List.length(&2, Bk.Def, ds), _) == True{} : Bool}; size), le))
    case 1n++p:
      +l2 = Pass(ds, l)
      +up = pass_low(ds, l, l2, O.in_self(l2))
      %Equal.sym(Nat, List.length(&2, Name(), Kept(ds, l, Nil{})), Count(ds, l), len_is(ds, l)) : Shut<ks, ds, Y.Rest.then(Nat.is_eq(_, m), Kept(ds, l, Nil{}), u => Y.Rest.more(p, _, ds, Y.Rest.go(ds, Y.Rest{Nil{}, V.Marks.of(l2)})))>
      %Equal.sym(Y.Rest, Y.Rest.go(ds, Y.Rest{Nil{}, V.Marks.of(l2)}), At(ds, l2), go_is(ds, l2, Nil{})) : Shut<ks, ds, Y.Rest.then(Nat.is_eq(Count(ds, l), m), Kept(ds, l, Nil{}), u => Y.Rest.more(p, Count(ds, l), ds, _))>
      then_if(r => Shut<ks, ds, r>, Nat.is_eq(Count(ds, l), m), Kept(ds, l, Nil{}), Count(ds, l), m, {==}, u => Y.Rest.more(p, Count(ds, l), ds, At(ds, l2)),
        e => stop_shut(ks, ds, l, hk, same(e)),
        e => more_shut(p, Count(ds, l), ds, ks, l2, in_trans(ks, l, l2, hk, up), count_le(ds, l, l2, up),
          y => pass_equal(ds, l, l2, l2, up, O.in_self(l2), O.in_self(l2), Equal.sym(Nat, Count(ds, l2), Count(ds, l), y)),
          room(List.length(&2, Bk.Def, ds), m, p, Count(ds, l), less(m, Count(ds, l), le, e), size)))

def rev_shut(+ds: Defs(), +ks: Names()) -> Shut<ks, ds, Y.Rest.rev(ds, V.Marks.of(ks))>:
  %Equal.sym(Y.Rest, Y.Rest.go(ds, Y.Rest{Nil{}, V.Marks.of(ks)}), At(ds, ks), go_is(ds, ks, Nil{})) : Shut<ks, ds, Y.Rest.more(List.length(&2, Bk.Def, ds), 0n, ds, _)>
  more_shut(List.length(&2, Bk.Def, ds), 0n, ds, ks, ks, O.in_self(ks), K.le.of_zero(Count(ds, ks)),
    y => (%Equal.sym(Names(), Pass(ds, ks), ks, pass_none(ds, ks, y)) : In(_, ks); O.in_self(ks)), K.le.refl(List.length(&2, Bk.Def, ds)))

def closed_less(p: Bool, q: Bool, -x: Bool, pq: {p == True{} : Bool} -> {q == True{} : Bool}, h: {Bool.or(Bool.not(q), x) == True{} : Bool}) -> {Bool.or(Bool.not(p), x) == True{} : Bool}:
  match p q:
    case False{} _:
      {==}
    case True{} True{}:
      h
    case True{} False{}:
      K.ff({x == p : Bool}, pq({==}))

def pass_least(ds: Defs(), +l: Names(), +js: Names(), +h: In(l, js), +c: {Closed(ds, js, js) == True{} : Bool}) -> In(Pass(ds, l), js):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      +x = Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js))
      pass_least(rest, Next(Th.Names.has(l, k), T, v, l), js,
        By.bool(Th.Names.has(l, k), b => @+c2: {Bool.or(Bool.not(b), Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js))) == True{} : Bool} -> In(Next(b, T, v, l), js), +c2 => refs_in(T, Term.refs(v, l), js, K.and.l(Sl.Term.within(T, js), Sl.Term.within(v, js), c2), refs_in(v, l, js, K.and.r(Sl.Term.within(T, js), Sl.Term.within(v, js), c2), h)), +c2 => h)(closed_less(Th.Names.has(l, k), Th.Names.has(js, k), x, y => O.has_in(l, js, k, h, y), K.and.l(Bool.or(Bool.not(Th.Names.has(js, k)), x), Closed(rest, js, js), c))),
        K.and.r(Bool.or(Bool.not(Th.Names.has(js, k)), x), Closed(rest, js, js), c))

def more_least(n: Nat, +m: Nat, +ds: Defs(), +l: Names(), +js: Names(), +h: In(l, js), +c: {Closed(ds, js, js) == True{} : Bool}) -> In(Y.Rest.more(n, m, ds, At(ds, l)), js):
  match n:
    case 0n:
      kept_in(ds, l, Nil{}, js, pass_least(ds, l, js, h, c), {==})
    case 1n++p:
      +l2 = Pass(ds, l)
      +g = pass_least(ds, l, js, h, c)
      %Equal.sym(Nat, List.length(&2, Name(), Kept(ds, l, Nil{})), Count(ds, l), len_is(ds, l)) : In(Y.Rest.then(Nat.is_eq(_, m), Kept(ds, l, Nil{}), u => Y.Rest.more(p, _, ds, Y.Rest.go(ds, Y.Rest{Nil{}, V.Marks.of(l2)}))), js)
      %Equal.sym(Y.Rest, Y.Rest.go(ds, Y.Rest{Nil{}, V.Marks.of(l2)}), At(ds, l2), go_is(ds, l2, Nil{})) : In(Y.Rest.then(Nat.is_eq(Count(ds, l), m), Kept(ds, l, Nil{}), u => Y.Rest.more(p, Count(ds, l), ds, _)), js)
      then_if(r => In(r, js), Nat.is_eq(Count(ds, l), m), Kept(ds, l, Nil{}), Count(ds, l), m, {==}, u => Y.Rest.more(p, Count(ds, l), ds, At(ds, l2)),
        e => kept_in(ds, l, Nil{}, js, g, {==}), e => more_least(p, Count(ds, l), ds, l2, js, g, c))

# From the last def first to the order of the book
# ------------------------------------------------

def Turn(xs: Defs(), ys: Defs()) -> Defs():
  List.reverse.go(&2, Bk.Def, xs, ys)

def Rev(ds: Defs()) -> Defs():
  List.reverse(&2, Bk.Def, ds)

def Shuts(d: Bk.Def, +b: Names(), +js: Names()) -> Bool:
  match d:
    case Bk.Def{k, T, v, _}:
      Bool.or(Bool.not(Th.Names.has(b, k)), Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)))

def turn_closed(xs: Defs(), +ys: Defs(), +b: Names(), +js: Names(), +h: {Closed(Turn(xs, ys), b, js) == True{} : Bool}) -> Sp.And<{Closed(xs, b, js) == True{} : Bool}, {Closed(ys, b, js) == True{} : Bool}>:
  match xs:
    case Nil{}:
      Sp.And{{==}, h}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +ih = turn_closed(rest, Con{Bk.Def{k, T, v, o}, ys}, b, js, h)
      +g = E.And.r({Closed(rest, b, js) == True{} : Bool}, {Closed(Con{Bk.Def{k, T, v, o}, ys}, b, js) == True{} : Bool}, ih)
      Sp.And{K.and.i(Shuts(Bk.Def{k, T, v, o}, b, js), Closed(rest, b, js), K.and.l(Shuts(Bk.Def{k, T, v, o}, b, js), Closed(ys, b, js), g), E.And.l({Closed(rest, b, js) == True{} : Bool}, {Closed(Con{Bk.Def{k, T, v, o}, ys}, b, js) == True{} : Bool}, ih)), K.and.r(Shuts(Bk.Def{k, T, v, o}, b, js), Closed(ys, b, js), g)}

def closed_turn(xs: Defs(), +ys: Defs(), +b: Names(), +js: Names(), +h: {Closed(xs, b, js) == True{} : Bool}, +g: {Closed(ys, b, js) == True{} : Bool}) -> {Closed(Turn(xs, ys), b, js) == True{} : Bool}:
  match xs:
    case Nil{}:
      g
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      closed_turn(rest, Con{Bk.Def{k, T, v, o}, ys}, b, js, K.and.r(Shuts(Bk.Def{k, T, v, o}, b, js), Closed(rest, b, js), h), K.and.i(Shuts(Bk.Def{k, T, v, o}, b, js), Closed(ys, b, js), K.and.l(Shuts(Bk.Def{k, T, v, o}, b, js), Closed(rest, b, js), h), g))

def turn_has(xs: Defs(), +ys: Defs(), +n: Name(), h: {Bool.or(Th.Names.has(Sl.Defs.names(xs), n), Th.Names.has(Sl.Defs.names(ys), n)) == True{} : Bool}) -> Has(Sl.Defs.names(Turn(xs, ys)), n):
  match xs:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      turn_has(rest, Con{Bk.Def{k, T, v, o}, ys}, n, {\{True: \{True: h2 => {==}; \{False: h2 => {==}; \{}}}; \{False: \{True: h2 => {==}; \{False: h2 => h2; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @h2: {Bool.or(Bool.or(a2, b2), Th.Names.has(Sl.Defs.names(ys), n)) == True{} : Bool} -> {Bool.or(b2, Bool.or(a2, Th.Names.has(Sl.Defs.names(ys), n))) == True{} : Bool}}(Sd.Name.is_eq(k, n), Th.Names.has(Sl.Defs.names(rest), n), h))

def there(ds: Defs(), +k: Name(), h: {Ck.is_marked(H.Counted(Sl.Defs.count(ds, k))) == True{} : Bool}) -> Has(Sl.Defs.names(ds), k):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+n, T, _, _}, +rest}:
      By.bool(Sd.Name.is_eq(n, k), b => @h2: {Ck.is_marked(H.Counted(Sl.Defs.count.if(b, Sl.Defs.count(rest, k)))) == True{} : Bool} -> {Bool.or(b, Th.Names.has(Sl.Defs.names(rest), k)) == True{} : Bool}, h2 => {==}, h2 => there(rest, k, h2))(h)

def known_in(+ds: Defs(), +k: Name(), h: {Y.Marks.has(k, H.Known(ds)) == True{} : Bool}) -> Has(Sl.Defs.names(ds), k):
  there(ds, k, (%H.counted(ds, k) : {Ck.is_marked(_) == True{} : Bool}; h))

def term_closed(t: Bk.Term, +ds: Defs(), +r: Names(), +js: Names(), +c: {Cover(js, r, Sl.Defs.names(Rev(ds))) == True{} : Bool}, +w: {Sl.Term.within(t, js) == True{} : Bool}) -> {Cl.Term.closed(t, V.Marks.of(r), H.Known(ds)) == True{} : Bool}:
  match t:
    case Bk.Term.Ref{+k}:
      %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(r)), Th.Names.has(r, k), Ck.marks(r, k)) : {Bool.or(_, Bool.not(Y.Marks.has(k, H.Known(ds)))) == True{} : Bool}
      By.bool.of(Y.Marks.has(k, H.Known(ds)), b => {Bool.or(Th.Names.has(r, k), Bool.not(b)) == True{} : Bool}, +e => N.or.l(Th.Names.has(r, k), False{}, cover_in(k, r, Sl.Defs.names(Rev(ds)), cover_at(js, r, Sl.Defs.names(Rev(ds)), k, c, w), turn_has(ds, Nil{}, k, N.or.l(Th.Names.has(Sl.Defs.names(ds), k), False{}, known_in(ds, k, e))))), +e => O.or_right(Th.Names.has(r, k), True{}, {==}))
    case Bk.Term.Ann{+x0, +T0}:
      K.and.i(Cl.Term.closed(x0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(r), H.Known(ds)), term_closed(x0, ds, r, js, c, K.and.l(Sl.Term.within(x0, js), Sl.Term.within(T0, js), w)), term_closed(T0, ds, r, js, c, K.and.r(Sl.Term.within(x0, js), Sl.Term.within(T0, js), w)))
    case Bk.Term.Let{_, +x0, +f0}:
      K.and.i(Cl.Term.closed(x0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds)), term_closed(x0, ds, r, js, c, K.and.l(Sl.Term.within(x0, js), Sl.Term.within(f0, js), w)), term_closed(f0, ds, r, js, c, K.and.r(Sl.Term.within(x0, js), Sl.Term.within(f0, js), w)))
    case Bk.Term.Typ{+q0}:
      term_closed(q0, ds, r, js, c, w)
    case Bk.Term.Min{+a0, +b0}:
      K.and.i(Cl.Term.closed(a0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), term_closed(a0, ds, r, js, c, K.and.l(Sl.Term.within(a0, js), Sl.Term.within(b0, js), w)), term_closed(b0, ds, r, js, c, K.and.r(Sl.Term.within(a0, js), Sl.Term.within(b0, js), w)))
    case Bk.Term.All{_, +A0, +B0}:
      K.and.i(Cl.Term.closed(A0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(B0, V.Marks.of(r), H.Known(ds)), term_closed(A0, ds, r, js, c, K.and.l(Sl.Term.within(A0, js), Sl.Term.within(B0, js), w)), term_closed(B0, ds, r, js, c, K.and.r(Sl.Term.within(A0, js), Sl.Term.within(B0, js), w)))
    case Bk.Term.Lam{_, +f0}:
      term_closed(f0, ds, r, js, c, w)
    case Bk.Term.App{_, +f0, +x0}:
      K.and.i(Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(x0, V.Marks.of(r), H.Known(ds)), term_closed(f0, ds, r, js, c, K.and.l(Sl.Term.within(f0, js), Sl.Term.within(x0, js), w)), term_closed(x0, ds, r, js, c, K.and.r(Sl.Term.within(f0, js), Sl.Term.within(x0, js), w)))
    case Bk.Term.Sig{_, +A0, +B0}:
      K.and.i(Cl.Term.closed(A0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(B0, V.Marks.of(r), H.Known(ds)), term_closed(A0, ds, r, js, c, K.and.l(Sl.Term.within(A0, js), Sl.Term.within(B0, js), w)), term_closed(B0, ds, r, js, c, K.and.r(Sl.Term.within(A0, js), Sl.Term.within(B0, js), w)))
    case Bk.Term.Tup{_, +a0, +b0}:
      K.and.i(Cl.Term.closed(a0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), term_closed(a0, ds, r, js, c, K.and.l(Sl.Term.within(a0, js), Sl.Term.within(b0, js), w)), term_closed(b0, ds, r, js, c, K.and.r(Sl.Term.within(a0, js), Sl.Term.within(b0, js), w)))
    case Bk.Term.Prj{+h0}:
      term_closed(h0, ds, r, js, c, w)
    case Bk.Term.Mat{_, +h0, +m0}:
      K.and.i(Cl.Term.closed(h0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(m0, V.Marks.of(r), H.Known(ds)), term_closed(h0, ds, r, js, c, K.and.l(Sl.Term.within(h0, js), Sl.Term.within(m0, js), w)), term_closed(m0, ds, r, js, c, K.and.r(Sl.Term.within(h0, js), Sl.Term.within(m0, js), w)))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      K.and.i(Cl.Term.closed(a0, V.Marks.of(r), H.Known(ds)), Bool.and(Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(r), H.Known(ds))), term_closed(a0, ds, r, js, c, K.and.l(Sl.Term.within(a0, js), Sl.Term.within(b0, js), K.and.l(Bool.and(Sl.Term.within(a0, js), Sl.Term.within(b0, js)), Sl.Term.within(T0, js), w))), K.and.i(Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(r), H.Known(ds)), term_closed(b0, ds, r, js, c, K.and.r(Sl.Term.within(a0, js), Sl.Term.within(b0, js), K.and.l(Bool.and(Sl.Term.within(a0, js), Sl.Term.within(b0, js)), Sl.Term.within(T0, js), w))), term_closed(T0, ds, r, js, c, K.and.r(Bool.and(Sl.Term.within(a0, js), Sl.Term.within(b0, js)), Sl.Term.within(T0, js), w))))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      K.and.i(Cl.Term.closed(e0, V.Marks.of(r), H.Known(ds)), Bool.and(Cl.Term.closed(P0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds))), term_closed(e0, ds, r, js, c, K.and.l(Sl.Term.within(e0, js), Sl.Term.within(P0, js), K.and.l(Bool.and(Sl.Term.within(e0, js), Sl.Term.within(P0, js)), Sl.Term.within(f0, js), w))), K.and.i(Cl.Term.closed(P0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds)), term_closed(P0, ds, r, js, c, K.and.r(Sl.Term.within(e0, js), Sl.Term.within(P0, js), K.and.l(Bool.and(Sl.Term.within(e0, js), Sl.Term.within(P0, js)), Sl.Term.within(f0, js), w))), term_closed(f0, ds, r, js, c, K.and.r(Bool.and(Sl.Term.within(e0, js), Sl.Term.within(P0, js)), Sl.Term.within(f0, js), w))))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

def keep_closed(xs: Defs(), +ds: Defs(), +r: Names(), +js: Names(), +c: {Cover(js, r, Sl.Defs.names(Rev(ds))) == True{} : Bool}, +w: {Closed(xs, r, js) == True{} : Bool}) -> {Cl.Defs.closed(D.Defs.keep(xs, r), V.Marks.of(r), H.Known(ds)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +x = Bool.or(Bool.not(Th.Names.has(r, k)), Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)))
      By.bool(Th.Names.has(r, k), b => @+w2: {Bool.or(Bool.not(b), Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js))) == True{} : Bool} -> {Cl.Defs.closed(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, D.Defs.keep(rest, r)), V.Marks.of(r), H.Known(ds)) == True{} : Bool}, +w2 => K.and.i(Cl.Term.closed(T, V.Marks.of(r), H.Known(ds)), Bool.and(Cl.Term.closed(v, V.Marks.of(r), H.Known(ds)), Cl.Defs.closed(D.Defs.keep(rest, r), V.Marks.of(r), H.Known(ds))), term_closed(T, ds, r, js, c, K.and.l(Sl.Term.within(T, js), Sl.Term.within(v, js), w2)), K.and.i(Cl.Term.closed(v, V.Marks.of(r), H.Known(ds)), Cl.Defs.closed(D.Defs.keep(rest, r), V.Marks.of(r), H.Known(ds)), term_closed(v, ds, r, js, c, K.and.r(Sl.Term.within(T, js), Sl.Term.within(v, js), w2)), keep_closed(rest, ds, r, js, c, K.and.r(x, Closed(rest, r, js), w)))), +w2 => keep_closed(rest, ds, r, js, c, K.and.r(x, Closed(rest, r, js), w)))(K.and.l(x, Closed(rest, r, js), w))

def Of(ds: Defs(), ks: Names()) -> Names():
  Y.Rest.names(ds, V.Marks.of(ks))

# each name in a def of the part is in the part, or no def has it
def names_closed(+ds: Defs(), +ks: Names()) -> {Cl.Defs.closed(D.Defs.keep(ds, Y.Rest.names(ds, V.Marks.of(ks))), V.Marks.of(Y.Rest.names(ds, V.Marks.of(ks))), V.Names.of(Sl.Defs.names(ds))) == True{} : Bool}:
  {\{Shut: +js => a => +c => +cv => keep_closed(ds, ds, Of(ds, ks), js, cv, E.And.l({Closed(ds, Of(ds, ks), js) == True{} : Bool}, {Closed(Nil{}, Of(ds, ks), js) == True{} : Bool}, turn_closed(ds, Nil{}, Of(ds, ks), js, c))); \{}} : @x2: Shut<ks, Rev(ds), Of(ds, ks)> -> {Cl.Defs.closed(D.Defs.keep(ds, Of(ds, ks)), V.Marks.of(Of(ds, ks)), H.Known(ds)) == True{} : Bool}}(rev_shut(Rev(ds), ks))

# each asked name that a def has is in the part
def names_asked(+ds: Defs(), +ks: Names(), +k: Name(), h: Has(ks, k), hd: Has(Sl.Defs.names(ds), k)) -> Has(Y.Rest.names(ds, V.Marks.of(ks)), k):
  {\{Shut: +js => +a => _ => +cv => cover_in(k, Of(ds, ks), Sl.Defs.names(Rev(ds)), cover_at(js, Of(ds, ks), Sl.Defs.names(Rev(ds)), k, cv, O.has_in(ks, js, k, a, h)), turn_has(ds, Nil{}, k, N.or.l(Th.Names.has(Sl.Defs.names(ds), k), False{}, hd))); \{}} : @x2: Shut<ks, Rev(ds), Of(ds, ks)> -> Has(Of(ds, ks), k)}(rev_shut(Rev(ds), ks))

# the part is in each closed list that has the asked names
def names_least(+ds: Defs(), +ks: Names(), +js: Names(), +h: In(ks, js), +c: {Closed(ds, js, js) == True{} : Bool}) -> In(Y.Rest.names(ds, V.Marks.of(ks)), js):
  %Equal.sym(Y.Rest, Y.Rest.go(Rev(ds), Y.Rest{Nil{}, V.Marks.of(ks)}), At(Rev(ds), ks), go_is(Rev(ds), ks, Nil{})) : In(Y.Rest.more(List.length(&2, Bk.Def, Rev(ds)), 0n, Rev(ds), _), js)
  more_least(List.length(&2, Bk.Def, Rev(ds)), 0n, Rev(ds), ks, js, h, closed_turn(ds, Nil{}, js, js, c, {==}))

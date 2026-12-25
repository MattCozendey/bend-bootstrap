import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../rest.bend as Y
import ./solver_check.bend as Ck
import ./solver_every.bend as E
import ./solver_names.bend as N
import ./solver_out.bend as O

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
    case Bk.Term.Ref{+k}:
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

def step_is(b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +ks: Names(), +l: Names()) -> {Y.Rest.if(b, k, T, v, Y.Rest{ks, V.Marks.of(l)}) == Y.Rest{Put(b, k, ks), V.Marks.of(Next(b, T, v, l))} : Y.Rest}:
  match b:
    case True{}:
      %mark_refs(T, Term.refs(v, l)) : {Y.Rest{Con{k, ks}, Y.Term.mark(T, Y.Term.mark(v, V.Marks.of(l)))} == Y.Rest{Con{k, ks}, _} : Y.Rest}
      %mark_refs(v, l) : {Y.Rest{Con{k, ks}, Y.Term.mark(T, Y.Term.mark(v, V.Marks.of(l)))} == Y.Rest{Con{k, ks}, Y.Term.mark(T, _)} : Y.Rest}
      {==}
    case False{}:
      {==}

def go_is(ds: Defs(), +l: Names(), +ks: Names()) -> {Y.Rest.go(ds, Y.Rest{ks, V.Marks.of(l)}) == Y.Rest{Kept(ds, l, ks), V.Marks.of(Pass(ds, l))} : Y.Rest}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(l)), Th.Names.has(l, k), Ck.marks(l, k)) : {Y.Rest.go(rest, Y.Rest.if(_, k, T, v, Y.Rest{ks, V.Marks.of(l)})) == Y.Rest{Kept(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks)), V.Marks.of(Pass(rest, Next(Th.Names.has(l, k), T, v, l)))} : Y.Rest}
      %Equal.sym(Y.Rest, Y.Rest.if(Th.Names.has(l, k), k, T, v, Y.Rest{ks, V.Marks.of(l)}), Y.Rest{Put(Th.Names.has(l, k), k, ks), V.Marks.of(Next(Th.Names.has(l, k), T, v, l))}, step_is(Th.Names.has(l, k), k, T, v, ks, l)) :
        {Y.Rest.go(rest, _) == Y.Rest{Kept(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks)), V.Marks.of(Pass(rest, Next(Th.Names.has(l, k), T, v, l)))} : Y.Rest}
      go_is(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks))

def put_len(b: Bool, -k: Name(), +ks: Names(), +c: Nat) -> {Nat.add(c, List.length(&2, Name(), Put(b, k, ks))) == Nat.add(More(b, c), List.length(&2, Name(), ks)) : Nat}:
  match b:
    case True{}:
      K.add.succ(c, List.length(&2, Name(), ks))
    case False{}:
      {==}

def kept_len(ds: Defs(), +l: Names(), +ks: Names()) -> {List.length(&2, Name(), Kept(ds, l, ks)) == Nat.add(Count(ds, l), List.length(&2, Name(), ks)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      Equal.trans(Nat, List.length(&2, Name(), Kept(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks))), Nat.add(Count(rest, Next(Th.Names.has(l, k), T, v, l)), List.length(&2, Name(), Put(Th.Names.has(l, k), k, ks))),
        Nat.add(More(Th.Names.has(l, k), Count(rest, Next(Th.Names.has(l, k), T, v, l))), List.length(&2, Name(), ks)),
        kept_len(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks)), put_len(Th.Names.has(l, k), k, ks, Count(rest, Next(Th.Names.has(l, k), T, v, l))))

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

def next_more(p: Bool, q: Bool, +T: Bk.Term, +v: Bk.Term, +a: Names(), +b: Names(), +h: In(a, b), pq: {p == True{} : Bool} -> {q == True{} : Bool}) -> In(Next(p, T, v, a), Next(q, T, v, b)):
  match p q:
    case True{} True{}:
      +js = Term.refs(T, Term.refs(v, b))
      refs_both(T, v, a, b, js, in_trans(a, b, js, h, next_low(True{}, T, v, b, js, O.in_self(js))), O.in_self(js))
    case True{} False{}:
      K.ff(In(Term.refs(T, Term.refs(v, a)), b), pq({==}))
    case False{} True{}:
      in_trans(a, b, Term.refs(T, Term.refs(v, b)), h, next_low(True{}, T, v, b, Term.refs(T, Term.refs(v, b)), O.in_self(Term.refs(T, Term.refs(v, b)))))
    case False{} False{}:
      h

def next_in(+k: Name(), +T: Bk.Term, +v: Bk.Term, +a: Names(), +b: Names(), +h: In(a, b)) -> In(Next(Th.Names.has(a, k), T, v, a), Next(Th.Names.has(b, k), T, v, b)):
  next_more(Th.Names.has(a, k), Th.Names.has(b, k), T, v, a, b, h, y => O.has_in(a, b, k, h, y))

def le_succ(a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  K.le.succ(a, b, h)

def more_le(p: Bool, q: Bool, +a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, pq: {p == True{} : Bool} -> {q == True{} : Bool}) -> {Nat.is_le(More(p, a), More(q, b)) == True{} : Bool}:
  match p q:
    case True{} True{}:
      h
    case True{} False{}:
      K.ff({Nat.is_le(1n+a, b) == True{} : Bool}, pq({==}))
    case False{} True{}:
      le_succ(a, b, h)
    case False{} False{}:
      h

def count_le(ds: Defs(), +a: Names(), +b: Names(), +h: In(a, b)) -> {Nat.is_le(Count(ds, a), Count(ds, b)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      more_le(Th.Names.has(a, k), Th.Names.has(b, k), Count(rest, Next(Th.Names.has(a, k), T, v, a)), Count(rest, Next(Th.Names.has(b, k), T, v, b)),
        count_le(rest, Next(Th.Names.has(a, k), T, v, a), Next(Th.Names.has(b, k), T, v, b), next_in(k, T, v, a, b, h)), y => O.has_in(a, b, k, h, y))

# When a pass finds as many defs as the one before
# ------------------------------------------------

def one_less(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def is_none(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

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
      Sp.And{Equal.cong(Nat, Nat, n => one_less(n), 1n+ca, 1n+cb, e), refs_both(T, v, b, a, js, hb, ha)}
    case True{} False{}:
      K.ff(Sp.And<{ca == cb : Nat}, In(b, js)>, pq({==}))
    case False{} True{}:
      no_less(cb, (%e : {Nat.is_le(_, cb) == True{} : Bool}; le), Sp.And<{ca == cb : Nat}, In(Term.refs(T, Term.refs(v, b)), js)>)
    case False{} False{}:
      Sp.And{e, hb}

def equal_next(+rest: Defs(), +a2: Names(), +b2: Names(), +js: Names(), x: Sp.And<{Count(rest, a2) == Count(rest, b2) : Nat}, In(b2, js)>, go: {Count(rest, a2) == Count(rest, b2) : Nat} -> In(b2, js) -> In(Pass(rest, b2), js)) -> In(Pass(rest, b2), js):
  match x:
    case Sp.And{e, h}:
      go(e, h)

def pass_equal(ds: Defs(), +a: Names(), +b: Names(), +js: Names(), +h: In(a, b), +hb: In(b, js), +ha: In(Pass(ds, a), js), e: {Count(ds, a) == Count(ds, b) : Nat}) -> In(Pass(ds, b), js):
  match ds:
    case Nil{}:
      hb
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      equal_next(rest, Next(Th.Names.has(a, k), T, v, a), Next(Th.Names.has(b, k), T, v, b), js,
        equal_if(Th.Names.has(a, k), Th.Names.has(b, k), T, v, a, b, js, Count(rest, Next(Th.Names.has(a, k), T, v, a)), Count(rest, Next(Th.Names.has(b, k), T, v, b)), y => O.has_in(a, b, k, h, y),
          count_le(rest, Next(Th.Names.has(a, k), T, v, a), Next(Th.Names.has(b, k), T, v, b), next_in(k, T, v, a, b, h)), e, hb, pass_low(rest, Next(Th.Names.has(a, k), T, v, a), js, ha)),
        e2 => h2 => pass_equal(rest, Next(Th.Names.has(a, k), T, v, a), Next(Th.Names.has(b, k), T, v, b), js, next_in(k, T, v, a, b, h), h2, ha, e2))

def none_if(q: Bool, +T: Bk.Term, +v: Bk.Term, +b: Names(), +cb: Nat, e: {More(q, cb) == 0n : Nat}) -> Sp.And<{cb == 0n : Nat}, {Next(q, T, v, b) == b : Names()}>:
  match q:
    case True{}:
      K.ff(Sp.And<{cb == 0n : Nat}, {Term.refs(T, Term.refs(v, b)) == b : Names()}>, Equal.cong(Nat, Bool, n => is_none(n), 1n+cb, 0n, e))
    case False{}:
      Sp.And{e, {==}}

def none_next(+rest: Defs(), -l: Names(), +b: Names(), x: Sp.And<{Count(rest, l) == 0n : Nat}, {l == b : Names()}>, go: {Count(rest, b) == 0n : Nat} -> {Pass(rest, b) == b : Names()}) -> {Pass(rest, l) == b : Names()}:
  match x:
    case Sp.And{e, +n}:
      %Equal.sym(Names(), l, b, n) : {Pass(rest, _) == b : Names()}
      go((%n : {Count(rest, _) == 0n : Nat}; e))

# no def is in, so no name comes
def pass_none(ds: Defs(), +b: Names(), e: {Count(ds, b) == 0n : Nat}) -> {Pass(ds, b) == b : Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      none_next(rest, Next(Th.Names.has(b, k), T, v, b), b, none_if(Th.Names.has(b, k), T, v, b, Count(rest, Next(Th.Names.has(b, k), T, v, b)), e), y => pass_none(rest, b, y))

# What is kept
# ------------

def put_low(b: Bool, +k: Name(), +ks: Names(), +n: Name(), h: Has(ks, n)) -> Has(Put(b, k, ks), n):
  match b:
    case True{}:
      O.or_right(Sd.Name.is_eq(k, n), Th.Names.has(ks, n), h)
    case False{}:
      h

def kept_low(ds: Defs(), +l: Names(), +ks: Names(), +n: Name(), h: Has(ks, n)) -> Has(Kept(ds, l, ks), n):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      kept_low(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks), n, put_low(Th.Names.has(l, k), k, ks, n, h))

def put_self(b: Bool, +k: Name(), +ks: Names(), h: {b == True{} : Bool}) -> Has(Put(b, k, ks), k):
  match b:
    case True{}:
      N.or.l(Sd.Name.is_eq(k, k), Th.Names.has(ks, k), Np.name.refl(k))
    case False{}:
      K.ff(Has(ks, k), h)

def kept_here(b: Bool, +ds: Defs(), +l: Names(), +ks: Names(), +k: Name(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +eb: {Sd.Name.is_eq(k, n) == b : Bool}, e: Has(l, k), hn: {Bool.or(b, Th.Names.has(Sl.Defs.names(ds), n)) == True{} : Bool},
  go: Has(Sl.Defs.names(ds), n) -> Has(Kept(ds, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks)), n)) -> Has(Kept(ds, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks)), n):
  match b:
    case True{}:
      kept_low(ds, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks), n, (%Np.name.eq(k, n, eb) : Has(Put(Th.Names.has(l, k), k, ks), _); put_self(Th.Names.has(l, k), k, ks, e)))
    case False{}:
      go(hn)

def kept_if(b: Bool, +ds: Defs(), +l: Names(), +ks: Names(), +k: Name(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +eb: {Sd.Name.is_eq(k, n) == b : Bool}, +hl: Has(l, n), hn: {Bool.or(b, Th.Names.has(Sl.Defs.names(ds), n)) == True{} : Bool},
  go: Has(Sl.Defs.names(ds), n) -> Has(Kept(ds, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks)), n)) -> Has(Kept(ds, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks)), n):
  match b:
    case True{}:
      kept_here(True{}, ds, l, ks, k, n, T, v, eb, (%Equal.sym(Name(), k, n, Np.name.eq(k, n, eb)) : Has(l, _); hl), hn, go)
    case False{}:
      go(hn)

# a def with a name in l is kept
def kept_has(ds: Defs(), +l: Names(), +ks: Names(), +n: Name(), +hl: Has(l, n), hn: Has(Sl.Defs.names(ds), n)) -> Has(Kept(ds, l, ks), n):
  match ds:
    case Nil{}:
      K.ff(Has(ks, n), hn)
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      kept_if(Sd.Name.is_eq(k, n), rest, l, ks, k, n, T, v, {==}, hl, hn,
        y => kept_has(rest, Next(Th.Names.has(l, k), T, v, l), Put(Th.Names.has(l, k), k, ks), n,
          O.has_in(l, Next(Th.Names.has(l, k), T, v, l), n, next_low(Th.Names.has(l, k), T, v, l, Next(Th.Names.has(l, k), T, v, l), O.in_self(Next(Th.Names.has(l, k), T, v, l))), hl), y))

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
      K.ff({Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)) == True{} : Bool}, pq({==}))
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

# When each def is in
# -------------------

def more_most(b: Bool, +c: Nat, +m: Nat, h: {Nat.is_le(c, m) == True{} : Bool}) -> {Nat.is_le(More(b, c), 1n+m) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      K.le.succ(c, m, h)

def count_most(ds: Defs(), +l: Names()) -> {Nat.is_le(Count(ds, l), List.length(&2, Bk.Def, ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      more_most(Th.Names.has(l, k), Count(rest, Next(Th.Names.has(l, k), T, v, l)), List.length(&2, Bk.Def, rest), count_most(rest, Next(Th.Names.has(l, k), T, v, l)))

def all_if(b: Bool, +c: Nat, +m: Nat, le: {Nat.is_le(c, m) == True{} : Bool}, h: {Nat.is_le(1n+m, More(b, c)) == True{} : Bool}) -> Sp.And<{b == True{} : Bool}, {Nat.is_le(m, c) == True{} : Bool}>:
  match b:
    case True{}:
      Sp.And{{==}, h}
    case False{}:
      no_less(m, K.le.trans(1n+m, c, m, h, le), Sp.And<{False{} == True{} : Bool}, {Nat.is_le(m, c) == True{} : Bool}>)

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

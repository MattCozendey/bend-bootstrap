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
import ../rest.bend as Y
import ./solver_closed.bend as Cl
import ./solver_check.bend as Ck
import ./solver_hints.bend as H
import ./solver_names.bend as N
import ./solver_out.bend as O
import ./solver_parts.bend as Pa
import ./solver_rest.bend as R

# Two ways to the part of some names
# ==================================
#
# Index.reach finds what names rest on with one look at each reference. Rest.names finds it with passes over all defs,
# and its facts are proven. Both give the same names.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Has(a: Names(), k: Name()) -> Data:
  {Th.Names.has(a, k) == True{} : Bool}

def Len(a: Names()) -> Nat:
  List.length(&2, Name(), a)

def Join(a: Names(), b: Names()) -> Names():
  List.append(&2, Name(), a, b)

# The names that a term names, each one time
# ------------------------------------------

def Add(is_in: Bool, k: Name(), l: Names()) -> Names():
  match is_in:
    case True{}:
      l
    case False{}:
      Con{k, l}

def Sn(t: Bk.Term, +l: Names()) -> Names():
  match t:
    case Bk.Term.Ref{+k}:
      Add(Th.Names.has(l, k), k, l)
    case Bk.Term.Ann{+x0, +T0}:
      Sn(x0, Sn(T0, l))
    case Bk.Term.Let{_, +x0, +f0}:
      Sn(x0, Sn(f0, l))
    case Bk.Term.Typ{+q0}:
      Sn(q0, l)
    case Bk.Term.Min{+a0, +b0}:
      Sn(a0, Sn(b0, l))
    case Bk.Term.All{_, +A0, +B0}:
      Sn(A0, Sn(B0, l))
    case Bk.Term.Lam{_, +f0}:
      Sn(f0, l)
    case Bk.Term.App{_, +f0, +x0}:
      Sn(f0, Sn(x0, l))
    case Bk.Term.Sig{_, +A0, +B0}:
      Sn(A0, Sn(B0, l))
    case Bk.Term.Tup{_, +a0, +b0}:
      Sn(a0, Sn(b0, l))
    case Bk.Term.Prj{+h0}:
      Sn(h0, l)
    case Bk.Term.Mat{_, +h0, +m0}:
      Sn(h0, Sn(m0, l))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      Sn(a0, Sn(b0, Sn(T0, l)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      Sn(e0, Sn(P0, Sn(f0, l)))
    case _:
      l

def add_is(b: Bool, +k: Name(), +l: Names()) -> {Y.Seen.if(b, k, Y.Seen{l, V.Marks.of(l)}) == Y.Seen{Add(b, k, l), V.Marks.of(Add(b, k, l))} : Y.Seen}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def seen_is(t: Bk.Term, +l: Names()) -> {Y.Term.seen(t, Y.Seen{l, V.Marks.of(l)}) == Y.Seen{Sn(t, l), V.Marks.of(Sn(t, l))} : Y.Seen}:
  match t:
    case Bk.Term.Ref{+k}:
      %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(l)), Th.Names.has(l, k), Ck.marks(l, k)) : {Y.Seen.if(_, k, Y.Seen{l, V.Marks.of(l)}) == Y.Seen{Add(Th.Names.has(l, k), k, l), V.Marks.of(Add(Th.Names.has(l, k), k, l))} : Y.Seen}
      add_is(Th.Names.has(l, k), k, l)
    case Bk.Term.Ann{+x0, +T0}:
      %Equal.sym(Y.Seen, Y.Term.seen(T0, Y.Seen{l, V.Marks.of(l)}), Y.Seen{Sn(T0, l), V.Marks.of(Sn(T0, l))}, seen_is(T0, l)) : {Y.Term.seen(x0, _) == Y.Seen{Sn(x0, Sn(T0, l)), V.Marks.of(Sn(x0, Sn(T0, l)))} : Y.Seen}
      seen_is(x0, Sn(T0, l))
    case Bk.Term.Let{_, +x0, +f0}:
      %Equal.sym(Y.Seen, Y.Term.seen(f0, Y.Seen{l, V.Marks.of(l)}), Y.Seen{Sn(f0, l), V.Marks.of(Sn(f0, l))}, seen_is(f0, l)) : {Y.Term.seen(x0, _) == Y.Seen{Sn(x0, Sn(f0, l)), V.Marks.of(Sn(x0, Sn(f0, l)))} : Y.Seen}
      seen_is(x0, Sn(f0, l))
    case Bk.Term.Typ{+q0}:
      seen_is(q0, l)
    case Bk.Term.Min{+a0, +b0}:
      %Equal.sym(Y.Seen, Y.Term.seen(b0, Y.Seen{l, V.Marks.of(l)}), Y.Seen{Sn(b0, l), V.Marks.of(Sn(b0, l))}, seen_is(b0, l)) : {Y.Term.seen(a0, _) == Y.Seen{Sn(a0, Sn(b0, l)), V.Marks.of(Sn(a0, Sn(b0, l)))} : Y.Seen}
      seen_is(a0, Sn(b0, l))
    case Bk.Term.All{_, +A0, +B0}:
      %Equal.sym(Y.Seen, Y.Term.seen(B0, Y.Seen{l, V.Marks.of(l)}), Y.Seen{Sn(B0, l), V.Marks.of(Sn(B0, l))}, seen_is(B0, l)) : {Y.Term.seen(A0, _) == Y.Seen{Sn(A0, Sn(B0, l)), V.Marks.of(Sn(A0, Sn(B0, l)))} : Y.Seen}
      seen_is(A0, Sn(B0, l))
    case Bk.Term.Lam{_, +f0}:
      seen_is(f0, l)
    case Bk.Term.App{_, +f0, +x0}:
      %Equal.sym(Y.Seen, Y.Term.seen(x0, Y.Seen{l, V.Marks.of(l)}), Y.Seen{Sn(x0, l), V.Marks.of(Sn(x0, l))}, seen_is(x0, l)) : {Y.Term.seen(f0, _) == Y.Seen{Sn(f0, Sn(x0, l)), V.Marks.of(Sn(f0, Sn(x0, l)))} : Y.Seen}
      seen_is(f0, Sn(x0, l))
    case Bk.Term.Sig{_, +A0, +B0}:
      %Equal.sym(Y.Seen, Y.Term.seen(B0, Y.Seen{l, V.Marks.of(l)}), Y.Seen{Sn(B0, l), V.Marks.of(Sn(B0, l))}, seen_is(B0, l)) : {Y.Term.seen(A0, _) == Y.Seen{Sn(A0, Sn(B0, l)), V.Marks.of(Sn(A0, Sn(B0, l)))} : Y.Seen}
      seen_is(A0, Sn(B0, l))
    case Bk.Term.Tup{_, +a0, +b0}:
      %Equal.sym(Y.Seen, Y.Term.seen(b0, Y.Seen{l, V.Marks.of(l)}), Y.Seen{Sn(b0, l), V.Marks.of(Sn(b0, l))}, seen_is(b0, l)) : {Y.Term.seen(a0, _) == Y.Seen{Sn(a0, Sn(b0, l)), V.Marks.of(Sn(a0, Sn(b0, l)))} : Y.Seen}
      seen_is(a0, Sn(b0, l))
    case Bk.Term.Prj{+h0}:
      seen_is(h0, l)
    case Bk.Term.Mat{_, +h0, +m0}:
      %Equal.sym(Y.Seen, Y.Term.seen(m0, Y.Seen{l, V.Marks.of(l)}), Y.Seen{Sn(m0, l), V.Marks.of(Sn(m0, l))}, seen_is(m0, l)) : {Y.Term.seen(h0, _) == Y.Seen{Sn(h0, Sn(m0, l)), V.Marks.of(Sn(h0, Sn(m0, l)))} : Y.Seen}
      seen_is(h0, Sn(m0, l))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      %Equal.sym(Y.Seen, Y.Term.seen(T0, Y.Seen{l, V.Marks.of(l)}), Y.Seen{Sn(T0, l), V.Marks.of(Sn(T0, l))}, seen_is(T0, l)) : {Y.Term.seen(a0, Y.Term.seen(b0, _)) == Y.Seen{Sn(a0, Sn(b0, Sn(T0, l))), V.Marks.of(Sn(a0, Sn(b0, Sn(T0, l))))} : Y.Seen}
      %Equal.sym(Y.Seen, Y.Term.seen(b0, Y.Seen{Sn(T0, l), V.Marks.of(Sn(T0, l))}), Y.Seen{Sn(b0, Sn(T0, l)), V.Marks.of(Sn(b0, Sn(T0, l)))}, seen_is(b0, Sn(T0, l))) : {Y.Term.seen(a0, _) == Y.Seen{Sn(a0, Sn(b0, Sn(T0, l))), V.Marks.of(Sn(a0, Sn(b0, Sn(T0, l))))} : Y.Seen}
      seen_is(a0, Sn(b0, Sn(T0, l)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      %Equal.sym(Y.Seen, Y.Term.seen(f0, Y.Seen{l, V.Marks.of(l)}), Y.Seen{Sn(f0, l), V.Marks.of(Sn(f0, l))}, seen_is(f0, l)) : {Y.Term.seen(e0, Y.Term.seen(P0, _)) == Y.Seen{Sn(e0, Sn(P0, Sn(f0, l))), V.Marks.of(Sn(e0, Sn(P0, Sn(f0, l))))} : Y.Seen}
      %Equal.sym(Y.Seen, Y.Term.seen(P0, Y.Seen{Sn(f0, l), V.Marks.of(Sn(f0, l))}), Y.Seen{Sn(P0, Sn(f0, l)), V.Marks.of(Sn(P0, Sn(f0, l)))}, seen_is(P0, Sn(f0, l))) : {Y.Term.seen(e0, _) == Y.Seen{Sn(e0, Sn(P0, Sn(f0, l))), V.Marks.of(Sn(e0, Sn(P0, Sn(f0, l))))} : Y.Seen}
      seen_is(e0, Sn(P0, Sn(f0, l)))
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

def add_tail(b: Bool, +k: Name(), +l: Names(), +js: Names(), h: O.In(Add(b, k, l), js)) -> O.In(l, js):
  match b:
    case True{}:
      h
    case False{}:
      K.and.r(Th.Names.has(js, k), Th.Names.within(l, js), h)

def add_has(b: Bool, +k: Name(), +l: Names(), +js: Names(), +e: {Th.Names.has(l, k) == b : Bool}, +h: O.In(Add(b, k, l), js)) -> Has(js, k):
  match b:
    case True{}:
      O.has_in(l, js, k, h, e)
    case False{}:
      K.and.l(Th.Names.has(js, k), Th.Names.within(l, js), h)

def sn_tail(t: Bk.Term, +l: Names(), +js: Names(), h: O.In(Sn(t, l), js)) -> O.In(l, js):
  match t:
    case Bk.Term.Ref{+k}:
      add_tail(Th.Names.has(l, k), k, l, js, h)
    case Bk.Term.Ann{+x0, +T0}:
      sn_tail(T0, l, js, sn_tail(x0, Sn(T0, l), js, h))
    case Bk.Term.Let{_, +x0, +f0}:
      sn_tail(f0, l, js, sn_tail(x0, Sn(f0, l), js, h))
    case Bk.Term.Typ{+q0}:
      sn_tail(q0, l, js, h)
    case Bk.Term.Min{+a0, +b0}:
      sn_tail(b0, l, js, sn_tail(a0, Sn(b0, l), js, h))
    case Bk.Term.All{_, +A0, +B0}:
      sn_tail(B0, l, js, sn_tail(A0, Sn(B0, l), js, h))
    case Bk.Term.Lam{_, +f0}:
      sn_tail(f0, l, js, h)
    case Bk.Term.App{_, +f0, +x0}:
      sn_tail(x0, l, js, sn_tail(f0, Sn(x0, l), js, h))
    case Bk.Term.Sig{_, +A0, +B0}:
      sn_tail(B0, l, js, sn_tail(A0, Sn(B0, l), js, h))
    case Bk.Term.Tup{_, +a0, +b0}:
      sn_tail(b0, l, js, sn_tail(a0, Sn(b0, l), js, h))
    case Bk.Term.Prj{+h0}:
      sn_tail(h0, l, js, h)
    case Bk.Term.Mat{_, +h0, +m0}:
      sn_tail(m0, l, js, sn_tail(h0, Sn(m0, l), js, h))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      sn_tail(T0, l, js, sn_tail(b0, Sn(T0, l), js, sn_tail(a0, Sn(b0, Sn(T0, l)), js, h)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      sn_tail(f0, l, js, sn_tail(P0, Sn(f0, l), js, sn_tail(e0, Sn(P0, Sn(f0, l)), js, h)))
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

def sn_within(t: Bk.Term, +l: Names(), +js: Names(), +h: O.In(Sn(t, l), js)) -> {Sl.Term.within(t, js) == True{} : Bool}:
  match t:
    case Bk.Term.Ref{+k}:
      add_has(Th.Names.has(l, k), k, l, js, {==}, h)
    case Bk.Term.Ann{+x0, +T0}:
      K.and.i(Sl.Term.within(x0, js), Sl.Term.within(T0, js), sn_within(x0, Sn(T0, l), js, h), sn_within(T0, l, js, sn_tail(x0, Sn(T0, l), js, h)))
    case Bk.Term.Let{_, +x0, +f0}:
      K.and.i(Sl.Term.within(x0, js), Sl.Term.within(f0, js), sn_within(x0, Sn(f0, l), js, h), sn_within(f0, l, js, sn_tail(x0, Sn(f0, l), js, h)))
    case Bk.Term.Typ{+q0}:
      sn_within(q0, l, js, h)
    case Bk.Term.Min{+a0, +b0}:
      K.and.i(Sl.Term.within(a0, js), Sl.Term.within(b0, js), sn_within(a0, Sn(b0, l), js, h), sn_within(b0, l, js, sn_tail(a0, Sn(b0, l), js, h)))
    case Bk.Term.All{_, +A0, +B0}:
      K.and.i(Sl.Term.within(A0, js), Sl.Term.within(B0, js), sn_within(A0, Sn(B0, l), js, h), sn_within(B0, l, js, sn_tail(A0, Sn(B0, l), js, h)))
    case Bk.Term.Lam{_, +f0}:
      sn_within(f0, l, js, h)
    case Bk.Term.App{_, +f0, +x0}:
      K.and.i(Sl.Term.within(f0, js), Sl.Term.within(x0, js), sn_within(f0, Sn(x0, l), js, h), sn_within(x0, l, js, sn_tail(f0, Sn(x0, l), js, h)))
    case Bk.Term.Sig{_, +A0, +B0}:
      K.and.i(Sl.Term.within(A0, js), Sl.Term.within(B0, js), sn_within(A0, Sn(B0, l), js, h), sn_within(B0, l, js, sn_tail(A0, Sn(B0, l), js, h)))
    case Bk.Term.Tup{_, +a0, +b0}:
      K.and.i(Sl.Term.within(a0, js), Sl.Term.within(b0, js), sn_within(a0, Sn(b0, l), js, h), sn_within(b0, l, js, sn_tail(a0, Sn(b0, l), js, h)))
    case Bk.Term.Prj{+h0}:
      sn_within(h0, l, js, h)
    case Bk.Term.Mat{_, +h0, +m0}:
      K.and.i(Sl.Term.within(h0, js), Sl.Term.within(m0, js), sn_within(h0, Sn(m0, l), js, h), sn_within(m0, l, js, sn_tail(h0, Sn(m0, l), js, h)))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      K.and.i(Bool.and(Sl.Term.within(a0, js), Sl.Term.within(b0, js)), Sl.Term.within(T0, js), K.and.i(Sl.Term.within(a0, js), Sl.Term.within(b0, js), sn_within(a0, Sn(b0, Sn(T0, l)), js, h), sn_within(b0, Sn(T0, l), js, sn_tail(a0, Sn(b0, Sn(T0, l)), js, h))), sn_within(T0, l, js, sn_tail(b0, Sn(T0, l), js, sn_tail(a0, Sn(b0, Sn(T0, l)), js, h))))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      K.and.i(Bool.and(Sl.Term.within(e0, js), Sl.Term.within(P0, js)), Sl.Term.within(f0, js), K.and.i(Sl.Term.within(e0, js), Sl.Term.within(P0, js), sn_within(e0, Sn(P0, Sn(f0, l)), js, h), sn_within(P0, Sn(f0, l), js, sn_tail(e0, Sn(P0, Sn(f0, l)), js, h))), sn_within(f0, l, js, sn_tail(P0, Sn(f0, l), js, sn_tail(e0, Sn(P0, Sn(f0, l)), js, h))))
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

# Names that a closed term names
# ------------------------------

def Closed(t: Bk.Term, r: Names(), +ds: Defs()) -> Data:
  {Cl.Term.closed(t, V.Marks.of(r), H.Known(ds)) == True{} : Bool}

def Cov(a: Names(), +b: Names(), +ds: Defs()) -> Data:
  {R.Cover(a, b, Sl.Defs.names(ds)) == True{} : Bool}

# as Name.is_closed, with the list in place of its set
def one_has(+k: Name(), +r: Names(), +ds: Defs(), c: {Cl.Name.is_closed(k, V.Marks.of(r), H.Known(ds)) == True{} : Bool}) -> {Bool.or(Th.Names.has(r, k), Bool.not(Y.Marks.has(k, H.Known(ds)))) == True{} : Bool}:
  %Ck.marks(r, k) : {Bool.or(_, Bool.not(Y.Marks.has(k, H.Known(ds)))) == True{} : Bool}
  c

def has_one(+k: Name(), +r: Names(), +ds: Defs(), c: {Bool.or(Th.Names.has(r, k), Bool.not(Y.Marks.has(k, H.Known(ds)))) == True{} : Bool}) -> {Cl.Name.is_closed(k, V.Marks.of(r), H.Known(ds)) == True{} : Bool}:
  %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(r)), Th.Names.has(r, k), Ck.marks(r, k)) : {Bool.or(_, Bool.not(Y.Marks.has(k, H.Known(ds)))) == True{} : Bool}
  c

def one_cover(+k: Name(), +r: Names(), +ds: Defs(), +c: {Cl.Name.is_closed(k, V.Marks.of(r), H.Known(ds)) == True{} : Bool}) -> {R.Cover.one(k, r, Sl.Defs.names(ds)) == True{} : Bool}:
  R.cover_if(Th.Names.has(Sl.Defs.names(ds), k), k, r, Sl.Defs.names(ds), {==}, y => R.cover_out(Th.Names.has(r, k), Y.Marks.has(k, H.Known(ds)), one_has(k, r, ds, c), H.is_known(ds, k, y)))

def add_cover(b: Bool, +k: Name(), +l: Names(), +r: Names(), +ds: Defs(), h: {R.Cover.one(k, r, Sl.Defs.names(ds)) == True{} : Bool}, g: Cov(l, r, ds)) -> Cov(Add(b, k, l), r, ds):
  match b:
    case True{}:
      g
    case False{}:
      K.and.i(R.Cover.one(k, r, Sl.Defs.names(ds)), R.Cover(l, r, Sl.Defs.names(ds)), h, g)

def sn_cover(t: Bk.Term, +l: Names(), +r: Names(), +ds: Defs(), +c: Closed(t, r, ds), +g: Cov(l, r, ds)) -> Cov(Sn(t, l), r, ds):
  match t:
    case Bk.Term.Ref{+k}:
      add_cover(Th.Names.has(l, k), k, l, r, ds, one_cover(k, r, ds, c), g)
    case Bk.Term.Ann{+x0, +T0}:
      sn_cover(x0, Sn(T0, l), r, ds, K.and.l(Cl.Term.closed(x0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(r), H.Known(ds)), c), sn_cover(T0, l, r, ds, K.and.r(Cl.Term.closed(x0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(r), H.Known(ds)), c), g))
    case Bk.Term.Let{_, +x0, +f0}:
      sn_cover(x0, Sn(f0, l), r, ds, K.and.l(Cl.Term.closed(x0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds)), c), sn_cover(f0, l, r, ds, K.and.r(Cl.Term.closed(x0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds)), c), g))
    case Bk.Term.Typ{+q0}:
      sn_cover(q0, l, r, ds, c, g)
    case Bk.Term.Min{+a0, +b0}:
      sn_cover(a0, Sn(b0, l), r, ds, K.and.l(Cl.Term.closed(a0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), c), sn_cover(b0, l, r, ds, K.and.r(Cl.Term.closed(a0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), c), g))
    case Bk.Term.All{_, +A0, +B0}:
      sn_cover(A0, Sn(B0, l), r, ds, K.and.l(Cl.Term.closed(A0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(B0, V.Marks.of(r), H.Known(ds)), c), sn_cover(B0, l, r, ds, K.and.r(Cl.Term.closed(A0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(B0, V.Marks.of(r), H.Known(ds)), c), g))
    case Bk.Term.Lam{_, +f0}:
      sn_cover(f0, l, r, ds, c, g)
    case Bk.Term.App{_, +f0, +x0}:
      sn_cover(f0, Sn(x0, l), r, ds, K.and.l(Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(x0, V.Marks.of(r), H.Known(ds)), c), sn_cover(x0, l, r, ds, K.and.r(Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(x0, V.Marks.of(r), H.Known(ds)), c), g))
    case Bk.Term.Sig{_, +A0, +B0}:
      sn_cover(A0, Sn(B0, l), r, ds, K.and.l(Cl.Term.closed(A0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(B0, V.Marks.of(r), H.Known(ds)), c), sn_cover(B0, l, r, ds, K.and.r(Cl.Term.closed(A0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(B0, V.Marks.of(r), H.Known(ds)), c), g))
    case Bk.Term.Tup{_, +a0, +b0}:
      sn_cover(a0, Sn(b0, l), r, ds, K.and.l(Cl.Term.closed(a0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), c), sn_cover(b0, l, r, ds, K.and.r(Cl.Term.closed(a0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), c), g))
    case Bk.Term.Prj{+h0}:
      sn_cover(h0, l, r, ds, c, g)
    case Bk.Term.Mat{_, +h0, +m0}:
      sn_cover(h0, Sn(m0, l), r, ds, K.and.l(Cl.Term.closed(h0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(m0, V.Marks.of(r), H.Known(ds)), c), sn_cover(m0, l, r, ds, K.and.r(Cl.Term.closed(h0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(m0, V.Marks.of(r), H.Known(ds)), c), g))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      sn_cover(a0, Sn(b0, Sn(T0, l)), r, ds, K.and.l(Cl.Term.closed(a0, V.Marks.of(r), H.Known(ds)), Bool.and(Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(r), H.Known(ds))), c), sn_cover(b0, Sn(T0, l), r, ds, K.and.l(Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(r), H.Known(ds)), K.and.r(Cl.Term.closed(a0, V.Marks.of(r), H.Known(ds)), Bool.and(Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(r), H.Known(ds))), c)), sn_cover(T0, l, r, ds, K.and.r(Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(r), H.Known(ds)), K.and.r(Cl.Term.closed(a0, V.Marks.of(r), H.Known(ds)), Bool.and(Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(r), H.Known(ds))), c)), g)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      sn_cover(e0, Sn(P0, Sn(f0, l)), r, ds, K.and.l(Cl.Term.closed(e0, V.Marks.of(r), H.Known(ds)), Bool.and(Cl.Term.closed(P0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds))), c), sn_cover(P0, Sn(f0, l), r, ds, K.and.l(Cl.Term.closed(P0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds)), K.and.r(Cl.Term.closed(e0, V.Marks.of(r), H.Known(ds)), Bool.and(Cl.Term.closed(P0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds))), c)), sn_cover(f0, l, r, ds, K.and.r(Cl.Term.closed(P0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds)), K.and.r(Cl.Term.closed(e0, V.Marks.of(r), H.Known(ds)), Bool.and(Cl.Term.closed(P0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds))), c)), g)))
    case Bk.Term.Var{_}:
      g
    case Bk.Term.Enu{_}:
      g
    case Bk.Term.Lab{_}:
      g
    case Bk.Term.Efq{}:
      g
    case Bk.Term.Rfl{}:
      g

def within_closed(t: Bk.Term, +r: Names(), +ds: Defs(), +w: {Sl.Term.within(t, r) == True{} : Bool}) -> Closed(t, r, ds):
  match t:
    case Bk.Term.Ref{+k}:
      has_one(k, r, ds, N.or.l(Th.Names.has(r, k), Bool.not(Y.Marks.has(k, H.Known(ds))), w))
    case Bk.Term.Ann{+x0, +T0}:
      K.and.i(Cl.Term.closed(x0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(r), H.Known(ds)), within_closed(x0, r, ds, K.and.l(Sl.Term.within(x0, r), Sl.Term.within(T0, r), w)), within_closed(T0, r, ds, K.and.r(Sl.Term.within(x0, r), Sl.Term.within(T0, r), w)))
    case Bk.Term.Let{_, +x0, +f0}:
      K.and.i(Cl.Term.closed(x0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds)), within_closed(x0, r, ds, K.and.l(Sl.Term.within(x0, r), Sl.Term.within(f0, r), w)), within_closed(f0, r, ds, K.and.r(Sl.Term.within(x0, r), Sl.Term.within(f0, r), w)))
    case Bk.Term.Typ{+q0}:
      within_closed(q0, r, ds, w)
    case Bk.Term.Min{+a0, +b0}:
      K.and.i(Cl.Term.closed(a0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), within_closed(a0, r, ds, K.and.l(Sl.Term.within(a0, r), Sl.Term.within(b0, r), w)), within_closed(b0, r, ds, K.and.r(Sl.Term.within(a0, r), Sl.Term.within(b0, r), w)))
    case Bk.Term.All{_, +A0, +B0}:
      K.and.i(Cl.Term.closed(A0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(B0, V.Marks.of(r), H.Known(ds)), within_closed(A0, r, ds, K.and.l(Sl.Term.within(A0, r), Sl.Term.within(B0, r), w)), within_closed(B0, r, ds, K.and.r(Sl.Term.within(A0, r), Sl.Term.within(B0, r), w)))
    case Bk.Term.Lam{_, +f0}:
      within_closed(f0, r, ds, w)
    case Bk.Term.App{_, +f0, +x0}:
      K.and.i(Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(x0, V.Marks.of(r), H.Known(ds)), within_closed(f0, r, ds, K.and.l(Sl.Term.within(f0, r), Sl.Term.within(x0, r), w)), within_closed(x0, r, ds, K.and.r(Sl.Term.within(f0, r), Sl.Term.within(x0, r), w)))
    case Bk.Term.Sig{_, +A0, +B0}:
      K.and.i(Cl.Term.closed(A0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(B0, V.Marks.of(r), H.Known(ds)), within_closed(A0, r, ds, K.and.l(Sl.Term.within(A0, r), Sl.Term.within(B0, r), w)), within_closed(B0, r, ds, K.and.r(Sl.Term.within(A0, r), Sl.Term.within(B0, r), w)))
    case Bk.Term.Tup{_, +a0, +b0}:
      K.and.i(Cl.Term.closed(a0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), within_closed(a0, r, ds, K.and.l(Sl.Term.within(a0, r), Sl.Term.within(b0, r), w)), within_closed(b0, r, ds, K.and.r(Sl.Term.within(a0, r), Sl.Term.within(b0, r), w)))
    case Bk.Term.Prj{+h0}:
      within_closed(h0, r, ds, w)
    case Bk.Term.Mat{_, +h0, +m0}:
      K.and.i(Cl.Term.closed(h0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(m0, V.Marks.of(r), H.Known(ds)), within_closed(h0, r, ds, K.and.l(Sl.Term.within(h0, r), Sl.Term.within(m0, r), w)), within_closed(m0, r, ds, K.and.r(Sl.Term.within(h0, r), Sl.Term.within(m0, r), w)))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      K.and.i(Cl.Term.closed(a0, V.Marks.of(r), H.Known(ds)), Bool.and(Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(r), H.Known(ds))), within_closed(a0, r, ds, K.and.l(Sl.Term.within(a0, r), Sl.Term.within(b0, r), K.and.l(Bool.and(Sl.Term.within(a0, r), Sl.Term.within(b0, r)), Sl.Term.within(T0, r), w))), K.and.i(Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(r), H.Known(ds)), within_closed(b0, r, ds, K.and.r(Sl.Term.within(a0, r), Sl.Term.within(b0, r), K.and.l(Bool.and(Sl.Term.within(a0, r), Sl.Term.within(b0, r)), Sl.Term.within(T0, r), w))), within_closed(T0, r, ds, K.and.r(Bool.and(Sl.Term.within(a0, r), Sl.Term.within(b0, r)), Sl.Term.within(T0, r), w))))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      K.and.i(Cl.Term.closed(e0, V.Marks.of(r), H.Known(ds)), Bool.and(Cl.Term.closed(P0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds))), within_closed(e0, r, ds, K.and.l(Sl.Term.within(e0, r), Sl.Term.within(P0, r), K.and.l(Bool.and(Sl.Term.within(e0, r), Sl.Term.within(P0, r)), Sl.Term.within(f0, r), w))), K.and.i(Cl.Term.closed(P0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds)), within_closed(P0, r, ds, K.and.r(Sl.Term.within(e0, r), Sl.Term.within(P0, r), K.and.l(Bool.and(Sl.Term.within(e0, r), Sl.Term.within(P0, r)), Sl.Term.within(f0, r), w))), within_closed(f0, r, ds, K.and.r(Bool.and(Sl.Term.within(e0, r), Sl.Term.within(P0, r)), Sl.Term.within(f0, r), w))))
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

def one_more(b: Bool, +k: Name(), +a: Names(), +r: Names(), +ds: Defs(), +e: {Y.Marks.has(k, H.Known(ds)) == b : Bool}, +cv: Cov(a, r, ds), h: {Bool.or(Th.Names.has(a, k), Bool.not(b)) == True{} : Bool}) -> {Bool.or(Th.Names.has(r, k), Bool.not(b)) == True{} : Bool}:
  match b:
    case True{}:
      N.or.l(Th.Names.has(r, k), False{}, R.cover_in(k, r, Sl.Defs.names(ds), R.cover_at(a, r, Sl.Defs.names(ds), k, cv, R.cover_out(Th.Names.has(a, k), True{}, h, {==})), R.known_in(ds, k, e)))
    case False{}:
      O.or_right(Th.Names.has(r, k), True{}, {==})

# more names keep it closed
def closed_more(t: Bk.Term, +a: Names(), +r: Names(), +ds: Defs(), +cv: Cov(a, r, ds), +c: Closed(t, a, ds)) -> Closed(t, r, ds):
  match t:
    case Bk.Term.Ref{+k}:
      has_one(k, r, ds, one_more(Y.Marks.has(k, H.Known(ds)), k, a, r, ds, {==}, cv, one_has(k, a, ds, c)))
    case Bk.Term.Ann{+x0, +T0}:
      K.and.i(Cl.Term.closed(x0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(r), H.Known(ds)), closed_more(x0, a, r, ds, cv, K.and.l(Cl.Term.closed(x0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(a), H.Known(ds)), c)), closed_more(T0, a, r, ds, cv, K.and.r(Cl.Term.closed(x0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(a), H.Known(ds)), c)))
    case Bk.Term.Let{_, +x0, +f0}:
      K.and.i(Cl.Term.closed(x0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds)), closed_more(x0, a, r, ds, cv, K.and.l(Cl.Term.closed(x0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(a), H.Known(ds)), c)), closed_more(f0, a, r, ds, cv, K.and.r(Cl.Term.closed(x0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(a), H.Known(ds)), c)))
    case Bk.Term.Typ{+q0}:
      closed_more(q0, a, r, ds, cv, c)
    case Bk.Term.Min{+a0, +b0}:
      K.and.i(Cl.Term.closed(a0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), closed_more(a0, a, r, ds, cv, K.and.l(Cl.Term.closed(a0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(b0, V.Marks.of(a), H.Known(ds)), c)), closed_more(b0, a, r, ds, cv, K.and.r(Cl.Term.closed(a0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(b0, V.Marks.of(a), H.Known(ds)), c)))
    case Bk.Term.All{_, +A0, +B0}:
      K.and.i(Cl.Term.closed(A0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(B0, V.Marks.of(r), H.Known(ds)), closed_more(A0, a, r, ds, cv, K.and.l(Cl.Term.closed(A0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(B0, V.Marks.of(a), H.Known(ds)), c)), closed_more(B0, a, r, ds, cv, K.and.r(Cl.Term.closed(A0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(B0, V.Marks.of(a), H.Known(ds)), c)))
    case Bk.Term.Lam{_, +f0}:
      closed_more(f0, a, r, ds, cv, c)
    case Bk.Term.App{_, +f0, +x0}:
      K.and.i(Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(x0, V.Marks.of(r), H.Known(ds)), closed_more(f0, a, r, ds, cv, K.and.l(Cl.Term.closed(f0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(x0, V.Marks.of(a), H.Known(ds)), c)), closed_more(x0, a, r, ds, cv, K.and.r(Cl.Term.closed(f0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(x0, V.Marks.of(a), H.Known(ds)), c)))
    case Bk.Term.Sig{_, +A0, +B0}:
      K.and.i(Cl.Term.closed(A0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(B0, V.Marks.of(r), H.Known(ds)), closed_more(A0, a, r, ds, cv, K.and.l(Cl.Term.closed(A0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(B0, V.Marks.of(a), H.Known(ds)), c)), closed_more(B0, a, r, ds, cv, K.and.r(Cl.Term.closed(A0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(B0, V.Marks.of(a), H.Known(ds)), c)))
    case Bk.Term.Tup{_, +a0, +b0}:
      K.and.i(Cl.Term.closed(a0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), closed_more(a0, a, r, ds, cv, K.and.l(Cl.Term.closed(a0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(b0, V.Marks.of(a), H.Known(ds)), c)), closed_more(b0, a, r, ds, cv, K.and.r(Cl.Term.closed(a0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(b0, V.Marks.of(a), H.Known(ds)), c)))
    case Bk.Term.Prj{+h0}:
      closed_more(h0, a, r, ds, cv, c)
    case Bk.Term.Mat{_, +h0, +m0}:
      K.and.i(Cl.Term.closed(h0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(m0, V.Marks.of(r), H.Known(ds)), closed_more(h0, a, r, ds, cv, K.and.l(Cl.Term.closed(h0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(m0, V.Marks.of(a), H.Known(ds)), c)), closed_more(m0, a, r, ds, cv, K.and.r(Cl.Term.closed(h0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(m0, V.Marks.of(a), H.Known(ds)), c)))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      K.and.i(Cl.Term.closed(a0, V.Marks.of(r), H.Known(ds)), Bool.and(Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(r), H.Known(ds))), closed_more(a0, a, r, ds, cv, K.and.l(Cl.Term.closed(a0, V.Marks.of(a), H.Known(ds)), Bool.and(Cl.Term.closed(b0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(a), H.Known(ds))), c)), K.and.i(Cl.Term.closed(b0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(r), H.Known(ds)), closed_more(b0, a, r, ds, cv, K.and.l(Cl.Term.closed(b0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(a), H.Known(ds)), K.and.r(Cl.Term.closed(a0, V.Marks.of(a), H.Known(ds)), Bool.and(Cl.Term.closed(b0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(a), H.Known(ds))), c))), closed_more(T0, a, r, ds, cv, K.and.r(Cl.Term.closed(b0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(a), H.Known(ds)), K.and.r(Cl.Term.closed(a0, V.Marks.of(a), H.Known(ds)), Bool.and(Cl.Term.closed(b0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(T0, V.Marks.of(a), H.Known(ds))), c)))))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      K.and.i(Cl.Term.closed(e0, V.Marks.of(r), H.Known(ds)), Bool.and(Cl.Term.closed(P0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds))), closed_more(e0, a, r, ds, cv, K.and.l(Cl.Term.closed(e0, V.Marks.of(a), H.Known(ds)), Bool.and(Cl.Term.closed(P0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(a), H.Known(ds))), c)), K.and.i(Cl.Term.closed(P0, V.Marks.of(r), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(r), H.Known(ds)), closed_more(P0, a, r, ds, cv, K.and.l(Cl.Term.closed(P0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(a), H.Known(ds)), K.and.r(Cl.Term.closed(e0, V.Marks.of(a), H.Known(ds)), Bool.and(Cl.Term.closed(P0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(a), H.Known(ds))), c))), closed_more(f0, a, r, ds, cv, K.and.r(Cl.Term.closed(P0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(a), H.Known(ds)), K.and.r(Cl.Term.closed(e0, V.Marks.of(a), H.Known(ds)), Bool.and(Cl.Term.closed(P0, V.Marks.of(a), H.Known(ds)), Cl.Term.closed(f0, V.Marks.of(a), H.Known(ds))), c)))))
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

def AllClosed(xs: Defs(), r: Names(), +ds: Defs()) -> Data:
  {Cl.Defs.closed(xs, V.Marks.of(r), H.Known(ds)) == True{} : Bool}

def all_more(xs: Defs(), +a: Names(), +r: Names(), +ds: Defs(), +cv: Cov(a, r, ds), +c: AllClosed(xs, a, ds)) -> AllClosed(xs, r, ds):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T, +v, _}, +rest}:
      +ca = V.Marks.of(a)
      +cr = V.Marks.of(r)
      +kn = H.Known(ds)
      +c2 = K.and.r(Cl.Term.closed(T, ca, kn), Bool.and(Cl.Term.closed(v, ca, kn), Cl.Defs.closed(rest, ca, kn)), c)
      K.and.i(Cl.Term.closed(T, cr, kn), Bool.and(Cl.Term.closed(v, cr, kn), Cl.Defs.closed(rest, cr, kn)),
        closed_more(T, a, r, ds, cv, K.and.l(Cl.Term.closed(T, ca, kn), Bool.and(Cl.Term.closed(v, ca, kn), Cl.Defs.closed(rest, ca, kn)), c)),
        K.and.i(Cl.Term.closed(v, cr, kn), Cl.Defs.closed(rest, cr, kn), closed_more(v, a, r, ds, cv, K.and.l(Cl.Term.closed(v, ca, kn), Cl.Defs.closed(rest, ca, kn), c2)),
          all_more(rest, a, r, ds, cv, K.and.r(Cl.Term.closed(v, ca, kn), Cl.Defs.closed(rest, ca, kn), c2))))

# The index
# ---------

def Found() -> Data:
  Maybe<&2, List<&2, List<&2, Word(8n)>>>

def Ix.refs(x: Y.Index) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match x:
    case Y.Index{_, refs, _}:
      refs

def Ix.n(x: Y.Index) -> Nat:
  match x:
    case Y.Index{_, _, n}:
      n

# the names of a def
def Ns(+T: Bk.Term, +v: Bk.Term) -> Names():
  Sn(T, Sn(v, Nil{}))

def ns_is(+T: Bk.Term, +v: Bk.Term) -> {Y.Seen.ks(Y.Term.seen(T, Y.Term.seen(v, Y.Seen{Nil{}, Nm.Trie.empty{}}))) == Ns(T, v) : Names()}:
  %Equal.sym(Y.Seen, Y.Term.seen(v, Y.Seen{Nil{}, V.Marks.of(Nil{})}), Y.Seen{Sn(v, Nil{}), V.Marks.of(Sn(v, Nil{}))}, seen_is(v, Nil{})) : {Y.Seen.ks(Y.Term.seen(T, _)) == Ns(T, v) : Names()}
  %Equal.sym(Y.Seen, Y.Term.seen(T, Y.Seen{Sn(v, Nil{}), V.Marks.of(Sn(v, Nil{}))}), Y.Seen{Ns(T, v), V.Marks.of(Ns(T, v))}, seen_is(T, Sn(v, Nil{}))) : {Y.Seen.ks(_) == Ns(T, v) : Names()}
  {==}

def Spec.if(same: Bool, js: Names(), m: Found()) -> Found():
  match same:
    case True{}:
      Some{Join(js, Y.Refs.list(m))}
    case False{}:
      m

# the names of the defs with the name k
def Spec(ds: Defs(), +k: Name()) -> Found():
  match ds:
    case Nil{}:
      None{}
    case Con{Bk.Def{+n, +T, +v, _}, rest}:
      Spec.if(Sd.Name.is_eq(n, k), Ns(T, v), Spec(rest, k))

def put_refs(x: Y.Index, +k: Name(), +js: Names(), +ds: Defs()) -> {Ix.refs(Y.Index.put(k, js, ds, x)) == Nm.Trie.set(Names(), k, Some{Join(js, Y.Refs.list(Nm.Trie.get(Names(), k, Ix.refs(x))))}, Ix.refs(x)) : Nm.Trie<List<&2, List<&2, Word(8n)>>>}:
  match x:
    case Y.Index{_, _, _}:
      {==}

def put_n(x: Y.Index, +k: Name(), +js: Names(), +ds: Defs()) -> {Ix.n(Y.Index.put(k, js, ds, x)) == Nat.add(Len(js), 1n+Ix.n(x)) : Nat}:
  match x:
    case Y.Index{_, _, _}:
      {==}

def spec_put(b: Bool, +n: Name(), +k: Name(), +js: Names(), +t: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +m: Found(), +e: {Sd.Name.is_eq(n, k) == b : Bool}, +ih: {Nm.Trie.get(Names(), k, t) == m : Found()}) ->
  {Nm.Trie.get(Names(), k, Nm.Trie.set(Names(), n, Some{Join(js, Y.Refs.list(Nm.Trie.get(Names(), n, t)))}, t)) == Spec.if(b, js, m) : Found()}:
  match b:
    case True{}:
      %ih : {Nm.Trie.get(Names(), k, Nm.Trie.set(Names(), n, Some{Join(js, Y.Refs.list(Nm.Trie.get(Names(), n, t)))}, t)) == Some{Join(js, Y.Refs.list(_))} : Found()}
      %Np.name.eq(n, k, e) : {Nm.Trie.get(Names(), _, Nm.Trie.set(Names(), n, Some{Join(js, Y.Refs.list(Nm.Trie.get(Names(), n, t)))}, t)) == Some{Join(js, Y.Refs.list(Nm.Trie.get(Names(), _, t)))} : Found()}
      Np.get.same(Names(), n, Some{Join(js, Y.Refs.list(Nm.Trie.get(Names(), n, t)))}, t)
    case False{}:
      Equal.trans(Found(), Nm.Trie.get(Names(), k, Nm.Trie.set(Names(), n, Some{Join(js, Y.Refs.list(Nm.Trie.get(Names(), n, t)))}, t)), Nm.Trie.get(Names(), k, t), m,
        Np.get.other(Names(), k, n, Some{Join(js, Y.Refs.list(Nm.Trie.get(Names(), n, t)))}, t, Np.name.sym(n, k, e)), ih)

def spec_is(ds: Defs(), +k: Name()) -> {Nm.Trie.get(Names(), k, Ix.refs(Y.Index.of(ds))) == Spec(ds, k) : Found()}:
  match ds:
    case Nil{}:
      Np.to.get(Names(), m => {m == None{} : Found()}, k, Nm.Trie.empty{}, {==})
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      %Equal.sym(Names(), Y.Seen.ks(Y.Term.seen(T, Y.Term.seen(v, Y.Seen{Nil{}, Nm.Trie.empty{}}))), Ns(T, v), ns_is(T, v)) : {Nm.Trie.get(Names(), k, Ix.refs(Y.Index.put(n, _, Con{Bk.Def{n, T, v, o}, rest}, Y.Index.of(rest)))) == Spec.if(Sd.Name.is_eq(n, k), Ns(T, v), Spec(rest, k)) : Found()}
      %Equal.sym(Nm.Trie<List<&2, List<&2, Word(8n)>>>, Ix.refs(Y.Index.put(n, Ns(T, v), Con{Bk.Def{n, T, v, o}, rest}, Y.Index.of(rest))),
        Nm.Trie.set(Names(), n, Some{Join(Ns(T, v), Y.Refs.list(Nm.Trie.get(Names(), n, Ix.refs(Y.Index.of(rest)))))}, Ix.refs(Y.Index.of(rest))), put_refs(Y.Index.of(rest), n, Ns(T, v), Con{Bk.Def{n, T, v, o}, rest})) :
        {Nm.Trie.get(Names(), k, _) == Spec.if(Sd.Name.is_eq(n, k), Ns(T, v), Spec(rest, k)) : Found()}
      spec_put(Sd.Name.is_eq(n, k), n, k, Ns(T, v), Ix.refs(Y.Index.of(rest)), Spec(rest, k), {==}, spec_is(rest, k))

# How many looks are left
# -----------------------

def Cost(is_out: Bool, js: Names(), n: Nat) -> Nat:
  match is_out:
    case True{}:
      n
    case False{}:
      1n+Nat.add(Len(js), n)

def Left(ds: Defs(), +out: Names()) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{Bk.Def{+n, +T, +v, _}, rest}:
      Cost(Th.Names.has(out, n), Ns(T, v), Left(rest, out))

def join_len(a: Names(), +b: Names()) -> {Len(Join(a, b)) == Nat.add(Len(a), Len(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Len(Join(rest, b)), Nat.add(Len(rest), Len(b)), join_len(rest, b))

def LeP(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def cost_step(same: Bool, b: Bool, +js: Names(), +m: Found(), +u2: Nat, +u: Nat, no: {Bool.and(same, b) == False{} : Bool}, +ih: LeP(Nat.add(Len(Y.Refs.list(m)), u2), u)) -> LeP(Nat.add(Len(Y.Refs.list(Spec.if(same, js, m))), Cost(Bool.or(same, b), js, u2)), Cost(b, js, u)):
  match same b:
    case True{} True{}:
      K.ft(LeP(Nat.add(Len(Join(js, Y.Refs.list(m))), u2), u), no)
    case True{} False{}:
      +l = Y.Refs.list(m)
      %Equal.sym(Nat, Len(Join(js, l)), Nat.add(Len(js), Len(l)), join_len(js, l)) : LeP(Nat.add(_, u2), 1n+Nat.add(Len(js), u))
      %Equal.sym(Nat, Nat.add(Nat.add(Len(js), Len(l)), u2), Nat.add(Len(js), Nat.add(Len(l), u2)), K.add.assoc(Len(js), Len(l), u2)) : LeP(_, 1n+Nat.add(Len(js), u))
      K.le.succ(Nat.add(Len(js), Nat.add(Len(l), u2)), Nat.add(Len(js), u), K.le.mono(Len(js), Nat.add(Len(l), u2), u, ih))
    case False{} True{}:
      ih
    case False{} False{}:
      +l = Y.Refs.list(m)
      %Equal.sym(Nat, Nat.add(Len(l), 1n+Nat.add(Len(js), u2)), 1n+Nat.add(Len(l), Nat.add(Len(js), u2)), K.add.succ(Len(l), Nat.add(Len(js), u2))) : LeP(_, 1n+Nat.add(Len(js), u))
      %Equal.sym(Nat, Nat.add(Len(l), Nat.add(Len(js), u2)), Nat.add(Len(js), Nat.add(Len(l), u2)), K.add.swap(Len(js), Len(l), u2)) : LeP(1n+_, 1n+Nat.add(Len(js), u))
      K.le.mono(Len(js), Nat.add(Len(l), u2), u, ih)

def not_out(b: Bool, +k: Name(), +n: Name(), +out: Names(), +e: {Sd.Name.is_eq(k, n) == b : Bool}, +hno: {Th.Names.has(out, k) == False{} : Bool}) -> {Bool.and(b, Th.Names.has(out, n)) == False{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(k, n, e) : {Th.Names.has(out, _) == False{} : Bool}
      hno
    case False{}:
      {==}

def turn_if(b: Bool, +a: Name(), +c: Name(), +e: {Sd.Name.is_eq(a, c) == b : Bool}) -> {b == Sd.Name.is_eq(c, a) : Bool}:
  match b:
    case True{}:
      %Np.name.eq(a, c, e) : {True{} == Sd.Name.is_eq(_, a) : Bool}
      Equal.sym(Bool, Sd.Name.is_eq(a, a), True{}, Np.name.refl(a))
    case False{}:
      Equal.sym(Bool, Sd.Name.is_eq(c, a), False{}, Np.name.sym(a, c, e))

def eq_turn(+a: Name(), +c: Name()) -> {Sd.Name.is_eq(a, c) == Sd.Name.is_eq(c, a) : Bool}:
  turn_if(Sd.Name.is_eq(a, c), a, c, {==})

# to put a name out frees as many looks as its defs have names
def left_step(ds: Defs(), +out: Names(), +k: Name(), +hno: {Th.Names.has(out, k) == False{} : Bool}) -> LeP(Nat.add(Len(Y.Refs.list(Spec(ds, k))), Left(ds, Con{k, out})), Left(ds, out)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, _}, +rest}:
      %eq_turn(k, n) : LeP(Nat.add(Len(Y.Refs.list(Spec.if(_, Ns(T, v), Spec(rest, k)))), Cost(Bool.or(Sd.Name.is_eq(k, n), Th.Names.has(out, n)), Ns(T, v), Left(rest, Con{k, out}))), Cost(Th.Names.has(out, n), Ns(T, v), Left(rest, out)))
      cost_step(Sd.Name.is_eq(k, n), Th.Names.has(out, n), Ns(T, v), Spec(rest, k), Left(rest, Con{k, out}), Left(rest, out), not_out(Sd.Name.is_eq(k, n), k, n, out, {==}, hno), left_step(rest, out, k, hno))

def left_first(ds: Defs()) -> LeP(Left(ds, Nil{}), Ix.n(Y.Index.of(ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      +js = Y.Seen.ks(Y.Term.seen(T, Y.Term.seen(v, Y.Seen{Nil{}, Nm.Trie.empty{}})))
      %Equal.sym(Nat, Ix.n(Y.Index.put(n, js, Con{Bk.Def{n, T, v, o}, rest}, Y.Index.of(rest))), Nat.add(Len(js), 1n+Ix.n(Y.Index.of(rest))), put_n(Y.Index.of(rest), n, js, Con{Bk.Def{n, T, v, o}, rest})) : LeP(1n+Nat.add(Len(Ns(T, v)), Left(rest, Nil{})), _)
      %Equal.sym(Names(), js, Ns(T, v), ns_is(T, v)) : LeP(1n+Nat.add(Len(Ns(T, v)), Left(rest, Nil{})), Nat.add(Len(_), 1n+Ix.n(Y.Index.of(rest))))
      %Equal.sym(Nat, Nat.add(Len(Ns(T, v)), 1n+Ix.n(Y.Index.of(rest))), 1n+Nat.add(Len(Ns(T, v)), Ix.n(Y.Index.of(rest))), K.add.succ(Len(Ns(T, v)), Ix.n(Y.Index.of(rest)))) : LeP(1n+Nat.add(Len(Ns(T, v)), Left(rest, Nil{})), _)
      K.le.mono(Len(Ns(T, v)), Left(rest, Nil{}), Ix.n(Y.Index.of(rest)), left_first(rest))

def look_less(+js: Names(), +more: Names(), +u2: Nat, +u: Nat, +m: Nat, +h: LeP(Nat.add(Len(js), u2), u), +g: LeP(Nat.add(Len(more), u), m)) -> LeP(Nat.add(Len(Join(js, more)), u2), m):
  %Equal.sym(Nat, Len(Join(js, more)), Nat.add(Len(js), Len(more)), join_len(js, more)) : LeP(Nat.add(_, u2), m)
  %Equal.sym(Nat, Nat.add(Nat.add(Len(js), Len(more)), u2), Nat.add(Len(js), Nat.add(Len(more), u2)), K.add.assoc(Len(js), Len(more), u2)) : LeP(_, m)
  %Equal.sym(Nat, Nat.add(Len(js), Nat.add(Len(more), u2)), Nat.add(Len(more), Nat.add(Len(js), u2)), K.add.swap(Len(more), Len(js), u2)) : LeP(_, m)
  K.le.trans(Nat.add(Len(more), Nat.add(Len(js), u2)), Nat.add(Len(more), u), m, K.le.mono(Len(more), Nat.add(Len(js), u2), u, h), g)

# Lists that are joined
# ---------------------

def join_if(a: Bool, -b: Bool, -c: Bool, h: {Bool.or(a, b) == True{} : Bool}, go: {b == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.or(a, c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      go(h)

def join_has_l(a: Names(), +b: Names(), +k: Name(), h: Has(a, k)) -> Has(Join(a, b), k):
  match a:
    case Nil{}:
      K.ff(Has(b, k), h)
    case Con{+j, +rest}:
      join_if(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), Th.Names.has(Join(rest, b), k), h, y => join_has_l(rest, b, k, y))

def join_has_r(a: Names(), +b: Names(), +k: Name(), h: Has(b, k)) -> Has(Join(a, b), k):
  match a:
    case Nil{}:
      h
    case Con{+j, +rest}:
      O.or_right(Sd.Name.is_eq(j, k), Th.Names.has(Join(rest, b), k), join_has_r(rest, b, k, h))

# the names of xs are in js
def join_in_l(a: Names(), +b: Names(), +js: Names(), +h: O.In(Join(a, b), js)) -> O.In(a, js):
  match a:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(js, k), Th.Names.within(rest, js), K.and.l(Th.Names.has(js, k), Th.Names.within(Join(rest, b), js), h), join_in_l(rest, b, js, K.and.r(Th.Names.has(js, k), Th.Names.within(Join(rest, b), js), h)))

def join_in_r(a: Names(), +b: Names(), +js: Names(), +h: O.In(Join(a, b), js)) -> O.In(b, js):
  match a:
    case Nil{}:
      h
    case Con{+k, +rest}:
      join_in_r(rest, b, js, K.and.r(Th.Names.has(js, k), Th.Names.within(Join(rest, b), js), h))

def in_join_l(xs: Names(), +a: Names(), +b: Names(), +h: O.In(xs, a)) -> O.In(xs, Join(a, b)):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(Join(a, b), k), Th.Names.within(rest, Join(a, b)), join_has_l(a, b, k, K.and.l(Th.Names.has(a, k), Th.Names.within(rest, a), h)), in_join_l(rest, a, b, K.and.r(Th.Names.has(a, k), Th.Names.within(rest, a), h)))

def in_join_r(xs: Names(), +a: Names(), +b: Names(), +h: O.In(xs, b)) -> O.In(xs, Join(a, b)):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(Join(a, b), k), Th.Names.within(rest, Join(a, b)), join_has_r(a, b, k, K.and.l(Th.Names.has(b, k), Th.Names.within(rest, b), h)), in_join_r(rest, a, b, K.and.r(Th.Names.has(b, k), Th.Names.within(rest, b), h)))

def join_in(a: Names(), +b: Names(), +js: Names(), +h: O.In(a, js), +g: O.In(b, js)) -> O.In(Join(a, b), js):
  match a:
    case Nil{}:
      g
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(js, k), Th.Names.within(Join(rest, b), js), K.and.l(Th.Names.has(js, k), Th.Names.within(rest, js), h), join_in(rest, b, js, K.and.r(Th.Names.has(js, k), Th.Names.within(rest, js), h), g))

def join_cover(a: Names(), +b: Names(), +r: Names(), +ds: Defs(), +h: Cov(a, r, ds), +g: Cov(b, r, ds)) -> Cov(Join(a, b), r, ds):
  match a:
    case Nil{}:
      g
    case Con{+k, +rest}:
      +ns = Sl.Defs.names(ds)
      K.and.i(R.Cover.one(k, r, ns), R.Cover(Join(rest, b), r, ns), K.and.l(R.Cover.one(k, r, ns), R.Cover(rest, r, ns), h), join_cover(rest, b, r, ds, K.and.r(R.Cover.one(k, r, ns), R.Cover(rest, r, ns), h), g))

def two_in(+k: Name(), +a: Names(), +b: Names(), +ns: Names(), +hk: Has(ns, k), h: {R.Cover.one(k, a, ns) == True{} : Bool}, +g: {R.Cover(a, b, ns) == True{} : Bool}) -> Has(b, k):
  R.cover_in(k, b, ns, R.cover_at(a, b, ns, k, g, R.cover_in(k, a, ns, h, hk)), hk)

def cover_two(xs: Names(), +a: Names(), +b: Names(), +ds: Defs(), +h: Cov(xs, a, ds), +g: Cov(a, b, ds)) -> Cov(xs, b, ds):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +ns = Sl.Defs.names(ds)
      K.and.i(R.Cover.one(k, b, ns), R.Cover(rest, b, ns),
        R.cover_if(Th.Names.has(ns, k), k, b, ns, {==}, y => two_in(k, a, b, ns, y, K.and.l(R.Cover.one(k, a, ns), R.Cover(rest, a, ns), h), g)),
        cover_two(rest, a, b, ds, K.and.r(R.Cover.one(k, a, ns), R.Cover(rest, a, ns), h), g))

# The defs of one name
# --------------------

def Ks(ds: Defs()) -> Names():
  Sl.Defs.names(ds)

def is_no(m: Found()) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{_}:
      False{}

def none_is(-A: Type, -js: Names(), h: {Some{js} == None{} : Found()}) -> A:
  K.ff(A, Equal.cong(Found(), Bool, m => is_no(m), Some{js}, None{}, h))

def spec_none_if(b: Bool, -js: Names(), -m: Found(), -r: Bool, h: {Spec.if(b, js, m) == None{} : Found()}, go: {m == None{} : Found()} -> {r == False{} : Bool}) -> {Bool.or(b, r) == False{} : Bool}:
  match b:
    case True{}:
      none_is({True{} == False{} : Bool}, Join(js, Y.Refs.list(m)), h)
    case False{}:
      go(h)

def spec_none(ds: Defs(), +k: Name(), h: {Spec(ds, k) == None{} : Found()}) -> {Th.Names.has(Ks(ds), k) == False{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, _}, +rest}:
      spec_none_if(Sd.Name.is_eq(n, k), Ns(T, v), Spec(rest, k), Th.Names.has(Ks(rest), k), h, y => spec_none(rest, k, y))

def spec_some_if(b: Bool, -js: Names(), -m: Found(), -r: Bool, -out: Names(), h: {Spec.if(b, js, m) == Some{out} : Found()}, go: {m == Some{out} : Found()} -> {r == True{} : Bool}) -> {Bool.or(b, r) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      go(h)

def spec_some(ds: Defs(), +k: Name(), -js: Names(), h: {Spec(ds, k) == Some{js} : Found()}) -> Has(Ks(ds), k):
  match ds:
    case Nil{}:
      none_is(Has(Nil{}, k), js, Equal.sym(Found(), None{}, Some{js}, h))
    case Con{Bk.Def{+n, +T, +v, _}, +rest}:
      spec_some_if(Sd.Name.is_eq(n, k), Ns(T, v), Spec(rest, k), Th.Names.has(Ks(rest), k), js, h, y => spec_some(rest, k, js, y))

def list_rest(b: Bool, +js: Names(), +m: Found(), +z: Names(), h: O.In(Y.Refs.list(Spec.if(b, js, m)), z)) -> O.In(Y.Refs.list(m), z):
  match b:
    case True{}:
      join_in_r(js, Y.Refs.list(m), z, h)
    case False{}:
      h

def kept_rest(b: Bool, +d: Bk.Def, +kept: Defs(), +r: Names(), +ds: Defs(), c: AllClosed(D.Defs.keep.if(b, d, kept), r, ds)) -> AllClosed(kept, r, ds):
  match b d:
    case True{} Bk.Def{k, +T, +v, o}:
      +m = V.Marks.of(r)
      +kn = H.Known(ds)
      K.and.r(Cl.Term.closed(v, m, kn), Cl.Defs.closed(kept, m, kn), K.and.r(Cl.Term.closed(T, m, kn), Bool.and(Cl.Term.closed(v, m, kn), Cl.Defs.closed(kept, m, kn)), c))
    case False{} d:
      c

def out_one(a: Bool, b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Defs(), +kept2: Defs(), +m: Found(), +z: Names(), +ds: Defs(), +c: AllClosed(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, kept), z, ds),
  +h: O.In(Y.Refs.list(Spec.if(a, Ns(T, v), m)), z), +ih: AllClosed(kept2, z, ds)) -> AllClosed(D.Defs.keep.if(Bool.or(a, b), Bk.Def{k, T, v, o}, kept2), z, ds):
  match a b:
    case True{} _:
      +mz = V.Marks.of(z)
      +kn = H.Known(ds)
      +g = join_in_l(Ns(T, v), Y.Refs.list(m), z, h)
      K.and.i(Cl.Term.closed(T, mz, kn), Bool.and(Cl.Term.closed(v, mz, kn), Cl.Defs.closed(kept2, mz, kn)), within_closed(T, z, ds, sn_within(T, Sn(v, Nil{}), z, g)),
        K.and.i(Cl.Term.closed(v, mz, kn), Cl.Defs.closed(kept2, mz, kn), within_closed(v, z, ds, sn_within(v, Nil{}, z, sn_tail(T, Sn(v, Nil{}), z, g))), ih))
    case False{} True{}:
      +mz = V.Marks.of(z)
      +kn = H.Known(ds)
      +R0 = Cl.Defs.closed(kept, mz, kn)
      +c2 = K.and.r(Cl.Term.closed(T, mz, kn), Bool.and(Cl.Term.closed(v, mz, kn), R0), c)
      K.and.i(Cl.Term.closed(T, mz, kn), Bool.and(Cl.Term.closed(v, mz, kn), Cl.Defs.closed(kept2, mz, kn)), K.and.l(Cl.Term.closed(T, mz, kn), Bool.and(Cl.Term.closed(v, mz, kn), R0), c),
        K.and.i(Cl.Term.closed(v, mz, kn), Cl.Defs.closed(kept2, mz, kn), K.and.l(Cl.Term.closed(v, mz, kn), R0, c2), ih))
    case False{} False{}:
      ih

# z has the names of the defs out, and of the ones with the name k: so it does with k out
def out_more(xs: Defs(), +out: Names(), +k: Name(), +z: Names(), +ds: Defs(), +c: AllClosed(D.Defs.keep(xs, out), z, ds), +h: O.In(Y.Refs.list(Spec(xs, k)), z)) -> AllClosed(D.Defs.keep(xs, Con{k, out}), z, ds):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      out_one(Sd.Name.is_eq(k, n), Th.Names.has(out, n), n, T, v, o, D.Defs.keep(rest, out), D.Defs.keep(rest, Con{k, out}), Spec(rest, k), z, ds, c,
        (%eq_turn(n, k) : O.In(Y.Refs.list(Spec.if(_, Ns(T, v), Spec(rest, k))), z); h),
        out_more(rest, out, k, z, ds, kept_rest(Th.Names.has(out, n), Bk.Def{n, T, v, o}, D.Defs.keep(rest, out), z, ds, c), list_rest(Sd.Name.is_eq(n, k), Ns(T, v), Spec(rest, k), z, h)))

def ns_cover(+T: Bk.Term, +v: Bk.Term, -n: Name(), -o: Bool, +kept: Defs(), +r: Names(), +ds: Defs(), +c: AllClosed(Con{Bk.Def{n, T, v, o}, kept}, r, ds)) -> Cov(Ns(T, v), r, ds):
  +m = V.Marks.of(r)
  +kn = H.Known(ds)
  sn_cover(T, Sn(v, Nil{}), r, ds, K.and.l(Cl.Term.closed(T, m, kn), Bool.and(Cl.Term.closed(v, m, kn), Cl.Defs.closed(kept, m, kn)), c),
    sn_cover(v, Nil{}, r, ds, K.and.l(Cl.Term.closed(v, m, kn), Cl.Defs.closed(kept, m, kn), K.and.r(Cl.Term.closed(T, m, kn), Bool.and(Cl.Term.closed(v, m, kn), Cl.Defs.closed(kept, m, kn)), c)), {==}))

def def_cover(b: Bool, +n: Name(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Defs(), +m: Found(), +r: Names(), +ds: Defs(), +e: {Sd.Name.is_eq(n, k) == b : Bool}, +hk: Has(r, k), +c: AllClosed(D.Defs.keep.if(Th.Names.has(r, n), Bk.Def{n, T, v, o}, kept), r, ds),
  ih: Cov(Y.Refs.list(m), r, ds)) -> Cov(Y.Refs.list(Spec.if(b, Ns(T, v), m)), r, ds):
  match b:
    case True{}:
      join_cover(Ns(T, v), Y.Refs.list(m), r, ds, ns_cover(T, v, n, o, kept, r, ds,
        (%Equal.trans(Bool, Th.Names.has(r, n), Th.Names.has(r, k), True{}, Equal.cong(Name(), Bool, j => Th.Names.has(r, j), n, k, Np.name.eq(n, k, e)), hk) : AllClosed(D.Defs.keep.if(_, Bk.Def{n, T, v, o}, kept), r, ds); c)), ih)
    case False{}:
      ih

# the defs of k are in the closed part r, so r has their names
def spec_cover(xs: Defs(), +k: Name(), +r: Names(), +ds: Defs(), +hk: Has(r, k), +c: AllClosed(D.Defs.keep(xs, r), r, ds)) -> Cov(Y.Refs.list(Spec(xs, k)), r, ds):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      def_cover(Sd.Name.is_eq(n, k), n, k, T, v, o, D.Defs.keep(rest, r), Spec(rest, k), r, ds, {==}, hk, c,
        spec_cover(rest, k, r, ds, hk, kept_rest(Th.Names.has(r, n), Bk.Def{n, T, v, o}, D.Defs.keep(rest, r), r, ds, c)))

# The loop
# --------

type Reached<-ds: Defs(), -ks: Names(), -m: Maybe<&2, Y.Seen>> is Data:
  Reached{r: Names(), e: {m == Some{Y.Seen{r, V.Marks.of(r)}} : Maybe<&2, Y.Seen>}, less: O.In(r, R.Of(ds, ks)), more: O.In(R.Of(ds, ks), r)}

def Go(+n: Nat, +todo: Names(), +out: Names(), +ds: Defs()) -> Maybe<&2, Y.Seen>:
  Y.Reach.go(n, Y.Reach{todo, Y.Seen{out, V.Marks.of(out)}}, Ix.refs(Y.Index.of(ds)))

def look(b: Bool, m: Found(), +ds: Defs(), +ks: Names(), +n: Nat, +k: Name(), +more: Names(), +out: Names(), +eb: {Th.Names.has(out, k) == b : Bool}, +em: {Spec(ds, k) == m : Found()},
  same: Cov([k], Join(more, out), ds) -> Reached<ds, ks, Go(n, more, out, ds)>, next: @+js: Names() -> {Th.Names.has(out, k) == False{} : Bool} -> {Spec(ds, k) == Some{js} : Found()} -> Reached<ds, ks, Go(n, Join(js, more), Con{k, out}, ds)>) ->
  Reached<ds, ks, Y.Reach.go(n, Y.Reach.if(b, m, k, more, Y.Seen{out, V.Marks.of(out)}), Ix.refs(Y.Index.of(ds)))>:
  match b m:
    case False{} Some{+js}:
      next(js, eb, em)
    case False{} None{}:
      same(K.and.i(R.Cover.one(k, Join(more, out), Ks(ds)), True{},
        (%Equal.sym(Bool, Th.Names.has(Ks(ds), k), False{}, spec_none(ds, k, em)) : {Bool.or(Th.Names.has(Join(more, out), k), Bool.not(_)) == True{} : Bool}; O.or_right(Th.Names.has(Join(more, out), k), True{}, {==})), {==}))
    case True{} Some{_}:
      same(K.and.i(R.Cover.one(k, Join(more, out), Ks(ds)), True{}, N.or.l(Th.Names.has(Join(more, out), k), Bool.not(Th.Names.has(Ks(ds), k)), join_has_r(more, out, k, eb)), {==}))
    case True{} None{}:
      same(K.and.i(R.Cover.one(k, Join(more, out), Ks(ds)), True{}, N.or.l(Th.Names.has(Join(more, out), k), Bool.not(Th.Names.has(Ks(ds), k)), join_has_r(more, out, k, eb)), {==}))

def first_cover(+k: Name(), +z: Names(), +ds: Defs(), g: Cov([k], z, ds)) -> Cov(Con{k, z}, z, ds):
  K.and.i(R.Cover.one(k, z, Ks(ds)), R.Cover(z, z, Ks(ds)), K.and.l(R.Cover.one(k, z, Ks(ds)), True{}, g), Pa.cover_sub(z, z, Ks(ds), O.in_self(z)))

def grown(+js: Names(), +more: Names(), +out: Names(), +k: Name()) -> O.In(Con{k, Join(more, out)}, Join(Join(js, more), Con{k, out})):
  +z = Join(Join(js, more), Con{k, out})
  K.and.i(Th.Names.has(z, k), Th.Names.within(Join(more, out), z), join_has_r(Join(js, more), Con{k, out}, k, N.or.l(Sd.Name.is_eq(k, k), Th.Names.has(out, k), Np.name.refl(k))),
    join_in(more, out, z, in_join_l(more, Join(js, more), Con{k, out}, in_join_r(more, js, more, O.in_self(more))), in_join_r(out, Join(js, more), Con{k, out}, O.in_more(out, out, k, O.in_self(out)))))

# todo and out have what ks and the defs out name, and all of it is in the part of ks
def go_reached(n: Nat, todo: Names(), +out: Names(), +ds: Defs(), +ks: Names(), +le: LeP(Nat.add(Len(todo), Left(ds, out)), n), +c: AllClosed(D.Defs.keep(ds, out), Join(todo, out), ds), +cv: Cov(ks, Join(todo, out), ds),
  +tr: Cov(todo, R.Of(ds, ks), ds), +or: O.In(out, R.Of(ds, ks))) -> Reached<ds, ks, Go(n, todo, out, ds)>:
  match n todo:
    case 0n Nil{}:
      Reached{out, {==}, or, Pa.closed_less(ds, ks, out, c, cv)}
    case 1n+_ Nil{}:
      Reached{out, {==}, or, Pa.closed_less(ds, ks, out, c, cv)}
    case 0n Con{k, more}:
      K.ff(Reached<ds, ks, Go(0n, Con{k, more}, out, ds)>, le)
    case 1n++m Con{+k, +more}:
      +r = R.Of(ds, ks)
      +refs = Ix.refs(Y.Index.of(ds))
      +z = Join(more, out)
      +trk = K.and.l(R.Cover.one(k, r, Ks(ds)), R.Cover(more, r, Ks(ds)), tr)
      +trm = K.and.r(R.Cover.one(k, r, Ks(ds)), R.Cover(more, r, Ks(ds)), tr)
      %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(out)), Th.Names.has(out, k), Ck.marks(out, k)) : Reached<ds, ks, Y.Reach.go(m, Y.Reach.if(_, Nm.Trie.get(Names(), k, refs), k, more, Y.Seen{out, V.Marks.of(out)}), refs)>
      %Equal.sym(Found(), Nm.Trie.get(Names(), k, refs), Spec(ds, k), spec_is(ds, k)) : Reached<ds, ks, Y.Reach.go(m, Y.Reach.if(Th.Names.has(out, k), _, k, more, Y.Seen{out, V.Marks.of(out)}), refs)>
      look(Th.Names.has(out, k), Spec(ds, k), ds, ks, m, k, more, out, {==}, {==},
        +g => go_reached(m, more, out, ds, ks, le,
          all_more(D.Defs.keep(ds, out), Con{k, z}, z, ds, first_cover(k, z, ds, g), c), cover_two(ks, Con{k, z}, z, ds, cv, first_cover(k, z, ds, g)), trm, or),
        +js => +hno => +sp => go_reached(m, Join(js, more), Con{k, out}, ds, ks,
          look_less(js, more, Left(ds, Con{k, out}), Left(ds, out), m, (%Equal.cong(Found(), Names(), q => Y.Refs.list(q), Spec(ds, k), Some{js}, sp) : LeP(Nat.add(Len(_), Left(ds, Con{k, out})), Left(ds, out)); left_step(ds, out, k, hno)), le),
          out_more(ds, out, k, Join(Join(js, more), Con{k, out}), ds,
            all_more(D.Defs.keep(ds, out), Con{k, z}, Join(Join(js, more), Con{k, out}), ds, Pa.cover_sub(Con{k, z}, Join(Join(js, more), Con{k, out}), Ks(ds), grown(js, more, out, k)), c),
            (%Equal.sym(Names(), Y.Refs.list(Spec(ds, k)), js, Equal.cong(Found(), Names(), q => Y.Refs.list(q), Spec(ds, k), Some{js}, sp)) : O.In(_, Join(Join(js, more), Con{k, out}));
             in_join_l(js, Join(js, more), Con{k, out}, in_join_l(js, js, more, O.in_self(js))))),
          cover_two(ks, Con{k, z}, Join(Join(js, more), Con{k, out}), ds, cv, Pa.cover_sub(Con{k, z}, Join(Join(js, more), Con{k, out}), Ks(ds), grown(js, more, out, k))),
          join_cover(js, more, r, ds, (%Equal.cong(Found(), Names(), q => Y.Refs.list(q), Spec(ds, k), Some{js}, sp) : Cov(_, r, ds); spec_cover(ds, k, r, ds, R.cover_in(k, r, Ks(ds), trk, spec_some(ds, k, js, sp)), R.names_closed(ds, ks))), trm),
          K.and.i(Th.Names.has(r, k), Th.Names.within(out, r), R.cover_in(k, r, Ks(ds), trk, spec_some(ds, k, js, sp)), or)))

def keep_none(xs: Defs()) -> {D.Defs.keep(xs, Nil{}) == Nil{} : Defs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      keep_none(rest)

def asked_cover(xs: Names(), +ks: Names(), +ds: Defs(), +h: O.In(xs, ks)) -> Cov(xs, R.Of(ds, ks), ds):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(R.Cover.one(k, R.Of(ds, ks), Ks(ds)), R.Cover(rest, R.Of(ds, ks), Ks(ds)),
        R.cover_if(Th.Names.has(Ks(ds), k), k, R.Of(ds, ks), Ks(ds), {==}, y => R.names_asked(ds, ks, k, K.and.l(Th.Names.has(ks, k), Th.Names.within(rest, ks), h), y)),
        asked_cover(rest, ks, ds, K.and.r(Th.Names.has(ks, k), Th.Names.within(rest, ks), h)))

def reach_open(x: Y.Index, +ks: Names()) -> {Y.Index.reach(x, ks) == Y.Reach.go(Nat.add(Len(ks), Ix.n(x)), Y.Reach{ks, Y.Seen{Nil{}, Nm.Trie.empty{}}}, Ix.refs(x)) : Maybe<&2, Y.Seen>}:
  match x:
    case Y.Index{_, _, _}:
      {==}

# Index.reach always gives names, and they are the names of the part
def reached(+ds: Defs(), +ks: Names()) -> Reached<ds, ks, Y.Index.reach(Y.Index.of(ds), ks)>:
  +n = Nat.add(Len(ks), Ix.n(Y.Index.of(ds)))
  %Equal.sym(Maybe<&2, Y.Seen>, Y.Index.reach(Y.Index.of(ds), ks), Go(n, ks, Nil{}, ds), reach_open(Y.Index.of(ds), ks)) : Reached<ds, ks, _>
  go_reached(n, ks, Nil{}, ds, ks, K.le.mono(Len(ks), Left(ds, Nil{}), Ix.n(Y.Index.of(ds)), left_first(ds)),
    (%Equal.sym(Defs(), D.Defs.keep(ds, Nil{}), Nil{}, keep_none(ds)) : AllClosed(_, Join(ks, Nil{}), ds); {==}),
    Pa.cover_sub(ks, Join(ks, Nil{}), Ks(ds), in_join_l(ks, ks, Nil{}, O.in_self(ks))), asked_cover(ks, ks, ds, O.in_self(ks)), {==})

# Lists with the same names keep the same defs
# --------------------------------------------

def same_if(p: Bool, q: Bool, pq: {p == True{} : Bool} -> {q == True{} : Bool}, qp: {q == True{} : Bool} -> {p == True{} : Bool}) -> {p == q : Bool}:
  match p q:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      Equal.sym(Bool, False{}, True{}, pq({==}))
    case False{} True{}:
      qp({==})

def keep_same(xs: Defs(), +a: Names(), +b: Names(), +h: O.In(a, b), +g: O.In(b, a)) -> {D.Defs.keep(xs, a) == D.Defs.keep(xs, b) : Defs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      Ck.keep_if(Th.Names.has(a, n), Th.Names.has(b, n), Bk.Def{n, T, v, o}, D.Defs.keep(rest, a), D.Defs.keep(rest, b), same_if(Th.Names.has(a, n), Th.Names.has(b, n), y => O.has_in(a, b, n, h, y), y => O.has_in(b, a, n, g, y)), keep_same(rest, a, b, h, g))

def in_two(a: Names(), +b: Names(), +c: Names(), +h: O.In(a, b), +g: O.In(b, c)) -> O.In(a, c):
  match a:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(c, k), Th.Names.within(rest, c), O.has_in(b, c, k, g, K.and.l(Th.Names.has(b, k), Th.Names.within(rest, b), h)), in_two(rest, b, c, K.and.r(Th.Names.has(b, k), Th.Names.within(rest, b), h), g))

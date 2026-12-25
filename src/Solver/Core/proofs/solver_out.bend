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
import ./solver_closed.bend as Cl
import ./solver_check.bend as Ck

# The names in a part that no def of the book has
# ===============================================
#
# With them, the names of a closed part hold all that its defs name; and they add no def to it.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def In(ks: Names(), js: Names()) -> Data:
  {Th.Names.within(ks, js) == True{} : Bool}

def Out.if(known: Bool, k: Name(), rest: Names()) -> Names():
  match known:
    case True{}:
      rest
    case False{}:
      Con{k, rest}

# rest, and before it the names in the term that are not in names
def Term.out(t: Bk.Term, +names: Nm.Trie<Bool>, rest: Names()) -> Names():
  match t:
    case Bk.Term.Ref{+k}:
      Out.if(Y.Marks.has(k, names), k, rest)
    case Bk.Term.Ann{+x0, +T0}:
      Term.out(x0, names, Term.out(T0, names, rest))
    case Bk.Term.Let{_, +x0, +f0}:
      Term.out(x0, names, Term.out(f0, names, rest))
    case Bk.Term.Typ{+q0}:
      Term.out(q0, names, rest)
    case Bk.Term.Min{+a0, +b0}:
      Term.out(a0, names, Term.out(b0, names, rest))
    case Bk.Term.All{_, +A0, +B0}:
      Term.out(A0, names, Term.out(B0, names, rest))
    case Bk.Term.Lam{_, +f0}:
      Term.out(f0, names, rest)
    case Bk.Term.App{_, +f0, +x0}:
      Term.out(f0, names, Term.out(x0, names, rest))
    case Bk.Term.Sig{_, +A0, +B0}:
      Term.out(A0, names, Term.out(B0, names, rest))
    case Bk.Term.Tup{_, +a0, +b0}:
      Term.out(a0, names, Term.out(b0, names, rest))
    case Bk.Term.Prj{+h0}:
      Term.out(h0, names, rest)
    case Bk.Term.Mat{_, +h0, +m0}:
      Term.out(h0, names, Term.out(m0, names, rest))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      Term.out(a0, names, Term.out(b0, names, Term.out(T0, names, rest)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      Term.out(e0, names, Term.out(P0, names, Term.out(f0, names, rest)))
    case _:
      rest

def Defs.out(ds: Defs(), +names: Nm.Trie<Bool>, rest: Names()) -> Names():
  match ds:
    case Nil{}:
      rest
    case Con{Bk.Def{_, T, v, _}, more}:
      Term.out(T, names, Term.out(v, names, Defs.out(more, names, rest)))

# Lists that hold lists
# ---------------------

def if_tail(known: Bool, +k: Name(), +rest: Names(), +js: Names(), h: In(Out.if(known, k, rest), js)) -> In(rest, js):
  match known:
    case True{}:
      h
    case False{}:
      K.and.r(Th.Names.has(js, k), Th.Names.within(rest, js), h)

def tail(t: Bk.Term, +names: Nm.Trie<Bool>, +rest: Names(), +js: Names(), h: In(Term.out(t, names, rest), js)) -> In(rest, js):
  match t:
    case Bk.Term.Ref{+k}:
      if_tail(Y.Marks.has(k, names), k, rest, js, h)
    case Bk.Term.Ann{+x0, +T0}:
      tail(T0, names, rest, js, tail(x0, names, Term.out(T0, names, rest), js, h))
    case Bk.Term.Let{_, +x0, +f0}:
      tail(f0, names, rest, js, tail(x0, names, Term.out(f0, names, rest), js, h))
    case Bk.Term.Typ{+q0}:
      tail(q0, names, rest, js, h)
    case Bk.Term.Min{+a0, +b0}:
      tail(b0, names, rest, js, tail(a0, names, Term.out(b0, names, rest), js, h))
    case Bk.Term.All{_, +A0, +B0}:
      tail(B0, names, rest, js, tail(A0, names, Term.out(B0, names, rest), js, h))
    case Bk.Term.Lam{_, +f0}:
      tail(f0, names, rest, js, h)
    case Bk.Term.App{_, +f0, +x0}:
      tail(x0, names, rest, js, tail(f0, names, Term.out(x0, names, rest), js, h))
    case Bk.Term.Sig{_, +A0, +B0}:
      tail(B0, names, rest, js, tail(A0, names, Term.out(B0, names, rest), js, h))
    case Bk.Term.Tup{_, +a0, +b0}:
      tail(b0, names, rest, js, tail(a0, names, Term.out(b0, names, rest), js, h))
    case Bk.Term.Prj{+h0}:
      tail(h0, names, rest, js, h)
    case Bk.Term.Mat{_, +h0, +m0}:
      tail(m0, names, rest, js, tail(h0, names, Term.out(m0, names, rest), js, h))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      tail(T0, names, rest, js, tail(b0, names, Term.out(T0, names, rest), js, tail(a0, names, Term.out(b0, names, Term.out(T0, names, rest)), js, h)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      tail(f0, names, rest, js, tail(P0, names, Term.out(f0, names, rest), js, tail(e0, names, Term.out(P0, names, Term.out(f0, names, rest)), js, h)))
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

def defs_tail(ds: Defs(), +names: Nm.Trie<Bool>, +rest: Names(), +js: Names(), h: In(Defs.out(ds, names, rest), js)) -> In(rest, js):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{_, +T, +v, _}, +more}:
      defs_tail(more, names, rest, js, tail(v, names, Defs.out(more, names, rest), js, tail(T, names, Term.out(v, names, Defs.out(more, names, rest)), js, h)))

def or_right(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def has_in_if(b: Bool, -more: Names(), +js: Names(), +j: Name(), +k: Name(), +eb: {Sd.Name.is_eq(j, k) == b : Bool}, hj: {Th.Names.has(js, j) == True{} : Bool}, e: {Bool.or(b, Th.Names.has(more, k)) == True{} : Bool},
  go: {Th.Names.has(more, k) == True{} : Bool} -> {Th.Names.has(js, k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, eb) : {Th.Names.has(js, _) == True{} : Bool}
      hj
    case False{}:
      go(e)

def has_in(ks: Names(), +js: Names(), +k: Name(), +h: In(ks, js), e: {Th.Names.has(ks, k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match ks:
    case Nil{}:
      K.ff({Th.Names.has(js, k) == True{} : Bool}, e)
    case Con{+j, +more}:
      has_in_if(Sd.Name.is_eq(j, k), more, js, j, k, {==}, K.and.l(Th.Names.has(js, j), Th.Names.within(more, js), h), e, y => has_in(more, js, k, K.and.r(Th.Names.has(js, j), Th.Names.within(more, js), h), y))

# one more name in the list that holds the other one
def in_more(ks: Names(), +js: Names(), +j: Name(), +h: In(ks, js)) -> In(ks, Con{j, js}):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +more}:
      K.and.i(Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(js, k)), Th.Names.within(more, Con{j, js}),
        or_right(Sd.Name.is_eq(j, k), Th.Names.has(js, k), K.and.l(Th.Names.has(js, k), Th.Names.within(more, js), h)), in_more(more, js, j, K.and.r(Th.Names.has(js, k), Th.Names.within(more, js), h)))

def in_self(ks: Names()) -> In(ks, ks):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +more}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Bool.and(Bool.or(_, Th.Names.has(more, k)), Th.Names.within(more, Con{k, more})) == True{} : Bool}
      in_more(more, more, k, in_self(more))

# A closed term
# -------------

def ref_if(a: Bool, b: Bool, +k: Name(), +ks: Names(), +rest: Names(), +js: Names(), +hk: In(ks, js), ea: {Th.Names.has(ks, k) == a : Bool}, c: {Bool.or(a, Bool.not(b)) == True{} : Bool}, h: In(Out.if(b, k, rest), js)) -> {Th.Names.has(js, k) == True{} : Bool}:
  match a b:
    case True{} _:
      has_in(ks, js, k, hk, ea)
    case False{} True{}:
      K.ff({Th.Names.has(js, k) == True{} : Bool}, c)
    case False{} False{}:
      K.and.l(Th.Names.has(js, k), Th.Names.within(rest, js), h)

def within(t: Bk.Term, +ks: Names(), +names: Nm.Trie<Bool>, +rest: Names(), +js: Names(), +hk: In(ks, js), +c: {Cl.Term.closed(t, V.Marks.of(ks), names) == True{} : Bool}, +h: In(Term.out(t, names, rest), js)) -> {Sl.Term.within(t, js) == True{} : Bool}:
  match t:
    case Bk.Term.Ref{+k}:
      ref_if(Th.Names.has(ks, k), Y.Marks.has(k, names), k, ks, rest, js, hk, {==}, (%Ck.marks(ks, k) : {Bool.or(_, Bool.not(Y.Marks.has(k, names))) == True{} : Bool}; c), h)
    case Bk.Term.Ann{+x0, +T0}:
      K.and.i(Sl.Term.within(x0, js), Sl.Term.within(T0, js),
        within(x0, ks, names, Term.out(T0, names, rest), js, hk, K.and.l(Cl.Term.closed(x0, V.Marks.of(ks), names), Cl.Term.closed(T0, V.Marks.of(ks), names), c), h),
        within(T0, ks, names, rest, js, hk, K.and.r(Cl.Term.closed(x0, V.Marks.of(ks), names), Cl.Term.closed(T0, V.Marks.of(ks), names), c), tail(x0, names, Term.out(T0, names, rest), js, h)))
    case Bk.Term.Let{_, +x0, +f0}:
      K.and.i(Sl.Term.within(x0, js), Sl.Term.within(f0, js),
        within(x0, ks, names, Term.out(f0, names, rest), js, hk, K.and.l(Cl.Term.closed(x0, V.Marks.of(ks), names), Cl.Term.closed(f0, V.Marks.of(ks), names), c), h),
        within(f0, ks, names, rest, js, hk, K.and.r(Cl.Term.closed(x0, V.Marks.of(ks), names), Cl.Term.closed(f0, V.Marks.of(ks), names), c), tail(x0, names, Term.out(f0, names, rest), js, h)))
    case Bk.Term.Typ{+q0}:
      within(q0, ks, names, rest, js, hk, c, h)
    case Bk.Term.Min{+a0, +b0}:
      K.and.i(Sl.Term.within(a0, js), Sl.Term.within(b0, js),
        within(a0, ks, names, Term.out(b0, names, rest), js, hk, K.and.l(Cl.Term.closed(a0, V.Marks.of(ks), names), Cl.Term.closed(b0, V.Marks.of(ks), names), c), h),
        within(b0, ks, names, rest, js, hk, K.and.r(Cl.Term.closed(a0, V.Marks.of(ks), names), Cl.Term.closed(b0, V.Marks.of(ks), names), c), tail(a0, names, Term.out(b0, names, rest), js, h)))
    case Bk.Term.All{_, +A0, +B0}:
      K.and.i(Sl.Term.within(A0, js), Sl.Term.within(B0, js),
        within(A0, ks, names, Term.out(B0, names, rest), js, hk, K.and.l(Cl.Term.closed(A0, V.Marks.of(ks), names), Cl.Term.closed(B0, V.Marks.of(ks), names), c), h),
        within(B0, ks, names, rest, js, hk, K.and.r(Cl.Term.closed(A0, V.Marks.of(ks), names), Cl.Term.closed(B0, V.Marks.of(ks), names), c), tail(A0, names, Term.out(B0, names, rest), js, h)))
    case Bk.Term.Lam{_, +f0}:
      within(f0, ks, names, rest, js, hk, c, h)
    case Bk.Term.App{_, +f0, +x0}:
      K.and.i(Sl.Term.within(f0, js), Sl.Term.within(x0, js),
        within(f0, ks, names, Term.out(x0, names, rest), js, hk, K.and.l(Cl.Term.closed(f0, V.Marks.of(ks), names), Cl.Term.closed(x0, V.Marks.of(ks), names), c), h),
        within(x0, ks, names, rest, js, hk, K.and.r(Cl.Term.closed(f0, V.Marks.of(ks), names), Cl.Term.closed(x0, V.Marks.of(ks), names), c), tail(f0, names, Term.out(x0, names, rest), js, h)))
    case Bk.Term.Sig{_, +A0, +B0}:
      K.and.i(Sl.Term.within(A0, js), Sl.Term.within(B0, js),
        within(A0, ks, names, Term.out(B0, names, rest), js, hk, K.and.l(Cl.Term.closed(A0, V.Marks.of(ks), names), Cl.Term.closed(B0, V.Marks.of(ks), names), c), h),
        within(B0, ks, names, rest, js, hk, K.and.r(Cl.Term.closed(A0, V.Marks.of(ks), names), Cl.Term.closed(B0, V.Marks.of(ks), names), c), tail(A0, names, Term.out(B0, names, rest), js, h)))
    case Bk.Term.Tup{_, +a0, +b0}:
      K.and.i(Sl.Term.within(a0, js), Sl.Term.within(b0, js),
        within(a0, ks, names, Term.out(b0, names, rest), js, hk, K.and.l(Cl.Term.closed(a0, V.Marks.of(ks), names), Cl.Term.closed(b0, V.Marks.of(ks), names), c), h),
        within(b0, ks, names, rest, js, hk, K.and.r(Cl.Term.closed(a0, V.Marks.of(ks), names), Cl.Term.closed(b0, V.Marks.of(ks), names), c), tail(a0, names, Term.out(b0, names, rest), js, h)))
    case Bk.Term.Prj{+h0}:
      within(h0, ks, names, rest, js, hk, c, h)
    case Bk.Term.Mat{_, +h0, +m0}:
      K.and.i(Sl.Term.within(h0, js), Sl.Term.within(m0, js),
        within(h0, ks, names, Term.out(m0, names, rest), js, hk, K.and.l(Cl.Term.closed(h0, V.Marks.of(ks), names), Cl.Term.closed(m0, V.Marks.of(ks), names), c), h),
        within(m0, ks, names, rest, js, hk, K.and.r(Cl.Term.closed(h0, V.Marks.of(ks), names), Cl.Term.closed(m0, V.Marks.of(ks), names), c), tail(h0, names, Term.out(m0, names, rest), js, h)))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      K.and.i(Bool.and(Sl.Term.within(a0, js), Sl.Term.within(b0, js)), Sl.Term.within(T0, js), K.and.i(Sl.Term.within(a0, js), Sl.Term.within(b0, js),
        within(a0, ks, names, Term.out(b0, names, Term.out(T0, names, rest)), js, hk, K.and.l(Cl.Term.closed(a0, V.Marks.of(ks), names), Bool.and(Cl.Term.closed(b0, V.Marks.of(ks), names), Cl.Term.closed(T0, V.Marks.of(ks), names)), c), h),
        within(b0, ks, names, Term.out(T0, names, rest), js, hk, K.and.l(Cl.Term.closed(b0, V.Marks.of(ks), names), Cl.Term.closed(T0, V.Marks.of(ks), names), K.and.r(Cl.Term.closed(a0, V.Marks.of(ks), names), Bool.and(Cl.Term.closed(b0, V.Marks.of(ks), names), Cl.Term.closed(T0, V.Marks.of(ks), names)), c)), tail(a0, names, Term.out(b0, names, Term.out(T0, names, rest)), js, h))),
        within(T0, ks, names, rest, js, hk, K.and.r(Cl.Term.closed(b0, V.Marks.of(ks), names), Cl.Term.closed(T0, V.Marks.of(ks), names), K.and.r(Cl.Term.closed(a0, V.Marks.of(ks), names), Bool.and(Cl.Term.closed(b0, V.Marks.of(ks), names), Cl.Term.closed(T0, V.Marks.of(ks), names)), c)), tail(b0, names, Term.out(T0, names, rest), js, tail(a0, names, Term.out(b0, names, Term.out(T0, names, rest)), js, h))))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      K.and.i(Bool.and(Sl.Term.within(e0, js), Sl.Term.within(P0, js)), Sl.Term.within(f0, js), K.and.i(Sl.Term.within(e0, js), Sl.Term.within(P0, js),
        within(e0, ks, names, Term.out(P0, names, Term.out(f0, names, rest)), js, hk, K.and.l(Cl.Term.closed(e0, V.Marks.of(ks), names), Bool.and(Cl.Term.closed(P0, V.Marks.of(ks), names), Cl.Term.closed(f0, V.Marks.of(ks), names)), c), h),
        within(P0, ks, names, Term.out(f0, names, rest), js, hk, K.and.l(Cl.Term.closed(P0, V.Marks.of(ks), names), Cl.Term.closed(f0, V.Marks.of(ks), names), K.and.r(Cl.Term.closed(e0, V.Marks.of(ks), names), Bool.and(Cl.Term.closed(P0, V.Marks.of(ks), names), Cl.Term.closed(f0, V.Marks.of(ks), names)), c)), tail(e0, names, Term.out(P0, names, Term.out(f0, names, rest)), js, h))),
        within(f0, ks, names, rest, js, hk, K.and.r(Cl.Term.closed(P0, V.Marks.of(ks), names), Cl.Term.closed(f0, V.Marks.of(ks), names), K.and.r(Cl.Term.closed(e0, V.Marks.of(ks), names), Bool.and(Cl.Term.closed(P0, V.Marks.of(ks), names), Cl.Term.closed(f0, V.Marks.of(ks), names)), c)), tail(P0, names, Term.out(f0, names, rest), js, tail(e0, names, Term.out(P0, names, Term.out(f0, names, rest)), js, h))))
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

def defs_within(ds: Defs(), +ks: Names(), +names: Nm.Trie<Bool>, +rest: Names(), +js: Names(), +hk: In(ks, js), +c: {Cl.Defs.closed(ds, V.Marks.of(ks), names) == True{} : Bool}, +h: In(Defs.out(ds, names, rest), js)) -> {Sl.Defs.within(ds, js) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T, +v, _}, +more}:
      K.and.i(Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)), Sl.Defs.within(more, js),
        K.and.i(Sl.Term.within(T, js), Sl.Term.within(v, js),
          within(T, ks, names, Term.out(v, names, Defs.out(more, names, rest)), js, hk, K.and.l(Cl.Term.closed(T, V.Marks.of(ks), names), Bool.and(Cl.Term.closed(v, V.Marks.of(ks), names), Cl.Defs.closed(more, V.Marks.of(ks), names)), c), h),
          within(v, ks, names, Defs.out(more, names, rest), js, hk, K.and.l(Cl.Term.closed(v, V.Marks.of(ks), names), Cl.Defs.closed(more, V.Marks.of(ks), names), K.and.r(Cl.Term.closed(T, V.Marks.of(ks), names), Bool.and(Cl.Term.closed(v, V.Marks.of(ks), names), Cl.Defs.closed(more, V.Marks.of(ks), names)), c)), tail(T, names, Term.out(v, names, Defs.out(more, names, rest)), js, h))),
        defs_within(more, ks, names, rest, js, hk, K.and.r(Cl.Term.closed(v, V.Marks.of(ks), names), Cl.Defs.closed(more, V.Marks.of(ks), names), K.and.r(Cl.Term.closed(T, V.Marks.of(ks), names), Bool.and(Cl.Term.closed(v, V.Marks.of(ks), names), Cl.Defs.closed(more, V.Marks.of(ks), names)), c)),
          tail(v, names, Defs.out(more, names, rest), js, tail(T, names, Term.out(v, names, Defs.out(more, names, rest)), js, h))))

# They add no def
# ---------------

def apart_if(b: Bool, +k: Name(), +n: Name(), +names: Nm.Trie<Bool>, +e: {Sd.Name.is_eq(k, n) == b : Bool}, hn: {Y.Marks.has(n, names) == True{} : Bool}, hk: {Y.Marks.has(k, names) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, Y.Marks.has(k, names), False{}, (%Equal.sym(Name(), k, n, Np.name.eq(k, n, e)) : {True{} == Y.Marks.has(_, names) : Bool}; Equal.sym(Bool, Y.Marks.has(n, names), True{}, hn)), hk)
    case False{}:
      {==}

def ref_same(b: Bool, +k: Name(), +n: Name(), +names: Nm.Trie<Bool>, +rest: Names(), hn: {Y.Marks.has(n, names) == True{} : Bool}, eb: {Y.Marks.has(k, names) == b : Bool}) -> {Th.Names.has(Out.if(b, k, rest), n) == Th.Names.has(rest, n) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, n), False{}, apart_if(Sd.Name.is_eq(k, n), k, n, names, {==}, hn, eb)) : {Bool.or(_, Th.Names.has(rest, n)) == Th.Names.has(rest, n) : Bool}
      {==}

# a name that is in names is in the list only when it was there before
def same(t: Bk.Term, +names: Nm.Trie<Bool>, +rest: Names(), +n: Name(), +hn: {Y.Marks.has(n, names) == True{} : Bool}) -> {Th.Names.has(Term.out(t, names, rest), n) == Th.Names.has(rest, n) : Bool}:
  match t:
    case Bk.Term.Ref{+k}:
      ref_same(Y.Marks.has(k, names), k, n, names, rest, hn, {==})
    case Bk.Term.Ann{+x0, +T0}:
      Equal.trans(Bool, Th.Names.has(Term.out(x0, names, Term.out(T0, names, rest)), n), Th.Names.has(Term.out(T0, names, rest), n), Th.Names.has(rest, n),
        same(x0, names, Term.out(T0, names, rest), n, hn), same(T0, names, rest, n, hn))
    case Bk.Term.Let{_, +x0, +f0}:
      Equal.trans(Bool, Th.Names.has(Term.out(x0, names, Term.out(f0, names, rest)), n), Th.Names.has(Term.out(f0, names, rest), n), Th.Names.has(rest, n),
        same(x0, names, Term.out(f0, names, rest), n, hn), same(f0, names, rest, n, hn))
    case Bk.Term.Typ{+q0}:
      same(q0, names, rest, n, hn)
    case Bk.Term.Min{+a0, +b0}:
      Equal.trans(Bool, Th.Names.has(Term.out(a0, names, Term.out(b0, names, rest)), n), Th.Names.has(Term.out(b0, names, rest), n), Th.Names.has(rest, n),
        same(a0, names, Term.out(b0, names, rest), n, hn), same(b0, names, rest, n, hn))
    case Bk.Term.All{_, +A0, +B0}:
      Equal.trans(Bool, Th.Names.has(Term.out(A0, names, Term.out(B0, names, rest)), n), Th.Names.has(Term.out(B0, names, rest), n), Th.Names.has(rest, n),
        same(A0, names, Term.out(B0, names, rest), n, hn), same(B0, names, rest, n, hn))
    case Bk.Term.Lam{_, +f0}:
      same(f0, names, rest, n, hn)
    case Bk.Term.App{_, +f0, +x0}:
      Equal.trans(Bool, Th.Names.has(Term.out(f0, names, Term.out(x0, names, rest)), n), Th.Names.has(Term.out(x0, names, rest), n), Th.Names.has(rest, n),
        same(f0, names, Term.out(x0, names, rest), n, hn), same(x0, names, rest, n, hn))
    case Bk.Term.Sig{_, +A0, +B0}:
      Equal.trans(Bool, Th.Names.has(Term.out(A0, names, Term.out(B0, names, rest)), n), Th.Names.has(Term.out(B0, names, rest), n), Th.Names.has(rest, n),
        same(A0, names, Term.out(B0, names, rest), n, hn), same(B0, names, rest, n, hn))
    case Bk.Term.Tup{_, +a0, +b0}:
      Equal.trans(Bool, Th.Names.has(Term.out(a0, names, Term.out(b0, names, rest)), n), Th.Names.has(Term.out(b0, names, rest), n), Th.Names.has(rest, n),
        same(a0, names, Term.out(b0, names, rest), n, hn), same(b0, names, rest, n, hn))
    case Bk.Term.Prj{+h0}:
      same(h0, names, rest, n, hn)
    case Bk.Term.Mat{_, +h0, +m0}:
      Equal.trans(Bool, Th.Names.has(Term.out(h0, names, Term.out(m0, names, rest)), n), Th.Names.has(Term.out(m0, names, rest), n), Th.Names.has(rest, n),
        same(h0, names, Term.out(m0, names, rest), n, hn), same(m0, names, rest, n, hn))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      Equal.trans(Bool, Th.Names.has(Term.out(a0, names, Term.out(b0, names, Term.out(T0, names, rest))), n), Th.Names.has(Term.out(b0, names, Term.out(T0, names, rest)), n), Th.Names.has(rest, n),
        same(a0, names, Term.out(b0, names, Term.out(T0, names, rest)), n, hn), Equal.trans(Bool, Th.Names.has(Term.out(b0, names, Term.out(T0, names, rest)), n), Th.Names.has(Term.out(T0, names, rest), n), Th.Names.has(rest, n),
        same(b0, names, Term.out(T0, names, rest), n, hn), same(T0, names, rest, n, hn)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      Equal.trans(Bool, Th.Names.has(Term.out(e0, names, Term.out(P0, names, Term.out(f0, names, rest))), n), Th.Names.has(Term.out(P0, names, Term.out(f0, names, rest)), n), Th.Names.has(rest, n),
        same(e0, names, Term.out(P0, names, Term.out(f0, names, rest)), n, hn), Equal.trans(Bool, Th.Names.has(Term.out(P0, names, Term.out(f0, names, rest)), n), Th.Names.has(Term.out(f0, names, rest), n), Th.Names.has(rest, n),
        same(P0, names, Term.out(f0, names, rest), n, hn), same(f0, names, rest, n, hn)))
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

def defs_same(ds: Defs(), +names: Nm.Trie<Bool>, +rest: Names(), +n: Name(), +hn: {Y.Marks.has(n, names) == True{} : Bool}) -> {Th.Names.has(Defs.out(ds, names, rest), n) == Th.Names.has(rest, n) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T, +v, _}, +more}:
      Equal.trans(Bool, Th.Names.has(Term.out(T, names, Term.out(v, names, Defs.out(more, names, rest))), n), Th.Names.has(Term.out(v, names, Defs.out(more, names, rest)), n), Th.Names.has(rest, n),
        same(T, names, Term.out(v, names, Defs.out(more, names, rest)), n, hn),
        Equal.trans(Bool, Th.Names.has(Term.out(v, names, Defs.out(more, names, rest)), n), Th.Names.has(Defs.out(more, names, rest), n), Th.Names.has(rest, n),
          same(v, names, Defs.out(more, names, rest), n, hn), defs_same(more, names, rest, n, hn)))

# each def has a name of names
def Marked(ds: Defs(), +names: Nm.Trie<Bool>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, _, _, _}, more}:
      Sp.And<{Y.Marks.has(k, names) == True{} : Bool}, Marked(more, names)>

# the part of bs is the same with the names in ds that are not in names
def keep_same(bs: Defs(), +ds: Defs(), +names: Nm.Trie<Bool>, +ks: Names(), h: Marked(bs, names)) -> {D.Defs.keep(bs, Defs.out(ds, names, ks)) == D.Defs.keep(bs, ks) : Defs()}:
  match bs h:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, T, v, o}, +more} Sp.And{+a, b}:
      Ck.keep_if(Th.Names.has(Defs.out(ds, names, ks), k), Th.Names.has(ks, k), Bk.Def{k, T, v, o}, D.Defs.keep(more, Defs.out(ds, names, ks)), D.Defs.keep(more, ks), defs_same(ds, names, ks, k, a), keep_same(more, ds, names, ks, b))

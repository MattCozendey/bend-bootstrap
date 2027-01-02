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
import ../../../Shared/proofs/split.bend as By
import ../../../Theory/swaps.bend as Sw
import ./refs.bend as Rf
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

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
# rest, and before it the names of ks that are not in names
def Outs(ks: Names(), +names: Nm.Trie<Bool>, rest: Names()) -> Names():
  match ks:
    case Nil{}:
      rest
    case Con{+k, more}:
      Out.if(Y.Marks.has(k, names), k, Outs(more, names, rest))

def Term.out(+t: Bk.Term, +names: Nm.Trie<Bool>, rest: Names()) -> Names():
  Outs(Sw.Term.refs(t, Nil{}), names, rest)

def Defs.out(ds: Defs(), +names: Nm.Trie<Bool>, rest: Names()) -> Names():
  match ds:
    case Nil{}:
      rest
    case Con{Bk.Def{_, T, v, _}, more}:
      Term.out(T, names, Term.out(v, names, Defs.out(more, names, rest)))

def outs_tail(ks: Names(), +names: Nm.Trie<Bool>, +rest: Names(), +js: Names(), h: In(Outs(ks, names, rest), js)) -> In(rest, js):
  match ks:
    case Nil{}:
      h
    case Con{+k, +more}:
      -t1 = Outs(more, names, rest)
      outs_tail(more, names, rest, js, By.bool(Y.Marks.has(k, names), b => In(Out.if(b, k, t1), js) -> In(t1, js), h2 => h2, h2 => K.and.r(Th.Names.has(js, k), Th.Names.within(t1, js), h2))(h))

def tail(+t: Bk.Term, +names: Nm.Trie<Bool>, +rest: Names(), +js: Names(), h: In(Term.out(t, names, rest), js)) -> In(rest, js):
  outs_tail(Sw.Term.refs(t, Nil{}), names, rest, js, h)

def defs_tail(ds: Defs(), +names: Nm.Trie<Bool>, +rest: Names(), +js: Names(), h: In(Defs.out(ds, names, rest), js)) -> In(rest, js):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{_, +T, +v, _}, +more}:
      defs_tail(more, names, rest, js, tail(v, names, Defs.out(more, names, rest), js, tail(T, names, Term.out(v, names, Defs.out(more, names, rest)), js, h)))

def has_in_if(b: Bool, -more: Names(), +js: Names(), +j: Name(), +k: Name(), +eb: {Sd.Name.is_eq(j, k) == b : Bool}, hj: {Th.Names.has(js, j) == True{} : Bool}, e: {Bool.or(b, Th.Names.has(more, k)) == True{} : Bool},
  go: {Th.Names.has(more, k) == True{} : Bool} -> {Th.Names.has(js, k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, eb) : {Th.Names.has(js, _) == b : Bool}
      hj
    case False{}:
      go(e)
def has_in(ks: Names(), +js: Names(), +k: Name(), +h: In(ks, js), e: {Th.Names.has(ks, k) == True{} : Bool}) -> {Th.Names.has(js, k) == True{} : Bool}:
  match ks:
    case Nil{}:
      K.ff({Th.Names.has(js, k) == True{} : Bool}, e)
    case Con{+j, +more}:
      has_in_if(Sd.Name.is_eq(j, k), more, js, j, k, {==}, K.and.l(Th.Names.has(js, j), Th.Names.within(more, js), h), e, y => has_in(more, js, k, K.and.r(Th.Names.has(js, j), Th.Names.within(more, js), h), y))

def or_right(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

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
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Bool.and(Bool.or(_, Th.Names.has(more, k)), Th.Names.within(more, ks)) == True{} : Bool}
      in_more(more, more, k, in_self(more))

# a closed name that a def has is in the set
def closed_in(+ks: Names(), +names: Nm.Trie<Bool>, +k: Name(), c: K.Yes(Cl.Name.is_closed(k, V.Marks.of(ks), names)), +h: K.Yes(Y.Marks.has(k, names))) -> K.Yes(Th.Names.has(ks, k)):
  By.bool(Th.Names.has(ks, k), a => K.Yes(Bool.or(a, Bool.not(True{}))) -> K.Yes(a), _ => {==}, e => e)((%h : K.Yes(Bool.or(Th.Names.has(ks, k), Bool.not(_))); %Ck.marks(ks, k) : K.Yes(Bool.or(_, Bool.not(Y.Marks.has(k, names)))); c))

def outs_has(ns: Names(), +names: Nm.Trie<Bool>, +rest: Names(), +js: Names(), +k: Name(), +hn: K.No(Y.Marks.has(k, names)), +h: In(Outs(ns, names, rest), js), o: Rf.Has(ns, k)) -> K.Yes(Th.Names.has(js, k)):
  match ns:
    case Nil{}:
      K.ff(K.Yes(Th.Names.has(js, k)), o)
    case Con{+j, +more}:
      -t1 = Outs(more, names, rest)
      By.bool.of(Sd.Name.is_eq(j, k), b => K.Yes(Te.or.of2(b, more, k)) -> K.Yes(Th.Names.has(js, k)), e => _ => K.and.l(Th.Names.has(js, k), Th.Names.within(t1, js), (%hn : In(Out.if(_, k, t1), js); (%Np.name.eq(j, k, e) : In(Out.if(Y.Marks.has(_, names), _, t1), js); h))),
        _ => o2 => outs_has(more, names, rest, js, k, hn, By.bool(Y.Marks.has(j, names), b => In(Out.if(b, j, t1), js) -> In(t1, js), h2 => h2, h2 => K.and.r(Th.Names.has(js, j), Th.Names.within(t1, js), h2))(h), o2))(o)

def within(+t: Bk.Term, +ks: Names(), +names: Nm.Trie<Bool>, +rest: Names(), +js: Names(), +hk: In(ks, js), +c: K.Yes(Cl.Term.closed(t, V.Marks.of(ks), names)), +h: In(Term.out(t, names, rest), js)) -> K.Yes(Sl.Term.within(t, js)):
  Rf.every(t, Rf.Test.list{js}, +k => +o => By.bool.of(Y.Marks.has(k, names), b => K.Yes(Th.Names.has(js, k)), +e => has_in(ks, js, k, hk, closed_in(ks, names, k, Rf.has(t, Rf.Test.closed{V.Marks.of(ks), names}, c, k, o), e)), e => outs_has(Sw.Term.refs(t, Nil{}), names, rest, js, k, e, h, o)))

def defs_within(ds: Defs(), +ks: Names(), +names: Nm.Trie<Bool>, +rest: Names(), +js: Names(), +hk: In(ks, js), +c: K.Yes(Cl.Defs.closed(ds, V.Marks.of(ks), names)), +h: In(Defs.out(ds, names, rest), js)) -> K.Yes(Sl.Defs.within(ds, js)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T, +v, _}, +more}:
      +t3 = V.Marks.of(ks)
      +t6 = Cl.Term.closed(T, t3, names)
      +t5 = Cl.Term.closed(v, t3, names)
      -t4 = Cl.Defs.closed(more, t3, names)
      +t2 = Defs.out(more, names, rest)
      +t7 = tail(T, names, Term.out(v, names, t2), js, h)
      -t1 = Bool.and(t5, t4)
      K.and.i(Te.and.within(T, js, v), Sl.Defs.within(more, js),
        K.and.i(Sl.Term.within(T, js), Sl.Term.within(v, js),
          within(T, ks, names, Term.out(v, names, t2), js, hk, K.and.l(t6, t1, c), h),
          within(v, ks, names, t2, js, hk, K.and.l(t5, t4, K.and.r(t6, t1, c)), t7)),
        defs_within(more, ks, names, rest, js, hk, K.and.r(t5, t4, K.and.r(t6, t1, c)),
          tail(v, names, t2, js, t7)))

# a name that is in names is in the list only when it was there before
def outs_same(ks: Names(), +names: Nm.Trie<Bool>, +rest: Names(), +n: Name(), +hn: K.Yes(Y.Marks.has(n, names))) -> {Th.Names.has(Outs(ks, names, rest), n) == Th.Names.has(rest, n) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +more}:
      -t2 = Outs(more, names, rest)
      -t1 = Th.Names.has(t2, n)
      %outs_same(more, names, rest, n, hn) : {Th.Names.has(Out.if(Y.Marks.has(k, names), k, t2), n) == _ : Bool}
      By.bool.of(Y.Marks.has(k, names), b => {Th.Names.has(Out.if(b, k, t2), n) == t1 : Bool}, _ => {==}, +eb =>
        By.bool.of(Sd.Name.is_eq(k, n), b => {Bool.or(b, t1) == t1 : Bool}, e => Rf.true_no({True{} == t1 : Bool}, Y.Marks.has(k, names), eb, (%Equal.sym(Name(), k, n, Np.name.eq(k, n, e)) : K.Yes(Y.Marks.has(_, names)); hn)), _ => {==}))

def same(+t: Bk.Term, +names: Nm.Trie<Bool>, +rest: Names(), +n: Name(), +hn: K.Yes(Y.Marks.has(n, names))) -> {Th.Names.has(Term.out(t, names, rest), n) == Th.Names.has(rest, n) : Bool}:
  outs_same(Sw.Term.refs(t, Nil{}), names, rest, n, hn)

def defs_same(ds: Defs(), +names: Nm.Trie<Bool>, +rest: Names(), +n: Name(), +hn: K.Yes(Y.Marks.has(n, names))) -> {Th.Names.has(Defs.out(ds, names, rest), n) == Th.Names.has(rest, n) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T, +v, _}, +more}:
      +t1 = Term.out(v, names, Defs.out(more, names, rest))
      %defs_same(more, names, rest, n, hn) : {Th.Names.has(Term.out(T, names, t1), n) == _ : Bool}
      %same(v, names, Defs.out(more, names, rest), n, hn) : {Th.Names.has(Term.out(T, names, t1), n) == _ : Bool}
      same(T, names, t1, n, hn)

# each def has a name of names
def Marked(ds: Defs(), +names: Nm.Trie<Bool>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, _, _, _}, more}:
      Sp.And<K.Yes(Y.Marks.has(k, names)), Marked(more, names)>

# the part of bs is the same with the names in ds that are not in names
def keep_same(bs: Defs(), +ds: Defs(), +names: Nm.Trie<Bool>, +ks: Names(), h: Marked(bs, names)) -> {D.Defs.keep(bs, Defs.out(ds, names, ks)) == D.Defs.keep(bs, ks) : Defs()}:
  match bs h:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, T, v, o}, +more} Sp.And{+a, b}:
      Ck.keep_if(Th.Names.has(Defs.out(ds, names, ks), k), Th.Names.has(ks, k), Bk.Def{k, T, v, o}, D.Defs.keep(more, Defs.out(ds, names, ks)), D.Defs.keep(more, ks), defs_same(ds, names, ks, k, a), keep_same(more, ds, names, ks, b))

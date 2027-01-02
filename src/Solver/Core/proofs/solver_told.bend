import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as Nu
import ../../../Shared/proofs/numop.bend as Q
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../rest.bend as Y
import ./solver_closed.bend as Cl
import ./solver_check.bend as Ck
import ./solver_every.bend as E
import ./solver_hints.bend as H
import ./solver_letters.bend as Le
import ./solver_out.bend as O
import ./solver_rest.bend as R
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By
import ../../../Theory/swaps.bend as Sw
import ./refs.bend as Rf
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te
import ./solver_names.bend as N

# A failure has a hint
# ====================
#
# When the core refuses a part, or gives up in it, its letters tell of a def. The hint of that def is left out only
# when the solver is not sure of the part; and then the part has a name with two defs, which is a hint too.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Terms() -> Data:
  List<&2, Bk.Term>

def Has(a: Names(), k: Name()) -> Data:
  {Th.Names.has(a, k) == True{} : Bool}

# The core tells of a def
# -----------------------

def some_if(b: Bool, +n: U32, +p: Nat, +e: {U32.is_zero(n) == b : Bool}, +h: {U32.to_nat(n) == 1n+p : Nat}) -> {U32.to_nat(V.Count.if(b, n)) == 1n+p : Nat}:
  match b:
    case True{}:
      K.ff({U32.to_nat(1) == 1n+p : Nat}, Equal.sym(Bool, b, False{}, Equal.cong(Nat, Bool, m => Sd.Nat.is_zero(m), 0n, 1n+p, (%Q.eq.of(n, 0, e) : {U32.to_nat(_) == 1n+p : Nat}; h))))
    case False{}:
      h

def Letters(+n: Sl.Sizes, +ds: Defs()) -> List<&2, Word(8n)>:
  V.Core.letters(n, ds)

def letters_len(+n: Sl.Sizes, +ds: Defs()) -> {List.length(&2, Word(8n), Letters(n, ds)) == U32.to_nat(V.Defs.count(ds)) : Nat}:
  %Ck.reply_letters(n, ds) : {List.length(&2, Word(8n), _) == U32.to_nat(V.Defs.count(ds)) : Nat}
  Le.ask_letters(Sl.Commands.whole(n, ds), V.Defs.count(ds))

def sure_core(+n: Sl.Sizes, ds: Defs(), +hf: K.Yes(Nu.fits(32n, List.length(&2, Bk.Def, ds)))) -> K.Yes(Le.Sure(V.Core.heard(n, ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      Le.sure_heard(ds, Letters(n, ds), 0n, Nil{}, True{},
        (%some_if(U32.is_zero(U32.from_nat(List.length(&2, Bk.Def, ds))), U32.from_nat(List.length(&2, Bk.Def, ds)), List.length(&2, Bk.Def, rest), {==}, U321.to.from(List.length(&2, Bk.Def, ds), hf)) : {List.length(&2, Word(8n), Letters(n, ds)) == _ : Nat}; letters_len(n, ds)), hf, {==})

# A def with no bad name
# ----------------------

def Bad() -> Data:
  Maybe<&2, V.Misnamed>

def None_(m: Bad()) -> Data:
  {m == None{} : Bad()}

def Twice(names: Nm.Trie<Bool>, k: Name()) -> Data:
  {Nm.Trie.get(Bool, k, names) == Some{True{}} : Maybe<&2, Bool>}

def is_no(m: Bad()) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{_}:
      False{}

def no_some(-A: Type, -x: V.Misnamed, h: {Some{x} == None{} : Bad()}) -> A:
  K.ff(A, Equal.cong(Bad(), Bool, m => is_no(m), Some{x}, None{}, h))

def name_tail(m: Maybe<&2, Bool>, -k: Name(), -rest: Bad(), h: None_(V.Name.bad(m, k, rest))) -> None_(rest):
  match m:
    case Some{False{}}:
      h
    case Some{True{}}:
      no_some(None_(rest), V.Misnamed{True{}, k}, h)
    case None{}:
      no_some(None_(rest), V.Misnamed{False{}, k}, h)

def tail_if(m: Maybe<&2, Bool>, -k: Name(), -rest: Bad(), h: None_(V.Name.bad(m, k, rest))) -> None_(rest):
  match m:
    case Some{False{}}:
      h
    case Some{True{}}:
      no_some(None_(rest), V.Misnamed{True{}, k}, h)
    case None{}:
      no_some(None_(rest), V.Misnamed{False{}, k}, h)

def bad_tail(t: Bk.Term, +names: Nm.Trie<Bool>, +rest: Bad(), h: None_(V.Term.bad(t, names, rest))) -> None_(rest):
  match t:
    case Bk.Term.Ref{+k}:
      tail_if(Nm.Trie.get(Bool, k, names), k, rest, h)
    case Bk.Term.Ann{+x0, +T0}:
      bad_tail(T0, names, rest, bad_tail(x0, names, V.Term.bad(T0, names, rest), h))
    case Bk.Term.Let{_, +x0, +f0}:
      bad_tail(f0, names, rest, bad_tail(x0, names, V.Term.bad(f0, names, rest), h))
    case Bk.Term.Typ{+q0}:
      bad_tail(q0, names, rest, h)
    case Bk.Term.Min{+a0, +b0}:
      bad_tail(b0, names, rest, bad_tail(a0, names, V.Term.bad(b0, names, rest), h))
    case Bk.Term.All{_, +A0, +B0}:
      bad_tail(B0, names, rest, bad_tail(A0, names, V.Term.bad(B0, names, rest), h))
    case Bk.Term.Lam{_, +f0}:
      bad_tail(f0, names, rest, h)
    case Bk.Term.App{_, +f0, +x0}:
      bad_tail(x0, names, rest, bad_tail(f0, names, V.Term.bad(x0, names, rest), h))
    case Bk.Term.Sig{_, +A0, +B0}:
      bad_tail(B0, names, rest, bad_tail(A0, names, V.Term.bad(B0, names, rest), h))
    case Bk.Term.Tup{_, +a0, +b0}:
      bad_tail(b0, names, rest, bad_tail(a0, names, V.Term.bad(b0, names, rest), h))
    case Bk.Term.Prj{+h0}:
      bad_tail(h0, names, rest, h)
    case Bk.Term.Mat{_, +h0, +m0}:
      bad_tail(m0, names, rest, bad_tail(h0, names, V.Term.bad(m0, names, rest), h))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      bad_tail(T0, names, rest, bad_tail(b0, names, V.Term.bad(T0, names, rest), bad_tail(a0, names, V.Term.bad(b0, names, V.Term.bad(T0, names, rest)), h)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      bad_tail(f0, names, rest, bad_tail(P0, names, V.Term.bad(f0, names, rest), bad_tail(e0, names, V.Term.bad(P0, names, V.Term.bad(f0, names, rest)), h)))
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

def ref_if(b: Bool, +names: Nm.Trie<Bool>, +k: Name(), +rest: Bad(), -l: Names(), +j: Name(), +e: {Sd.Name.is_eq(k, j) == b : Bool}, +tw: Twice(names, j), +h: None_(V.Name.bad(Nm.Trie.get(Bool, k, names), k, rest)), hr: {Bool.or(b, Th.Names.has(l, j)) == True{} : Bool}) -> Has(l, j):
  match b:
    case True{}:
      no_some(Has(l, j), V.Misnamed{b, j}, (%tw : None_(V.Name.bad(_, j, rest)); %Np.name.eq(k, j, e) : None_(V.Name.bad(Nm.Trie.get(Bool, _, names), _, rest)); h))
    case False{}:
      hr

def bad_ref(t: Bk.Term, +names: Nm.Trie<Bool>, +rest: Bad(), +l: Names(), +j: Name(), +tw: Twice(names, j), +h: None_(V.Term.bad(t, names, rest)), hr: Has(R.Term.refs(t, l), j)) -> Has(l, j):
  match t:
    case Bk.Term.Ref{+k}:
      ref_if(Sd.Name.is_eq(k, j), names, k, rest, l, j, {==}, tw, h, hr)
    case Bk.Term.Ann{+x0, +T0}:
      bad_ref(T0, names, rest, l, j, tw, bad_tail(x0, names, V.Term.bad(T0, names, rest), h), bad_ref(x0, names, V.Term.bad(T0, names, rest), R.Term.refs(T0, l), j, tw, h, hr))
    case Bk.Term.Let{_, +x0, +f0}:
      bad_ref(f0, names, rest, l, j, tw, bad_tail(x0, names, V.Term.bad(f0, names, rest), h), bad_ref(x0, names, V.Term.bad(f0, names, rest), R.Term.refs(f0, l), j, tw, h, hr))
    case Bk.Term.Typ{+q0}:
      bad_ref(q0, names, rest, l, j, tw, h, hr)
    case Bk.Term.Min{+a0, +b0}:
      bad_ref(b0, names, rest, l, j, tw, bad_tail(a0, names, V.Term.bad(b0, names, rest), h), bad_ref(a0, names, V.Term.bad(b0, names, rest), R.Term.refs(b0, l), j, tw, h, hr))
    case Bk.Term.All{_, +A0, +B0}:
      bad_ref(B0, names, rest, l, j, tw, bad_tail(A0, names, V.Term.bad(B0, names, rest), h), bad_ref(A0, names, V.Term.bad(B0, names, rest), R.Term.refs(B0, l), j, tw, h, hr))
    case Bk.Term.Lam{_, +f0}:
      bad_ref(f0, names, rest, l, j, tw, h, hr)
    case Bk.Term.App{_, +f0, +x0}:
      bad_ref(x0, names, rest, l, j, tw, bad_tail(f0, names, V.Term.bad(x0, names, rest), h), bad_ref(f0, names, V.Term.bad(x0, names, rest), R.Term.refs(x0, l), j, tw, h, hr))
    case Bk.Term.Sig{_, +A0, +B0}:
      bad_ref(B0, names, rest, l, j, tw, bad_tail(A0, names, V.Term.bad(B0, names, rest), h), bad_ref(A0, names, V.Term.bad(B0, names, rest), R.Term.refs(B0, l), j, tw, h, hr))
    case Bk.Term.Tup{_, +a0, +b0}:
      bad_ref(b0, names, rest, l, j, tw, bad_tail(a0, names, V.Term.bad(b0, names, rest), h), bad_ref(a0, names, V.Term.bad(b0, names, rest), R.Term.refs(b0, l), j, tw, h, hr))
    case Bk.Term.Prj{+h0}:
      bad_ref(h0, names, rest, l, j, tw, h, hr)
    case Bk.Term.Mat{_, +h0, +m0}:
      bad_ref(m0, names, rest, l, j, tw, bad_tail(h0, names, V.Term.bad(m0, names, rest), h), bad_ref(h0, names, V.Term.bad(m0, names, rest), R.Term.refs(m0, l), j, tw, h, hr))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      bad_ref(T0, names, rest, l, j, tw, bad_tail(b0, names, V.Term.bad(T0, names, rest), bad_tail(a0, names, V.Term.bad(b0, names, V.Term.bad(T0, names, rest)), h)), bad_ref(b0, names, V.Term.bad(T0, names, rest), R.Term.refs(T0, l), j, tw, bad_tail(a0, names, V.Term.bad(b0, names, V.Term.bad(T0, names, rest)), h), bad_ref(a0, names, V.Term.bad(b0, names, V.Term.bad(T0, names, rest)), R.Term.refs(b0, R.Term.refs(T0, l)), j, tw, h, hr)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      bad_ref(f0, names, rest, l, j, tw, bad_tail(P0, names, V.Term.bad(f0, names, rest), bad_tail(e0, names, V.Term.bad(P0, names, V.Term.bad(f0, names, rest)), h)), bad_ref(P0, names, V.Term.bad(f0, names, rest), R.Term.refs(f0, l), j, tw, bad_tail(e0, names, V.Term.bad(P0, names, V.Term.bad(f0, names, rest)), h), bad_ref(e0, names, V.Term.bad(P0, names, V.Term.bad(f0, names, rest)), R.Term.refs(P0, R.Term.refs(f0, l)), j, tw, h, hr)))
    case Bk.Term.Var{_}:
      hr
    case Bk.Term.Enu{_}:
      hr
    case Bk.Term.Lab{_}:
      hr
    case Bk.Term.Efq{}:
      hr
    case Bk.Term.Rfl{}:
      hr

# The defs with names in r have no bad name
def Hinted(hs: List<&2, Sl.Hint>) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def Good(ds: Defs(), r: Names(), +names: Nm.Trie<Bool>) -> Data:
  {Hinted(V.Hints.within(V.Hints.bad(ds, names), V.Marks.of(r))) == False{} : Bool}

def put_rest(b: Bool, -h: Sl.Hint, -hs: List<&2, Sl.Hint>, g: K.No(Hinted(V.Hint.put(b, h, hs)))) -> K.No(Hinted(hs)):
  match b:
    case True{}:
      g
    case False{}:
      K.ft({Hinted(hs) == b : Bool}, g)

def cons_rest(m: Bad(), +k: Name(), +hs: List<&2, Sl.Hint>, +s: Nm.Trie<Bool>, g: K.No(Hinted(V.Hints.within(V.Hint.cons(V.Hint.bad(m, k), hs), s)))) -> K.No(Hinted(V.Hints.within(hs, s))):
  match m:
    case None{}:
      g
    case Some{V.Misnamed{True{}, +j}}:
      put_rest(Bool.not(Y.Marks.has(k, s)), Sl.Hint.twice{Some{k}, j}, V.Hints.within(hs, s), g)
    case Some{V.Misnamed{False{}, +j}}:
      put_rest(Bool.not(Y.Marks.has(k, s)), Sl.Hint.missing{Some{k}, j}, V.Hints.within(hs, s), g)

def good_rest(+k: Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +rest: Defs(), +r: Names(), +names: Nm.Trie<Bool>, g: Good(Con{Bk.Def{k, T, v, o}, rest}, r, names)) -> Good(rest, r, names):
  cons_rest(V.Term.bad(T, names, V.Term.bad(v, names, None{})), k, V.Hints.bad(rest, names), V.Marks.of(r), g)

def put_none(-A: Type, -b: Bool, -h: Sl.Hint, -hs: List<&2, Sl.Hint>, eb: {b == True{} : Bool}, g: {Hinted(V.Hint.put(Bool.not(b), h, hs)) == False{} : Bool}) -> A:
  K.ft(A, (%eb : {Hinted(V.Hint.put(Bool.not(_), h, hs)) == False{} : Bool}; g))

def cons_none(m: Bad(), +k: Name(), +hs: List<&2, Sl.Hint>, +s: Nm.Trie<Bool>, hk: {Y.Marks.has(k, s) == True{} : Bool}, g: {Hinted(V.Hints.within(V.Hint.cons(V.Hint.bad(m, k), hs), s)) == False{} : Bool}) -> None_(m):
  match m:
    case None{}:
      {==}
    case Some{V.Misnamed{True{}, +j}}:
      put_none(None_(m), Y.Marks.has(k, s), Sl.Hint.twice{Some{k}, j}, V.Hints.within(hs, s), hk, g)
    case Some{V.Misnamed{False{}, +j}}:
      put_none(None_(m), Y.Marks.has(k, s), Sl.Hint.missing{Some{k}, j}, V.Hints.within(hs, s), hk, g)

def good_here(+k: Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +rest: Defs(), +r: Names(), +names: Nm.Trie<Bool>, +hk: Has(r, k), g: Good(Con{Bk.Def{k, T, v, o}, rest}, r, names)) -> None_(V.Term.bad(T, names, V.Term.bad(v, names, None{}))):
  cons_none(V.Term.bad(T, names, V.Term.bad(v, names, None{})), k, V.Hints.bad(rest, names), V.Marks.of(r), Equal.trans(Bool, Y.Marks.has(k, V.Marks.of(r)), Th.Names.has(r, k), True{}, Ck.marks(r, k), hk), g)

def get_if(b: Bool, +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), +r: Names(), +names: Nm.Trie<Bool>, +k: Name(), +e: {Sd.Name.is_eq(n, k) == b : Bool}, +hk: Has(r, k), g: Good(Con{Bk.Def{n, T, v, o}, rest}, r, names),
  go: None_(V.Term.bad(V.Given.body(Ev.Book.get(rest, k)), names, None{}))) -> None_(V.Term.bad(V.Given.body(Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(rest, k))), names, None{})):
  match b:
    case True{}:
      bad_tail(T, names, V.Term.bad(v, names, None{}), good_here(n, T, v, o, rest, r, names, (%Equal.sym(Name(), n, k, Np.name.eq(n, k, e)) : Has(r, _); hk), g))
    case False{}:
      go

def good_get(ds: Defs(), +r: Names(), +names: Nm.Trie<Bool>, +k: Name(), +hk: Has(r, k), +g: Good(ds, r, names)) -> None_(V.Term.bad(V.Given.body(Ev.Book.get(ds, k)), names, None{})):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      get_if(Sd.Name.is_eq(n, k), n, T, v, o, rest, r, names, k, {==}, hk, g, good_get(rest, r, names, k, hk, good_rest(n, T, v, o, rest, r, names, g)))

def body_if(b: Bool, +n: Name(), +k: Name(), +book: Defs(), +u: Bk.Term, +names: Nm.Trie<Bool>, +e: {Sd.Name.is_eq(n, k) == b : Bool}, hg: None_(V.Term.bad(V.Given.body(Ev.Book.get(book, k)), names, None{})), go: None_(V.Term.bad(u, names, None{}))) ->
  None_(V.Term.bad(D.World.body.if(b, V.Given.body(Ev.Book.get(book, n)), u), names, None{})):
  match b:
    case True{}:
      %Equal.sym(Name(), n, k, Np.name.eq(n, k, e)) : None_(V.Term.bad(V.Given.body(Ev.Book.get(book, _)), names, None{}))
      hg
    case False{}:
      go

# the given body of a hole is the one of the first def
def body_good(open: Names(), +book: Defs(), +k: Name(), +v: Bk.Term, +names: Nm.Trie<Bool>, +hg: None_(V.Term.bad(V.Given.body(Ev.Book.get(book, k)), names, None{})), hv: None_(V.Term.bad(v, names, None{}))) ->
  None_(V.Term.bad(D.World.body(open, V.World.given(open, book), k, v), names, None{})):
  match open:
    case Nil{}:
      hv
    case Con{+n, +rest}:
      body_if(Sd.Name.is_eq(n, k), n, k, book, D.World.body(rest, V.World.given(rest, book), k, v), names, {==}, hg, body_good(rest, book, k, v, names, hg, hv))

# Each name of a part is asked, or a def of the part has it
# ---------------------------------------------------------

def Refs(ds: Defs(), l: Names()) -> Names():
  match ds:
    case Nil{}:
      l
    case Con{Bk.Def{_, T, v, _}, rest}:
      R.Term.refs(T, R.Term.refs(v, Refs(rest, l)))

def refs_low(ds: Defs(), +l: Names(), +js: Names(), +h: R.In(Refs(ds, l), js)) -> R.In(l, js):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{_, +T, +v, _}, +rest}:
      refs_low(rest, l, js, R.refs_tail(v, Refs(rest, l), js, R.refs_tail(T, R.Term.refs(v, Refs(rest, l)), js, h)))

def or_go(a: Bool, -b: Bool, -c: Bool, h: {Bool.or(a, c) == True{} : Bool}, go: {a == True{} : Bool} -> {Bool.or(b, c) == True{} : Bool}, r: {c == True{} : Bool} -> {Bool.or(b, c) == True{} : Bool}) -> {Bool.or(b, c) == True{} : Bool}:
  match a:
    case True{}:
      go({==})
    case False{}:
      r(h)

def ref_in(b: Bool, +k: Name(), +j: Name(), +l: Names(), +r: Names(), +names: Nm.Trie<Bool>, +e: {Sd.Name.is_eq(k, j) == b : Bool}, +c: {Cl.Name.is_closed(k, V.Marks.of(r), names) == True{} : Bool}, +hj: {Y.Marks.has(j, names) == True{} : Bool}, h: {Bool.or(b, Th.Names.has(l, j)) == True{} : Bool}) ->
  {Bool.or(Th.Names.has(l, j), Th.Names.has(r, j)) == True{} : Bool}:
  match b:
    case True{}:
      O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), R.cover_out(Th.Names.has(r, j), Y.Marks.has(j, names),
        (%Ck.marks(r, j) : {Bool.or(_, Bool.not(Y.Marks.has(j, names))) == b : Bool}; %Np.name.eq(k, j, e) : {Cl.Name.is_closed(_, V.Marks.of(r), names) == b : Bool}; c), hj))
    case False{}:
      N.or.l(Th.Names.has(l, j), Th.Names.has(r, j), h)
def term_in(t: Bk.Term, +l: Names(), +r: Names(), +names: Nm.Trie<Bool>, +j: Name(), +c: {Cl.Term.closed(t, V.Marks.of(r), names) == True{} : Bool}, +hj: {Y.Marks.has(j, names) == True{} : Bool}, h: Has(R.Term.refs(t, l), j)) ->
  {Bool.or(Th.Names.has(l, j), Th.Names.has(r, j)) == True{} : Bool}:
  match t:
    case Bk.Term.Ref{+k}:
      ref_in(Sd.Name.is_eq(k, j), k, j, l, r, names, {==}, c, hj, h)
    case Bk.Term.Ann{+x0, +T0}:
      or_go(Th.Names.has(R.Term.refs(T0, l), j), Th.Names.has(l, j), Th.Names.has(r, j), term_in(x0, R.Term.refs(T0, l), r, names, j, K.and.l(Cl.Term.closed(x0, V.Marks.of(r), names), Cl.Term.closed(T0, V.Marks.of(r), names), c), hj, h),
        y0 => term_in(T0, l, r, names, j, K.and.r(Cl.Term.closed(x0, V.Marks.of(r), names), Cl.Term.closed(T0, V.Marks.of(r), names), c), hj, y0),
        z => O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), z))
    case Bk.Term.Let{_, +x0, +f0}:
      or_go(Th.Names.has(R.Term.refs(f0, l), j), Th.Names.has(l, j), Th.Names.has(r, j), term_in(x0, R.Term.refs(f0, l), r, names, j, K.and.l(Cl.Term.closed(x0, V.Marks.of(r), names), Cl.Term.closed(f0, V.Marks.of(r), names), c), hj, h),
        y0 => term_in(f0, l, r, names, j, K.and.r(Cl.Term.closed(x0, V.Marks.of(r), names), Cl.Term.closed(f0, V.Marks.of(r), names), c), hj, y0),
        z => O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), z))
    case Bk.Term.Typ{+q0}:
      term_in(q0, l, r, names, j, c, hj, h)
    case Bk.Term.Min{+a0, +b0}:
      or_go(Th.Names.has(R.Term.refs(b0, l), j), Th.Names.has(l, j), Th.Names.has(r, j), term_in(a0, R.Term.refs(b0, l), r, names, j, K.and.l(Cl.Term.closed(a0, V.Marks.of(r), names), Cl.Term.closed(b0, V.Marks.of(r), names), c), hj, h),
        y0 => term_in(b0, l, r, names, j, K.and.r(Cl.Term.closed(a0, V.Marks.of(r), names), Cl.Term.closed(b0, V.Marks.of(r), names), c), hj, y0),
        z => O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), z))
    case Bk.Term.All{_, +A0, +B0}:
      or_go(Th.Names.has(R.Term.refs(B0, l), j), Th.Names.has(l, j), Th.Names.has(r, j), term_in(A0, R.Term.refs(B0, l), r, names, j, K.and.l(Cl.Term.closed(A0, V.Marks.of(r), names), Cl.Term.closed(B0, V.Marks.of(r), names), c), hj, h),
        y0 => term_in(B0, l, r, names, j, K.and.r(Cl.Term.closed(A0, V.Marks.of(r), names), Cl.Term.closed(B0, V.Marks.of(r), names), c), hj, y0),
        z => O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), z))
    case Bk.Term.Lam{_, +f0}:
      term_in(f0, l, r, names, j, c, hj, h)
    case Bk.Term.App{_, +f0, +x0}:
      or_go(Th.Names.has(R.Term.refs(x0, l), j), Th.Names.has(l, j), Th.Names.has(r, j), term_in(f0, R.Term.refs(x0, l), r, names, j, K.and.l(Cl.Term.closed(f0, V.Marks.of(r), names), Cl.Term.closed(x0, V.Marks.of(r), names), c), hj, h),
        y0 => term_in(x0, l, r, names, j, K.and.r(Cl.Term.closed(f0, V.Marks.of(r), names), Cl.Term.closed(x0, V.Marks.of(r), names), c), hj, y0),
        z => O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), z))
    case Bk.Term.Sig{_, +A0, +B0}:
      or_go(Th.Names.has(R.Term.refs(B0, l), j), Th.Names.has(l, j), Th.Names.has(r, j), term_in(A0, R.Term.refs(B0, l), r, names, j, K.and.l(Cl.Term.closed(A0, V.Marks.of(r), names), Cl.Term.closed(B0, V.Marks.of(r), names), c), hj, h),
        y0 => term_in(B0, l, r, names, j, K.and.r(Cl.Term.closed(A0, V.Marks.of(r), names), Cl.Term.closed(B0, V.Marks.of(r), names), c), hj, y0),
        z => O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), z))
    case Bk.Term.Tup{_, +a0, +b0}:
      or_go(Th.Names.has(R.Term.refs(b0, l), j), Th.Names.has(l, j), Th.Names.has(r, j), term_in(a0, R.Term.refs(b0, l), r, names, j, K.and.l(Cl.Term.closed(a0, V.Marks.of(r), names), Cl.Term.closed(b0, V.Marks.of(r), names), c), hj, h),
        y0 => term_in(b0, l, r, names, j, K.and.r(Cl.Term.closed(a0, V.Marks.of(r), names), Cl.Term.closed(b0, V.Marks.of(r), names), c), hj, y0),
        z => O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), z))
    case Bk.Term.Prj{+h0}:
      term_in(h0, l, r, names, j, c, hj, h)
    case Bk.Term.Mat{_, +h0, +m0}:
      or_go(Th.Names.has(R.Term.refs(m0, l), j), Th.Names.has(l, j), Th.Names.has(r, j), term_in(h0, R.Term.refs(m0, l), r, names, j, K.and.l(Cl.Term.closed(h0, V.Marks.of(r), names), Cl.Term.closed(m0, V.Marks.of(r), names), c), hj, h),
        y0 => term_in(m0, l, r, names, j, K.and.r(Cl.Term.closed(h0, V.Marks.of(r), names), Cl.Term.closed(m0, V.Marks.of(r), names), c), hj, y0),
        z => O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), z))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      or_go(Th.Names.has(R.Term.refs(b0, R.Term.refs(T0, l)), j), Th.Names.has(l, j), Th.Names.has(r, j), term_in(a0, R.Term.refs(b0, R.Term.refs(T0, l)), r, names, j, K.and.l(Cl.Term.closed(a0, V.Marks.of(r), names), Bool.and(Cl.Term.closed(b0, V.Marks.of(r), names), Cl.Term.closed(T0, V.Marks.of(r), names)), c), hj, h),
        y0 => or_go(Th.Names.has(R.Term.refs(T0, l), j), Th.Names.has(l, j), Th.Names.has(r, j), term_in(b0, R.Term.refs(T0, l), r, names, j, K.and.l(Cl.Term.closed(b0, V.Marks.of(r), names), Cl.Term.closed(T0, V.Marks.of(r), names), K.and.r(Cl.Term.closed(a0, V.Marks.of(r), names), Bool.and(Cl.Term.closed(b0, V.Marks.of(r), names), Cl.Term.closed(T0, V.Marks.of(r), names)), c)), hj, y0),
        y1 => term_in(T0, l, r, names, j, K.and.r(Cl.Term.closed(b0, V.Marks.of(r), names), Cl.Term.closed(T0, V.Marks.of(r), names), K.and.r(Cl.Term.closed(a0, V.Marks.of(r), names), Bool.and(Cl.Term.closed(b0, V.Marks.of(r), names), Cl.Term.closed(T0, V.Marks.of(r), names)), c)), hj, y1),
        z => O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), z)),
        z => O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), z))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      or_go(Th.Names.has(R.Term.refs(P0, R.Term.refs(f0, l)), j), Th.Names.has(l, j), Th.Names.has(r, j), term_in(e0, R.Term.refs(P0, R.Term.refs(f0, l)), r, names, j, K.and.l(Cl.Term.closed(e0, V.Marks.of(r), names), Bool.and(Cl.Term.closed(P0, V.Marks.of(r), names), Cl.Term.closed(f0, V.Marks.of(r), names)), c), hj, h),
        y0 => or_go(Th.Names.has(R.Term.refs(f0, l), j), Th.Names.has(l, j), Th.Names.has(r, j), term_in(P0, R.Term.refs(f0, l), r, names, j, K.and.l(Cl.Term.closed(P0, V.Marks.of(r), names), Cl.Term.closed(f0, V.Marks.of(r), names), K.and.r(Cl.Term.closed(e0, V.Marks.of(r), names), Bool.and(Cl.Term.closed(P0, V.Marks.of(r), names), Cl.Term.closed(f0, V.Marks.of(r), names)), c)), hj, y0),
        y1 => term_in(f0, l, r, names, j, K.and.r(Cl.Term.closed(P0, V.Marks.of(r), names), Cl.Term.closed(f0, V.Marks.of(r), names), K.and.r(Cl.Term.closed(e0, V.Marks.of(r), names), Bool.and(Cl.Term.closed(P0, V.Marks.of(r), names), Cl.Term.closed(f0, V.Marks.of(r), names)), c)), hj, y1),
        z => O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), z)),
        z => O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), z))
    case Bk.Term.Var{_}:
      N.or.l(Th.Names.has(l, j), Th.Names.has(r, j), h)
    case Bk.Term.Enu{_}:
      N.or.l(Th.Names.has(l, j), Th.Names.has(r, j), h)
    case Bk.Term.Lab{_}:
      N.or.l(Th.Names.has(l, j), Th.Names.has(r, j), h)
    case Bk.Term.Efq{}:
      N.or.l(Th.Names.has(l, j), Th.Names.has(r, j), h)
    case Bk.Term.Rfl{}:
      N.or.l(Th.Names.has(l, j), Th.Names.has(r, j), h)

def or_out(a: Bool, -c: Bool, h: {Bool.or(a, c) == True{} : Bool}, go: {a == True{} : Bool} -> {c == True{} : Bool}) -> {c == True{} : Bool}:
  match a:
    case True{}:
      go({==})
    case False{}:
      h

def or_not(a: Bool, b: Bool, h: {Bool.or(Bool.not(a), b) == True{} : Bool}, e: {a == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b == True{} : Bool}, e)

def defs_in(xs: Defs(), +l: Names(), +r: Names(), +names: Nm.Trie<Bool>, +j: Name(), +c: {Cl.Defs.closed(xs, V.Marks.of(r), names) == True{} : Bool}, +hj: {Y.Marks.has(j, names) == True{} : Bool}, +hl: {Bool.or(Bool.not(Th.Names.has(l, j)), Th.Names.has(r, j)) == True{} : Bool}, h: Has(Refs(xs, l), j)) -> Has(r, j):
  match xs:
    case Nil{}:
      or_not(Th.Names.has(l, j), Th.Names.has(r, j), hl, h)
    case Con{Bk.Def{_, +T, +v, _}, +rest}:
      or_out(Th.Names.has(R.Term.refs(v, Refs(rest, l)), j), Th.Names.has(r, j), term_in(T, R.Term.refs(v, Refs(rest, l)), r, names, j, K.and.l(Cl.Term.closed(T, V.Marks.of(r), names), Bool.and(Cl.Term.closed(v, V.Marks.of(r), names), Cl.Defs.closed(rest, V.Marks.of(r), names)), c), hj, h),
        y => or_out(Th.Names.has(Refs(rest, l), j), Th.Names.has(r, j), term_in(v, Refs(rest, l), r, names, j, K.and.l(Cl.Term.closed(v, V.Marks.of(r), names), Cl.Defs.closed(rest, V.Marks.of(r), names), K.and.r(Cl.Term.closed(T, V.Marks.of(r), names), Bool.and(Cl.Term.closed(v, V.Marks.of(r), names), Cl.Defs.closed(rest, V.Marks.of(r), names)), c)), hj, y),
          z => defs_in(rest, l, r, names, j, K.and.r(Cl.Term.closed(v, V.Marks.of(r), names), Cl.Defs.closed(rest, V.Marks.of(r), names), K.and.r(Cl.Term.closed(T, V.Marks.of(r), names), Bool.and(Cl.Term.closed(v, V.Marks.of(r), names), Cl.Defs.closed(rest, V.Marks.of(r), names)), c)), hj, hl, z)))

def kept_if(b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Defs(), +l: Names(), +js: Names(), +h: R.In(Refs(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, kept), l), js)) ->
  Sp.And<{Bool.or(Bool.not(b), Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js))) == True{} : Bool}, R.In(Refs(kept, l), js)>:
  match b:
    case True{}:
      +g = R.refs_tail(T, R.Term.refs(v, Refs(kept, l)), js, h)
      Sp.And{K.and.i(Sl.Term.within(T, js), Sl.Term.within(v, js), R.refs_within(T, R.Term.refs(v, Refs(kept, l)), js, h), R.refs_within(v, Refs(kept, l), js, g)), R.refs_tail(v, Refs(kept, l), js, g)}
    case False{}:
      Sp.And{{==}, h}

# js has the names in each def of the part, and each name of js that a def has is in the part: so js is closed
def part_closed(xs: Defs(), +ds: Defs(), +ks: Names(), +r: Names(), +js: Names(), +er: {r == R.Of(ds, ks) : Names()}, +ej: {js == Refs(D.Defs.keep(ds, r), ks) : Names()}, +hn: R.In(Sl.Defs.names(xs), Sl.Defs.names(ds)), +h: R.In(Refs(D.Defs.keep(xs, r), ks), js)) -> K.Yes(R.Closed(xs, js, js)):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +t1 = K.and.l(Te.has.names(ds, k), Te.within.names2(rest, ds), hn)
      +W = Te.and.within(T, js, v)
      -t2 = K.Yes(Bool.or(Bool.not(Th.Names.has(r, k)), W))
      +x = kept_if(Th.Names.has(r, k), k, T, v, o, D.Defs.keep(rest, r), ks, js, h)
      K.and.i(Bool.or(Bool.not(Th.Names.has(js, k)), W), R.Closed(rest, js, js),
        R.closed_less(Th.Names.has(js, k), Th.Names.has(r, k), W,
          y => (%Equal.sym(Names(), r, R.Of(ds, ks), er) : Has(_, k); defs_in(D.Defs.keep(ds, R.Of(ds, ks)), ks, R.Of(ds, ks), H.Known(ds), k, R.names_closed(ds, ks), H.is_known(ds, k, t1), By.bool.of(Th.Names.has(ks, k), b => K.Yes(Bool.or(Bool.not(b), Th.Names.has(R.Of(ds, ks), k))), +e => R.names_asked(ds, ks, k, e, t1), e => {==}), (%er : Has(Refs(D.Defs.keep(ds, _), ks), k); %ej : Has(_, k); y))),
          E.And.l(t2, R.In(Refs(D.Defs.keep(rest, r), ks), js), x)),
        part_closed(rest, ds, ks, r, js, er, ej, K.and.r(Te.has.names(ds, k), Te.within.names2(rest, ds), hn),
          E.And.r(t2, R.In(Refs(D.Defs.keep(rest, r), ks), js), x)))

def Given(+open: Names(), +book: Defs(), ds: Defs()) -> Defs():
  D.Defs.fill(ds, open, V.World.given(open, book))

def body_y(+k: Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +rest: Defs(), +open: Names(), +book: Defs(), +r: Names(), +names: Nm.Trie<Bool>, +hk: Has(r, k), +g: Good(Con{Bk.Def{k, T, v, o}, rest}, r, names), +gb: Good(book, r, names)) ->
  None_(V.Term.bad(D.World.body(open, V.World.given(open, book), k, v), names, None{})):
  body_good(open, book, k, v, names, good_get(book, r, names, k, hk, gb), bad_tail(T, names, V.Term.bad(v, names, None{}), good_here(k, T, v, o, rest, r, names, hk, g)))

# A name with two defs in the part is asked, or a def of the part has it
# ----------------------------------------------------------------------

def part_ref(b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +u: Bk.Term, +o: Bool, +kept: Defs(), +ks: Names(), +names: Nm.Trie<Bool>, +j: Name(), +tw: Twice(names, j),
  hT: {b == True{} : Bool} -> None_(V.Term.bad(T, names, V.Term.bad(v, names, None{}))), hu: {b == True{} : Bool} -> None_(V.Term.bad(u, names, None{})), h: Has(Refs(D.Defs.keep.if(b, Bk.Def{k, T, u, o}, kept), ks), j)) -> Has(Refs(kept, ks), j):
  match b:
    case True{}:
      bad_ref(u, names, None{}, Refs(kept, ks), j, tw, hu({==}), bad_ref(T, names, V.Term.bad(v, names, None{}), R.Term.refs(u, Refs(kept, ks)), j, tw, hT({==}), h))
    case False{}:
      h

def part_asked(xs: Defs(), +open: Names(), +book: Defs(), +r: Names(), +ks: Names(), +names: Nm.Trie<Bool>, +j: Name(), +tw: Twice(names, j), +g: Good(xs, r, names), +gb: Good(book, r, names), h: Has(Refs(D.Defs.keep(Given(open, book, xs), r), ks), j)) -> Has(ks, j):
  match xs:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      part_asked(rest, open, book, r, ks, names, j, tw, good_rest(k, T, v, o, rest, r, names, g), gb,
        part_ref(Th.Names.has(r, k), k, T, v, D.World.body(open, V.World.given(open, book), k, v), o, D.Defs.keep(Given(open, book, rest), r), ks, names, j, tw,
          y => good_here(k, T, v, o, rest, r, names, y, g),
          y => body_y(k, T, v, o, rest, open, book, r, names, y, g, gb), h))

def not_twice(ks: Names(), -A: Type, +names: Nm.Trie<Bool>, +j: Name(), +tw: Twice(names, j), +h: None_(V.Names.twice(ks, names)), hj: Has(ks, j)) -> A:
  match ks:
    case Nil{}:
      K.ff(A, hj)
    case Con{+k, +rest}:
      -t1 = V.Names.twice(rest, names)
      By.bool.of(Sd.Name.is_eq(k, j), b => @hj2: K.Yes(Te.or.of2(b, rest, j)) -> A, +e => hj2 => no_some(A, V.Misnamed{True{}, j}, (%tw : None_(V.Name.twice(_, j, t1)); %Np.name.eq(k, j, e) : None_(V.Name.twice(Nm.Trie.get(Bool, _, names), _, t1)); h)), e => hj2 => not_twice(rest, A, names, j, tw, {\{Some: \{True: h2 => no_some(None_(t1), V.Misnamed{True{}, k}, h2); \{False: h2 => h2; \{}}}; \{None: h2 => h2; \{}}} : @m2: Maybe<&2, Bool> -> @h2: None_(V.Name.twice(m2, k, t1)) -> None_(t1)}(Nm.Trie.get(Bool, k, names), h), hj2))(hj)

# Each name of r has one def, or one has two
# ------------------------------------------

def Single(ds: Defs(), +r: Names()) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      Bool.and(Bool.or(Bool.not(Th.Names.has(r, k)), Bool.not(Te.has.names(rest, k))), Single(rest, r))

type Dup<-ds: Defs(), -r: Names()> is Data:
  Dup{k: Name(), is_in: Has(r, k), two: K.Yes(Nat.is_gt(Sl.Defs.count(ds, k), 1n))}

def dup_more(+k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), -r: Names(), x: Dup<rest, r>) -> Dup<Con{Bk.Def{k, T, v, o}, rest}, r>:
  match x:
    case Dup{+j, hj, two}:
      Dup{j, hj, {\{True: \{Zero: h2 => K.ff(K.Yes(Nat.is_gt(1n, 1n)), h2); \{Succ: _ => h2 => {==}; \{}}}; \{False: c2 => h2 => h2; \{}}} : @b2: Bool -> @c3: Nat -> @h2: K.Yes(Nat.is_gt(c3, 1n)) -> K.Yes(Nat.is_gt(Sl.Defs.count.if(b2, c3), 1n))}(Sd.Name.is_eq(k, j), Sl.Defs.count(rest, j), two)}

def dup(ds: Defs(), +r: Names(), h: K.No(Single(ds, r))) -> Dup<ds, r>:
  match ds:
    case Nil{}:
      K.ft(Dup<ds, r>, h)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      {\{True: \{True: ea2 => eb2 => h2 => Dup{k, ea2, (%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : K.Yes(Nat.is_gt(Sl.Defs.count.if(_, Sl.Defs.count(rest, k)), 1n)); By.nat.of(Sl.Defs.count(rest, k), n => K.Yes(Nat.is_gt(1n+n, 1n)), +e => K.no.both(K.Yes(Nat.is_gt(1n, 1n)), Te.has.names(rest, k), eb2, H.none_there(rest, k, Equal.cong(Nat, Maybe<&2, Bool>, m => H.Counted(m), Sl.Defs.count(rest, k), 0n, e))), _ => e => {==}))}; \{False: ea2 => eb2 => h2 => dup_more(k, T, v, o, rest, r, dup(rest, r, h2)); \{}}}; \{False: _ => ea2 => eb2 => h2 => dup_more(k, T, v, o, rest, r, dup(rest, r, h2)); \{}}} : @a2: Bool -> @b2: Bool -> @ea2: {Th.Names.has(r, k) == a2 : Bool} -> @eb2: {Te.has.names(rest, k) == b2 : Bool} -> @h2: K.No(Bool.and(Bool.or(Bool.not(a2), Bool.not(b2)), Single(rest, r))) -> Dup<Con{Bk.Def{k, T, v, o}, rest}, r>}(Th.Names.has(r, k), Te.has.names(rest, k), {==}, {==}, h)

def two_counted(n: Nat, h: K.Yes(Nat.is_gt(n, 1n))) -> {H.Counted(n) == Some{True{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      K.ff({None{} == Some{True{}} : Maybe<&2, Bool>}, h)
    case 1n:
      K.ff({Some{False{}} == Some{True{}} : Maybe<&2, Bool>}, h)
    case 1n+1n+_:
      {==}

# With one def for each name, the choices fit
# -------------------------------------------

def Left.one(+k: Name(), r: Names(), open: Names(), l: Names()) -> Bool:
  Bool.or(Bool.not(Te.and.has(r, k, open)), Th.Names.has(l, k))

# the holes of xs that are in r are left in l
def Left(xs: Defs(), +r: Names(), +open: Names(), +l: Names()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Bk.Def{+k, _, _, _}, rest}:
      Bool.and(Left.one(k, r, open, l), Left(rest, r, open, l))

def left_self(xs: Defs(), +r: Names(), +open: Names()) -> K.Yes(Left(xs, r, open, open)):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      K.and.i(Left.one(k, r, open, open), Left(rest, r, open, open), {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: _ => {==}; \{}}} : @a2: Bool -> @b2: Bool -> K.Yes(Bool.or(Bool.not(Bool.and(a2, b2)), b2))}(Th.Names.has(r, k), Th.Names.has(open, k)), left_self(rest, r, open))

# another name stays after a drop
def drop_has(l: Names(), +k: Name(), +n: Name(), +ne: K.No(Sd.Name.is_eq(n, k)), h: Has(l, n)) -> Has(Sl.Names.drop(l, k), n):
  match l:
    case Nil{}:
      h
    case Con{+j, +rest}:
      +t2 = Sd.Name.is_eq(j, n)
      -t1 = Sl.Names.drop(rest, k)
      {\{True: \{True: ea2 => eb2 => h2 => K.no.both(Has(t1, n), Sd.Name.is_eq(n, k), (%Np.name.eq(j, n, ea2) : K.Yes(Sd.Name.is_eq(_, k)); eb2), ne); \{False: ea2 => eb2 => h2 => Bo.or.l(t2, Th.Names.has(t1, n), ea2); \{}}}; \{False: \{True: ea2 => eb2 => h2 => drop_has(rest, k, n, ne, h2); \{False: ea2 => eb2 => h2 => Bo.or.r(t2, Th.Names.has(t1, n), drop_has(rest, k, n, ne, h2)); \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @+ea2: {t2 == a2 : Bool} -> @+eb2: {Sd.Name.is_eq(j, k) == b2 : Bool} -> @h2: K.Yes(Te.or.of2(a2, rest, n)) -> Has(Sl.Names.drop.if(b2, j, t1), n)}(t2, Sd.Name.is_eq(j, k), {==}, {==}, h)

def left_drop(xs: Defs(), +r: Names(), +open: Names(), +l: Names(), +k: Name(), +no: K.No(Te.has.names(xs, k)), +h: K.Yes(Left(xs, r, open, l))) -> K.Yes(Left(xs, r, open, Sl.Names.drop(l, k))):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, _, _, _}, +rest}:
      K.and.i(Left.one(n, r, open, Sl.Names.drop(l, k)), Left(rest, r, open, Sl.Names.drop(l, k)),
        By.bool(Bool.not(Te.and.has(r, n, open)), a => @h2: K.Yes(Te.or.of2(a, l, n)) -> K.Yes(Bool.or(a, Th.Names.has(Sl.Names.drop(l, k), n))), h2 => {==}, h2 => drop_has(l, k, n, K.or.l(Sd.Name.is_eq(n, k), Te.has.names(rest, k), no), h2))(K.and.l(Left.one(n, r, open, l), Left(rest, r, open, l), h)),
        left_drop(rest, r, open, l, k, K.or.r(Sd.Name.is_eq(n, k), Te.has.names(rest, k), no), K.and.r(Left.one(n, r, open, l), Left(rest, r, open, l), h)))

def single_no(a: Bool, b: Bool, h: K.Yes(Bool.or(Bool.not(a), Bool.not(b))), e: K.Yes(a)) -> K.No(b):
  match a b:
    case True{} True{}:
      K.ff(K.No(a), h)
    case _ False{}:
      {==}
    case False{} True{}:
      K.ff({b == a : Bool}, e)

def left_at(a: Bool, b: Bool, -c: Bool, h: K.Yes(Bool.or(Bool.not(Bool.and(a, b)), c)), ea: K.Yes(a), eb: K.Yes(b)) -> K.Yes(c):
  match a b:
    case True{} True{}:
      h
    case True{} False{}:
      K.ff({c == a : Bool}, eb)
    case False{} _:
      K.ff(K.Yes(c), ea)

def Fit(cs: List<&2, Sl.Choice>, l: Names(), ns: Names()) -> Data:
  K.Yes(Sl.Choices.fit(cs, l, ns))

def fit_all(xs: Defs(), +open: Names(), +w: Terms(), +r: Names(), +l: Names(), +ns: Names(), +one: K.Yes(Single(xs, r)), +hn: R.In(Sl.Defs.names(xs), ns), +lf: K.Yes(Left(xs, r, open, l))) ->
  Fit(H.Of(Te.keep.fill2(xs, open, w, r), open), l, ns):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +t1 = Th.Names.has(r, k)
      +u = D.World.body(open, w, k, v)
      +kept = Te.keep.fill2(rest, open, w, r)
      -t3 = H.Of(kept, open)
      +one2 = K.and.r(Bool.or(Bool.not(t1), Bool.not(Te.has.names(rest, k))), Single(rest, r), one)
      +hn2 = K.and.r(Th.Names.has(ns, k), Te.within.names(rest, ns), hn)
      +lf2 = K.and.r(Left.one(k, r, open, l), Left(rest, r, open, l), lf)
      +t2 = fit_all(rest, open, w, r, l, ns, one2, hn2, lf2)
      By.bool(t1, a2 => @one3: (K.Yes(a2) -> Fit(V.Choices.if(Th.Names.has(open, k), k, u, t3), l, ns)) -> Fit(H.Of(D.Defs.keep.if(a2, Bk.Def{k, T, u, o}, kept), open), l, ns), one3 => one3({==}), one3 => t2)(+a => By.bool(Th.Names.has(open, k), b2 => @hl: (K.Yes(b2) -> Has(l, k)) -> @dropped: (K.Yes(b2) -> Fit(t3, Sl.Names.drop(l, k), ns)) -> Fit(V.Choices.if(b2, k, u, t3), l, ns), hl => dropped => K.and.i(Te.and.has(l, k, ns), Sl.Choices.fit(t3, Sl.Names.drop(l, k), ns), K.and.i(Th.Names.has(l, k), Th.Names.has(ns, k), hl({==}), K.and.l(Th.Names.has(ns, k), Te.within.names(rest, ns), hn)), dropped({==})), hl => dropped => t2)(b => left_at(t1, Th.Names.has(open, k), Th.Names.has(l, k), K.and.l(Left.one(k, r, open, l), Left(rest, r, open, l), lf), a, b))(b => fit_all(rest, open, w, r, Sl.Names.drop(l, k), ns, one2, hn2, left_drop(rest, r, open, l, k, single_no(t1, Te.has.names(rest, k), K.and.l(Bool.or(Bool.not(t1), Bool.not(Te.has.names(rest, k))), Single(rest, r), one), a), lf2))))

# The hints of a part
# -------------------

def Filled(+book: Defs(), +open: Names()) -> Defs():
  Given(open, book, book)

def Rests(+book: Defs(), +open: Names(), asked: Names()) -> Names():
  R.Of(Filled(book, open), asked)

def fit_if(b: Bool, +book: Defs(), +open: Names(), +asked: Names(), +e: {Single(book, Rests(book, open, asked)) == b : Bool}, +g: Good(book, Rests(book, open, asked), H.Known(book)), +ht: None_(V.Names.twice(asked, H.Known(book)))) ->
  Fit(H.Of(D.Defs.keep(Filled(book, open), Rests(book, open, asked)), open), open, Sl.Defs.names(book)):
  match b:
    case True{}:
      fit_all(book, open, V.World.given(open, book), Rests(book, open, asked), open, Sl.Defs.names(book), e, O.in_self(Sl.Defs.names(book)), left_self(book, Rests(book, open, asked), open))
    case False{}:
      +t2 = Rests(book, open, asked)
      +t1 = Filled(book, open)
      -t3 = Fit(H.Of(D.Defs.keep(t1, t2), open), open, Sl.Defs.names(book))
      {\{Dup: +k => hk => two => (+r = t2; +tw = Equal.trans(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, H.Known(book)), H.Counted(Sl.Defs.count(book, k)), Some{True{}}, H.counted(book, k), two_counted(Sl.Defs.count(book, k), two)); not_twice(asked, t3, H.Known(book), k, tw, ht, part_asked(book, open, book, r, asked, H.Known(book), k, tw, g, g, O.has_in(r, Refs(D.Defs.keep(t1, r), asked), k, (+r2 = R.Of(t1, asked); +js = Refs(D.Defs.keep(t1, r2), asked); R.names_least(t1, asked, js, refs_low(D.Defs.keep(t1, r2), asked, js, O.in_self(js)), part_closed(t1, t1, asked, r2, js, {==}, {==}, O.in_self(Sl.Defs.names(t1)), O.in_self(js)))), hk)))); \{}} : @x2: Dup<book, t2> -> t3}(dup(book, t2, e))

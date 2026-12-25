import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as Nu
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/valid.bend as Va
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../laws.bend as La
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../rest.bend as Y
import ./solver_closed.bend as Cl
import ./solver_check.bend as Ck
import ./solver_every.bend as E
import ./solver_hints.bend as H
import ./solver_letters.bend as Le
import ./solver_names.bend as N
import ./solver_out.bend as O
import ./solver_rest.bend as R
import ./solver_whole.bend as Wh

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

def is_none(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

def some_if(b: Bool, +n: U32, +p: Nat, +e: {U32.is_zero(n) == b : Bool}, +h: {U32.to_nat(n) == 1n+p : Nat}) -> {U32.to_nat(V.Count.if(b, n)) == 1n+p : Nat}:
  match b:
    case True{}:
      K.ff({U32.to_nat(1) == 1n+p : Nat}, Equal.sym(Bool, True{}, False{}, Equal.cong(Nat, Bool, m => is_none(m), 0n, 1n+p, (%Q.eq.of(n, 0, e) : {U32.to_nat(_) == 1n+p : Nat}; h))))
    case False{}:
      h

def zero_of(+n: U32, h: {U32.to_nat(n) == 0n : Nat}) -> {U32.is_zero(n) == True{} : Bool}:
  %Equal.sym(U32, n, U32.from_nat(0n), Equal.trans(U32, n, U32.from_nat(U32.to_nat(n)), U32.from_nat(0n), Equal.sym(U32, U32.from_nat(U32.to_nat(n)), n, Va.back(n)), Equal.cong(Nat, U32, m => U32.from_nat(m), U32.to_nat(n), 0n, h))) : {U32.is_zero(_) == True{} : Bool}
  {==}

def is_some_nat(m: Nat, +n: U32, +em: {U32.to_nat(n) == m : Nat}, e: {U32.is_zero(n) == False{} : Bool}) -> {is_none(m) == False{} : Bool}:
  match m:
    case 0n:
      H.true_not({True{} == False{} : Bool}, U32.is_zero(n), zero_of(n, em), e)
    case 1n+_:
      {==}

def is_some_if(b: Bool, +n: U32, +e: {U32.is_zero(n) == b : Bool}) -> {is_none(U32.to_nat(V.Count.if(b, n))) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      is_some_nat(U32.to_nat(n), n, {==}, e)

def Letters(+n: Sl.Sizes, +ds: Defs()) -> List<&2, Word(8n)>:
  V.Core.letters(n, ds)

def letters_len(+n: Sl.Sizes, +ds: Defs()) -> {List.length(&2, Word(8n), Letters(n, ds)) == U32.to_nat(V.Defs.count(ds)) : Nat}:
  Le.ask_letters(Sl.Commands.whole(n, ds), V.Defs.count(ds))

def first_if(one: Bool, +n: Sl.Sizes, +d: Bk.Def, +rest: Defs(), +b: Word(8n), +more: List<&2, Word(8n)>, +e: {V.Byte.is_one(b) == one : Bool}, +eb: {Letters(n, Con{d, rest}) == Con{b, more} : List<&2, Word(8n)>},
  no: {Nu.fits(32n, List.length(&2, Bk.Def, Con{d, rest})) == False{} : Bool}) -> {Le.Told(V.Heard.of(Con{d, rest}, Con{b, more}, 0n, Nil{}, True{}, False{})) == True{} : Bool}:
  match one:
    case True{}:
      H.true_not({Le.Told(V.Heard.of(Con{d, rest}, Con{b, more}, 0n, Nil{}, True{}, False{})) == True{} : Bool}, Nu.fits(32n, List.length(&2, Bk.Def, Con{d, rest})),
        Le.one_fits(Sl.Commands.whole(n, Con{d, rest}), V.Defs.count(Con{d, rest}), Con{d, rest}, 0n, b, Wh.whole_read(n, Con{d, rest}),
          (%Equal.sym(List<&2, Word(8n)>, Letters(n, Con{d, rest}), Con{b, more}, eb) : {La.Bytes.at(_, 0n) == Some{b} : Maybe<&2, Word(8n)>}; {==}), e), no)
    case False{}:
      Le.any_heard(rest, more, 1n, V.Why.put(Bool.and(V.Index.fits(0n), Bool.not(V.Byte.is_one(b))), La.Def.name(d), 0n, b, Nil{}), Bool.and(True{}, Bool.and(V.Index.fits(0n), V.Byte.is_one(b))),
        Bool.or(False{}, Sl.Letter.gives_up(Sd.Byte.to_u32(b))),
        (%Equal.sym(Bool, V.Byte.is_one(b), False{}, e) : {Le.Any(V.Why.put(Bool.and(V.Index.fits(0n), Bool.not(_)), La.Def.name(d), 0n, b, Nil{})) == True{} : Bool}; {==}))

def first_told(bs: List<&2, Word(8n)>, +n: Sl.Sizes, +d: Bk.Def, +rest: Defs(), +eb: {Letters(n, Con{d, rest}) == bs : List<&2, Word(8n)>}, no: {Nu.fits(32n, List.length(&2, Bk.Def, Con{d, rest})) == False{} : Bool}) ->
  {Le.Told(V.Heard.of(Con{d, rest}, bs, 0n, Nil{}, True{}, False{})) == True{} : Bool}:
  match bs:
    case Nil{}:
      K.ft({Le.Told(V.Heard{Nil{}, False{}, True{}}) == True{} : Bool},
        (%Equal.sym(Nat, 0n, U32.to_nat(V.Defs.count(Con{d, rest})), (%eb : {List.length(&2, Word(8n), _) == U32.to_nat(V.Defs.count(Con{d, rest})) : Nat}; letters_len(n, Con{d, rest}))) : {is_none(_) == False{} : Bool};
         is_some_if(U32.is_zero(U32.from_nat(List.length(&2, Bk.Def, Con{d, rest}))), U32.from_nat(List.length(&2, Bk.Def, Con{d, rest})), {==})))
    case Con{+b, +more}:
      first_if(V.Byte.is_one(b), n, d, rest, b, more, {==}, eb, no)

def told_if(fits: Bool, +n: Sl.Sizes, +d: Bk.Def, +rest: Defs(), +e: {Nu.fits(32n, List.length(&2, Bk.Def, Con{d, rest})) == fits : Bool}) -> {Le.Told(V.Core.heard(n, Con{d, rest})) == True{} : Bool}:
  match fits:
    case True{}:
      Le.told_heard(Con{d, rest}, Letters(n, Con{d, rest}), 0n, Nil{}, True{}, False{},
        Equal.trans(Nat, List.length(&2, Word(8n), Letters(n, Con{d, rest})), U32.to_nat(V.Defs.count(Con{d, rest})), List.length(&2, Bk.Def, Con{d, rest}), letters_len(n, Con{d, rest}),
          some_if(U32.is_zero(U32.from_nat(List.length(&2, Bk.Def, Con{d, rest}))), U32.from_nat(List.length(&2, Bk.Def, Con{d, rest})), List.length(&2, Bk.Def, rest), {==}, Ix.to.from(List.length(&2, Bk.Def, Con{d, rest}), e))), e, {==})
    case False{}:
      first_told(Letters(n, Con{d, rest}), n, d, rest, {==}, e)

# it is clean, or a def is told of
def told_core(+n: Sl.Sizes, ds: Defs()) -> {Le.Told(V.Core.heard(n, ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      told_if(Nu.fits(32n, List.length(&2, Bk.Def, Con{d, rest})), n, d, rest, {==})

def or_left(a: Bool, h: {Bool.or(a, False{}) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def any_why(+n: Sl.Sizes, +ds: Defs(), +why: List<&2, V.Why>, -g: Bool, e: {V.Core.heard(n, ds) == V.Heard{why, False{}, g} : V.Heard}) -> {Le.Any(why) == True{} : Bool}:
  or_left(Le.Any(why), (%e : {Le.Told(_) == True{} : Bool}; told_core(n, ds)))

def said_keep(why: List<&2, V.Why>, +choices: List<&2, Sl.Choice>, +rest: List<&2, Sl.Hint>, h: {V.Hints.any(rest) == True{} : Bool}) -> {V.Hints.any(V.Hints.said(why, choices, rest)) == True{} : Bool}:
  match why:
    case Nil{}:
      h
    case Con{+w, more}:
      said_keep(more, choices, Con{V.Why.hint(w, choices), rest}, {==})

def said_any(why: List<&2, V.Why>, +choices: List<&2, Sl.Choice>, +rest: List<&2, Sl.Hint>, h: {Le.Any(why) == True{} : Bool}) -> {V.Hints.any(V.Hints.said(why, choices, rest)) == True{} : Bool}:
  match why:
    case Nil{}:
      K.ff({V.Hints.any(rest) == True{} : Bool}, h)
    case Con{+w, more}:
      said_keep(more, choices, Con{V.Why.hint(w, choices), rest}, {==})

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
      no_some(Has(l, j), V.Misnamed{True{}, j}, (%tw : None_(V.Name.bad(_, j, rest)); %Np.name.eq(k, j, e) : None_(V.Name.bad(Nm.Trie.get(Bool, _, names), _, rest)); h))
    case False{}:
      hr

# a name with two defs is not in a term with no bad name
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
def Good(ds: Defs(), r: Names(), +names: Nm.Trie<Bool>) -> Data:
  {V.Hints.any(V.Hints.bad(ds, V.Marks.of(r), names)) == False{} : Bool}

def cons_rest(m: Maybe<&2, Sl.Hint>, -hs: List<&2, Sl.Hint>, h: {V.Hints.any(V.Hint.cons(m, hs)) == False{} : Bool}) -> {V.Hints.any(hs) == False{} : Bool}:
  match m:
    case None{}:
      h
    case Some{x}:
      K.ft({V.Hints.any(hs) == False{} : Bool}, h)

def good_rest(+k: Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +rest: Defs(), +r: Names(), +names: Nm.Trie<Bool>, g: Good(Con{Bk.Def{k, T, v, o}, rest}, r, names)) -> Good(rest, r, names):
  cons_rest(V.Def.bad(Y.Marks.has(k, V.Marks.of(r)), k, T, v, names), V.Hints.bad(rest, V.Marks.of(r), names), g)

def cons_none(m: Bad(), -k: Name(), -hs: List<&2, Sl.Hint>, h: {V.Hints.any(V.Hint.cons(V.Hint.bad(m, k), hs)) == False{} : Bool}) -> None_(m):
  match m:
    case None{}:
      {==}
    case Some{V.Misnamed{True{}, j}}:
      K.ft(None_(Some{V.Misnamed{True{}, j}}), h)
    case Some{V.Misnamed{False{}, j}}:
      K.ft(None_(Some{V.Misnamed{False{}, j}}), h)

def good_here(+k: Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +rest: Defs(), +r: Names(), +names: Nm.Trie<Bool>, +hk: Has(r, k), g: Good(Con{Bk.Def{k, T, v, o}, rest}, r, names)) -> None_(V.Term.bad(T, names, V.Term.bad(v, names, None{}))):
  cons_none(V.Term.bad(T, names, V.Term.bad(v, names, None{})), k, V.Hints.bad(rest, V.Marks.of(r), names),
    (%Equal.trans(Bool, Y.Marks.has(k, V.Marks.of(r)), Th.Names.has(r, k), True{}, Ck.marks(r, k), hk) : {V.Hints.any(V.Hint.cons(V.Def.bad(_, k, T, v, names), V.Hints.bad(rest, V.Marks.of(r), names))) == False{} : Bool}; g))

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
        (%Ck.marks(r, j) : {Bool.or(_, Bool.not(Y.Marks.has(j, names))) == True{} : Bool}; %Np.name.eq(k, j, e) : {Cl.Name.is_closed(_, V.Marks.of(r), names) == True{} : Bool}; c), hj))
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

def asked_if(b: Bool, +ds: Defs(), +ks: Names(), +k: Name(), +e: {Th.Names.has(ks, k) == b : Bool}, hd: Has(Sl.Defs.names(ds), k)) -> {Bool.or(Bool.not(b), Th.Names.has(R.Of(ds, ks), k)) == True{} : Bool}:
  match b:
    case True{}:
      R.names_asked(ds, ks, k, e, hd)
    case False{}:
      {==}

def name_in(+ds: Defs(), +ks: Names(), +r: Names(), +js: Names(), +er: {r == R.Of(ds, ks) : Names()}, +ej: {js == Refs(D.Defs.keep(ds, r), ks) : Names()}, +k: Name(), +hd: Has(Sl.Defs.names(ds), k), h: Has(js, k)) -> Has(r, k):
  %Equal.sym(Names(), r, R.Of(ds, ks), er) : Has(_, k)
  defs_in(D.Defs.keep(ds, R.Of(ds, ks)), ks, R.Of(ds, ks), H.Known(ds), k, R.names_closed(ds, ks), H.is_known(ds, k, hd), asked_if(Th.Names.has(ks, k), ds, ks, k, {==}, hd),
    (%er : Has(Refs(D.Defs.keep(ds, _), ks), k); %ej : Has(_, k); h))

# js has the names in each def of the part, and each name of js that a def has is in the part: so js is closed
def part_closed(xs: Defs(), +ds: Defs(), +ks: Names(), +r: Names(), +js: Names(), +er: {r == R.Of(ds, ks) : Names()}, +ej: {js == Refs(D.Defs.keep(ds, r), ks) : Names()}, +hn: R.In(Sl.Defs.names(xs), Sl.Defs.names(ds)), +h: R.In(Refs(D.Defs.keep(xs, r), ks), js)) -> {R.Closed(xs, js, js) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +W = Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js))
      +x = kept_if(Th.Names.has(r, k), k, T, v, o, D.Defs.keep(rest, r), ks, js, h)
      K.and.i(Bool.or(Bool.not(Th.Names.has(js, k)), W), R.Closed(rest, js, js),
        R.closed_less(Th.Names.has(js, k), Th.Names.has(r, k), W,
          y => name_in(ds, ks, r, js, er, ej, k, K.and.l(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(Sl.Defs.names(rest), Sl.Defs.names(ds)), hn), y),
          E.And.l({Bool.or(Bool.not(Th.Names.has(r, k)), W) == True{} : Bool}, R.In(Refs(D.Defs.keep(rest, r), ks), js), x)),
        part_closed(rest, ds, ks, r, js, er, ej, K.and.r(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(Sl.Defs.names(rest), Sl.Defs.names(ds)), hn),
          E.And.r({Bool.or(Bool.not(Th.Names.has(r, k)), W) == True{} : Bool}, R.In(Refs(D.Defs.keep(rest, r), ks), js), x)))

def names_from(+ds: Defs(), +ks: Names()) -> R.In(R.Of(ds, ks), Refs(D.Defs.keep(ds, R.Of(ds, ks)), ks)):
  +r = R.Of(ds, ks)
  +js = Refs(D.Defs.keep(ds, r), ks)
  R.names_least(ds, ks, js, refs_low(D.Defs.keep(ds, r), ks, js, O.in_self(js)), part_closed(ds, ds, ks, r, js, {==}, {==}, O.in_self(Sl.Defs.names(ds)), O.in_self(js)))

# A name with two defs in the part is asked, or a def of the part has it
# ----------------------------------------------------------------------

def part_ref(b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +u: Bk.Term, +o: Bool, +kept: Defs(), +ks: Names(), +names: Nm.Trie<Bool>, +j: Name(), +tw: Twice(names, j),
  hT: {b == True{} : Bool} -> None_(V.Term.bad(T, names, V.Term.bad(v, names, None{}))), hu: {b == True{} : Bool} -> None_(V.Term.bad(u, names, None{})), h: Has(Refs(D.Defs.keep.if(b, Bk.Def{k, T, u, o}, kept), ks), j)) -> Has(Refs(kept, ks), j):
  match b:
    case True{}:
      bad_ref(u, names, None{}, Refs(kept, ks), j, tw, hu({==}), bad_ref(T, names, V.Term.bad(v, names, None{}), R.Term.refs(u, Refs(kept, ks)), j, tw, hT({==}), h))
    case False{}:
      h

def Given(+open: Names(), +book: Defs(), ds: Defs()) -> Defs():
  D.Defs.fill(ds, open, V.World.given(open, book))

def body_y(+k: Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +rest: Defs(), +open: Names(), +book: Defs(), +r: Names(), +names: Nm.Trie<Bool>, +hk: Has(r, k), +g: Good(Con{Bk.Def{k, T, v, o}, rest}, r, names), +gb: Good(book, r, names)) ->
  None_(V.Term.bad(D.World.body(open, V.World.given(open, book), k, v), names, None{})):
  body_good(open, book, k, v, names, good_get(book, r, names, k, hk, gb), bad_tail(T, names, V.Term.bad(v, names, None{}), good_here(k, T, v, o, rest, r, names, hk, g)))

def part_asked(xs: Defs(), +open: Names(), +book: Defs(), +r: Names(), +ks: Names(), +names: Nm.Trie<Bool>, +j: Name(), +tw: Twice(names, j), +g: Good(xs, r, names), +gb: Good(book, r, names), h: Has(Refs(D.Defs.keep(Given(open, book, xs), r), ks), j)) -> Has(ks, j):
  match xs:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      part_asked(rest, open, book, r, ks, names, j, tw, good_rest(k, T, v, o, rest, r, names, g), gb,
        part_ref(Th.Names.has(r, k), k, T, v, D.World.body(open, V.World.given(open, book), k, v), o, D.Defs.keep(Given(open, book, rest), r), ks, names, j, tw,
          y => good_here(k, T, v, o, rest, r, names, y, g),
          y => body_y(k, T, v, o, rest, open, book, r, names, y, g, gb), h))

def twice_tail(m: Maybe<&2, Bool>, -k: Name(), -rest: Bad(), h: None_(V.Name.twice(m, k, rest))) -> None_(rest):
  match m:
    case Some{True{}}:
      no_some(None_(rest), V.Misnamed{True{}, k}, h)
    case Some{False{}}:
      h
    case None{}:
      h

def twice_if(b: Bool, -A: Type, +names: Nm.Trie<Bool>, +k: Name(), +j: Name(), +rest: Names(), +e: {Sd.Name.is_eq(k, j) == b : Bool}, +tw: Twice(names, j), +h: None_(V.Name.twice(Nm.Trie.get(Bool, k, names), k, V.Names.twice(rest, names))),
  hj: {Bool.or(b, Th.Names.has(rest, j)) == True{} : Bool}, go: None_(V.Names.twice(rest, names)) -> Has(rest, j) -> A) -> A:
  match b:
    case True{}:
      no_some(A, V.Misnamed{True{}, j}, (%tw : None_(V.Name.twice(_, j, V.Names.twice(rest, names))); %Np.name.eq(k, j, e) : None_(V.Name.twice(Nm.Trie.get(Bool, _, names), _, V.Names.twice(rest, names))); h))
    case False{}:
      go(twice_tail(Nm.Trie.get(Bool, k, names), k, V.Names.twice(rest, names), h), hj)

def not_twice(ks: Names(), -A: Type, +names: Nm.Trie<Bool>, +j: Name(), +tw: Twice(names, j), +h: None_(V.Names.twice(ks, names)), hj: Has(ks, j)) -> A:
  match ks:
    case Nil{}:
      K.ff(A, hj)
    case Con{+k, +rest}:
      twice_if(Sd.Name.is_eq(k, j), A, names, k, j, rest, {==}, tw, h, hj, y => z => not_twice(rest, A, names, j, tw, y, z))

# Each name of r has one def, or one has two
# ------------------------------------------

def Single(ds: Defs(), +r: Names()) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      Bool.and(Bool.or(Bool.not(Th.Names.has(r, k)), Bool.not(Th.Names.has(Sl.Defs.names(rest), k))), Single(rest, r))

type Dup<-ds: Defs(), -r: Names()> is Data:
  Dup{k: Name(), is_in: Has(r, k), two: {Nat.is_gt(Old.Defs.count(ds, k), 1n) == True{} : Bool}}

def gt_more(b: Bool, c: Nat, h: {Nat.is_gt(c, 1n) == True{} : Bool}) -> {Nat.is_gt(Old.Defs.count.if(b, c), 1n) == True{} : Bool}:
  match b c:
    case True{} 0n:
      K.ff({Nat.is_gt(1n, 1n) == True{} : Bool}, h)
    case True{} 1n+_:
      {==}
    case False{} c:
      h

def one_more(n: Nat, +ds: Defs(), +k: Name(), +e: {Old.Defs.count(ds, k) == n : Nat}, h: Has(Sl.Defs.names(ds), k)) -> {Nat.is_gt(1n+n, 1n) == True{} : Bool}:
  match n:
    case 0n:
      H.true_not({Nat.is_gt(1n, 1n) == True{} : Bool}, Th.Names.has(Sl.Defs.names(ds), k), h, H.none_there(ds, k, Equal.cong(Nat, Maybe<&2, Bool>, m => H.Counted(m), Old.Defs.count(ds, k), 0n, e)))
    case 1n+_:
      {==}

def dup_more(+k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), -r: Names(), x: Dup<rest, r>) -> Dup<Con{Bk.Def{k, T, v, o}, rest}, r>:
  match x:
    case Dup{+j, hj, two}:
      Dup{j, hj, gt_more(Sd.Name.is_eq(k, j), Old.Defs.count(rest, j), two)}

def dup_here(+k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), -r: Names(), hk: Has(r, k), h: Has(Sl.Defs.names(rest), k)) -> Dup<Con{Bk.Def{k, T, v, o}, rest}, r>:
  Dup{k, hk, (%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Nat.is_gt(Old.Defs.count.if(_, Old.Defs.count(rest, k)), 1n) == True{} : Bool}; one_more(Old.Defs.count(rest, k), rest, k, {==}, h))}

def dup_if(a: Bool, b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), +r: Names(), ea: {Th.Names.has(r, k) == a : Bool}, eb: {Th.Names.has(Sl.Defs.names(rest), k) == b : Bool},
  h: {Bool.and(Bool.or(Bool.not(a), Bool.not(b)), Single(rest, r)) == False{} : Bool}, go: {Single(rest, r) == False{} : Bool} -> Dup<rest, r>) -> Dup<Con{Bk.Def{k, T, v, o}, rest}, r>:
  match a b:
    case True{} True{}:
      dup_here(k, T, v, o, rest, r, ea, eb)
    case True{} False{}:
      dup_more(k, T, v, o, rest, r, go(h))
    case False{} _:
      dup_more(k, T, v, o, rest, r, go(h))

def dup(ds: Defs(), +r: Names(), h: {Single(ds, r) == False{} : Bool}) -> Dup<ds, r>:
  match ds:
    case Nil{}:
      K.ft(Dup<Nil{}, r>, h)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      dup_if(Th.Names.has(r, k), Th.Names.has(Sl.Defs.names(rest), k), k, T, v, o, rest, r, {==}, {==}, h, y => dup(rest, r, y))

def two_counted(n: Nat, h: {Nat.is_gt(n, 1n) == True{} : Bool}) -> {H.Counted(n) == Some{True{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      K.ff({None{} == Some{True{}} : Maybe<&2, Bool>}, h)
    case 1n:
      K.ff({Some{False{}} == Some{True{}} : Maybe<&2, Bool>}, h)
    case 1n+1n+_:
      {==}

def two_twice(+ds: Defs(), +k: Name(), h: {Nat.is_gt(Old.Defs.count(ds, k), 1n) == True{} : Bool}) -> Twice(H.Known(ds), k):
  Equal.trans(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, H.Known(ds)), H.Counted(Old.Defs.count(ds, k)), Some{True{}}, H.counted(ds, k), two_counted(Old.Defs.count(ds, k), h))

# With one def for each name, the choices fit
# -------------------------------------------

def Left.one(+k: Name(), r: Names(), open: Names(), l: Names()) -> Bool:
  Bool.or(Bool.not(Bool.and(Th.Names.has(r, k), Th.Names.has(open, k))), Th.Names.has(l, k))

# the holes of xs that are in r are left in l
def Left(xs: Defs(), +r: Names(), +open: Names(), +l: Names()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Bk.Def{+k, _, _, _}, rest}:
      Bool.and(Left.one(k, r, open, l), Left(rest, r, open, l))

def left_one(a: Bool, b: Bool) -> {Bool.or(Bool.not(Bool.and(a, b)), b) == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def left_self(xs: Defs(), +r: Names(), +open: Names()) -> {Left(xs, r, open, open) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      K.and.i(Left.one(k, r, open, open), Left(rest, r, open, open), left_one(Th.Names.has(r, k), Th.Names.has(open, k)), left_self(rest, r, open))

def drop_if(a: Bool, b: Bool, +j: Name(), +k: Name(), +n: Name(), +dropped: Names(), -more: Bool, +ea: {Sd.Name.is_eq(j, n) == a : Bool}, +eb: {Sd.Name.is_eq(j, k) == b : Bool}, +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}, h: {Bool.or(a, more) == True{} : Bool},
  go: {more == True{} : Bool} -> Has(dropped, n)) -> Has(Sl.Names.drop.if(b, j, dropped), n):
  match a b:
    case True{} True{}:
      H.true_not(Has(dropped, n), Sd.Name.is_eq(n, k), (%Np.name.eq(j, n, ea) : {Sd.Name.is_eq(_, k) == True{} : Bool}; eb), ne)
    case True{} False{}:
      N.or.l(Sd.Name.is_eq(j, n), Th.Names.has(dropped, n), ea)
    case False{} True{}:
      go(h)
    case False{} False{}:
      O.or_right(Sd.Name.is_eq(j, n), Th.Names.has(dropped, n), go(h))

# another name stays after a drop
def drop_has(l: Names(), +k: Name(), +n: Name(), +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}, h: Has(l, n)) -> Has(Sl.Names.drop(l, k), n):
  match l:
    case Nil{}:
      h
    case Con{+j, +rest}:
      drop_if(Sd.Name.is_eq(j, n), Sd.Name.is_eq(j, k), j, k, n, Sl.Names.drop(rest, k), Th.Names.has(rest, n), {==}, {==}, ne, h, y => drop_has(rest, k, n, ne, y))

def or_map(a: Bool, -b: Bool, -c: Bool, h: {Bool.or(a, b) == True{} : Bool}, go: {b == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.or(a, c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      go(h)

def left_drop(xs: Defs(), +r: Names(), +open: Names(), +l: Names(), +k: Name(), +no: {Th.Names.has(Sl.Defs.names(xs), k) == False{} : Bool}, +h: {Left(xs, r, open, l) == True{} : Bool}) -> {Left(xs, r, open, Sl.Names.drop(l, k)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, _, _, _}, +rest}:
      K.and.i(Left.one(n, r, open, Sl.Names.drop(l, k)), Left(rest, r, open, Sl.Names.drop(l, k)),
        or_map(Bool.not(Bool.and(Th.Names.has(r, n), Th.Names.has(open, n))), Th.Names.has(l, n), Th.Names.has(Sl.Names.drop(l, k), n), K.and.l(Left.one(n, r, open, l), Left(rest, r, open, l), h),
          y => drop_has(l, k, n, H.or_no_l(Sd.Name.is_eq(n, k), Th.Names.has(Sl.Defs.names(rest), k), no), y)),
        left_drop(rest, r, open, l, k, H.or_no_r(Sd.Name.is_eq(n, k), Th.Names.has(Sl.Defs.names(rest), k), no), K.and.r(Left.one(n, r, open, l), Left(rest, r, open, l), h)))

def single_no(a: Bool, b: Bool, h: {Bool.or(Bool.not(a), Bool.not(b)) == True{} : Bool}, e: {a == True{} : Bool}) -> {b == False{} : Bool}:
  match a b:
    case True{} True{}:
      K.ff({True{} == False{} : Bool}, h)
    case _ False{}:
      {==}
    case False{} True{}:
      K.ff({True{} == False{} : Bool}, e)

def left_at(a: Bool, b: Bool, -c: Bool, h: {Bool.or(Bool.not(Bool.and(a, b)), c) == True{} : Bool}, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {c == True{} : Bool}:
  match a b:
    case True{} True{}:
      h
    case True{} False{}:
      K.ff({c == True{} : Bool}, eb)
    case False{} _:
      K.ff({c == True{} : Bool}, ea)

def Fit(cs: List<&2, Sl.Choice>, l: Names(), ns: Names()) -> Data:
  {Sl.Choices.fit(cs, l, ns) == True{} : Bool}

def fit_open(b: Bool, +k: Name(), +u: Bk.Term, +cs: List<&2, Sl.Choice>, +l: Names(), +ns: Names(), hk: Has(ns, k), hl: {b == True{} : Bool} -> Has(l, k), dropped: {b == True{} : Bool} -> Fit(cs, Sl.Names.drop(l, k), ns), same: Fit(cs, l, ns)) ->
  Fit(V.Choices.if(b, k, u, cs), l, ns):
  match b:
    case True{}:
      K.and.i(Bool.and(Th.Names.has(l, k), Th.Names.has(ns, k)), Sl.Choices.fit(cs, Sl.Names.drop(l, k), ns), K.and.i(Th.Names.has(l, k), Th.Names.has(ns, k), hl({==}), hk), dropped({==}))
    case False{}:
      same

def fit_kept(a: Bool, +k: Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +kept: Defs(), +open: Names(), +l: Names(), +ns: Names(), one: {a == True{} : Bool} -> Fit(V.Choices.if(Th.Names.has(open, k), k, u, H.Of(kept, open)), l, ns), same: Fit(H.Of(kept, open), l, ns)) ->
  Fit(H.Of(D.Defs.keep.if(a, Bk.Def{k, T, u, o}, kept), open), l, ns):
  match a:
    case True{}:
      one({==})
    case False{}:
      same

def fit_all(xs: Defs(), +open: Names(), +w: Terms(), +r: Names(), +l: Names(), +ns: Names(), +one: {Single(xs, r) == True{} : Bool}, +hn: R.In(Sl.Defs.names(xs), ns), +lf: {Left(xs, r, open, l) == True{} : Bool}) ->
  Fit(H.Of(D.Defs.keep(D.Defs.fill(xs, open, w), r), open), l, ns):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +u = D.World.body(open, w, k, v)
      +kept = D.Defs.keep(D.Defs.fill(rest, open, w), r)
      +one2 = K.and.r(Bool.or(Bool.not(Th.Names.has(r, k)), Bool.not(Th.Names.has(Sl.Defs.names(rest), k))), Single(rest, r), one)
      +hn2 = K.and.r(Th.Names.has(ns, k), Th.Names.within(Sl.Defs.names(rest), ns), hn)
      +lf2 = K.and.r(Left.one(k, r, open, l), Left(rest, r, open, l), lf)
      fit_kept(Th.Names.has(r, k), k, T, u, o, kept, open, l, ns,
        +a => fit_open(Th.Names.has(open, k), k, u, H.Of(kept, open), l, ns, K.and.l(Th.Names.has(ns, k), Th.Names.within(Sl.Defs.names(rest), ns), hn),
          b => left_at(Th.Names.has(r, k), Th.Names.has(open, k), Th.Names.has(l, k), K.and.l(Left.one(k, r, open, l), Left(rest, r, open, l), lf), a, b),
          b => fit_all(rest, open, w, r, Sl.Names.drop(l, k), ns, one2, hn2,
            left_drop(rest, r, open, l, k, single_no(Th.Names.has(r, k), Th.Names.has(Sl.Defs.names(rest), k), K.and.l(Bool.or(Bool.not(Th.Names.has(r, k)), Bool.not(Th.Names.has(Sl.Defs.names(rest), k))), Single(rest, r), one), a), lf2)),
          fit_all(rest, open, w, r, l, ns, one2, hn2, lf2)),
        fit_all(rest, open, w, r, l, ns, one2, hn2, lf2))

# The hints of a part
# -------------------

def Filled(+book: Defs(), +open: Names()) -> Defs():
  Given(open, book, book)

def Rests(+book: Defs(), +open: Names(), asked: Names()) -> Names():
  R.Of(Filled(book, open), asked)

def no_dup(+book: Defs(), +open: Names(), +asked: Names(), -A: Type, +g: Good(book, Rests(book, open, asked), H.Known(book)), +ht: None_(V.Names.twice(asked, H.Known(book))), x: Dup<book, Rests(book, open, asked)>) -> A:
  match x:
    case Dup{+k, +hk, two}:
      +r = Rests(book, open, asked)
      +tw = two_twice(book, k, two)
      not_twice(asked, A, H.Known(book), k, tw, ht,
        part_asked(book, open, book, r, asked, H.Known(book), k, tw, g, g, O.has_in(r, Refs(D.Defs.keep(Filled(book, open), r), asked), k, names_from(Filled(book, open), asked), hk)))

def fit_if(b: Bool, +book: Defs(), +open: Names(), +asked: Names(), +e: {Single(book, Rests(book, open, asked)) == b : Bool}, +g: Good(book, Rests(book, open, asked), H.Known(book)), +ht: None_(V.Names.twice(asked, H.Known(book)))) ->
  Fit(H.Of(D.Defs.keep(Filled(book, open), Rests(book, open, asked)), open), open, Sl.Defs.names(book)):
  match b:
    case True{}:
      fit_all(book, open, V.World.given(open, book), Rests(book, open, asked), open, Sl.Defs.names(book), e, O.in_self(Sl.Defs.names(book)), left_self(book, Rests(book, open, asked), open))
    case False{}:
      no_dup(book, open, asked, Fit(H.Of(D.Defs.keep(Filled(book, open), Rests(book, open, asked)), open), open, Sl.Defs.names(book)), g, ht, dup(book, Rests(book, open, asked), e))

def bad_or(b: Bool, +bad: List<&2, Sl.Hint>, +e: {V.Hints.any(bad) == b : Bool}, go: {V.Hints.any(bad) == False{} : Bool} -> {False{} == True{} : Bool}) -> {V.Hints.any(bad) == True{} : Bool}:
  match b:
    case True{}:
      e
    case False{}:
      K.ff({V.Hints.any(bad) == True{} : Bool}, go(e))

def first_any(c: Bool, f: Bool, +choices: List<&2, Sl.Choice>, +why: List<&2, V.Why>, +bad: List<&2, Sl.Hint>, hc: {c == True{} : Bool}, hw: {Le.Any(why) == True{} : Bool}, go: {V.Hints.any(bad) == False{} : Bool} -> {f == True{} : Bool}) ->
  {V.Hints.any(V.Hints.first(Bool.and(c, f), choices, why, bad)) == True{} : Bool}:
  match c f:
    case True{} True{}:
      said_any(why, choices, bad, hw)
    case True{} False{}:
      bad_or(V.Hints.any(bad), bad, {==}, go)
    case False{} _:
      K.ff({V.Hints.any(bad) == True{} : Bool}, hc)

def rests_closed(+book: Defs(), +open: Names(), +asked: Names()) -> {Cl.Defs.closed(D.Defs.keep(Filled(book, open), Rests(book, open, asked)), V.Marks.of(Rests(book, open, asked)), H.Known(book)) == True{} : Bool}:
  %H.fill_names(book, open, V.World.given(open, book)) : {Cl.Defs.closed(D.Defs.keep(Filled(book, open), Rests(book, open, asked)), V.Marks.of(Rests(book, open, asked)), V.Names.of(_)) == True{} : Bool}
  R.names_closed(Filled(book, open), asked)

def part_any(+book: Defs(), +open: Names(), +asked: Names(), +why: List<&2, V.Why>, +hw: {Le.Any(why) == True{} : Bool}, +ht: None_(V.Names.twice(asked, H.Known(book)))) ->
  {V.Hints.any(V.Hints.of_part(V.Marks.of(Rests(book, open, asked)), D.Defs.keep(Filled(book, open), Rests(book, open, asked)), S.Instance{book, open}, H.Known(book), why)) == True{} : Bool}:
  +r = Rests(book, open, asked)
  +ds = D.Defs.keep(Filled(book, open), r)
  first_any(Cl.Defs.closed(ds, V.Marks.of(r), H.Known(book)), Sl.Choices.fit(H.Of(ds, open), open, Sl.Defs.names(book)), H.Of(ds, open), why, V.Hints.bad(book, V.Marks.of(r), H.Known(book)),
    rests_closed(book, open, asked), hw, y => fit_if(Single(book, r), book, open, asked, {==}, y, ht))

def Failed.all(f: V.Failed) -> List<&2, Sl.Hint>:
  match f:
    case V.Failed{_, _, all, _}:
      all

def told_given(i: S.Instance, +asked: Names(), -last: Bool, +why: List<&2, V.Why>, +hw: {Le.Any(why) == True{} : Bool}, +ht: None_(V.Names.twice(asked, H.Known(Old.Instance.book(i))))) ->
  {V.Hints.any(V.Hints.of_part(V.Marks.of(H.Resting(i, V.World.given(Sl.Instance.open(i), Old.Instance.book(i)), asked)), V.Defs.part(D.Instance.fill(i, V.World.given(Sl.Instance.open(i), Old.Instance.book(i))), V.Marks.of(H.Resting(i, V.World.given(Sl.Instance.open(i), Old.Instance.book(i)), asked))), i, H.Known(Old.Instance.book(i)), why)) == True{} : Bool}:
  match i:
    case S.Instance{+book, +open}:
      %Equal.sym(Defs(), V.Defs.part(Filled(book, open), V.Marks.of(Rests(book, open, asked))), D.Defs.keep(Filled(book, open), Rests(book, open, asked)), Ck.part_keep(Filled(book, open), Rests(book, open, asked))) :
        {V.Hints.any(V.Hints.of_part(V.Marks.of(Rests(book, open, asked)), _, S.Instance{book, open}, H.Known(book), why)) == True{} : Bool}
      part_any(book, open, asked, why, hw, ht)

def told_in(+i: S.Instance, +asked: Names(), -f: V.Failed, x: Sp.Failed.Of<i, V.World.given(Sl.Instance.open(i), Old.Instance.book(i)), asked, f>, +ht: None_(V.Names.twice(asked, H.Known(Old.Instance.book(i))))) -> {V.Hints.any(Failed.all(f)) == True{} : Bool}:
  match x:
    case Sp.Failed.Of{+big, +why, +gave_up, eh, ef}:
      +w = V.World.given(Sl.Instance.open(i), Old.Instance.book(i))
      +ks = H.Resting(i, w, asked)
      +ds = V.Defs.part(D.Instance.fill(i, w), V.Marks.of(ks))
      %Equal.sym(V.Failed, f, V.Failed.of(asked, Bool.or(big, Bool.not(gave_up)), V.Part{ks, V.Marks.of(ks)}, ds, i, H.Known(Old.Instance.book(i)), why), ef) : {V.Hints.any(Failed.all(_)) == True{} : Bool}
      told_given(i, asked, Bool.or(big, Bool.not(gave_up)), why, any_why(V.Sizes.of(big, ds), ds, why, gave_up, eh), ht)

# in the world of the book, a failure of names with one def each has a hint
def failed_told(+i: S.Instance, +w: Terms(), +asked: Names(), -f: V.Failed, x: Sp.Failed.Of<i, w, asked, f>, +ew: {w == V.World.given(Sl.Instance.open(i), Old.Instance.book(i)) : Terms()},
  +ht: {V.Names.twice(asked, V.Names.of(Sl.Defs.names(Old.Instance.book(i)))) == None{} : Maybe<&2, V.Misnamed>}) -> {V.Hints.any(Failed.all(f)) == True{} : Bool}:
  told_in(i, asked, f, (%ew : Sp.Failed.Of<i, _, asked, f>; x), ht)

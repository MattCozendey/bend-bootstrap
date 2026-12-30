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
import ./solver_names.bend as N
import ./solver_out.bend as O
import ./solver_rest.bend as R
import ../../../Shared/proofs/u32.bend as U321
import ./term_refs.bend as Tr
import ./ctx.bend as Ctx

# A failure has a hint
# ====================
#
# When the core refuses a part, or gives up in it, its letters tell of a def. The hint of that def is left out only
# when the solver is not sure of the part; and then the part has a name with two defs, which is a hint too.

def Has(a: Ctx.Names(), k: Ctx.Name()) -> Data:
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

def Letters(+n: Sl.Sizes, +ds: Ctx.Defs()) -> List<&2, Word(8n)>:
  V.Core.letters(n, ds)

def letters_len(+n: Sl.Sizes, +ds: Ctx.Defs()) -> {List.length(&2, Word(8n), Letters(n, ds)) == U32.to_nat(V.Defs.count(ds)) : Nat}:
  %Ck.reply_letters(n, ds) : {List.length(&2, Word(8n), _) == U32.to_nat(V.Defs.count(ds)) : Nat}
  Le.ask_letters(Sl.Commands.whole(n, ds), V.Defs.count(ds))

def sure_core(+n: Sl.Sizes, ds: Ctx.Defs(), +hf: {Nu.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}) -> {Le.Sure(V.Core.heard(n, ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      Le.sure_heard(Con{d, rest}, Letters(n, Con{d, rest}), 0n, Nil{}, True{},
        Equal.trans(Nat, List.length(&2, Word(8n), Letters(n, Con{d, rest})), U32.to_nat(V.Defs.count(Con{d, rest})), List.length(&2, Bk.Def, Con{d, rest}), letters_len(n, Con{d, rest}),
          some_if(U32.is_zero(U32.from_nat(List.length(&2, Bk.Def, Con{d, rest}))), U32.from_nat(List.length(&2, Bk.Def, Con{d, rest})), List.length(&2, Bk.Def, rest), {==}, U321.to.from(List.length(&2, Bk.Def, Con{d, rest}), hf))), hf, {==})

# A def with no bad name
# ----------------------

def Bad() -> Data:
  Maybe<&2, V.Misnamed>

def None_(m: Bad()) -> Data:
  {m == None{} : Bad()}

def Twice(names: Nm.Trie<Bool>, k: Ctx.Name()) -> Data:
  {Nm.Trie.get(Bool, k, names) == Some{True{}} : Maybe<&2, Bool>}

def is_no(m: Bad()) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{_}:
      False{}

def no_some(-A: Type, -x: V.Misnamed, h: {Some{x} == None{} : Bad()}) -> A:
  K.ff(A, Equal.cong(Bad(), Bool, m => is_no(m), Some{x}, None{}, h))

def tail_if(m: Maybe<&2, Bool>, -k: Ctx.Name(), -rest: Bad(), h: None_(V.Name.bad(m, k, rest))) -> None_(rest):
  match m:
    case Some{False{}}:
      h
    case Some{True{}}:
      no_some(None_(rest), V.Misnamed{True{}, k}, h)
    case None{}:
      no_some(None_(rest), V.Misnamed{False{}, k}, h)

def bad_step(+ns: Nm.Trie<Bool>, +k: Ctx.Name(), +r: Bad()) -> Bad():
  V.Name.bad(Nm.Trie.get(Bool, k, ns), k, r)

def bad_tail_go(x: Tr.RTree, +names: Nm.Trie<Bool>, +rest: Bad(), h: None_(Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_step, names, x, rest))) -> None_(rest):
  Tr.rfold_back(~Nm.Trie<Bool>, ~Unit, ~Bad(), ~bad_step, ~(_ => _ => r => None_(r)), ~(ns => _ => k => r => y => tail_if(Nm.Trie.get(Bool, k, ns), k, r, y)), names, Unit{}, x, rest, h)

def bad_tail(t: Bk.Term, +names: Nm.Trie<Bool>, +rest: Bad(), h: None_(V.Term.bad(t, names, rest))) -> None_(rest):
  Tr.with_term(t, u => None_(V.Term.bad(u, names, rest)) -> None_(rest), +u => h0 => bad_tail_go(Tr.rtree(u), names, rest, (%Tr.bad_eq(names, u, rest) : None_(_); h0)))(h)

def ref_if(b: Bool, +names: Nm.Trie<Bool>, +k: Ctx.Name(), +rest: Bad(), -l: Ctx.Names(), +j: Ctx.Name(), +e: {Sd.Name.is_eq(k, j) == b : Bool}, +tw: Twice(names, j), +h: None_(V.Name.bad(Nm.Trie.get(Bool, k, names), k, rest)), hr: {Bool.or(b, Th.Names.has(l, j)) == True{} : Bool}) -> Has(l, j):
  match b:
    case True{}:
      no_some(Has(l, j), V.Misnamed{True{}, j}, (%tw : None_(V.Name.bad(_, j, rest)); %Np.name.eq(k, j, e) : None_(V.Name.bad(Nm.Trie.get(Bool, _, names), _, rest)); h))
    case False{}:
      hr

# a name with two defs is not in a term with no bad name
def bad_ref_go(x: Tr.RTree, +names: Nm.Trie<Bool>, +rest: Bad(), +l: Ctx.Names(), +j: Ctx.Name(), +tw: Twice(names, j), +h: None_(Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_step, names, x, rest)), hr: Has(Tr.rfold(~Unit, ~Ctx.Names(), ~R.refs_step, Unit{}, x, l), j)) -> Has(l, j):
  match x:
    case Tr.RTree.nil{}:
      hr
    case Tr.RTree.ref{+k}:
      ref_if(Sd.Name.is_eq(k, j), names, k, rest, l, j, {==}, tw, h, hr)
    case Tr.RTree.two{+a, +b}:
      +rb = Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_step, names, b, rest)
      +lb = Tr.rfold(~Unit, ~Ctx.Names(), ~R.refs_step, Unit{}, b, l)
      bad_ref_go(b, names, rest, l, j, tw, bad_tail_go(a, names, rb, h), bad_ref_go(a, names, rb, lb, j, tw, h, hr))
    case Tr.RTree.tri{+a, +b, +c0}:
      +rc = Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_step, names, c0, rest)
      +rb = Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_step, names, b, rc)
      +lc = Tr.rfold(~Unit, ~Ctx.Names(), ~R.refs_step, Unit{}, c0, l)
      +lb = Tr.rfold(~Unit, ~Ctx.Names(), ~R.refs_step, Unit{}, b, lc)
      +hb = bad_tail_go(a, names, rb, h)
      bad_ref_go(c0, names, rest, l, j, tw, bad_tail_go(b, names, rc, hb), bad_ref_go(b, names, rc, lc, j, tw, hb, bad_ref_go(a, names, rb, lb, j, tw, h, hr)))

def bad_ref(t: Bk.Term, +names: Nm.Trie<Bool>, +rest: Bad(), +l: Ctx.Names(), +j: Ctx.Name(), +tw: Twice(names, j), +h: None_(V.Term.bad(t, names, rest)), hr: Has(R.Term.refs(t, l), j)) -> Has(l, j):
  Tr.with_term(t, u => @+h0: None_(V.Term.bad(u, names, rest)) -> Has(R.Term.refs(u, l), j) -> Has(l, j), +u => +h0 => hr0 =>
    bad_ref_go(Tr.rtree(u), names, rest, l, j, tw, (%Tr.bad_eq(names, u, rest) : None_(_); h0), (%R.refs_eq(u, l) : Has(_, j); hr0)))(h, hr)

# The defs with names in r have no bad name
def Hinted(hs: List<&2, Sl.Hint>) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def Good(ds: Ctx.Defs(), r: Ctx.Names(), +names: Nm.Trie<Bool>) -> Data:
  {Hinted(V.Hints.within(V.Hints.bad(ds, names), V.Marks.of(r))) == False{} : Bool}

def put_rest(b: Bool, -h: Sl.Hint, -hs: List<&2, Sl.Hint>, g: {Hinted(V.Hint.put(b, h, hs)) == False{} : Bool}) -> {Hinted(hs) == False{} : Bool}:
  match b:
    case True{}:
      g
    case False{}:
      K.ft({Hinted(hs) == False{} : Bool}, g)

def cons_rest(m: Bad(), +k: Ctx.Name(), +hs: List<&2, Sl.Hint>, +s: Nm.Trie<Bool>, g: {Hinted(V.Hints.within(V.Hint.cons(V.Hint.bad(m, k), hs), s)) == False{} : Bool}) -> {Hinted(V.Hints.within(hs, s)) == False{} : Bool}:
  match m:
    case None{}:
      g
    case Some{V.Misnamed{True{}, +j}}:
      put_rest(Bool.not(Y.Marks.has(k, s)), Sl.Hint.twice{Some{k}, j}, V.Hints.within(hs, s), g)
    case Some{V.Misnamed{False{}, +j}}:
      put_rest(Bool.not(Y.Marks.has(k, s)), Sl.Hint.missing{Some{k}, j}, V.Hints.within(hs, s), g)

def good_rest(+k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +rest: Ctx.Defs(), +r: Ctx.Names(), +names: Nm.Trie<Bool>, g: Good(Con{Bk.Def{k, T, v, o}, rest}, r, names)) -> Good(rest, r, names):
  cons_rest(V.Term.bad(T, names, V.Term.bad(v, names, None{})), k, V.Hints.bad(rest, names), V.Marks.of(r), g)

def put_none(-A: Type, -b: Bool, -h: Sl.Hint, -hs: List<&2, Sl.Hint>, eb: {b == True{} : Bool}, g: {Hinted(V.Hint.put(Bool.not(b), h, hs)) == False{} : Bool}) -> A:
  K.ft(A, (%eb : {Hinted(V.Hint.put(Bool.not(_), h, hs)) == False{} : Bool}; g))

def cons_none(m: Bad(), +k: Ctx.Name(), +hs: List<&2, Sl.Hint>, +s: Nm.Trie<Bool>, hk: {Y.Marks.has(k, s) == True{} : Bool}, g: {Hinted(V.Hints.within(V.Hint.cons(V.Hint.bad(m, k), hs), s)) == False{} : Bool}) -> None_(m):
  match m:
    case None{}:
      {==}
    case Some{V.Misnamed{True{}, +j}}:
      put_none(None_(Some{V.Misnamed{True{}, j}}), Y.Marks.has(k, s), Sl.Hint.twice{Some{k}, j}, V.Hints.within(hs, s), hk, g)
    case Some{V.Misnamed{False{}, +j}}:
      put_none(None_(Some{V.Misnamed{False{}, j}}), Y.Marks.has(k, s), Sl.Hint.missing{Some{k}, j}, V.Hints.within(hs, s), hk, g)

def good_here(+k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +rest: Ctx.Defs(), +r: Ctx.Names(), +names: Nm.Trie<Bool>, +hk: Has(r, k), g: Good(Con{Bk.Def{k, T, v, o}, rest}, r, names)) -> None_(V.Term.bad(T, names, V.Term.bad(v, names, None{}))):
  cons_none(V.Term.bad(T, names, V.Term.bad(v, names, None{})), k, V.Hints.bad(rest, names), V.Marks.of(r), Equal.trans(Bool, Y.Marks.has(k, V.Marks.of(r)), Th.Names.has(r, k), True{}, Ck.marks(r, k), hk), g)

def get_if(b: Bool, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Ctx.Defs(), +r: Ctx.Names(), +names: Nm.Trie<Bool>, +k: Ctx.Name(), +e: {Sd.Name.is_eq(n, k) == b : Bool}, +hk: Has(r, k), g: Good(Con{Bk.Def{n, T, v, o}, rest}, r, names),
  go: None_(V.Term.bad(V.Given.body(Ev.Book.get(rest, k)), names, None{}))) -> None_(V.Term.bad(V.Given.body(Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(rest, k))), names, None{})):
  match b:
    case True{}:
      bad_tail(T, names, V.Term.bad(v, names, None{}), good_here(n, T, v, o, rest, r, names, (%Equal.sym(Ctx.Name(), n, k, Np.name.eq(n, k, e)) : Has(r, _); hk), g))
    case False{}:
      go

def good_get(ds: Ctx.Defs(), +r: Ctx.Names(), +names: Nm.Trie<Bool>, +k: Ctx.Name(), +hk: Has(r, k), +g: Good(ds, r, names)) -> None_(V.Term.bad(V.Given.body(Ev.Book.get(ds, k)), names, None{})):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      get_if(Sd.Name.is_eq(n, k), n, T, v, o, rest, r, names, k, {==}, hk, g, good_get(rest, r, names, k, hk, good_rest(n, T, v, o, rest, r, names, g)))

def body_if(b: Bool, +n: Ctx.Name(), +k: Ctx.Name(), +book: Ctx.Defs(), +u: Bk.Term, +names: Nm.Trie<Bool>, +e: {Sd.Name.is_eq(n, k) == b : Bool}, hg: None_(V.Term.bad(V.Given.body(Ev.Book.get(book, k)), names, None{})), go: None_(V.Term.bad(u, names, None{}))) ->
  None_(V.Term.bad(D.World.body.if(b, V.Given.body(Ev.Book.get(book, n)), u), names, None{})):
  match b:
    case True{}:
      %Equal.sym(Ctx.Name(), n, k, Np.name.eq(n, k, e)) : None_(V.Term.bad(V.Given.body(Ev.Book.get(book, _)), names, None{}))
      hg
    case False{}:
      go

# the given body of a hole is the one of the first def
def body_good(open: Ctx.Names(), +book: Ctx.Defs(), +k: Ctx.Name(), +v: Bk.Term, +names: Nm.Trie<Bool>, +hg: None_(V.Term.bad(V.Given.body(Ev.Book.get(book, k)), names, None{})), hv: None_(V.Term.bad(v, names, None{}))) ->
  None_(V.Term.bad(D.World.body(open, V.World.given(open, book), k, v), names, None{})):
  match open:
    case Nil{}:
      hv
    case Con{+n, +rest}:
      body_if(Sd.Name.is_eq(n, k), n, k, book, D.World.body(rest, V.World.given(rest, book), k, v), names, {==}, hg, body_good(rest, book, k, v, names, hg, hv))

# Each name of a part is asked, or a def of the part has it
# ---------------------------------------------------------

def Refs(ds: Ctx.Defs(), l: Ctx.Names()) -> Ctx.Names():
  match ds:
    case Nil{}:
      l
    case Con{Bk.Def{_, T, v, _}, rest}:
      R.Term.refs(T, R.Term.refs(v, Refs(rest, l)))

def refs_low(ds: Ctx.Defs(), +l: Ctx.Names(), +js: Ctx.Names(), +h: R.In(Refs(ds, l), js)) -> R.In(l, js):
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

def ref_in(b: Bool, +k: Ctx.Name(), +j: Ctx.Name(), +l: Ctx.Names(), +r: Ctx.Names(), +names: Nm.Trie<Bool>, +e: {Sd.Name.is_eq(k, j) == b : Bool}, +c: {Cl.Name.is_closed(k, V.Marks.of(r), names) == True{} : Bool}, +hj: {Y.Marks.has(j, names) == True{} : Bool}, h: {Bool.or(b, Th.Names.has(l, j)) == True{} : Bool}) ->
  {Bool.or(Th.Names.has(l, j), Th.Names.has(r, j)) == True{} : Bool}:
  match b:
    case True{}:
      O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), R.cover_out(Th.Names.has(r, j), Y.Marks.has(j, names),
        (%Ck.marks(r, j) : {Bool.or(_, Bool.not(Y.Marks.has(j, names))) == True{} : Bool}; %Np.name.eq(k, j, e) : {Cl.Name.is_closed(_, V.Marks.of(r), names) == True{} : Bool}; c), hj))
    case False{}:
      N.or.l(Th.Names.has(l, j), Th.Names.has(r, j), h)

def term_in_go(x: Tr.RTree, +l: Ctx.Names(), +r: Ctx.Names(), +names: Nm.Trie<Bool>, +j: Ctx.Name(),
  +c: {Tr.rand(~K.P2(Nm.Trie<Bool>, Nm.Trie<Bool>), ~True{}, ~Tr.closed_p, (V.Marks.of(r), names), x) == True{} : Bool},
  +hj: {Y.Marks.has(j, names) == True{} : Bool}, h: Has(Tr.rfold(~Unit, ~Ctx.Names(), ~R.refs_step, Unit{}, x, l), j)) ->
  {Bool.or(Th.Names.has(l, j), Th.Names.has(r, j)) == True{} : Bool}:
  match x:
    case Tr.RTree.nil{}:
      N.or.l(Th.Names.has(l, j), Th.Names.has(r, j), h)
    case Tr.RTree.ref{+k}:
      ref_in(Sd.Name.is_eq(k, j), k, j, l, r, names, {==}, c, hj, h)
    case Tr.RTree.two{+a, +b}:
      +lb = Tr.rfold(~Unit, ~Ctx.Names(), ~R.refs_step, Unit{}, b, l)
      +ca = Tr.rand(~K.P2(Nm.Trie<Bool>, Nm.Trie<Bool>), ~True{}, ~Tr.closed_p, (V.Marks.of(r), names), a)
      +cb = Tr.rand(~K.P2(Nm.Trie<Bool>, Nm.Trie<Bool>), ~True{}, ~Tr.closed_p, (V.Marks.of(r), names), b)
      or_go(Th.Names.has(lb, j), Th.Names.has(l, j), Th.Names.has(r, j), term_in_go(a, lb, r, names, j, K.and.l(ca, cb, c), hj, h),
        y0 => term_in_go(b, l, r, names, j, K.and.r(ca, cb, c), hj, y0), z => O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), z))
    case Tr.RTree.tri{+a, +b, +c0}:
      +lc = Tr.rfold(~Unit, ~Ctx.Names(), ~R.refs_step, Unit{}, c0, l)
      +lb = Tr.rfold(~Unit, ~Ctx.Names(), ~R.refs_step, Unit{}, b, lc)
      +ca = Tr.rand(~K.P2(Nm.Trie<Bool>, Nm.Trie<Bool>), ~True{}, ~Tr.closed_p, (V.Marks.of(r), names), a)
      +cb = Tr.rand(~K.P2(Nm.Trie<Bool>, Nm.Trie<Bool>), ~True{}, ~Tr.closed_p, (V.Marks.of(r), names), b)
      +cc = Tr.rand(~K.P2(Nm.Trie<Bool>, Nm.Trie<Bool>), ~True{}, ~Tr.closed_p, (V.Marks.of(r), names), c0)
      +cbc = K.and.r(ca, Bool.and(cb, cc), c)
      or_go(Th.Names.has(lb, j), Th.Names.has(l, j), Th.Names.has(r, j), term_in_go(a, lb, r, names, j, K.and.l(ca, Bool.and(cb, cc), c), hj, h),
        y0 => or_go(Th.Names.has(lc, j), Th.Names.has(l, j), Th.Names.has(r, j), term_in_go(b, lc, r, names, j, K.and.l(cb, cc, cbc), hj, y0),
          y1 => term_in_go(c0, l, r, names, j, K.and.r(cb, cc, cbc), hj, y1), z => O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), z)),
        z => O.or_right(Th.Names.has(l, j), Th.Names.has(r, j), z))

def term_in(t: Bk.Term, +l: Ctx.Names(), +r: Ctx.Names(), +names: Nm.Trie<Bool>, +j: Ctx.Name(), +c: {Cl.Term.closed(t, V.Marks.of(r), names) == True{} : Bool}, +hj: {Y.Marks.has(j, names) == True{} : Bool}, h: Has(R.Term.refs(t, l), j)) ->
  {Bool.or(Th.Names.has(l, j), Th.Names.has(r, j)) == True{} : Bool}:
  Tr.with_term(t, u => @+c0: {Cl.Term.closed(u, V.Marks.of(r), names) == True{} : Bool} -> Has(R.Term.refs(u, l), j) -> {Bool.or(Th.Names.has(l, j), Th.Names.has(r, j)) == True{} : Bool}, +u => +c0 => h0 =>
    term_in_go(Tr.rtree(u), l, r, names, j, (%Tr.closed_eq(V.Marks.of(r), names, u) : {_ == True{} : Bool}; c0), hj, (%R.refs_eq(u, l) : Has(_, j); h0)))(c, h)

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

def defs_in(xs: Ctx.Defs(), +l: Ctx.Names(), +r: Ctx.Names(), +names: Nm.Trie<Bool>, +j: Ctx.Name(), +c: {Cl.Defs.closed(xs, V.Marks.of(r), names) == True{} : Bool}, +hj: {Y.Marks.has(j, names) == True{} : Bool}, +hl: {Bool.or(Bool.not(Th.Names.has(l, j)), Th.Names.has(r, j)) == True{} : Bool}, h: Has(Refs(xs, l), j)) -> Has(r, j):
  match xs:
    case Nil{}:
      or_not(Th.Names.has(l, j), Th.Names.has(r, j), hl, h)
    case Con{Bk.Def{_, +T, +v, _}, +rest}:
      or_out(Th.Names.has(R.Term.refs(v, Refs(rest, l)), j), Th.Names.has(r, j), term_in(T, R.Term.refs(v, Refs(rest, l)), r, names, j, K.and.l(Cl.Term.closed(T, V.Marks.of(r), names), Bool.and(Cl.Term.closed(v, V.Marks.of(r), names), Cl.Defs.closed(rest, V.Marks.of(r), names)), c), hj, h),
        y => or_out(Th.Names.has(Refs(rest, l), j), Th.Names.has(r, j), term_in(v, Refs(rest, l), r, names, j, K.and.l(Cl.Term.closed(v, V.Marks.of(r), names), Cl.Defs.closed(rest, V.Marks.of(r), names), K.and.r(Cl.Term.closed(T, V.Marks.of(r), names), Bool.and(Cl.Term.closed(v, V.Marks.of(r), names), Cl.Defs.closed(rest, V.Marks.of(r), names)), c)), hj, y),
          z => defs_in(rest, l, r, names, j, K.and.r(Cl.Term.closed(v, V.Marks.of(r), names), Cl.Defs.closed(rest, V.Marks.of(r), names), K.and.r(Cl.Term.closed(T, V.Marks.of(r), names), Bool.and(Cl.Term.closed(v, V.Marks.of(r), names), Cl.Defs.closed(rest, V.Marks.of(r), names)), c)), hj, hl, z)))

def kept_if(b: Bool, +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Ctx.Defs(), +l: Ctx.Names(), +js: Ctx.Names(), +h: R.In(Refs(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, kept), l), js)) ->
  Sp.And<{Bool.or(Bool.not(b), Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js))) == True{} : Bool}, R.In(Refs(kept, l), js)>:
  match b:
    case True{}:
      +g = R.refs_tail(T, R.Term.refs(v, Refs(kept, l)), js, h)
      Sp.And{K.and.i(Sl.Term.within(T, js), Sl.Term.within(v, js), R.refs_within(T, R.Term.refs(v, Refs(kept, l)), js, h), R.refs_within(v, Refs(kept, l), js, g)), R.refs_tail(v, Refs(kept, l), js, g)}
    case False{}:
      Sp.And{{==}, h}

def asked_if(b: Bool, +ds: Ctx.Defs(), +ks: Ctx.Names(), +k: Ctx.Name(), +e: {Th.Names.has(ks, k) == b : Bool}, hd: Has(Sl.Defs.names(ds), k)) -> {Bool.or(Bool.not(b), Th.Names.has(R.Of(ds, ks), k)) == True{} : Bool}:
  match b:
    case True{}:
      R.names_asked(ds, ks, k, e, hd)
    case False{}:
      {==}

def name_in(+ds: Ctx.Defs(), +ks: Ctx.Names(), +r: Ctx.Names(), +js: Ctx.Names(), +er: {r == R.Of(ds, ks) : Ctx.Names()}, +ej: {js == Refs(D.Defs.keep(ds, r), ks) : Ctx.Names()}, +k: Ctx.Name(), +hd: Has(Sl.Defs.names(ds), k), h: Has(js, k)) -> Has(r, k):
  %Equal.sym(Ctx.Names(), r, R.Of(ds, ks), er) : Has(_, k)
  defs_in(D.Defs.keep(ds, R.Of(ds, ks)), ks, R.Of(ds, ks), H.Known(ds), k, R.names_closed(ds, ks), H.is_known(ds, k, hd), asked_if(Th.Names.has(ks, k), ds, ks, k, {==}, hd),
    (%er : Has(Refs(D.Defs.keep(ds, _), ks), k); %ej : Has(_, k); h))

# js has the names in each def of the part, and each name of js that a def has is in the part: so js is closed
def part_closed(xs: Ctx.Defs(), +ds: Ctx.Defs(), +ks: Ctx.Names(), +r: Ctx.Names(), +js: Ctx.Names(), +er: {r == R.Of(ds, ks) : Ctx.Names()}, +ej: {js == Refs(D.Defs.keep(ds, r), ks) : Ctx.Names()}, +hn: R.In(Sl.Defs.names(xs), Sl.Defs.names(ds)), +h: R.In(Refs(D.Defs.keep(xs, r), ks), js)) -> {R.Closed(xs, js, js) == True{} : Bool}:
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

def names_from(+ds: Ctx.Defs(), +ks: Ctx.Names()) -> R.In(R.Of(ds, ks), Refs(D.Defs.keep(ds, R.Of(ds, ks)), ks)):
  +r = R.Of(ds, ks)
  +js = Refs(D.Defs.keep(ds, r), ks)
  R.names_least(ds, ks, js, refs_low(D.Defs.keep(ds, r), ks, js, O.in_self(js)), part_closed(ds, ds, ks, r, js, {==}, {==}, O.in_self(Sl.Defs.names(ds)), O.in_self(js)))

# A name with two defs in the part is asked, or a def of the part has it
# ----------------------------------------------------------------------

def part_ref(b: Bool, +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +u: Bk.Term, +o: Bool, +kept: Ctx.Defs(), +ks: Ctx.Names(), +names: Nm.Trie<Bool>, +j: Ctx.Name(), +tw: Twice(names, j),
  hT: {b == True{} : Bool} -> None_(V.Term.bad(T, names, V.Term.bad(v, names, None{}))), hu: {b == True{} : Bool} -> None_(V.Term.bad(u, names, None{})), h: Has(Refs(D.Defs.keep.if(b, Bk.Def{k, T, u, o}, kept), ks), j)) -> Has(Refs(kept, ks), j):
  match b:
    case True{}:
      bad_ref(u, names, None{}, Refs(kept, ks), j, tw, hu({==}), bad_ref(T, names, V.Term.bad(v, names, None{}), R.Term.refs(u, Refs(kept, ks)), j, tw, hT({==}), h))
    case False{}:
      h

def Given(+open: Ctx.Names(), +book: Ctx.Defs(), ds: Ctx.Defs()) -> Ctx.Defs():
  D.Defs.fill(ds, open, V.World.given(open, book))

def body_y(+k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +rest: Ctx.Defs(), +open: Ctx.Names(), +book: Ctx.Defs(), +r: Ctx.Names(), +names: Nm.Trie<Bool>, +hk: Has(r, k), +g: Good(Con{Bk.Def{k, T, v, o}, rest}, r, names), +gb: Good(book, r, names)) ->
  None_(V.Term.bad(D.World.body(open, V.World.given(open, book), k, v), names, None{})):
  body_good(open, book, k, v, names, good_get(book, r, names, k, hk, gb), bad_tail(T, names, V.Term.bad(v, names, None{}), good_here(k, T, v, o, rest, r, names, hk, g)))

def part_asked(xs: Ctx.Defs(), +open: Ctx.Names(), +book: Ctx.Defs(), +r: Ctx.Names(), +ks: Ctx.Names(), +names: Nm.Trie<Bool>, +j: Ctx.Name(), +tw: Twice(names, j), +g: Good(xs, r, names), +gb: Good(book, r, names), h: Has(Refs(D.Defs.keep(Given(open, book, xs), r), ks), j)) -> Has(ks, j):
  match xs:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      part_asked(rest, open, book, r, ks, names, j, tw, good_rest(k, T, v, o, rest, r, names, g), gb,
        part_ref(Th.Names.has(r, k), k, T, v, D.World.body(open, V.World.given(open, book), k, v), o, D.Defs.keep(Given(open, book, rest), r), ks, names, j, tw,
          y => good_here(k, T, v, o, rest, r, names, y, g),
          y => body_y(k, T, v, o, rest, open, book, r, names, y, g, gb), h))

def twice_tail(m: Maybe<&2, Bool>, -k: Ctx.Name(), -rest: Bad(), h: None_(V.Name.twice(m, k, rest))) -> None_(rest):
  match m:
    case Some{True{}}:
      no_some(None_(rest), V.Misnamed{True{}, k}, h)
    case Some{False{}}:
      h
    case None{}:
      h

def twice_if(b: Bool, -A: Type, +names: Nm.Trie<Bool>, +k: Ctx.Name(), +j: Ctx.Name(), +rest: Ctx.Names(), +e: {Sd.Name.is_eq(k, j) == b : Bool}, +tw: Twice(names, j), +h: None_(V.Name.twice(Nm.Trie.get(Bool, k, names), k, V.Names.twice(rest, names))),
  hj: {Bool.or(b, Th.Names.has(rest, j)) == True{} : Bool}, go: None_(V.Names.twice(rest, names)) -> Has(rest, j) -> A) -> A:
  match b:
    case True{}:
      no_some(A, V.Misnamed{True{}, j}, (%tw : None_(V.Name.twice(_, j, V.Names.twice(rest, names))); %Np.name.eq(k, j, e) : None_(V.Name.twice(Nm.Trie.get(Bool, _, names), _, V.Names.twice(rest, names))); h))
    case False{}:
      go(twice_tail(Nm.Trie.get(Bool, k, names), k, V.Names.twice(rest, names), h), hj)

def not_twice(ks: Ctx.Names(), -A: Type, +names: Nm.Trie<Bool>, +j: Ctx.Name(), +tw: Twice(names, j), +h: None_(V.Names.twice(ks, names)), hj: Has(ks, j)) -> A:
  match ks:
    case Nil{}:
      K.ff(A, hj)
    case Con{+k, +rest}:
      twice_if(Sd.Name.is_eq(k, j), A, names, k, j, rest, {==}, tw, h, hj, y => z => not_twice(rest, A, names, j, tw, y, z))

# Each name of r has one def, or one has two
# ------------------------------------------

def Single(ds: Ctx.Defs(), +r: Ctx.Names()) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      Bool.and(Bool.or(Bool.not(Th.Names.has(r, k)), Bool.not(Th.Names.has(Sl.Defs.names(rest), k))), Single(rest, r))

type Dup<-ds: Ctx.Defs(), -r: Ctx.Names()> is Data:
  Dup{k: Ctx.Name(), is_in: Has(r, k), two: {Nat.is_gt(Sl.Defs.count(ds, k), 1n) == True{} : Bool}}

def gt_more(b: Bool, c: Nat, h: {Nat.is_gt(c, 1n) == True{} : Bool}) -> {Nat.is_gt(Sl.Defs.count.if(b, c), 1n) == True{} : Bool}:
  match b c:
    case True{} 0n:
      K.ff({Nat.is_gt(1n, 1n) == True{} : Bool}, h)
    case True{} 1n+_:
      {==}
    case False{} c:
      h

def one_more(n: Nat, +ds: Ctx.Defs(), +k: Ctx.Name(), +e: {Sl.Defs.count(ds, k) == n : Nat}, h: Has(Sl.Defs.names(ds), k)) -> {Nat.is_gt(1n+n, 1n) == True{} : Bool}:
  match n:
    case 0n:
      H.true_not({Nat.is_gt(1n, 1n) == True{} : Bool}, Th.Names.has(Sl.Defs.names(ds), k), h, H.none_there(ds, k, Equal.cong(Nat, Maybe<&2, Bool>, m => H.Counted(m), Sl.Defs.count(ds, k), 0n, e)))
    case 1n+_:
      {==}

def dup_more(+k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Ctx.Defs(), -r: Ctx.Names(), x: Dup<rest, r>) -> Dup<Con{Bk.Def{k, T, v, o}, rest}, r>:
  match x:
    case Dup{+j, hj, two}:
      Dup{j, hj, gt_more(Sd.Name.is_eq(k, j), Sl.Defs.count(rest, j), two)}

def dup_here(+k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Ctx.Defs(), -r: Ctx.Names(), hk: Has(r, k), h: Has(Sl.Defs.names(rest), k)) -> Dup<Con{Bk.Def{k, T, v, o}, rest}, r>:
  Dup{k, hk, (%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Nat.is_gt(Sl.Defs.count.if(_, Sl.Defs.count(rest, k)), 1n) == True{} : Bool}; one_more(Sl.Defs.count(rest, k), rest, k, {==}, h))}

def dup_if(a: Bool, b: Bool, +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Ctx.Defs(), +r: Ctx.Names(), ea: {Th.Names.has(r, k) == a : Bool}, eb: {Th.Names.has(Sl.Defs.names(rest), k) == b : Bool},
  h: {Bool.and(Bool.or(Bool.not(a), Bool.not(b)), Single(rest, r)) == False{} : Bool}, go: {Single(rest, r) == False{} : Bool} -> Dup<rest, r>) -> Dup<Con{Bk.Def{k, T, v, o}, rest}, r>:
  match a b:
    case True{} True{}:
      dup_here(k, T, v, o, rest, r, ea, eb)
    case True{} False{}:
      dup_more(k, T, v, o, rest, r, go(h))
    case False{} _:
      dup_more(k, T, v, o, rest, r, go(h))

def dup(ds: Ctx.Defs(), +r: Ctx.Names(), h: {Single(ds, r) == False{} : Bool}) -> Dup<ds, r>:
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

def two_twice(+ds: Ctx.Defs(), +k: Ctx.Name(), h: {Nat.is_gt(Sl.Defs.count(ds, k), 1n) == True{} : Bool}) -> Twice(H.Known(ds), k):
  Equal.trans(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, H.Known(ds)), H.Counted(Sl.Defs.count(ds, k)), Some{True{}}, H.counted(ds, k), two_counted(Sl.Defs.count(ds, k), h))

# With one def for each name, the choices fit
# -------------------------------------------

def Left.one(+k: Ctx.Name(), r: Ctx.Names(), open: Ctx.Names(), l: Ctx.Names()) -> Bool:
  Bool.or(Bool.not(Bool.and(Th.Names.has(r, k), Th.Names.has(open, k))), Th.Names.has(l, k))

# the holes of xs that are in r are left in l
def Left(xs: Ctx.Defs(), +r: Ctx.Names(), +open: Ctx.Names(), +l: Ctx.Names()) -> Bool:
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

def left_self(xs: Ctx.Defs(), +r: Ctx.Names(), +open: Ctx.Names()) -> {Left(xs, r, open, open) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      K.and.i(Left.one(k, r, open, open), Left(rest, r, open, open), left_one(Th.Names.has(r, k), Th.Names.has(open, k)), left_self(rest, r, open))

def drop_if(a: Bool, b: Bool, +j: Ctx.Name(), +k: Ctx.Name(), +n: Ctx.Name(), +dropped: Ctx.Names(), -more: Bool, +ea: {Sd.Name.is_eq(j, n) == a : Bool}, +eb: {Sd.Name.is_eq(j, k) == b : Bool}, +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}, h: {Bool.or(a, more) == True{} : Bool},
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
def drop_has(l: Ctx.Names(), +k: Ctx.Name(), +n: Ctx.Name(), +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}, h: Has(l, n)) -> Has(Sl.Names.drop(l, k), n):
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

def left_drop(xs: Ctx.Defs(), +r: Ctx.Names(), +open: Ctx.Names(), +l: Ctx.Names(), +k: Ctx.Name(), +no: {Th.Names.has(Sl.Defs.names(xs), k) == False{} : Bool}, +h: {Left(xs, r, open, l) == True{} : Bool}) -> {Left(xs, r, open, Sl.Names.drop(l, k)) == True{} : Bool}:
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

def Fit(cs: List<&2, Sl.Choice>, l: Ctx.Names(), ns: Ctx.Names()) -> Data:
  {Sl.Choices.fit(cs, l, ns) == True{} : Bool}

def fit_open(b: Bool, +k: Ctx.Name(), +u: Bk.Term, +cs: List<&2, Sl.Choice>, +l: Ctx.Names(), +ns: Ctx.Names(), hk: Has(ns, k), hl: {b == True{} : Bool} -> Has(l, k), dropped: {b == True{} : Bool} -> Fit(cs, Sl.Names.drop(l, k), ns), same: Fit(cs, l, ns)) ->
  Fit(V.Choices.if(b, k, u, cs), l, ns):
  match b:
    case True{}:
      K.and.i(Bool.and(Th.Names.has(l, k), Th.Names.has(ns, k)), Sl.Choices.fit(cs, Sl.Names.drop(l, k), ns), K.and.i(Th.Names.has(l, k), Th.Names.has(ns, k), hl({==}), hk), dropped({==}))
    case False{}:
      same

def fit_kept(a: Bool, +k: Ctx.Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +kept: Ctx.Defs(), +open: Ctx.Names(), +l: Ctx.Names(), +ns: Ctx.Names(), one: {a == True{} : Bool} -> Fit(V.Choices.if(Th.Names.has(open, k), k, u, H.Of(kept, open)), l, ns), same: Fit(H.Of(kept, open), l, ns)) ->
  Fit(H.Of(D.Defs.keep.if(a, Bk.Def{k, T, u, o}, kept), open), l, ns):
  match a:
    case True{}:
      one({==})
    case False{}:
      same

def fit_all(xs: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.Terms(), +r: Ctx.Names(), +l: Ctx.Names(), +ns: Ctx.Names(), +one: {Single(xs, r) == True{} : Bool}, +hn: R.In(Sl.Defs.names(xs), ns), +lf: {Left(xs, r, open, l) == True{} : Bool}) ->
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

def Filled(+book: Ctx.Defs(), +open: Ctx.Names()) -> Ctx.Defs():
  Given(open, book, book)

def Rests(+book: Ctx.Defs(), +open: Ctx.Names(), asked: Ctx.Names()) -> Ctx.Names():
  R.Of(Filled(book, open), asked)

def no_dup(+book: Ctx.Defs(), +open: Ctx.Names(), +asked: Ctx.Names(), -A: Type, +g: Good(book, Rests(book, open, asked), H.Known(book)), +ht: None_(V.Names.twice(asked, H.Known(book))), x: Dup<book, Rests(book, open, asked)>) -> A:
  match x:
    case Dup{+k, +hk, two}:
      +r = Rests(book, open, asked)
      +tw = two_twice(book, k, two)
      not_twice(asked, A, H.Known(book), k, tw, ht,
        part_asked(book, open, book, r, asked, H.Known(book), k, tw, g, g, O.has_in(r, Refs(D.Defs.keep(Filled(book, open), r), asked), k, names_from(Filled(book, open), asked), hk)))

def fit_if(b: Bool, +book: Ctx.Defs(), +open: Ctx.Names(), +asked: Ctx.Names(), +e: {Single(book, Rests(book, open, asked)) == b : Bool}, +g: Good(book, Rests(book, open, asked), H.Known(book)), +ht: None_(V.Names.twice(asked, H.Known(book)))) ->
  Fit(H.Of(D.Defs.keep(Filled(book, open), Rests(book, open, asked)), open), open, Sl.Defs.names(book)):
  match b:
    case True{}:
      fit_all(book, open, V.World.given(open, book), Rests(book, open, asked), open, Sl.Defs.names(book), e, O.in_self(Sl.Defs.names(book)), left_self(book, Rests(book, open, asked), open))
    case False{}:
      no_dup(book, open, asked, Fit(H.Of(D.Defs.keep(Filled(book, open), Rests(book, open, asked)), open), open, Sl.Defs.names(book)), g, ht, dup(book, Rests(book, open, asked), e))

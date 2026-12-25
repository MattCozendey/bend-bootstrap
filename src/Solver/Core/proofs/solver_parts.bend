import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as Nu
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../impl.bend as S
import ../../spec.bend as D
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
import ./solver_told.bend as To

# The part of a question in the part of a run
# ===========================================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Has(a: Names(), k: Name()) -> Data:
  {Th.Names.has(a, k) == True{} : Bool}

# A part has only names of defs
# -----------------------------

def kept_known(xs: Defs(), +ds: Defs(), +l: Names(), +ks: Names(), +hx: O.In(Sl.Defs.names(xs), Sl.Defs.names(ds)), +hk: O.In(ks, Sl.Defs.names(ds))) -> O.In(R.Kept(xs, l, ks), Sl.Defs.names(ds)):
  match xs:
    case Nil{}:
      hk
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      kept_known(rest, ds, R.Next(Th.Names.has(l, k), T, v, l), R.Put(Th.Names.has(l, k), k, ks), K.and.r(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(Sl.Defs.names(rest), Sl.Defs.names(ds)), hx),
        R.put_in(Th.Names.has(l, k), k, ks, Sl.Defs.names(ds), hk, y => K.and.l(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(Sl.Defs.names(rest), Sl.Defs.names(ds)), hx)))

def more_known(n: Nat, +m: Nat, +xs: Defs(), +ds: Defs(), +l: Names(), +hx: O.In(Sl.Defs.names(xs), Sl.Defs.names(ds))) -> O.In(Y.Rest.more(n, m, xs, R.At(xs, l)), Sl.Defs.names(ds)):
  match n:
    case 0n:
      kept_known(xs, ds, l, Nil{}, hx, {==})
    case 1n++p:
      +l2 = R.Pass(xs, l)
      +c = List.length(&2, Name(), R.Kept(xs, l, Nil{}))
      %Equal.sym(Y.Rest, Y.Rest.go(xs, Y.Rest{Nil{}, V.Marks.of(l2)}), R.At(xs, l2), R.go_is(xs, l2, Nil{})) : O.In(Y.Rest.then(Nat.is_eq(c, m), R.Kept(xs, l, Nil{}), u => Y.Rest.more(p, c, xs, _)), Sl.Defs.names(ds))
      R.then_if(r => O.In(r, Sl.Defs.names(ds)), Nat.is_eq(c, m), R.Kept(xs, l, Nil{}), c, m, {==}, u => Y.Rest.more(p, c, xs, R.At(xs, l2)),
        e => kept_known(xs, ds, l, Nil{}, hx, {==}), e => more_known(p, c, xs, ds, l2, hx))

def turn_names(xs: Defs(), +ys: Defs(), +ns: Names(), +hx: O.In(Sl.Defs.names(xs), ns), +hy: O.In(Sl.Defs.names(ys), ns)) -> O.In(Sl.Defs.names(R.Turn(xs, ys)), ns):
  match xs:
    case Nil{}:
      hy
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      turn_names(rest, Con{Bk.Def{k, T, v, o}, ys}, ns, K.and.r(Th.Names.has(ns, k), Th.Names.within(Sl.Defs.names(rest), ns), hx),
        K.and.i(Th.Names.has(ns, k), Th.Names.within(Sl.Defs.names(ys), ns), K.and.l(Th.Names.has(ns, k), Th.Names.within(Sl.Defs.names(rest), ns), hx), hy))

# each name of a part has a def
def names_known(+ds: Defs(), +ks: Names()) -> O.In(R.Of(ds, ks), Sl.Defs.names(ds)):
  +xs = R.Rev(ds)
  %Equal.sym(Y.Rest, Y.Rest.go(xs, Y.Rest{Nil{}, V.Marks.of(ks)}), R.At(xs, ks), R.go_is(xs, ks, Nil{})) : O.In(Y.Rest.more(List.length(&2, Bk.Def, xs), 0n, xs, _), Sl.Defs.names(ds))
  more_known(List.length(&2, Bk.Def, xs), 0n, xs, ds, ks, turn_names(ds, Nil{}, Sl.Defs.names(ds), O.in_self(Sl.Defs.names(ds)), {==}))

# The part of fewer names
# -----------------------

def there_if(b: Bool, +ds: Defs(), +ks: Names(), +r: Names(), +k: Name(), +e: {Th.Names.has(ks, k) == b : Bool}, +cv: {R.Cover(ks, r, Sl.Defs.names(ds)) == True{} : Bool}, hd: Has(Sl.Defs.names(ds), k)) -> {Bool.or(Bool.not(b), Th.Names.has(r, k)) == True{} : Bool}:
  match b:
    case True{}:
      R.cover_in(k, r, Sl.Defs.names(ds), R.cover_at(ks, r, Sl.Defs.names(ds), k, cv, e), hd)
    case False{}:
      {==}

# js: the names in r, and the names ks. A name of js that a def has is in r
def in_part(+ds: Defs(), +ks: Names(), +r: Names(), +hc: {Cl.Defs.closed(D.Defs.keep(ds, r), V.Marks.of(r), H.Known(ds)) == True{} : Bool}, +cv: {R.Cover(ks, r, Sl.Defs.names(ds)) == True{} : Bool}, +k: Name(), +hd: Has(Sl.Defs.names(ds), k), h: Has(To.Refs(D.Defs.keep(ds, r), ks), k)) -> Has(r, k):
  To.defs_in(D.Defs.keep(ds, r), ks, r, H.Known(ds), k, hc, H.is_known(ds, k, hd), there_if(Th.Names.has(ks, k), ds, ks, r, k, {==}, cv, hd), h)

def js_closed(xs: Defs(), +ds: Defs(), +ks: Names(), +r: Names(), +hc: {Cl.Defs.closed(D.Defs.keep(ds, r), V.Marks.of(r), H.Known(ds)) == True{} : Bool}, +js: Names(), +ej: {js == To.Refs(D.Defs.keep(ds, r), ks) : Names()}, +cv: {R.Cover(ks, r, Sl.Defs.names(ds)) == True{} : Bool},
  +hn: O.In(Sl.Defs.names(xs), Sl.Defs.names(ds)), +h: O.In(To.Refs(D.Defs.keep(xs, r), ks), js)) -> {R.Closed(xs, js, js) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +W = Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js))
      +x = To.kept_if(Th.Names.has(r, k), k, T, v, o, D.Defs.keep(rest, r), ks, js, h)
      K.and.i(Bool.or(Bool.not(Th.Names.has(js, k)), W), R.Closed(rest, js, js),
        R.closed_less(Th.Names.has(js, k), Th.Names.has(r, k), W,
          y => in_part(ds, ks, r, hc, cv, k, K.and.l(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(Sl.Defs.names(rest), Sl.Defs.names(ds)), hn), (%ej : Has(_, k); y)),
          E.And.l({Bool.or(Bool.not(Th.Names.has(r, k)), W) == True{} : Bool}, O.In(To.Refs(D.Defs.keep(rest, r), ks), js), x)),
        js_closed(rest, ds, ks, r, hc, js, ej, cv, K.and.r(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(Sl.Defs.names(rest), Sl.Defs.names(ds)), hn),
          E.And.r({Bool.or(Bool.not(Th.Names.has(r, k)), W) == True{} : Bool}, O.In(To.Refs(D.Defs.keep(rest, r), ks), js), x)))

def both_in(xs: Names(), +ds: Defs(), +ks: Names(), +r: Names(), +hc: {Cl.Defs.closed(D.Defs.keep(ds, r), V.Marks.of(r), H.Known(ds)) == True{} : Bool}, +cv: {R.Cover(ks, r, Sl.Defs.names(ds)) == True{} : Bool}, +hd: O.In(xs, Sl.Defs.names(ds)), +hj: O.In(xs, To.Refs(D.Defs.keep(ds, r), ks))) -> O.In(xs, r):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +js = To.Refs(D.Defs.keep(ds, r), ks)
      K.and.i(Th.Names.has(r, k), Th.Names.within(rest, r),
        in_part(ds, ks, r, hc, cv, k, K.and.l(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(rest, Sl.Defs.names(ds)), hd), K.and.l(Th.Names.has(js, k), Th.Names.within(rest, js), hj)),
        both_in(rest, ds, ks, r, hc, cv, K.and.r(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(rest, Sl.Defs.names(ds)), hd), K.and.r(Th.Names.has(js, k), Th.Names.within(rest, js), hj)))

# the part of ks is in each list r that has the names of its defs, and the names ks, as far as defs have them
def closed_less(+ds: Defs(), +ks: Names(), +r: Names(), +hc: {Cl.Defs.closed(D.Defs.keep(ds, r), V.Marks.of(r), H.Known(ds)) == True{} : Bool}, +cv: {R.Cover(ks, r, Sl.Defs.names(ds)) == True{} : Bool}) -> O.In(R.Of(ds, ks), r):
  +js = To.Refs(D.Defs.keep(ds, r), ks)
  both_in(R.Of(ds, ks), ds, ks, r, hc, cv, names_known(ds, ks),
    R.names_least(ds, ks, js, To.refs_low(D.Defs.keep(ds, r), ks, js, O.in_self(js)), js_closed(ds, ds, ks, r, hc, js, {==}, cv, O.in_self(Sl.Defs.names(ds)), O.in_self(js))))

# when each name of ks that a def has is in the part of all, the part of ks is in it
def part_less(+ds: Defs(), +ks: Names(), +all: Names(), +cv: {R.Cover(ks, R.Of(ds, all), Sl.Defs.names(ds)) == True{} : Bool}) -> O.In(R.Of(ds, ks), R.Of(ds, all)):
  closed_less(ds, ks, R.Of(ds, all), R.names_closed(ds, all), cv)

def cover_sub(xs: Names(), +r: Names(), +ns: Names(), +h: O.In(xs, r)) -> {R.Cover(xs, r, ns) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(R.Cover.one(k, r, ns), R.Cover(rest, r, ns), N.or.l(Th.Names.has(r, k), Bool.not(Th.Names.has(ns, k)), K.and.l(Th.Names.has(r, k), Th.Names.within(rest, r), h)), cover_sub(rest, r, ns, K.and.r(Th.Names.has(r, k), Th.Names.within(rest, r), h)))

# so it is for names that are in the part
def part_in(+ds: Defs(), +ks: Names(), +all: Names(), +h: O.In(ks, R.Of(ds, all))) -> O.In(R.Of(ds, ks), R.Of(ds, all)):
  part_less(ds, ks, all, cover_sub(ks, R.Of(ds, all), Sl.Defs.names(ds), h))

# The letters of a run
# --------------------

# a letter for each def, when their number fits
def letters_all(+n: Sl.Sizes, +d: Bk.Def, +rest: Defs(), +h: {Nu.fits(32n, List.length(&2, Bk.Def, Con{d, rest})) == True{} : Bool}) -> {List.length(&2, Word(8n), V.Core.letters(n, Con{d, rest})) == List.length(&2, Bk.Def, Con{d, rest}) : Nat}:
  Equal.trans(Nat, List.length(&2, Word(8n), V.Core.letters(n, Con{d, rest})), U32.to_nat(V.Defs.count(Con{d, rest})), List.length(&2, Bk.Def, Con{d, rest}), To.letters_len(n, Con{d, rest}),
    To.some_if(U32.is_zero(U32.from_nat(List.length(&2, Bk.Def, Con{d, rest}))), U32.from_nat(List.length(&2, Bk.Def, Con{d, rest})), List.length(&2, Bk.Def, rest), {==}, Ix.to.from(List.length(&2, Bk.Def, Con{d, rest}), h)))

# A part with no bad name has all names of its defs
# --------------------------------------------------

def out_if(m: Maybe<&2, Bool>, -k: Name(), -rest: To.Bad(), -l: Names(), h: To.None_(V.Name.bad(m, k, rest))) -> {O.Out.if(Ck.is_marked(m), k, l) == l : Names()}:
  match m:
    case Some{False{}}:
      {==}
    case Some{True{}}:
      {==}
    case None{}:
      To.no_some({Con{k, l} == l : Names()}, V.Misnamed{False{}, k}, h)

def term_out(t: Bk.Term, +names: Nm.Trie<Bool>, +rest: To.Bad(), +l: Names(), +h: To.None_(V.Term.bad(t, names, rest))) -> {O.Term.out(t, names, l) == l : Names()}:
  match t:
    case Bk.Term.Ref{+k}:
      out_if(Nm.Trie.get(Bool, k, names), k, rest, l, h)
    case Bk.Term.Ann{+x0, +T0}:
      Equal.trans(Names(), O.Term.out(x0, names, O.Term.out(T0, names, l)), O.Term.out(T0, names, l), l,
        term_out(x0, names, V.Term.bad(T0, names, rest), O.Term.out(T0, names, l), h), term_out(T0, names, rest, l, To.bad_tail(x0, names, V.Term.bad(T0, names, rest), h)))
    case Bk.Term.Let{_, +x0, +f0}:
      Equal.trans(Names(), O.Term.out(x0, names, O.Term.out(f0, names, l)), O.Term.out(f0, names, l), l,
        term_out(x0, names, V.Term.bad(f0, names, rest), O.Term.out(f0, names, l), h), term_out(f0, names, rest, l, To.bad_tail(x0, names, V.Term.bad(f0, names, rest), h)))
    case Bk.Term.Typ{+q0}:
      term_out(q0, names, rest, l, h)
    case Bk.Term.Min{+a0, +b0}:
      Equal.trans(Names(), O.Term.out(a0, names, O.Term.out(b0, names, l)), O.Term.out(b0, names, l), l,
        term_out(a0, names, V.Term.bad(b0, names, rest), O.Term.out(b0, names, l), h), term_out(b0, names, rest, l, To.bad_tail(a0, names, V.Term.bad(b0, names, rest), h)))
    case Bk.Term.All{_, +A0, +B0}:
      Equal.trans(Names(), O.Term.out(A0, names, O.Term.out(B0, names, l)), O.Term.out(B0, names, l), l,
        term_out(A0, names, V.Term.bad(B0, names, rest), O.Term.out(B0, names, l), h), term_out(B0, names, rest, l, To.bad_tail(A0, names, V.Term.bad(B0, names, rest), h)))
    case Bk.Term.Lam{_, +f0}:
      term_out(f0, names, rest, l, h)
    case Bk.Term.App{_, +f0, +x0}:
      Equal.trans(Names(), O.Term.out(f0, names, O.Term.out(x0, names, l)), O.Term.out(x0, names, l), l,
        term_out(f0, names, V.Term.bad(x0, names, rest), O.Term.out(x0, names, l), h), term_out(x0, names, rest, l, To.bad_tail(f0, names, V.Term.bad(x0, names, rest), h)))
    case Bk.Term.Sig{_, +A0, +B0}:
      Equal.trans(Names(), O.Term.out(A0, names, O.Term.out(B0, names, l)), O.Term.out(B0, names, l), l,
        term_out(A0, names, V.Term.bad(B0, names, rest), O.Term.out(B0, names, l), h), term_out(B0, names, rest, l, To.bad_tail(A0, names, V.Term.bad(B0, names, rest), h)))
    case Bk.Term.Tup{_, +a0, +b0}:
      Equal.trans(Names(), O.Term.out(a0, names, O.Term.out(b0, names, l)), O.Term.out(b0, names, l), l,
        term_out(a0, names, V.Term.bad(b0, names, rest), O.Term.out(b0, names, l), h), term_out(b0, names, rest, l, To.bad_tail(a0, names, V.Term.bad(b0, names, rest), h)))
    case Bk.Term.Prj{+h0}:
      term_out(h0, names, rest, l, h)
    case Bk.Term.Mat{_, +h0, +m0}:
      Equal.trans(Names(), O.Term.out(h0, names, O.Term.out(m0, names, l)), O.Term.out(m0, names, l), l,
        term_out(h0, names, V.Term.bad(m0, names, rest), O.Term.out(m0, names, l), h), term_out(m0, names, rest, l, To.bad_tail(h0, names, V.Term.bad(m0, names, rest), h)))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      Equal.trans(Names(), O.Term.out(a0, names, O.Term.out(b0, names, O.Term.out(T0, names, l))), O.Term.out(b0, names, O.Term.out(T0, names, l)), l,
        term_out(a0, names, V.Term.bad(b0, names, V.Term.bad(T0, names, rest)), O.Term.out(b0, names, O.Term.out(T0, names, l)), h), Equal.trans(Names(), O.Term.out(b0, names, O.Term.out(T0, names, l)), O.Term.out(T0, names, l), l,
        term_out(b0, names, V.Term.bad(T0, names, rest), O.Term.out(T0, names, l), To.bad_tail(a0, names, V.Term.bad(b0, names, V.Term.bad(T0, names, rest)), h)), term_out(T0, names, rest, l, To.bad_tail(b0, names, V.Term.bad(T0, names, rest), To.bad_tail(a0, names, V.Term.bad(b0, names, V.Term.bad(T0, names, rest)), h)))))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      Equal.trans(Names(), O.Term.out(e0, names, O.Term.out(P0, names, O.Term.out(f0, names, l))), O.Term.out(P0, names, O.Term.out(f0, names, l)), l,
        term_out(e0, names, V.Term.bad(P0, names, V.Term.bad(f0, names, rest)), O.Term.out(P0, names, O.Term.out(f0, names, l)), h), Equal.trans(Names(), O.Term.out(P0, names, O.Term.out(f0, names, l)), O.Term.out(f0, names, l), l,
        term_out(P0, names, V.Term.bad(f0, names, rest), O.Term.out(f0, names, l), To.bad_tail(e0, names, V.Term.bad(P0, names, V.Term.bad(f0, names, rest)), h)), term_out(f0, names, rest, l, To.bad_tail(P0, names, V.Term.bad(f0, names, rest), To.bad_tail(e0, names, V.Term.bad(P0, names, V.Term.bad(f0, names, rest)), h)))))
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

def def_out(b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +u: Bk.Term, +o: Bool, +kept: Defs(), +names: Nm.Trie<Bool>, +l: Names(), hT: {b == True{} : Bool} -> To.None_(V.Term.bad(T, names, V.Term.bad(v, names, None{}))), hu: {b == True{} : Bool} -> To.None_(V.Term.bad(u, names, None{})),
  +ih: {O.Defs.out(kept, names, l) == l : Names()}) -> {O.Defs.out(D.Defs.keep.if(b, Bk.Def{k, T, u, o}, kept), names, l) == l : Names()}:
  match b:
    case True{}:
      Equal.trans(Names(), O.Term.out(T, names, O.Term.out(u, names, O.Defs.out(kept, names, l))), O.Term.out(u, names, O.Defs.out(kept, names, l)), l, term_out(T, names, V.Term.bad(v, names, None{}), O.Term.out(u, names, O.Defs.out(kept, names, l)), hT({==})),
        Equal.trans(Names(), O.Term.out(u, names, O.Defs.out(kept, names, l)), O.Defs.out(kept, names, l), l, term_out(u, names, None{}, O.Defs.out(kept, names, l), hu({==})), ih))
    case False{}:
      ih

def given_out(xs: Defs(), +open: Names(), +book: Defs(), +r: Names(), +names: Nm.Trie<Bool>, +l: Names(), +g: To.Good(xs, r, names), +gb: To.Good(book, r, names)) -> {O.Defs.out(D.Defs.keep(To.Given(open, book, xs), r), names, l) == l : Names()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      def_out(Th.Names.has(r, k), k, T, v, D.World.body(open, V.World.given(open, book), k, v), o, D.Defs.keep(To.Given(open, book, rest), r), names, l,
        y => To.good_here(k, T, v, o, rest, r, names, y, g), y => To.body_y(k, T, v, o, rest, open, book, r, names, y, g, gb),
        given_out(rest, open, book, r, names, l, To.good_rest(k, T, v, o, rest, r, names, g), gb))

# in the world of the book: with no missing or twice hint in it, the part has each name of its defs
def part_strict(+book: Defs(), +open: Names(), +ks: Names(), +g: To.Good(book, To.Rests(book, open, ks), H.Known(book))) -> {Sl.Defs.within(D.Defs.keep(To.Filled(book, open), To.Rests(book, open, ks)), To.Rests(book, open, ks)) == True{} : Bool}:
  +r = To.Rests(book, open, ks)
  %given_out(book, open, book, r, H.Known(book), r, g, g) : {Sl.Defs.within(D.Defs.keep(To.Filled(book, open), r), _) == True{} : Bool}
  H.outer_within(S.Instance{book, open}, V.World.given(open, book), r, To.rests_closed(book, open, ks))

# Each letter that is not 1 is told of
# ------------------------------------

def Bytes() -> Data:
  List<&2, Word(8n)>

def Heard.why(x: V.Heard) -> List<&2, V.Why>:
  match x:
    case V.Heard{why, _, _}:
      why

def put_every(bad: Bool, -P: V.Why -> Data, +k: Name(), +j: Nat, +b: Word(8n), +why: List<&2, V.Why>, h: Sp.Every(V.Why, V.Why.put(bad, k, j, b, why), P)) -> Sp.Every(V.Why, why, P):
  match bad:
    case True{}:
      E.And.r(P(V.Why{j, k, b}), Sp.Every(V.Why, why, P), h)
    case False{}:
      h

# what holds of all that is told holds of what was told before
def heard_every(ds: Defs(), bs: Bytes(), -P: V.Why -> Data, +from: Nat, +why: List<&2, V.Why>, +clean: Bool, +g: Bool, h: Sp.Every(V.Why, Heard.why(V.Heard.of(ds, bs, from, why, clean, g)), P)) -> Sp.Every(V.Why, why, P):
  match ds bs:
    case Nil{} _:
      h
    case Con{_, _} Nil{}:
      h
    case Con{+d, +rest} Con{+b, +more}:
      +bad = Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b)))
      put_every(bad, P, La.Def.name(d), from, b, why,
        heard_every(rest, more, P, 1n+from, V.Why.put(bad, La.Def.name(d), from, b, why), Bool.and(clean, Bool.and(V.Index.fits(from), V.Byte.is_one(b))), Bool.or(g, Sl.Letter.gives_up(Sd.Byte.to_u32(b))), h))

def put_here(+b: Word(8n), -P: V.Why -> Data, +k: Name(), +from: Nat, +why: List<&2, V.Why>, +no: {V.Byte.is_one(b) == False{} : Bool}, +hf: {V.Index.fits(from) == True{} : Bool},
  h: Sp.Every(V.Why, V.Why.put(Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b))), k, from, b, why), P)) -> P(V.Why{from, k, b}):
  E.And.l(P(V.Why{from, k, b}), Sp.Every(V.Why, why, P),
    (%no : Sp.Every(V.Why, V.Why.put(Bool.and(True{}, Bool.not(_)), k, from, b, why), P);
     %hf : Sp.Every(V.Why, V.Why.put(Bool.and(_, Bool.not(V.Byte.is_one(b))), k, from, b, why), P); h))

# so what holds of all that is told holds of each def with another letter than 1
def heard_at(ds: Defs(), bs: Bytes(), j: Nat, -P: V.Why -> Data, +from: Nat, +why: List<&2, V.Why>, +clean: Bool, +g: Bool, +d: Bk.Def, +b: Word(8n), +hd: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>},
  +hb: {La.Bytes.at(bs, j) == Some{b} : Maybe<&2, Word(8n)>}, +no: {V.Byte.is_one(b) == False{} : Bool}, +hf: {Nu.fits(32n, Nat.add(from, j)) == True{} : Bool}, h: Sp.Every(V.Why, Heard.why(V.Heard.of(ds, bs, from, why, clean, g)), P)) -> P(V.Why{Nat.add(from, j), La.Def.name(d), b}):
  match ds bs j:
    case Nil{} _ _:
      K.none.some(Bk.Def, P(V.Why{Nat.add(from, j), La.Def.name(d), b}), d, hd)
    case Con{_, _} Nil{} _:
      K.none.some(Word(8n), P(V.Why{Nat.add(from, j), La.Def.name(d), b}), b, hb)
    case Con{+d2, +rest} Con{+b2, +more} 0n:
      %Equal.sym(Nat, Nat.add(from, 0n), from, K.add.zero(from)) : P(V.Why{_, La.Def.name(d), b})
      %K.some.inj(Bk.Def, d2, d, hd) : P(V.Why{from, La.Def.name(_), b})
      %K.some.inj(Word(8n), b2, b, hb) : P(V.Why{from, La.Def.name(d2), _})
      put_here(b2, P, La.Def.name(d2), from, why, (%Equal.sym(Word(8n), b2, b, K.some.inj(Word(8n), b2, b, hb)) : {V.Byte.is_one(_) == False{} : Bool}; no), Le.index_fits(from, (%K.add.zero(from) : {Nu.fits(32n, _) == True{} : Bool}; hf)),
        heard_every(rest, more, P, 1n+from, V.Why.put(Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b2))), La.Def.name(d2), from, b2, why), Bool.and(clean, Bool.and(V.Index.fits(from), V.Byte.is_one(b2))), Bool.or(g, Sl.Letter.gives_up(Sd.Byte.to_u32(b2))), h))
    case Con{+d2, +rest} Con{+b2, +more} 1n++p:
      %Equal.sym(Nat, Nat.add(from, 1n+p), 1n+Nat.add(from, p), K.add.succ(from, p)) : P(V.Why{_, La.Def.name(d), b})
      heard_at(rest, more, p, P, 1n+from, V.Why.put(Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b2))), La.Def.name(d2), from, b2, why), Bool.and(clean, Bool.and(V.Index.fits(from), V.Byte.is_one(b2))), Bool.or(g, Sl.Letter.gives_up(Sd.Byte.to_u32(b2))), d, b, hd, hb, no,
        (%K.add.succ(from, p) : {Nu.fits(32n, _) == True{} : Bool}; hf), h)

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../laws.bend as L
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./solver_check.bend as Ck
import ./solver_hints.bend as H
import ./solver_bodies.bend as Bo
import ./laws.bend as Lp
import ./edit_refs.bend as R
import ./edit_left.bend as Lf
import ./edit_fill.bend as Fl

# Law.Edit, for the edit that keeps the parts
# ===========================================

def Defs() -> Data:
  List<&2, Bk.Def>

# A good book names only its own defs
# -----------------------------------

def type_at(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, T, _, _}:
      T

def body_at(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, _, v, _}:
      v

def def_within(+bs: Defs(), +ks: R.Names(), -k: R.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, x: Th.Def.Typed<D.Defs.keep(bs, ks), Bk.Def{k, T, v, o}>) -> Sp.And<R.Within(T, ks), R.Within(v, ks)>:
  match x:
    case Th.Def.Typed{k2, T2, v2, o2, pT, pv, ec, +ed}:
      +eT = Equal.cong(Bk.Def, Bk.Term, type_at, Bk.Def{k, T, v, o}, Bk.Def{k2, T2, v2, o2}, ed)
      +ev = Equal.cong(Bk.Def, Bk.Term, body_at, Bk.Def{k, T, v, o}, Bk.Def{k2, T2, v2, o2}, ed)
      Sp.And{
        (%Equal.sym(Bk.Term, T, T2, eT) : R.Within(_, ks); R.typed_within(bs, ks, Nil{}, T2, Th.Term.T1(), pT)),
        (%Equal.sym(Bk.Term, v, v2, ev) : R.Within(_, ks); R.typed_within(bs, ks, Nil{}, v2, T2, pv))}

def three(-a: Bool, -b: Bool, -c: Bool, x: Sp.And<{a == True{} : Bool}, {b == True{} : Bool}>, ec: {c == True{} : Bool}) -> {Bool.and(Bool.and(a, b), c) == True{} : Bool}:
  match x:
    case Sp.And{ea, eb}:
      R.and_both(Bool.and(a, b), c, R.and_both(a, b, ea, eb), ec)

def good_within(rest: Defs(), +bs: Defs(), +ks: R.Names(), -i: Nat, g: D.Defs.Good(D.Defs.keep(bs, ks), i, rest)) -> {Sl.Defs.within(rest, ks) == True{} : Bool}:
  match rest g:
    case Nil{} _:
      {==}
    case Con{Bk.Def{k, +T, +v, o}, +more} Tuple{Tuple{t, _}, gs}:
      three(Sl.Term.within(T, ks), Sl.Term.within(v, ks), Sl.Defs.within(more, ks), def_within(bs, ks, k, T, v, o, t), good_within(more, bs, ks, 1n+i, gs))

# Less of a book
# --------------

def twice_step(b: Bool, +ks: R.Names(), +d: Bk.Def, -a: Defs(), ek: {Th.Names.has(ks, L.Def.name(d)) == b : Bool}, ih: {D.Defs.keep(a, ks) == a : Defs()}) -> {D.Defs.keep(D.Defs.keep.if(b, d, a), ks) == D.Defs.keep.if(b, d, a) : Defs()}:
  match b d:
    case True{} Bk.Def{+k, T, v, o}:
      %Equal.sym(Bool, Th.Names.has(ks, k), True{}, ek) : {D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(a, ks)) == Con{Bk.Def{k, T, v, o}, a} : Defs()}
      Equal.cong(Defs(), Defs(), x => Con{Bk.Def{k, T, v, o}, x}, D.Defs.keep(a, ks), a, ih)
    case False{} _:
      ih

def keep_twice(bs: Defs(), +ks: R.Names()) -> {D.Defs.keep(D.Defs.keep(bs, ks), ks) == D.Defs.keep(bs, ks) : Defs()}:
  match bs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      twice_step(Th.Names.has(ks, k), ks, Bk.Def{k, T, v, o}, D.Defs.keep(rest, ks), {==}, keep_twice(rest, ks))

type Stays<-ks: R.Names(), -gone: Lf.Gone(), -k: R.Name()> is Data:
  Stays{h: {Th.Names.has(ks, k) == True{} : Bool}, g: {Y.Marks.has(k, gone) == False{} : Bool}}

def stays_more(+j: R.Name(), +more: R.Names(), -gone: Lf.Gone(), +k: R.Name(), x: Stays<more, gone, k>) -> Stays<Con{j, more}, gone, k>:
  match x:
    case Stays{h, g}:
      Stays{(%Equal.sym(Bool, Th.Names.has(more, k), True{}, h) : {Bool.or(Sd.Name.is_eq(j, k), _) == True{} : Bool}; K.or.t(Sd.Name.is_eq(j, k))), g}

def out_first(b: Bool, +j: R.Name(), +more: R.Names(), +gone: Lf.Gone(), +k: R.Name(), +eb: {Sd.Name.is_eq(j, k) == b : Bool}, em: {Y.Marks.has(j, gone) == False{} : Bool}, h: {Bool.or(b, Th.Names.has(E.Names.out(more, gone), k)) == True{} : Bool},
  ih: {Th.Names.has(E.Names.out(more, gone), k) == True{} : Bool} -> Stays<more, gone, k>) -> Stays<Con{j, more}, gone, k>:
  match b:
    case True{}:
      Stays{
        (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : {Bool.or(_, Th.Names.has(more, k)) == True{} : Bool}; {==}),
        (%Np.name.eq(j, k, eb) : {Y.Marks.has(_, gone) == False{} : Bool}; em)}
    case False{}:
      stays_more(j, more, gone, k, ih(h))

def out_look(m: Bool, +j: R.Name(), +more: R.Names(), +gone: Lf.Gone(), +k: R.Name(), em: {Y.Marks.has(j, gone) == m : Bool}, h: {Th.Names.has(E.Names.out.if(m, j, E.Names.out(more, gone)), k) == True{} : Bool},
  ih: {Th.Names.has(E.Names.out(more, gone), k) == True{} : Bool} -> Stays<more, gone, k>) -> Stays<Con{j, more}, gone, k>:
  match m:
    case True{}:
      stays_more(j, more, gone, k, ih(h))
    case False{}:
      out_first(Sd.Name.is_eq(j, k), j, more, gone, k, {==}, em, h, ih)

# a name of the rest is one of ks that did not go
def out_in(ks: R.Names(), +gone: Lf.Gone(), +k: R.Name(), h: {Th.Names.has(E.Names.out(ks, gone), k) == True{} : Bool}) -> Stays<ks, gone, k>:
  match ks:
    case Nil{}:
      K.ff(Stays<Nil{}, gone, k>, h)
    case Con{+j, +more}:
      out_look(Y.Marks.has(j, gone), j, more, gone, k, {==}, h, x => out_in(more, gone, k, x))

def out_kept(-ks: R.Names(), -gone: Lf.Gone(), -k: R.Name(), x: Stays<ks, gone, k>) -> {Th.Names.has(ks, k) == True{} : Bool}:
  match x:
    case Stays{h, _}:
      h

def less_step(b: Bool, m: Bool, +ks: R.Names(), +gone: Lf.Gone(), +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -a: Defs(), -r: Defs(), eb: {Th.Names.has(ks, k) == b : Bool}, +em: {Th.Names.has(E.Names.out(ks, gone), k) == m : Bool},
  ih: {D.Defs.keep(a, E.Names.out(ks, gone)) == r : Defs()}) -> {D.Defs.keep(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, a), E.Names.out(ks, gone)) == D.Defs.keep.if(m, Bk.Def{k, T, v, o}, r) : Defs()}:
  match b m:
    case True{} True{}:
      %Equal.sym(Bool, Th.Names.has(E.Names.out(ks, gone), k), True{}, em) : {D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(a, E.Names.out(ks, gone))) == Con{Bk.Def{k, T, v, o}, r} : Defs()}
      Equal.cong(Defs(), Defs(), x => Con{Bk.Def{k, T, v, o}, x}, D.Defs.keep(a, E.Names.out(ks, gone)), r, ih)
    case True{} False{}:
      %Equal.sym(Bool, Th.Names.has(E.Names.out(ks, gone), k), False{}, em) : {D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(a, E.Names.out(ks, gone))) == r : Defs()}
      ih
    case False{} True{}:
      K.ff({D.Defs.keep(a, E.Names.out(ks, gone)) == Con{Bk.Def{k, T, v, o}, r} : Defs()}, (%eb : {_ == True{} : Bool}; out_kept(ks, gone, k, out_in(ks, gone, k, em))))
    case False{} False{}:
      ih

# the defs that stay of the kept ones
def keep_less(bs: Defs(), +ks: R.Names(), +gone: Lf.Gone()) -> {D.Defs.keep(D.Defs.keep(bs, ks), E.Names.out(ks, gone)) == D.Defs.keep(bs, E.Names.out(ks, gone)) : Defs()}:
  match bs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      less_step(Th.Names.has(ks, k), Th.Names.has(E.Names.out(ks, gone), k), ks, gone, k, T, v, o, D.Defs.keep(rest, ks), D.Defs.keep(rest, E.Names.out(ks, gone)), {==}, {==}, keep_less(rest, ks, gone))

def clean_pair(+k: R.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +gone: Lf.Gone(), +ks: R.Names(), hk: {Y.Marks.has(k, gone) == False{} : Bool}, x: Lf.Stay<gone, Bk.Def{k, T, v, o}, Lf.Clean(gone, Bk.Def{k, T, v, o})>, wT: R.Within(T, ks), wv: R.Within(v, ks)) ->
  Sp.And<R.Within(T, E.Names.out(ks, gone)), R.Within(v, E.Names.out(ks, gone))>:
  match x:
    case Lf.Stay.out{e}:
      K.ff(Sp.And<R.Within(T, E.Names.out(ks, gone)), R.Within(v, E.Names.out(ks, gone))>, (%hk : {_ == True{} : Bool}; e))
    case Lf.Stay.in{+q}:
      +h = R.or_r(Y.Marks.has(k, gone), Bool.or(E.Term.hits(T, gone), E.Term.hits(v, gone)), q)
      Sp.And{R.within_rest(T, ks, gone, wT, R.or_l(E.Term.hits(T, gone), E.Term.hits(v, gone), h)), R.within_rest(v, ks, gone, wv, R.or_r(E.Term.hits(T, gone), E.Term.hits(v, gone), h))}

def stays_not(-ks: R.Names(), -gone: Lf.Gone(), -k: R.Name(), x: Stays<ks, gone, k>) -> {Y.Marks.has(k, gone) == False{} : Bool}:
  match x:
    case Stays{_, g}:
      g

def less_within_step(m: Bool, +ks: R.Names(), +gone: Lf.Gone(), +k: R.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, -a: Defs(), em: {Th.Names.has(E.Names.out(ks, gone), k) == m : Bool}, x: Lf.Stay<gone, Bk.Def{k, T, v, o}, Lf.Clean(gone, Bk.Def{k, T, v, o})>,
  wT: R.Within(T, ks), wv: R.Within(v, ks), ih: {Sl.Defs.within(a, E.Names.out(ks, gone)) == True{} : Bool}) -> {Sl.Defs.within(D.Defs.keep.if(m, Bk.Def{k, T, v, o}, a), E.Names.out(ks, gone)) == True{} : Bool}:
  match m:
    case True{}:
      three(Sl.Term.within(T, E.Names.out(ks, gone)), Sl.Term.within(v, E.Names.out(ks, gone)), Sl.Defs.within(a, E.Names.out(ks, gone)), clean_pair(k, T, v, o, gone, ks, stays_not(ks, gone, k, out_in(ks, gone, k, em)), x, wT, wv), ih)
    case False{}:
      ih

# what stays names only what stays
def less_within(ds: Defs(), +ks: R.Names(), +gone: Lf.Gone(), +w: {Sl.Defs.within(ds, ks) == True{} : Bool}, x: Sp.Every(Bk.Def, ds, d => Lf.Stay<gone, d, Lf.Clean(gone, d)>)) -> {Sl.Defs.within(D.Defs.keep(ds, E.Names.out(ks, gone)), E.Names.out(ks, gone)) == True{} : Bool}:
  match ds x:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Sp.And{a, b}:
      +l = K.and.l(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(rest, ks), w)
      less_within_step(Th.Names.has(E.Names.out(ks, gone), k), ks, gone, k, T, v, o, D.Defs.keep(rest, E.Names.out(ks, gone)), {==}, a, K.and.l(Sl.Term.within(T, ks), Sl.Term.within(v, ks), l), K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), l),
        less_within(rest, ks, gone, K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(rest, ks), w), b))

# The parts
# ---------

# the accepted book of which the part is a closed piece
type Piece<-ks: R.Names(), -ds: Defs()> is Data:
  Piece{bs: Defs(), acc: Sp.Accepted(bs), eq: {ds == D.Defs.keep(bs, ks) : Defs()}, closed: {Sl.Defs.within(D.Defs.keep(bs, ks), ks) == True{} : Bool}}

def own_piece(+f: Defs(), +ks: R.Names(), acc: Sp.Accepted(D.Defs.keep(f, ks)), g: Sigma<D.Defs.Good(D.Defs.keep(f, ks), 0n, D.Defs.keep(f, ks)), _ => L.Defs.Distinct(D.Defs.keep(f, ks))>) -> Piece<ks, D.Defs.keep(f, ks)>:
  match g:
    case Tuple{good, _}:
      Piece{D.Defs.keep(f, ks), acc, Equal.sym(Defs(), D.Defs.keep(D.Defs.keep(f, ks), ks), D.Defs.keep(f, ks), keep_twice(f, ks)),
        (%Equal.sym(Defs(), D.Defs.keep(D.Defs.keep(f, ks), ks), D.Defs.keep(f, ks), keep_twice(f, ks)) : {Sl.Defs.within(_, ks) == True{} : Bool}; good_within(D.Defs.keep(f, ks), f, ks, 0n, good))}

def piece(~book: L.Law.Book(), +f: Defs(), +ks: R.Names(), x: Sp.Part.Good<ks, D.Defs.keep(f, ks)>) -> Piece<ks, D.Defs.keep(f, ks)>:
  match x:
    case Sp.Part.own{+acc}:
      own_piece(f, ks, acc, book(D.Defs.keep(f, ks), acc))
    case Sp.Part.cut{bs, acc, eq, closed}:
      Piece{bs, acc, eq, closed}

# what stays of a good part is one
def piece_less(+f: Defs(), +ks: R.Names(), +n: R.Name(), x: Piece<ks, D.Defs.keep(f, ks)>) -> Sp.Part.Good<E.Names.out(ks, Lf.Went(D.Defs.keep(f, ks), n)), D.Defs.keep(f, E.Names.out(ks, Lf.Went(D.Defs.keep(f, ks), n)))>:
  match x:
    case Piece{+bs, acc, +eq, closed}:
      +g = Lf.Went(D.Defs.keep(f, ks), n)
      +js = E.Names.out(ks, g)
      Sp.Part.cut{bs, acc,
        Equal.trans(Defs(), D.Defs.keep(f, js), D.Defs.keep(D.Defs.keep(f, ks), js), D.Defs.keep(bs, js), Equal.sym(Defs(), D.Defs.keep(D.Defs.keep(f, ks), js), D.Defs.keep(f, js), keep_less(f, ks, g)),
          (%Equal.sym(Defs(), D.Defs.keep(f, ks), D.Defs.keep(bs, ks), eq) : {D.Defs.keep(_, js) == D.Defs.keep(bs, js) : Defs()}; keep_less(bs, ks, g))),
        (%keep_less(bs, ks, g) : {Sl.Defs.within(_, js) == True{} : Bool}
          %eq : {Sl.Defs.within(D.Defs.keep(_, js), js) == True{} : Bool}
          less_within(D.Defs.keep(f, ks), ks, g, (%Equal.sym(Defs(), D.Defs.keep(f, ks), D.Defs.keep(bs, ks), eq) : {Sl.Defs.within(_, ks) == True{} : Bool}; closed), Lf.settled(D.Defs.keep(f, ks), n)))}

# Which parts are good after a change: all that was one, or a good rest
def BookAt(+i: S.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change) -> Defs():
  D.Instance.fill(Sl.Instance.change(i, c), E.World.change(c, Sl.Instance.open(i), w))

def Good(+i: S.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, p: V.Part) -> Data:
  Sp.Part.Ok(Sl.Instance.change(i, c), E.World.change(c, Sl.Instance.open(i), w), p)

# a part of the names ks, that are not the changed one, is good after the change when its defs were before
def good_after(+i: S.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +ks: R.Names(), hn: {Th.Names.has(ks, Sl.Change.name(c)) == False{} : Bool}, e: Fl.Fits(Sl.Instance.open(i), w), g: Sp.Part.Good<ks, D.Defs.keep(D.Instance.fill(i, w), ks)>) -> Good(i, w, c, V.Part{ks, V.Marks.of(ks)}):
  Sp.And{{==},
    (%Equal.sym(Defs(), V.Defs.part(BookAt(i, w, c), V.Marks.of(ks)), D.Defs.keep(BookAt(i, w, c), ks), Ck.part_keep(BookAt(i, w, c), ks)) : Sp.Part.Good<ks, _>
      %Equal.sym(Defs(), D.Defs.keep(BookAt(i, w, c), ks), D.Defs.keep(D.Instance.fill(i, w), ks), Fl.change_keep(i, w, c, ks, hn, e)) : Sp.Part.Good<ks, _>
      g)}

def put_good(js: R.Names(), +i: S.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, -rest: List<&2, V.Part>, hn: {Th.Names.has(js, Sl.Change.name(c)) == False{} : Bool}, e: Fl.Fits(Sl.Instance.open(i), w), g: Sp.Part.Good<js, D.Defs.keep(D.Instance.fill(i, w), js)>,
  r: Sp.Every(V.Part, rest, p => Good(i, w, c, p))) -> Sp.Every(V.Part, E.Parts.put(js, rest), p => Good(i, w, c, p)):
  match js:
    case Nil{}:
      r
    case Con{+k, +more}:
      Sp.And{good_after(i, w, c, Con{k, more}, hn, e, g), r}

def not_there(b: Bool, -ks: R.Names(), -gone: Lf.Gone(), -n: R.Name(), h: Lf.In(gone, n), eb: {Th.Names.has(E.Names.out(ks, gone), n) == b : Bool}, go: {Th.Names.has(E.Names.out(ks, gone), n) == True{} : Bool} -> Stays<ks, gone, n>) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, (%stays_not(ks, gone, n, go(eb)) : {_ == True{} : Bool}; h))
    case False{}:
      {==}

def marked_if(b: Bool, -ks: R.Names(), -s: Nm.Trie<Bool>, +n: R.Name(), em: {s == V.Marks.of(ks) : Nm.Trie<Bool>}, eb: {Y.Marks.has(n, s) == b : Bool}, h: {Y.Marks.has(n, V.Marks.of(ks)) == Th.Names.has(ks, n) : Bool}) -> {Th.Names.has(ks, n) == b : Bool}:
  %h : {_ == b : Bool}
  %em : {Y.Marks.has(n, _) == b : Bool}
  eb

def part_change(~book: L.Law.Book(), b: Bool, +ks: R.Names(), +s: Nm.Trie<Bool>, +i: S.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, -rest: List<&2, V.Part>, +e: Fl.Fits(Sl.Instance.open(i), w), eb: {Y.Marks.has(Sl.Change.name(c), s) == b : Bool}, ok: Sp.Part.Ok(i, w, V.Part{ks, s}),
  r: Sp.Every(V.Part, rest, p => Good(i, w, c, p))) -> Sp.Every(V.Part, E.Part.change(b, V.Part{ks, s}, D.Instance.fill(i, w), Sl.Change.name(c), rest), p => Good(i, w, c, p)):
  match b ok:
    case True{} Sp.And{+em, g}:
      +f = D.Instance.fill(i, w)
      +n = Sl.Change.name(c)
      +ed : {V.Defs.part(f, s) == D.Defs.keep(f, ks) : Defs()} = (%Equal.sym(Nm.Trie<Bool>, s, V.Marks.of(ks), em) : {V.Defs.part(f, _) == D.Defs.keep(f, ks) : Defs()}; Ck.part_keep(f, ks))
      %Equal.sym(Defs(), V.Defs.part(f, s), D.Defs.keep(f, ks), ed) : Sp.Every(V.Part, E.Parts.put(E.Names.out(ks, Lf.Went(_, n)), rest), p => Good(i, w, c, p))
      +g2 : Sp.Part.Good<ks, D.Defs.keep(f, ks)> = (%ed : Sp.Part.Good<ks, _>; g)
      +gone = Lf.Went(D.Defs.keep(f, ks), n)
      put_good(E.Names.out(ks, gone), i, w, c, rest, not_there(Th.Names.has(E.Names.out(ks, gone), n), ks, gone, n, Lf.went_n(D.Defs.keep(f, ks), n), {==}, x => out_in(ks, gone, n, x)), e, piece_less(f, ks, n, piece(book, f, ks, g2)), r)
    case False{} Sp.And{+em, g}:
      +f = D.Instance.fill(i, w)
      +n = Sl.Change.name(c)
      %Equal.sym(Nm.Trie<Bool>, s, V.Marks.of(ks), em) : Sp.And<Good(i, w, c, V.Part{ks, _}), Sp.Every(V.Part, rest, p => Good(i, w, c, p))>
      Sp.And{good_after(i, w, c, ks, marked_if(False{}, ks, s, n, em, eb, Ck.marks(ks, n)), e, (%Ck.part_keep(f, ks) : Sp.Part.Good<ks, _>; %em : Sp.Part.Good<ks, V.Defs.part(f, _)>; g)), r}

def parts_change(~book: L.Law.Book(), ps: List<&2, V.Part>, +i: S.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +e: Fl.Fits(Sl.Instance.open(i), w), ok: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p))) ->
  Sp.Every(V.Part, E.Parts.change(ps, D.Instance.fill(i, w), Sl.Change.name(c)), p => Good(i, w, c, p)):
  match ps ok:
    case Nil{} _:
      Unit{}
    case Con{V.Part{+ks, +s}, +rest} Sp.And{a, b}:
      part_change(book, Y.Marks.has(Sl.Change.name(c), s), ks, s, i, w, c, E.Parts.change(rest, D.Instance.fill(i, w), Sl.Change.name(c)), e, {==}, a, parts_change(book, rest, i, w, c, e, b))

# The compiled instance
# ---------------------

def tried_change(~book: L.Law.Book(), t: V.Tried, +i: S.Instance, +c: Sl.Change, ok: Sp.Tried.Ok(i, t)) -> Sp.Tried.Ok(Sl.Instance.change(i, c), E.Tried.change(t, i, c)):
  match t ok:
    case V.Tried{+w, parts, _, _} Sp.Tried.Of{+en, ps, _, _}:
      Sp.Tried.Of{Fl.change_fits(i, w, c, en), parts_change(book, parts, i, w, c, en, ps), Unit{}, Unit{}}

def worlds_change(~book: L.Law.Book(), ts: List<&2, V.Tried>, +i: S.Instance, +c: Sl.Change, ok: Sp.Every(V.Tried, ts, t => Sp.Tried.Ok(i, t))) -> Sp.Every(V.Tried, E.Worlds.change(ts, i, c), t => Sp.Tried.Ok(Sl.Instance.change(i, c), t)):
  match ts ok:
    case Nil{} _:
      Unit{}
    case Con{+t, +rest} Sp.And{a, b}:
      Sp.And{tried_change(book, t, i, c, a), worlds_change(book, rest, i, c, b)}

# a def in the place of the only one of its name leaves the names as they are
def swap_names_step(b: Bool, +d: Bk.Def, +old: Bk.Def, +rest: Defs(), eb: {Sd.Name.is_eq(L.Def.name(old), L.Def.name(d)) == b : Bool}, h: {Bool.or(b, Th.Names.has(Sl.Defs.names(rest), L.Def.name(d))) == True{} : Bool},
  ih: {Th.Names.has(Sl.Defs.names(rest), L.Def.name(d)) == True{} : Bool} -> {Sl.Defs.names(Old.Defs.swap(rest, d)) == Sl.Defs.names(rest) : R.Names()}) ->
  {Sl.Defs.names(Old.Defs.put.if(b, d, old, u => Old.Defs.swap(rest, d), rest)) == Sl.Defs.names(Con{old, rest}) : R.Names()}:
  match b d old:
    case True{} Bk.Def{+n, T, v, o} Bk.Def{+m, T2, v2, o2}:
      Equal.cong(R.Name(), R.Names(), x => Con{x, Sl.Defs.names(rest)}, n, m, Equal.sym(R.Name(), m, n, Np.name.eq(m, n, eb)))
    case False{} +d Bk.Def{+m, T2, v2, o2}:
      Equal.cong(R.Names(), R.Names(), x => Con{m, x}, Sl.Defs.names(Old.Defs.swap(rest, d)), Sl.Defs.names(rest), ih(h))

def swap_names(ds: Defs(), +n: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, h: {Th.Names.has(Sl.Defs.names(ds), n) == True{} : Bool}) -> {Sl.Defs.names(Old.Defs.swap(ds, Bk.Def{n, T, v, o})) == Sl.Defs.names(ds) : R.Names()}:
  match ds:
    case Nil{}:
      K.ff({[n] == Nil{} : R.Names()}, h)
    case Con{Bk.Def{+m, +T2, +v2, +o2}, +rest}:
      swap_names_step(Sd.Name.is_eq(m, n), Bk.Def{n, T, v, o}, Bk.Def{m, T2, v2, o2}, rest, {==}, h, x => swap_names(rest, n, T, v, o, x))

def is_twice(m: Maybe<&2, Bool>) -> Bool:
  match m:
    case Some{b}:
      b
    case None{}:
      False{}

def once_not(-G: Type, -b: Bool, h: {Some{True{}} == Some{False{}} : Maybe<&2, Bool>}) -> G:
  K.ft(G, Equal.cong(Maybe<&2, Bool>, Bool, m => is_twice(m), Some{True{}}, Some{False{}}, h))

def once_count(c: Nat, h: {H.Counted(c) == Some{False{}} : Maybe<&2, Bool>}) -> {Nat.is_gt(c, 1n) == False{} : Bool}:
  match c:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+p:
      once_not({Nat.is_gt(2n+p, 1n) == False{} : Bool}, True{}, h)

# the names that the edit gives are the ones of the new book
def names_same(m: Maybe<&2, Bool>, +ds: Defs(), +n: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, em: {Nm.Trie.get(Bool, n, H.Known(ds)) == m : Maybe<&2, Bool>}) ->
  {E.Names.same.if(m, H.Known(ds), u => H.Known(Old.Defs.put(ds, Bk.Def{n, T, v, o}))) == H.Known(Old.Defs.put(ds, Bk.Def{n, T, v, o})) : Nm.Trie<Bool>}:
  match m:
    case Some{False{}}:
      +em2 = em
      %Equal.sym(Bool, Nat.is_gt(Old.Defs.count(ds, n), 1n), False{}, once_count(Old.Defs.count(ds, n), (%H.counted(ds, n) : {_ == Some{False{}} : Maybe<&2, Bool>}; em2))) : {H.Known(ds) == H.Known(Old.Defs.put.at(_, ds, Bk.Def{n, T, v, o})) : Nm.Trie<Bool>}
      %Equal.sym(R.Names(), Sl.Defs.names(Old.Defs.swap(ds, Bk.Def{n, T, v, o})), Sl.Defs.names(ds),
        swap_names(ds, n, T, v, o, (%Bo.named(Sl.Defs.names(ds), n) : {_ == True{} : Bool}; %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, n, H.Known(ds)), Some{False{}}, em2) : {Maybe.is_some(&2, Bool, _) == True{} : Bool}; {==}))) : {H.Known(ds) == V.Names.of(_) : Nm.Trie<Bool>}
      {==}
    case Some{True{}}:
      {==}
    case None{}:
      {==}

def names_change(+i: S.Instance, c: Sl.Change) -> {E.Names.change(c, H.Known(Old.Instance.book(i)), Sl.Instance.change(i, c)) == H.Known(Old.Instance.book(Sl.Instance.change(i, c))) : Nm.Trie<Bool>}:
  match i c:
    case S.Instance{+ds, open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, is_open}:
      names_same(Nm.Trie.get(Bool, n, H.Known(ds)), ds, n, T, v, o, {==})
    case S.Instance{+ds, open} Sl.Change.drop{+k}:
      {==}

# Law.Edit: what the edit gives stands for the instance after the change
def edited(~book: L.Law.Book(), c: V.Compiled, +i: S.Instance, +change: Sl.Change, r: Sp.Represents(c, i)) -> Sp.Represents(E.Edit.solver(c, change), Sl.Instance.change(i, change)):
  match c r:
    case V.Compiled{+j, +names, _, +t, +more} Sp.Compiled.Of{+ei, +en, _, +tt, +ts}:
      +i2 = Sl.Instance.change(i, change)
      %Equal.sym(S.Instance, j, i, ei) : Sp.Represents(E.Edit.with(_, Sl.Instance.change(_, change), E.Names.change(change, names, Sl.Instance.change(_, change)), t, more, change), i2)
      Sp.Compiled.Of{{==},
        (%Equal.sym(Nm.Trie<Bool>, names, H.Known(Old.Instance.book(i)), en) : {E.Names.change(change, _, i2) == H.Known(Old.Instance.book(i2)) : Nm.Trie<Bool>}; names_change(i, change)),
        {==}, tried_change(book, t, i, change, tt), worlds_change(book, more, i, change, ts)}

def law_edit() -> Sl.Law.Edit(Sp.solver(), E.Edit.solver):
  c => i => change => r => edited(Lp.Law.Book(), c, i, change, r)

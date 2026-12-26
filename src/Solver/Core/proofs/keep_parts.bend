import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../../laws.bend as Old
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ../shelf.bend as Sh
import ./solver_check.bend as Ck
import ./edit_refs.bend as R
import ./edit_left.bend as Lf
import ./edit_fill.bend as Fl
import ./edit_stay.bend as St
import ./edit_users.bend as Eu

# What is known stays known over a change
# =======================================
#
# The defs of the names ks name only names of ks, and the changed def n is not one of them. Then each name of ks that a
# part has is in a part after the change.

def Defs() -> Data:
  List<&2, Bk.Def>

def Parts() -> Data:
  List<&2, V.Part>

def in_name(b: Bool, +j: R.Name(), +n: R.Name(), +ks: R.Names(), eb: {Sd.Name.is_eq(n, j) == b : Bool}, hj: {Th.Names.has(ks, j) == True{} : Bool}, hn: {Th.Names.has(ks, n) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, (%hn : {_ == True{} : Bool}; %Equal.sym(R.Name(), n, j, Np.name.eq(n, j, eb)) : {Th.Names.has(ks, _) == True{} : Bool}; hj))
    case False{}:
      {==}

# no name of ks is the changed one
def one_apart(xs: R.Names(), +n: R.Name(), hn: {Th.Names.has(xs, n) == False{} : Bool}) -> R.Apart(xs, Y.Marks.put(n, Nm.Trie.empty{})):
  +xs2 = xs
  Lf.apart_put(xs2, n, Nm.Trie.empty{}, Lf.apart_empty(xs2), hn)

# the part p is one of the list ps before the change; rest: the parts after it, after the change
def part_first(b: Bool, +ks0: R.Names(), +s: Nm.Trie<Bool>, +f: Defs(), +n: R.Name(), +rest: Parts(), +ks: R.Names(), +j: R.Name(), hc: St.Closed(f, ks), hn: {Th.Names.has(ks, n) == False{} : Bool}, hj: {Th.Names.has(ks, j) == True{} : Bool},
  +m: {s == V.Marks.of(ks0) : Nm.Trie<Bool>}, +h: {V.Part.has(V.Part{ks0, s}, j) == True{} : Bool}) -> {V.Parts.has(E.Part.change(b, V.Part{ks0, s}, f, n, rest), j) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Nm.Trie<Bool>, s, V.Marks.of(ks0), m) : {V.Parts.has(E.Parts.put(E.Names.out(ks0, Lf.Went(Sh.Defs.part(f, _), n)), rest), j) == True{} : Bool}
      %Equal.sym(Defs(), Sh.Defs.part(f, V.Marks.of(ks0)), D.Defs.keep(f, ks0), Ck.part_keep(f, ks0)) : {V.Parts.has(E.Parts.put(E.Names.out(ks0, Lf.Went(_, n)), rest), j) == True{} : Bool}
      St.put_new(E.Names.out(ks0, Lf.Went(D.Defs.keep(f, ks0), n)), rest, j,
        St.stays(f, ks0, Y.Marks.put(n, Nm.Trie.empty{}), ks, j, hc, one_apart(ks, n, hn), hj, (%Ck.marks(ks0, j) : {_ == True{} : Bool}; %m : {Y.Marks.has(j, _) == True{} : Bool}; h)))
    case False{}:
      %Equal.sym(Bool, V.Part.has(V.Part{ks0, s}, j), True{}, h) : {Bool.or(_, V.Parts.has(rest, j)) == True{} : Bool}
      {==}

def part_later(b: Bool, +ks0: R.Names(), +s: Nm.Trie<Bool>, +f: Defs(), +n: R.Name(), +rest: Parts(), +j: R.Name(), h: {V.Parts.has(rest, j) == True{} : Bool}) -> {V.Parts.has(E.Part.change(b, V.Part{ks0, s}, f, n, rest), j) == True{} : Bool}:
  match b:
    case True{}:
      St.put_old(E.Names.out(ks0, Lf.Went(Sh.Defs.part(f, s), n)), rest, j, h)
    case False{}:
      %Equal.sym(Bool, V.Parts.has(rest, j), True{}, h) : {Bool.or(V.Part.has(V.Part{ks0, s}, j), _) == True{} : Bool}
      K.or.t(V.Part.has(V.Part{ks0, s}, j))

def part_step(a: Bool, +ks0: R.Names(), +s: Nm.Trie<Bool>, +f: Defs(), +n: R.Name(), -old: Parts(), +rest: Parts(), +ks: R.Names(), +j: R.Name(), hc: St.Closed(f, ks), hn: {Th.Names.has(ks, n) == False{} : Bool}, hj: {Th.Names.has(ks, j) == True{} : Bool},
  m: {s == V.Marks.of(ks0) : Nm.Trie<Bool>}, ea: {V.Part.has(V.Part{ks0, s}, j) == a : Bool}, h: {Bool.or(a, V.Parts.has(old, j)) == True{} : Bool}, go: {V.Parts.has(old, j) == True{} : Bool} -> {V.Parts.has(rest, j) == True{} : Bool}) ->
  {V.Parts.has(E.Part.change(Y.Marks.has(n, s), V.Part{ks0, s}, f, n, rest), j) == True{} : Bool}:
  match a:
    case True{}:
      part_first(Y.Marks.has(n, s), ks0, s, f, n, rest, ks, j, hc, hn, hj, m, ea)
    case False{}:
      part_later(Y.Marks.has(n, s), ks0, s, f, n, rest, j, go(h))

def one_stays(ps: Parts(), +f: Defs(), +n: R.Name(), +ks: R.Names(), +j: R.Name(), +hc: St.Closed(f, ks), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +hj: {Th.Names.has(ks, j) == True{} : Bool}, ms: Sp.Every(V.Part, ps, Sp.Part.Marked), h: {V.Parts.has(ps, j) == True{} : Bool}) ->
  {V.Parts.has(E.Parts.change(ps, f, n), j) == True{} : Bool}:
  match ps ms:
    case Nil{} _:
      h
    case Con{V.Part{+ks0, +s}, +more} Sp.And{m, mm}:
      part_step(V.Part.has(V.Part{ks0, s}, j), ks0, s, f, n, more, E.Parts.change(more, f, n), ks, j, hc, hn, hj, m, {==}, h, x => one_stays(more, f, n, ks, j, hc, hn, hj, mm, x))

# js: the names that a question asks for
def all_stay(js: R.Names(), +ps: Parts(), +f: Defs(), +n: R.Name(), +ks: R.Names(), +hc: St.Closed(f, ks), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +hj: {Th.Names.within(js, ks) == True{} : Bool}, +ms: Sp.Every(V.Part, ps, Sp.Part.Marked), +h: {V.Parts.all(js, ps) == True{} : Bool}) ->
  {V.Parts.all(js, E.Parts.change(ps, f, n)) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      K.and.i(V.Parts.has(E.Parts.change(ps, f, n), j), V.Parts.all(more, E.Parts.change(ps, f, n)),
        one_stays(ps, f, n, ks, j, hc, hn, K.and.l(Th.Names.has(ks, j), Th.Names.within(more, ks), hj), ms, K.and.l(V.Parts.has(ps, j), V.Parts.all(more, ps), h)),
        all_stay(more, ps, f, n, ks, hc, hn, K.and.r(Th.Names.has(ks, j), Th.Names.within(more, ks), hj), ms, K.and.r(V.Parts.has(ps, j), V.Parts.all(more, ps), h)))

# the same, with the names g that go. No name of ks is one
def less_first(b: Bool, +ks0: R.Names(), +s: Nm.Trie<Bool>, +g: Lf.Gone(), +rest: Parts(), +j: R.Name(), hg: {Y.Marks.has(j, g) == False{} : Bool}, +m: {s == V.Marks.of(ks0) : Nm.Trie<Bool>}, +h: {V.Part.has(V.Part{ks0, s}, j) == True{} : Bool}) -> {V.Parts.has(E.Part.less(b, V.Part{ks0, s}, g, rest), j) == True{} : Bool}:
  match b:
    case True{}:
      St.put_new(E.Names.out(ks0, g), rest, j, R.out_has(ks0, g, j, (%Ck.marks(ks0, j) : {_ == True{} : Bool}; %m : {Y.Marks.has(j, _) == True{} : Bool}; h), hg))
    case False{}:
      %Equal.sym(Bool, V.Part.has(V.Part{ks0, s}, j), True{}, h) : {Bool.or(_, V.Parts.has(rest, j)) == True{} : Bool}
      {==}

def less_later(b: Bool, +ks0: R.Names(), +s: Nm.Trie<Bool>, +g: Lf.Gone(), +rest: Parts(), +j: R.Name(), h: {V.Parts.has(rest, j) == True{} : Bool}) -> {V.Parts.has(E.Part.less(b, V.Part{ks0, s}, g, rest), j) == True{} : Bool}:
  match b:
    case True{}:
      St.put_old(E.Names.out(ks0, g), rest, j, h)
    case False{}:
      %Equal.sym(Bool, V.Parts.has(rest, j), True{}, h) : {Bool.or(V.Part.has(V.Part{ks0, s}, j), _) == True{} : Bool}
      K.or.t(V.Part.has(V.Part{ks0, s}, j))

def less_step(a: Bool, -b: Bool, +ks0: R.Names(), +s: Nm.Trie<Bool>, +g: Lf.Gone(), +n: R.Name(), -old: Parts(), +rest: Parts(), +j: R.Name(), hg: {Y.Marks.has(j, g) == False{} : Bool}, m: {s == V.Marks.of(ks0) : Nm.Trie<Bool>}, ea: {V.Part.has(V.Part{ks0, s}, j) == a : Bool},
  h: {Bool.or(a, V.Parts.has(old, j)) == True{} : Bool}, go: {V.Parts.has(old, j) == True{} : Bool} -> {V.Parts.has(rest, j) == True{} : Bool}) -> {V.Parts.has(E.Part.less(Y.Marks.has(n, s), V.Part{ks0, s}, g, rest), j) == True{} : Bool}:
  match a:
    case True{}:
      less_first(Y.Marks.has(n, s), ks0, s, g, rest, j, hg, m, ea)
    case False{}:
      less_later(Y.Marks.has(n, s), ks0, s, g, rest, j, go(h))

def one_less(ps: Parts(), +n: R.Name(), +g: Lf.Gone(), +j: R.Name(), +hg: {Y.Marks.has(j, g) == False{} : Bool}, ms: Sp.Every(V.Part, ps, Sp.Part.Marked), h: {V.Parts.has(ps, j) == True{} : Bool}) -> {V.Parts.has(E.Parts.less(ps, n, g), j) == True{} : Bool}:
  match ps ms:
    case Nil{} _:
      h
    case Con{V.Part{+ks0, +s}, +more} Sp.And{m, mm}:
      less_step(V.Part.has(V.Part{ks0, s}, j), True{}, ks0, s, g, n, more, E.Parts.less(more, n, g), j, hg, m, {==}, h, x => one_less(more, n, g, j, hg, mm, x))

def all_less(js: R.Names(), +ps: Parts(), +n: R.Name(), +g: Lf.Gone(), +ks: R.Names(), +ha: R.Apart(ks, g), +hj: {Th.Names.within(js, ks) == True{} : Bool}, +ms: Sp.Every(V.Part, ps, Sp.Part.Marked), +h: {V.Parts.all(js, ps) == True{} : Bool}) -> {V.Parts.all(js, E.Parts.less(ps, n, g)) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      K.and.i(V.Parts.has(E.Parts.less(ps, n, g), j), V.Parts.all(more, E.Parts.less(ps, n, g)),
        one_less(ps, n, g, j, R.every_has(ks, j, k => {Y.Marks.has(k, g) == False{} : Bool}, ha, K.and.l(Th.Names.has(ks, j), Th.Names.within(more, ks), hj)), ms, K.and.l(V.Parts.has(ps, j), V.Parts.all(more, ps), h)),
        all_less(more, ps, n, g, ks, ha, K.and.r(Th.Names.has(ks, j), Th.Names.within(more, ks), hj), ms, K.and.r(V.Parts.has(ps, j), V.Parts.all(more, ps), h)))

def all_out(m: Maybe<&2, Lf.Gone()>, +js: R.Names(), +ps: Parts(), +f: Defs(), +n: R.Name(), +x: Sh.Shelf, +ex: Sp.Shelf.For<x, f>, em: {Sh.Shelf.gone(x, n) == m : Maybe<&2, Lf.Gone()>}, +ks: R.Names(), +hc: St.Closed(f, ks), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +hj: {Th.Names.within(js, ks) == True{} : Bool},
  +ms: Sp.Every(V.Part, ps, Sp.Part.Marked), +h: {V.Parts.all(js, ps) == True{} : Bool}) -> {V.Parts.all(js, E.Parts.out(m, ps, f, n)) == True{} : Bool}:
  match m:
    case Some{+g}:
      all_less(js, ps, n, g, ks, Eu.apart(x, f, ex, ks, hc, n, hn, g, Eu.walk(x, n, g, em)), hj, ms, h)
    case None{}:
      all_stay(js, ps, f, n, ks, hc, hn, hj, ms, h)

# The names of the book
# ---------------------

def some_step(b: Bool, +d: Bk.Def, -m: Maybe<Bk.Def>, -h: Bool, ih: {Maybe.is_some(&1, Bk.Def, m) == h : Bool}) -> {Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(b, d, m)) == Bool.or(b, h) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      ih

def get_named(ds: Defs(), +k: R.Name()) -> {Maybe.is_some(&1, Bk.Def, Ev.Book.get(ds, k)) == Th.Names.has(Sl.Defs.names(ds), k) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      some_step(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(rest, k), Th.Names.has(Sl.Defs.names(rest), k), get_named(rest, k))

# a name of the book that is not the changed one is one of the new book
def named_stays(+ds: Defs(), +n: R.Name(), +ds2: Defs(), x: Fl.Changed<ds, n, ds2>, +k: R.Name(), ne: {Sd.Name.is_eq(n, k) == False{} : Bool}, h: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}) -> {Th.Names.has(Sl.Defs.names(ds2), k) == True{} : Bool}:
  %get_named(ds2, k) : {_ == True{} : Bool}
  %Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds2, k), Ev.Book.get(ds, k), Fl.alike(ds, n, ds2, x, k, ne)) : {Maybe.is_some(&1, Bk.Def, _) == True{} : Bool}
  %Equal.sym(Bool, Maybe.is_some(&1, Bk.Def, Ev.Book.get(ds, k)), Th.Names.has(Sl.Defs.names(ds), k), get_named(ds, k)) : {_ == True{} : Bool}
  h

def all_named(js: R.Names(), +ds: Defs(), +n: R.Name(), +ds2: Defs(), +x: Fl.Changed<ds, n, ds2>, +ks: R.Names(), +hn: {Th.Names.has(ks, n) == False{} : Bool}, +hj: {Th.Names.within(js, ks) == True{} : Bool}, +h: {Th.Names.within(js, Sl.Defs.names(ds)) == True{} : Bool}) ->
  {Th.Names.within(js, Sl.Defs.names(ds2)) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      K.and.i(Th.Names.has(Sl.Defs.names(ds2), j), Th.Names.within(more, Sl.Defs.names(ds2)),
        named_stays(ds, n, ds2, x, j, in_name(Sd.Name.is_eq(n, j), j, n, ks, {==}, K.and.l(Th.Names.has(ks, j), Th.Names.within(more, ks), hj), hn), K.and.l(Th.Names.has(Sl.Defs.names(ds), j), Th.Names.within(more, Sl.Defs.names(ds)), h)),
        all_named(more, ds, n, ds2, x, ks, hn, K.and.r(Th.Names.has(ks, j), Th.Names.within(more, ks), hj), K.and.r(Th.Names.has(Sl.Defs.names(ds), j), Th.Names.within(more, Sl.Defs.names(ds)), h)))

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Incremental/Engine/proofs/same.bend as Ps
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../laws.bend as L
import ../shelf.bend as Sh
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./edit_fill.bend as Fl
import ./ones_edit.bend as Oe
import ./solver_hints.bend as H

# The shelf and the hints after an edit
# =====================================
#
# An edit that gives one def another body changes one place of the shelf (E.Shelf.change), and looks only at this def for
# misnamed ones (E.Hints.change). Both give what a new look at the whole book gives.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def World() -> Data:
  List<&2, Bk.Term>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Not(b: Bool) -> Data:
  {b == False{} : Bool}

# A world that has no body for n
# ------------------------------

def or_l(a: Bool, -b: Bool, h: Not(Bool.or(a, b))) -> Not(a):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or_r(a: Bool, -b: Bool, h: Not(Bool.or(a, b))) -> Not(b):
  match a:
    case True{}:
      K.ft(Not(b), h)
    case False{}:
      h

def names_drop(open: Names(), +n: Name(), +h: Not(Th.Names.has(open, n))) -> {Sl.Names.drop(open, n) == open : Names()}:
  match open:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, n), False{}, or_l(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h)) : {Sl.Names.drop.if(_, j, Sl.Names.drop(rest, n)) == Con{j, rest} : Names()}
      Equal.cong(Names(), Names(), r => Con{j, r}, Sl.Names.drop(rest, n), rest, names_drop(rest, n, or_r(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h)))

def world_drop(open: Names(), w: World(), +n: Name(), +h: Not(Th.Names.has(open, n)), e: Fl.Fits(open, w)) -> {E.World.drop(open, w, n) == w : World()}:
  match open w:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+x, +xs}:
      Fl.succ_zero({E.World.drop(Nil{}, Con{x, xs}, n) == Con{x, xs} : World()}, List.length(&2, Bk.Term, xs), e)
    case Con{+j, +rest} Nil{}:
      Fl.zero_succ({E.World.drop(Con{j, rest}, Nil{}, n) == Nil{} : World()}, List.length(&2, Name(), rest), e)
    case Con{+j, +rest} Con{+x, +xs}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, n), False{}, or_l(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h)) : {E.World.drop.if(_, x, E.World.drop(rest, xs, n)) == Con{x, xs} : World()}
      Equal.cong(World(), World(), r => Con{x, r}, E.World.drop(rest, xs, n), xs, world_drop(rest, xs, n, or_r(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h), Fl.fits_pred(rest, xs, e)))

def no_body(open: Names(), w: World(), +n: Name(), +v: Bk.Term, +h: Not(Th.Names.has(open, n))) -> {D.World.body(open, w, n, v) == v : Bk.Term}:
  match open w:
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+j, +rest} Con{+x, +xs}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, n), False{}, or_l(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h)) : {D.World.body.if(_, x, D.World.body(rest, xs, n, v)) == v : Bk.Term}
      no_body(rest, xs, n, v, or_r(Sd.Name.is_eq(j, n), Th.Names.has(rest, n), h))

# The filled book
# ---------------

def With(ds: Defs(), +n: Name(), +v: Bk.Term) -> Defs():
  Sh.Defs.with(ds, [Sl.Choice{n, v}], Nil{})

def count_zero(b: Bool, -c: Nat, h: {Old.Defs.count.if(b, c) == 0n : Nat}) -> Sp.And<Not(b), {c == 0n : Nat}>:
  match b:
    case True{}:
      Fl.succ_zero(Sp.And<Not(True{}), {c == 0n : Nat}>, c, h)
    case False{}:
      Sp.And{{==}, h}

def with_other(-b: Bool, +k: Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, -a: Defs(), -r: Defs(), +n: Name(), +v: Bk.Term, +ne: Not(Sd.Name.is_eq(k, n)), ih: {a == r : Defs()}) -> {Con{Bk.Def{k, T, Sh.Choice.get([Sl.Choice{n, v}], k, u), o}, a} == Con{Bk.Def{k, T, u, o}, r} : Defs()}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, Np.name.sym(k, n, ne)) : {Con{Bk.Def{k, T, D.World.body.if(_, v, u), o}, a} == Con{Bk.Def{k, T, u, o}, r} : Defs()}
  Equal.cong(Defs(), Defs(), x => Con{Bk.Def{k, T, u, o}, x}, a, r, ih)

def Fill(ds: Defs(), +open: Names(), +w: World()) -> Defs():
  D.Defs.fill(ds, open, w)

def Count(+n: Name(), r: Defs()) -> Data:
  {Old.Defs.count(r, n) == 0n : Nat}

def with_none_two(+k: Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Defs(), +open: Names(), +w: World(), +n: Name(), +v: Bk.Term, z: Sp.And<Not(Sd.Name.is_eq(k, n)), Count(n, r)>, go: Count(n, r) -> {With(Fill(r, open, w), n, v) == Fill(r, open, w) : Defs()}) ->
  {With(Con{Bk.Def{k, T, u, o}, Fill(r, open, w)}, n, v) == Con{Bk.Def{k, T, u, o}, Fill(r, open, w)} : Defs()}:
  match z:
    case Sp.And{ne, c}:
      with_other(False{}, k, T, u, o, With(Fill(r, open, w), n, v), Fill(r, open, w), n, v, ne, go(c))

# no def has the name
def with_none(ds: Defs(), +open: Names(), +w: World(), +n: Name(), +v: Bk.Term, h: Count(n, ds)) -> {With(Fill(ds, open, w), n, v) == Fill(ds, open, w) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      with_none_two(k, T, D.World.body(open, w, k, u), o, r, open, w, n, v, count_zero(Sd.Name.is_eq(k, n), Old.Defs.count(r, n), h), y => with_none(r, open, w, n, v, y))

def one_left(c: Nat, h: Not(Nat.is_gt(1n+c, 1n))) -> {c == 0n : Nat}:
  match c:
    case 0n:
      {==}
    case 1n+p:
      K.ft({1n+p == 0n : Nat}, h)

def flag_eq(a: Bool, b: Bool, -n: Name(), -T: Bk.Term, -v: Bk.Term, h: Is(E.Flag.is_same(Some{Bk.Def{n, T, v, a}}, b))) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)

# the only def of the name n gets the body v, and keeps its type and its flag
def Swaps(+n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +open: Names(), +w: World(), after: Defs(), ds: Defs()) -> Data:
  {Fill(after, open, w) == With(Fill(ds, open, w), n, v) : Defs()}

def swap_step(b: Bool, +n: Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +k: Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Defs(), +open: Names(), +w: World(), +hn: Not(Th.Names.has(open, n)), +eb: {Sd.Name.is_eq(k, n) == b : Bool},
  hc: Not(Nat.is_gt(Old.Defs.count.if(b, Old.Defs.count(r, n)), 1n)),
  ht: Is(E.Type.is_same(Ev.Book.get.if(b, Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ev.Book.get(Fill(r, open, w), n)), Tn)),
  hf: Is(E.Flag.is_same(Ev.Book.get.if(b, Bk.Def{k, T, D.World.body(open, w, k, u), o}, Ev.Book.get(Fill(r, open, w), n)), on)),
  go: Not(Nat.is_gt(Old.Defs.count(r, n), 1n)) -> Is(E.Type.is_same(Ev.Book.get(Fill(r, open, w), n), Tn)) -> Is(E.Flag.is_same(Ev.Book.get(Fill(r, open, w), n), on)) -> Swaps(n, Tn, v, on, open, w, Old.Defs.swap(r, Bk.Def{n, Tn, v, on}), r)) ->
  Swaps(n, Tn, v, on, open, w, Old.Defs.put.if(b, Bk.Def{n, Tn, v, on}, Bk.Def{k, T, u, o}, x => Old.Defs.swap(r, Bk.Def{n, Tn, v, on}), r), Con{Bk.Def{k, T, u, o}, r}):
  match b:
    case True{}:
      +f = Fill(r, open, w)
      %Np.name.eq(k, n, eb) : {Con{Bk.Def{_, Tn, D.World.body(open, w, n, v), on}, f} == With(Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, f}, n, v) : Defs()}
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, (%Np.name.eq(k, n, eb) : Is(Sd.Name.is_eq(_, k)); Np.name.refl(k))) :
        {Con{Bk.Def{k, Tn, D.World.body(open, w, n, v), on}, f} == Con{Bk.Def{k, T, D.World.body.if(_, v, D.World.body(open, w, k, u)), o}, With(f, n, v)} : Defs()}
      %Equal.sym(Bk.Term, D.World.body(open, w, n, v), v, no_body(open, w, n, v, hn)) : {Con{Bk.Def{k, Tn, _, on}, f} == Con{Bk.Def{k, T, v, o}, With(f, n, v)} : Defs()}
      %Ps.term.eq(T, Tn, ht) : {Con{Bk.Def{k, _, v, on}, f} == Con{Bk.Def{k, T, v, o}, With(f, n, v)} : Defs()}
      %flag_eq(o, on, k, T, D.World.body(open, w, k, u), hf) : {Con{Bk.Def{k, T, v, _}, f} == Con{Bk.Def{k, T, v, o}, With(f, n, v)} : Defs()}
      %Equal.sym(Defs(), With(f, n, v), f, with_none(r, open, w, n, v, one_left(Old.Defs.count(r, n), hc))) : {Con{Bk.Def{k, T, v, o}, f} == Con{Bk.Def{k, T, v, o}, _} : Defs()}
      {==}
    case False{}:
      Equal.sym(Defs(), With(Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Fill(r, open, w)}, n, v), Con{Bk.Def{k, T, D.World.body(open, w, k, u), o}, Fill(Old.Defs.swap(r, Bk.Def{n, Tn, v, on}), open, w)},
        with_other(False{}, k, T, D.World.body(open, w, k, u), o, With(Fill(r, open, w), n, v), Fill(Old.Defs.swap(r, Bk.Def{n, Tn, v, on}), open, w), n, v, eb,
          Equal.sym(Defs(), Fill(Old.Defs.swap(r, Bk.Def{n, Tn, v, on}), open, w), With(Fill(r, open, w), n, v), go(hc, ht, hf))))

def swaps(ds: Defs(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +open: Names(), +w: World(), +hn: Not(Th.Names.has(open, n)), hc: Not(Nat.is_gt(Old.Defs.count(ds, n), 1n)),
  ht: Is(E.Type.is_same(Ev.Book.get(Fill(ds, open, w), n), T)), hf: Is(E.Flag.is_same(Ev.Book.get(Fill(ds, open, w), n), o))) -> Swaps(n, T, v, o, open, w, Old.Defs.swap(ds, Bk.Def{n, T, v, o}), ds):
  match ds:
    case Nil{}:
      K.ff(Swaps(n, T, v, o, open, w, [Bk.Def{n, T, v, o}], Nil{}), ht)
    case Con{Bk.Def{+k, +Tk, +u, +ok}, +r}:
      swap_step(Sd.Name.is_eq(k, n), n, T, v, o, k, Tk, u, ok, r, open, w, hn, {==}, hc, ht, hf, a => b => c => swaps(r, n, T, v, o, open, w, hn, a, b, c))

# The shelf
# ---------

def BookAt(+i: S.Instance, +w: World(), +c: Sl.Change) -> Defs():
  D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c))

def Known(+i: S.Instance, k: Name()) -> Maybe<&2, Bool>:
  Nm.Trie.get(Bool, k, H.Known(Old.Instance.book(i)))

# the one new body is all that the change does to the filled book
def body_book(+ds: Defs(), +open: Names(), +w: World(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +hk: {Nm.Trie.get(Bool, n, H.Known(ds)) == Some{False{}} : Maybe<&2, Bool>}, +hn: Not(Th.Names.has(open, n)), +e: Fl.Fits(open, w),
  ht: Is(E.Type.is_same(Ev.Book.get(Fill(ds, open, w), n), T)), hf: Is(E.Flag.is_same(Ev.Book.get(Fill(ds, open, w), n), o))) ->
  {BookAt(S.Instance{ds, open}, w, Sl.Change.put{Bk.Def{n, T, v, o}, False{}}) == With(Fill(ds, open, w), n, v) : Defs()}:
  %Equal.sym(Bool, Nat.is_gt(Old.Defs.count(ds, n), 1n), False{}, Oe.once_of(ds, n, hk)) :
    {Fill(Old.Defs.put.at(_, ds, Bk.Def{n, T, v, o}), Sl.Names.drop(open, n), E.World.drop(open, w, n)) == With(Fill(ds, open, w), n, v) : Defs()}
  %Equal.sym(Names(), Sl.Names.drop(open, n), open, names_drop(open, n, hn)) : {Fill(Old.Defs.swap(ds, Bk.Def{n, T, v, o}), _, E.World.drop(open, w, n)) == With(Fill(ds, open, w), n, v) : Defs()}
  %Equal.sym(World(), E.World.drop(open, w, n), w, world_drop(open, w, n, hn, e)) : {Fill(Old.Defs.swap(ds, Bk.Def{n, T, v, o}), open, _) == With(Fill(ds, open, w), n, v) : Defs()}
  swaps(ds, n, T, v, o, open, w, hn, Oe.once_of(ds, n, hk), ht, hf)

def and_both(-a: Bool, -b: Bool, ha: Is(a), hb: Is(b)) -> Is(Bool.and(a, b)):
  %Equal.sym(Bool, a, True{}, ha) : Is(Bool.and(_, b))
  hb

def not_not(b: Bool, h: Is(Bool.not(b))) -> Not(b):
  match b:
    case True{}:
      K.ff(Not(True{}), h)
    case False{}:
      {==}

# x: the shelf of the filled book before the change
def shelf_if(b: Bool, typed: Bool, m: Maybe<&2, Bool>, i: S.Instance, c: Sl.Change, +w: World(), +x: Sh.Shelf, +e: Fl.Fits(Sl.Instance.open(i), w), +ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +em: {Known(i, Sl.Change.name(c)) == m : Maybe<&2, Bool>},
  et: {E.Change.is_typed(m, c, D.Instance.fill(i, w)) == typed : Bool}, eb: {E.Change.is_body(typed, c, Sl.Instance.open(i), D.Instance.fill(i, w)) == b : Bool}) ->
  Sp.Shelf.For<E.Shelf.change(b, c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>:
  match b typed m i c:
    case False{} _ _ +i +c:
      Sp.For.of{{==}}
    case True{} False{} _ +i +c:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>, eb)
    case True{} True{} Some{False{}} S.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, False{}}:
      +f = Fill(ds, open, w)
      +eb2 = {eb : Is(Bool.and(Bool.not(Th.Names.has(open, n)), E.Flag.is_same(Ev.Book.get(f, n), o)))}
      Sp.For.with{x, f, [Sl.Choice{n, v}], Nil{}, ex,
        and_both(Th.Names.has(Sl.Defs.names(f), n), True{}, (%Equal.sym(Names(), Sl.Defs.names(f), Sl.Defs.names(ds), Oe.fill_names(ds, open, w)) : Is(Th.Names.has(_, n)); Oe.there_of(ds, n, em)), {==}), {==}, {==},
        body_book(ds, open, w, n, T, v, o, em, not_not(Th.Names.has(open, n), K.and.l(Bool.not(Th.Names.has(open, n)), E.Flag.is_same(Ev.Book.get(f, n), o), eb2)), e, et,
          K.and.r(Bool.not(Th.Names.has(open, n)), E.Flag.is_same(Ev.Book.get(f, n), o), eb2))}
    case True{} True{} m +i Sl.Change.put{Bk.Def{+n, +T, +v, +o}, True{}}:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, Sl.Change.put{Bk.Def{n, T, v, o}, True{}}, x, u => Sh.Shelf.of(BookAt(i, w, Sl.Change.put{Bk.Def{n, T, v, o}, True{}}))), BookAt(i, w, Sl.Change.put{Bk.Def{n, T, v, o}, True{}})>, eb)
    case True{} True{} m +i Sl.Change.before{+d, +at, +o}:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, Sl.Change.before{d, at, o}, x, u => Sh.Shelf.of(BookAt(i, w, Sl.Change.before{d, at, o}))), BookAt(i, w, Sl.Change.before{d, at, o})>, eb)
    case True{} True{} m +i Sl.Change.drop{+k}:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, Sl.Change.drop{k}, x, u => Sh.Shelf.of(BookAt(i, w, Sl.Change.drop{k}))), BookAt(i, w, Sl.Change.drop{k})>, eb)
    case True{} True{} None{} +i Sl.Change.put{+d, False{}}:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, Sl.Change.put{d, False{}}, x, u => Sh.Shelf.of(BookAt(i, w, Sl.Change.put{d, False{}}))), BookAt(i, w, Sl.Change.put{d, False{}})>, et)
    case True{} True{} Some{True{}} +i Sl.Change.put{+d, False{}}:
      K.ff(Sp.Shelf.For<E.Shelf.change(True{}, Sl.Change.put{d, False{}}, x, u => Sh.Shelf.of(BookAt(i, w, Sl.Change.put{d, False{}}))), BookAt(i, w, Sl.Change.put{d, False{}})>, et)

def shelf_ok(+i: S.Instance, +c: Sl.Change, +w: World(), +x: Sh.Shelf, e: Fl.Fits(Sl.Instance.open(i), w), ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>) ->
  Sp.Shelf.For<E.Shelf.change(E.Change.is_body(E.Change.is_typed(Known(i, Sl.Change.name(c)), c, D.Instance.fill(i, w)), c, Sl.Instance.open(i), D.Instance.fill(i, w)), c, x, u => Sh.Shelf.of(BookAt(i, w, c))), BookAt(i, w, c)>:
  +t = E.Change.is_typed(Known(i, Sl.Change.name(c)), c, D.Instance.fill(i, w))
  shelf_if(E.Change.is_body(t, c, Sl.Instance.open(i), D.Instance.fill(i, w)), t, Known(i, Sl.Change.name(c)), i, c, w, x, e, ex, {==}, {==}, {==})

# The hints for the misnamed
# --------------------------

def Bad(ds: Defs(), +names: Nm.Trie<Bool>) -> List<&2, Sl.Hint>:
  V.Hints.bad(ds, names)

def none_first(m: Maybe<&2, Sl.Hint>, -rest: List<&2, Sl.Hint>, h: {V.Hint.cons(m, rest) == Nil{} : List<&2, Sl.Hint>}) -> Sp.And<{m == None{} : Maybe<&2, Sl.Hint>}, {rest == Nil{} : List<&2, Sl.Hint>}>:
  match m:
    case None{}:
      Sp.And{{==}, h}
    case Some{x}:
      K.ff(Sp.And<{Some{x} == None{} : Maybe<&2, Sl.Hint>}, {rest == Nil{} : List<&2, Sl.Hint>}>, Equal.cong(List<&2, Sl.Hint>, Bool, l => List.is_empty(&2, Sl.Hint, l), Con{x, rest}, Nil{}, h))

def bad_step(b: Bool, +d: Bk.Def, +k: Name(), +T: Bk.Term, +u: Bk.Term, +o: Bool, +r: Defs(), +names: Nm.Trie<Bool>, x: Sp.And<{V.Hint.bad(V.Term.bad(T, names, V.Term.bad(u, names, None{})), k) == None{} : Maybe<&2, Sl.Hint>}, {Bad(r, names) == Nil{} : List<&2, Sl.Hint>}>,
  go: {Bad(r, names) == Nil{} : List<&2, Sl.Hint>} -> {Bad(Old.Defs.swap(r, d), names) == Bad([d], names) : List<&2, Sl.Hint>}) ->
  {Bad(Old.Defs.put.if(b, d, Bk.Def{k, T, u, o}, y => Old.Defs.swap(r, d), r), names) == Bad([d], names) : List<&2, Sl.Hint>}:
  match b d x:
    case True{} Bk.Def{+n, +Tn, +v, +on} Sp.And{_, er}:
      %Equal.sym(List<&2, Sl.Hint>, Bad(r, names), Nil{}, er) : {V.Hint.cons(V.Hint.bad(V.Term.bad(Tn, names, V.Term.bad(v, names, None{})), n), _) == Bad([Bk.Def{n, Tn, v, on}], names) : List<&2, Sl.Hint>}
      {==}
    case False{} +d Sp.And{ex, er}:
      %Equal.sym(Maybe<&2, Sl.Hint>, V.Hint.bad(V.Term.bad(T, names, V.Term.bad(u, names, None{})), k), None{}, ex) : {V.Hint.cons(_, Bad(Old.Defs.swap(r, d), names)) == Bad([d], names) : List<&2, Sl.Hint>}
      go(er)

# when no def was misnamed, only the new one can be
def bad_swap(ds: Defs(), +n: Name(), +Tn: Bk.Term, +v: Bk.Term, +on: Bool, +names: Nm.Trie<Bool>, h: {Bad(ds, names) == Nil{} : List<&2, Sl.Hint>}) ->
  {Bad(Old.Defs.swap(ds, Bk.Def{n, Tn, v, on}), names) == Bad([Bk.Def{n, Tn, v, on}], names) : List<&2, Sl.Hint>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +u, +o}, +r}:
      bad_step(Sd.Name.is_eq(k, n), Bk.Def{n, Tn, v, on}, k, T, u, o, r, names, none_first(V.Hint.bad(V.Term.bad(T, names, V.Term.bad(u, names, None{})), k), Bad(r, names), h), y => bad_swap(r, n, Tn, v, on, names, y))

def hints_put(m: Maybe<&2, Bool>, +ds: Defs(), +open: Names(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +is_open: Bool, bad: List<&2, Sl.Hint>, +names: Nm.Trie<Bool>, +names2: Nm.Trie<Bool>, +en: {names == H.Known(ds) : Nm.Trie<Bool>},
  eb: {bad == Bad(ds, names) : List<&2, Sl.Hint>}, em: {Nm.Trie.get(Bool, n, names) == m : Maybe<&2, Bool>}, e2: {names2 == E.Names.same.if(m, names, u => V.Names.of(Sl.Defs.names(Old.Defs.put(ds, Bk.Def{n, T, v, o})))) : Nm.Trie<Bool>}) ->
  {E.Hints.change(m, Sl.Change.put{Bk.Def{n, T, v, o}, is_open}, bad, names2, Sl.Instance.change(S.Instance{ds, open}, Sl.Change.put{Bk.Def{n, T, v, o}, is_open})) == Bad(Old.Defs.put(ds, Bk.Def{n, T, v, o}), names2) : List<&2, Sl.Hint>}:
  match m bad:
    case Some{False{}} Nil{}:
      +d = {Bk.Def{n, T, v, o} : Bk.Def}
      %Equal.sym(Nm.Trie<Bool>, names2, names, e2) : {Bad([d], _) == Bad(Old.Defs.put(ds, d), _) : List<&2, Sl.Hint>}
      %Equal.sym(Bool, Nat.is_gt(Old.Defs.count(ds, n), 1n), False{}, Oe.once_of(ds, n, (%en : {Nm.Trie.get(Bool, n, _) == Some{False{}} : Maybe<&2, Bool>}; em))) : {Bad([d], names) == Bad(Old.Defs.put.at(_, ds, d), names) : List<&2, Sl.Hint>}
      Equal.sym(List<&2, Sl.Hint>, Bad(Old.Defs.swap(ds, d), names), Bad([d], names), bad_swap(ds, n, T, v, o, names, Equal.sym(List<&2, Sl.Hint>, Nil{}, Bad(ds, names), eb)))
    case Some{False{}} Con{_, _}:
      {==}
    case Some{True{}} _:
      {==}
    case None{} _:
      {==}

def hints_drop(m: Maybe<&2, Bool>, -k: Name(), -bad: List<&2, Sl.Hint>, -names: Nm.Trie<Bool>, -j: S.Instance) -> {E.Hints.change(m, Sl.Change.drop{k}, bad, names, j) == Bad(Old.Instance.book(j), names) : List<&2, Sl.Hint>}:
  match m:
    case Some{False{}}:
      {==}
    case Some{True{}}:
      {==}
    case None{}:
      {==}

def hints_before(m: Maybe<&2, Bool>, -d: Bk.Def, -at: Name(), -o: Bool, -bad: List<&2, Sl.Hint>, -names: Nm.Trie<Bool>, -j: S.Instance) -> {E.Hints.change(m, Sl.Change.before{d, at, o}, bad, names, j) == Bad(Old.Instance.book(j), names) : List<&2, Sl.Hint>}:
  match m:
    case Some{False{}}:
      {==}
    case Some{True{}}:
      {==}
    case None{}:
      {==}

# names, bad: before the change
def hints_ok(i: S.Instance, c: Sl.Change, +bad: List<&2, Sl.Hint>, +names: Nm.Trie<Bool>, en: {names == H.Known(Old.Instance.book(i)) : Nm.Trie<Bool>}, eb: {bad == Bad(Old.Instance.book(i), names) : List<&2, Sl.Hint>}) ->
  {E.Hints.change(Nm.Trie.get(Bool, Sl.Change.name(c), names), c, bad, E.Names.change(c, names, Sl.Instance.change(i, c)), Sl.Instance.change(i, c)) == Bad(Old.Instance.book(Sl.Instance.change(i, c)), E.Names.change(c, names, Sl.Instance.change(i, c))) : List<&2, Sl.Hint>}:
  match i c:
    case S.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, +is_open}:
      hints_put(Nm.Trie.get(Bool, n, names), ds, open, n, T, v, o, is_open, bad, names, E.Names.change(Sl.Change.put{Bk.Def{n, T, v, o}, is_open}, names, Sl.Instance.change(S.Instance{ds, open}, Sl.Change.put{Bk.Def{n, T, v, o}, is_open})), en, eb, {==}, {==})
    case +i Sl.Change.before{+d, +at, +o}:
      +c : Sl.Change = Sl.Change.before{d, at, o}
      hints_before(Nm.Trie.get(Bool, Sl.Change.name(c), names), d, at, o, bad, E.Names.change(c, names, Sl.Instance.change(i, c)), Sl.Instance.change(i, c))
    case +i Sl.Change.drop{+k}:
      hints_drop(Nm.Trie.get(Bool, k, names), k, bad, E.Names.change(Sl.Change.drop{k}, names, Sl.Instance.change(i, Sl.Change.drop{k})), Sl.Instance.change(i, Sl.Change.drop{k}))

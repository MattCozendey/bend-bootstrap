import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../edit.bend as E
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../rest.bend as Y
import ./solver_reach.bend as Re
import ./solver_shelf.bend as Sf
import ./solver_loop.bend as Lp
import ./edit_users.bend as Eu
import ./edit_fill.bend as Fl
import ./solver_out.bend as O
import ./part_known.bend as Pk
import ./part_run.bend as Rc
import ../laws.bend as L
import ./solver_part.bend as Pt
import ./solver_failed.bend as Fd
import ./solver_hints.bend as H
import ./look_near.bend as Ln
import ./solver_index.bend as Si
import ./solver_rest.bend as R
import ../../../Theory/proofs/part.bend as Pa
import ../../../Theory/proofs/part_book.bend as Pb
import ./solver_check.bend as Ck

# A failed run that stays over an edit
# ====================================
#
# A run that asked for no name that goes, and whose part has no def that goes, is the same job in the book after the edit,
# and the core says the same of it.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Index() -> Data:
  Nm.Trie<List<&2, List<&2, Word(8n)>>>

def Marks() -> Data:
  Nm.Trie<Bool>

def Defs() -> Data:
  List<&2, Bk.Def>

# The walk of an index
# --------------------

def Todo(r: Y.Reach) -> Names():
  match r:
    case Y.Reach{ks, _}:
      ks

def go_none(-G: Type, -y: Y.Seen, e: {None{} == Some{y} : Maybe<&2, Y.Seen>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Y.Seen>, Bool, m => Maybe.is_some(&2, Y.Seen, m), None{}, Some{y}, e))

# a walk that ends with these looks ends the same with more of them
def go_more(n: Nat, m: Nat, r: Y.Reach, +refs: Index(), -y: Y.Seen, le: {Nat.is_le(n, m) == True{} : Bool}, e: {Y.Reach.go(n, r, refs) == Some{y} : Maybe<&2, Y.Seen>}) ->
  {Y.Reach.go(m, r, refs) == Some{y} : Maybe<&2, Y.Seen>}:
  match n m r:
    case _ 0n Y.Reach{Nil{}, x}:
      e
    case _ 1n+_ Y.Reach{Nil{}, x}:
      e
    case 0n +q Y.Reach{Con{+k, +ks}, +x}:
      go_none({Y.Reach.go(q, Y.Reach{Con{k, ks}, x}, refs) == Some{y} : Maybe<&2, Y.Seen>}, y, e)
    case 1n+_ 0n Y.Reach{Con{+k, +ks}, +x}:
      K.ff({Y.Reach.go(0n, Y.Reach{Con{k, ks}, x}, refs) == Some{y} : Maybe<&2, Y.Seen>}, le)
    case 1n+p 1n+q Y.Reach{Con{+k, ks}, +x}:
      go_more(p, q, Y.Reach.if(Y.Seen.has(x, k), Nm.Trie.get(Names(), k, refs), k, ks, x), refs, y, le, e)

def or_false_l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or_false_r(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

def meet_append(js: Names(), +ks: Names(), +s: Marks(), +a: {Y.Names.meet(js, s) == False{} : Bool}, b: {Y.Names.meet(ks, s) == False{} : Bool}) ->
  {Y.Names.meet(List.append(&2, List<&2, Word(8n)>, js, ks), s) == False{} : Bool}:
  match js:
    case Nil{}:
      b
    case Con{+j, +rest}:
      %Equal.sym(Bool, Y.Marks.has(j, s), False{}, Ck.or_then_l(Y.Marks.has(j, s), u => Y.Names.meet(rest, s), a)) : {Y.Or.then(_, u => Y.Names.meet(List.append(&2, List<&2, Word(8n)>, rest, ks), s)) == False{} : Bool}
      meet_append(rest, ks, s, Ck.or_then_r(Y.Marks.has(j, s), u => Y.Names.meet(rest, s), a), b)

def step_same(b: Bool, m: Maybe<&2, Names()>, n: Nat, +k: Name(), +ks: Names(), +x: Y.Seen, +a: Index(), +c: Index(), +g: Marks(),
  hm: {Y.Names.meet(Y.Refs.list(m), g) == False{} : Bool}, hk: {Y.Names.meet(ks, g) == False{} : Bool},
  go: @r: Y.Reach -> {Y.Names.meet(Todo(r), g) == False{} : Bool} -> {Y.Reach.go(n, r, a) == Y.Reach.go(n, r, c) : Maybe<&2, Y.Seen>}) ->
  {Y.Reach.go(n, Y.Reach.if(b, m, k, ks, x), a) == Y.Reach.go(n, Y.Reach.if(b, m, k, ks, x), c) : Maybe<&2, Y.Seen>}:
  match b m x:
    case False{} Some{+js} Y.Seen{+out, +s}:
      go(Y.Reach{List.append(&2, List<&2, Word(8n)>, js, ks), Y.Seen{Con{k, out}, Y.Marks.put(k, s)}}, meet_append(js, ks, g, hm, hk))
    case False{} None{} +x:
      go(Y.Reach{ks, x}, hk)
    case True{} +m +x:
      go(Y.Reach{ks, x}, hk)

# What a name names, by its defs
# ------------------------------

def spec_if(b: Bool, +j: Name(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), eb: {Sd.Name.is_eq(j, k) == b : Bool},
  ih: {Re.Spec(rest, k) == Re.Spec(D.Defs.keep(rest, [k]), k) : Re.Found()}) ->
  {Re.Spec.if(b, Re.Ns(T, v), Re.Spec(rest, k)) == Re.Spec(D.Defs.keep(Con{Bk.Def{j, T, v, o}, rest}, [k]), k) : Re.Found()}:
  match b:
    case True{}:
      %Equal.sym(Name(), j, k, Np.name.eq(j, k, eb)) : {Re.Spec.if(True{}, Re.Ns(T, v), Re.Spec(rest, k)) == Re.Spec(D.Defs.keep(Con{Bk.Def{_, T, v, o}, rest}, [k]), k) : Re.Found()}
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Re.Spec.if(True{}, Re.Ns(T, v), Re.Spec(rest, k)) == Re.Spec(D.Defs.keep.if(Bool.or(_, False{}), Bk.Def{k, T, v, o}, D.Defs.keep(rest, [k])), k) : Re.Found()}
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Re.Spec.if(True{}, Re.Ns(T, v), Re.Spec(rest, k)) == Re.Spec.if(_, Re.Ns(T, v), Re.Spec(D.Defs.keep(rest, [k]), k)) : Re.Found()}
      %Equal.sym(Re.Found(), Re.Spec(rest, k), Re.Spec(D.Defs.keep(rest, [k]), k), ih) : {Re.Spec.if(True{}, Re.Ns(T, v), _) == Re.Spec.if(True{}, Re.Ns(T, v), Re.Spec(D.Defs.keep(rest, [k]), k)) : Re.Found()}
      {==}
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, j), False{}, Np.name.sym(j, k, eb)) : {Re.Spec(rest, k) == Re.Spec(D.Defs.keep.if(Bool.or(_, False{}), Bk.Def{j, T, v, o}, D.Defs.keep(rest, [k])), k) : Re.Found()}
      ih

# what a def says of the name k is in the defs of the name k
def spec_keep(ds: Defs(), +k: Name()) -> {Re.Spec(ds, k) == Re.Spec(D.Defs.keep(ds, [k]), k) : Re.Found()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +T, +v, +o}, +rest}:
      spec_if(Sd.Name.is_eq(j, k), j, k, T, v, o, rest, {==}, spec_keep(rest, k))

def not_n(b: Bool, +k: Name(), +n: Name(), +g: Marks(), eb: {Sd.Name.is_eq(k, n) == b : Bool}, hk: {Y.Marks.has(k, g) == False{} : Bool}, hn: {Y.Marks.has(n, g) == True{} : Bool}) ->
  {Th.Names.has([k], n) == False{} : Bool}:
  match b:
    case True{}:
      +t1 = Equal.cong(Name(), Bool, z => Y.Marks.has(z, g), k, n, Np.name.eq(k, n, eb))
      +t2 = Equal.trans(Bool, Y.Marks.has(n, g), Y.Marks.has(k, g), False{}, Equal.sym(Bool, Y.Marks.has(k, g), Y.Marks.has(n, g), t1), hk)
      K.ft({Th.Names.has([k], n) == False{} : Bool}, Equal.trans(Bool, True{}, Y.Marks.has(n, g), False{}, Equal.sym(Bool, Y.Marks.has(n, g), True{}, hn), t2))
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, n), False{}, eb) : {Bool.or(_, False{}) == False{} : Bool}
      {==}

# a name that does not go names after the change what it named before
def spec_change(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Marks(), +e: Fl.Fits(Sl.Instance.open(i), w), +hn: {Y.Marks.has(Sl.Change.name(c), g) == True{} : Bool},
  +k: Name(), hk: {Y.Marks.has(k, g) == False{} : Bool}) ->
  {Re.Spec(D.Instance.fill(i, w), k) == Re.Spec(D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c)), k) : Re.Found()}:
  +f = D.Instance.fill(i, w)
  +f2 = D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c))
  %Equal.sym(Re.Found(), Re.Spec(f, k), Re.Spec(D.Defs.keep(f, [k]), k), spec_keep(f, k)) : {_ == Re.Spec(f2, k) : Re.Found()}
  %Equal.sym(Re.Found(), Re.Spec(f2, k), Re.Spec(D.Defs.keep(f2, [k]), k), spec_keep(f2, k)) : {Re.Spec(D.Defs.keep(f, [k]), k) == _ : Re.Found()}
  %Equal.sym(Defs(), D.Defs.keep(f2, [k]), D.Defs.keep(f, [k]), Fl.change_keep(i, w, c, [k], not_n(Sd.Name.is_eq(k, Sl.Change.name(c)), k, Sl.Change.name(c), g, {==}, hk, hn), e)) : {Re.Spec(D.Defs.keep(f, [k]), k) == Re.Spec(_, k) : Re.Found()}
  {==}

# What the index of a shelf says
# ------------------------------

def refs_hit(b: Bool, +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +n: Name(), +g: Marks(), +w: Eu.Walk<x, n, g>, +j: Name(), +r: Name(), +rest: Names(), eb: {Y.Marks.has(r, g) == b : Bool},
  hj: {Y.Marks.has(j, g) == False{} : Bool}, hr: Eu.Has(Eu.Refs(Eu.Rf(x), j), r), go: {Y.Names.meet(rest, g) == False{} : Bool}) -> {Y.Or.then(b, u => Y.Names.meet(rest, g)) == False{} : Bool}:
  match b:
    case True{}:
      K.ft({Y.Or.then(True{}, u => Y.Names.meet(rest, g)) == False{} : Bool}, Equal.trans(Bool, True{}, Y.Marks.has(j, g), False{}, Equal.sym(Bool, Y.Marks.has(j, g), True{}, Eu.up(x, ds, p, n, g, w, j, r, hr, eb)), hj))
    case False{}:
      go

# no name that the def j names goes, when j does not
def refs_apart(rs: Names(), +x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +n: Name(), +g: Marks(), +w: Eu.Walk<x, n, g>, +j: Name(), +hj: {Y.Marks.has(j, g) == False{} : Bool},
  +h: O.In(rs, Eu.Refs(Eu.Rf(x), j))) -> {Y.Names.meet(rs, g) == False{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +b = Eu.Refs(Eu.Rf(x), j)
      refs_hit(Y.Marks.has(r, g), x, ds, p, n, g, w, j, r, rest, {==}, hj, K.and.l(Th.Names.has(b, r), Th.Names.within(rest, b), h),
        refs_apart(rest, x, ds, p, n, g, w, j, hj, K.and.r(Th.Names.has(b, r), Th.Names.within(rest, b), h)))

def Ix(+x: Sh.Shelf) -> Y.Index:
  Sh.Shelf.x(x)

def Fuel(+x: Sh.Shelf, +ks: Names()) -> Nat:
  Nat.add(Re.Len(ks), Re.Ix.n(Ix(x)))

def Start(+ks: Names()) -> Y.Reach:
  Y.Reach{ks, Y.Seen{Nil{}, Nm.Trie.empty{}}}

# The walk of the shelf x of the book before the change, and of x2 of the book after it
# -------------------------------------------------------------------------------------

def Before(+i: D.Instance, +w: List<&2, Bk.Term>) -> Defs():
  D.Instance.fill(i, w)

def After(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change) -> Defs():
  D.Instance.fill(Sl.Instance.change(i, c), Fl.Next(i, w, c))

def agree_at(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Marks(), +x: Sh.Shelf, +p: Sp.Shelf.For<x, Before(i, w)>, +x2: Sh.Shelf, +p2: Sp.Shelf.For<x2, After(i, w, c)>,
  +e: Fl.Fits(Sl.Instance.open(i), w), +hn: {Y.Marks.has(Sl.Change.name(c), g) == True{} : Bool}, +k: Name(), hk: {Y.Marks.has(k, g) == False{} : Bool}) ->
  {Nm.Trie.get(Names(), k, Eu.Rf(x)) == Nm.Trie.get(Names(), k, Eu.Rf(x2)) : Maybe<&2, Names()>}:
  Equal.trans(Re.Found(), Sf.At2(Sh.Shelf.x(x), k), Re.Spec(After(i, w, c), k), Sf.At2(Sh.Shelf.x(x2), k),
    Equal.trans(Re.Found(), Sf.At2(Sh.Shelf.x(x), k), Re.Spec(Before(i, w), k), Re.Spec(After(i, w, c), k), Sf.serves(x, Before(i, w), p, k), spec_change(i, w, c, g, e, hn, k, hk)),
    Equal.sym(Re.Found(), Sf.At2(Sh.Shelf.x(x2), k), Re.Spec(After(i, w, c), k), Sf.serves(x2, After(i, w, c), p2, k)))

# the two walk the same from names that do not go
def go_same(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Marks(), +x: Sh.Shelf, +p: Sp.Shelf.For<x, Before(i, w)>, +x2: Sh.Shelf, +p2: Sp.Shelf.For<x2, After(i, w, c)>,
  +e: Fl.Fits(Sl.Instance.open(i), w), +hn: {Y.Marks.has(Sl.Change.name(c), g) == True{} : Bool}, +wk: Eu.Walk<x, Sl.Change.name(c), g>, n: Nat, r: Y.Reach, +h: {Y.Names.meet(Todo(r), g) == False{} : Bool}) ->
  {Y.Reach.go(n, r, Eu.Rf(x)) == Y.Reach.go(n, r, Eu.Rf(x2)) : Maybe<&2, Y.Seen>}:
  match n r:
    case _ Y.Reach{Nil{}, y}:
      {==}
    case 0n Y.Reach{Con{_, _}, _}:
      {==}
    case 1n++q Y.Reach{Con{+k, +ks}, +y}:
      +hk = Ck.or_then_l(Y.Marks.has(k, g), u => Y.Names.meet(ks, g), h)
      %agree_at(i, w, c, g, x, p, x2, p2, e, hn, k, hk) :
        {Y.Reach.go(q, Y.Reach.if(Y.Seen.has(y, k), Nm.Trie.get(Names(), k, Eu.Rf(x)), k, ks, y), Eu.Rf(x)) == Y.Reach.go(q, Y.Reach.if(Y.Seen.has(y, k), _, k, ks, y), Eu.Rf(x2)) : Maybe<&2, Y.Seen>}
      step_same(Y.Seen.has(y, k), Nm.Trie.get(Names(), k, Eu.Rf(x)), q, k, ks, y, Eu.Rf(x), Eu.Rf(x2), g,
        refs_apart(Eu.Refs(Eu.Rf(x), k), x, Before(i, w), p, Sl.Change.name(c), g, wk, k, hk, O.in_self(Eu.Refs(Eu.Rf(x), k))), Ck.or_then_r(Y.Marks.has(k, g), u => Y.Names.meet(ks, g), h),
        t => ht => go_same(i, w, c, g, x, p, x2, p2, e, hn, wk, q, t, ht))

def part_from(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Marks(), +x: Sh.Shelf, +p: Sp.Shelf.For<x, Before(i, w)>, +x2: Sh.Shelf, +p2: Sp.Shelf.For<x2, After(i, w, c)>,
  +e: Fl.Fits(Sl.Instance.open(i), w), +hn: {Y.Marks.has(Sl.Change.name(c), g) == True{} : Bool}, +wk: Eu.Walk<x, Sl.Change.name(c), g>, +ks: Names(), +hk: {Y.Names.meet(ks, g) == False{} : Bool},
  h1: Lp.Reached<Before(i, w), ks, Y.Index.reach(Ix(x), ks)>, h2: Lp.Reached<After(i, w, c), ks, Y.Index.reach(Ix(x2), ks)>) -> {V.Names.part(ks, x) == V.Names.part(ks, x2) : V.Part}:
  match h1 h2:
    case Lp.Reached{+r1, +e1, _, _} Lp.Reached{+r2, +e2, _, _}:
      +y1 : Y.Seen = Y.Seen{r1, V.Marks.of(r1)}
      +y2 : Y.Seen = Y.Seen{r2, V.Marks.of(r2)}
      +n1 = Fuel(x, ks)
      +n2 = Fuel(x2, ks)
      +m = Nat.add(n1, n2)
      +g1 = Equal.trans(Maybe<&2, Y.Seen>, Y.Reach.go(n1, Start(ks), Eu.Rf(x)), Y.Index.reach(Ix(x), ks), Some{y1}, Equal.sym(Maybe<&2, Y.Seen>, Y.Index.reach(Ix(x), ks), Y.Reach.go(n1, Start(ks), Eu.Rf(x)), Lp.reach_open(Ix(x), ks)), e1)
      +g2 = Equal.trans(Maybe<&2, Y.Seen>, Y.Reach.go(n2, Start(ks), Eu.Rf(x2)), Y.Index.reach(Ix(x2), ks), Some{y2}, Equal.sym(Maybe<&2, Y.Seen>, Y.Index.reach(Ix(x2), ks), Y.Reach.go(n2, Start(ks), Eu.Rf(x2)), Lp.reach_open(Ix(x2), ks)), e2)
      +m1 = go_more(n1, m, Start(ks), Eu.Rf(x), y1, K.le.add(n1, n2), g1)
      +m2 = go_more(n2, m, Start(ks), Eu.Rf(x2), y2, (%K.add.comm(n2, n1) : {Nat.is_le(n2, _) == True{} : Bool}; K.le.add(n2, n1)), g2)
      +sm = go_same(i, w, c, g, x, p, x2, p2, e, hn, wk, m, Start(ks), hk)
      +ys = Equal.trans(Maybe<&2, Y.Seen>, Some{y1}, Y.Reach.go(m, Start(ks), Eu.Rf(x)), Some{y2}, Equal.sym(Maybe<&2, Y.Seen>, Y.Reach.go(m, Start(ks), Eu.Rf(x)), Some{y1}, m1),
        Equal.trans(Maybe<&2, Y.Seen>, Y.Reach.go(m, Start(ks), Eu.Rf(x)), Y.Reach.go(m, Start(ks), Eu.Rf(x2)), Some{y2}, sm, m2))
      %Equal.sym(Maybe<&2, Y.Seen>, Y.Index.reach(Ix(x), ks), Some{y1}, e1) : {V.Part.seen(_, u => V.Part.of(Y.Rest.names(Sh.Shelf.defs(x), V.Marks.of(ks)))) == V.Names.part(ks, x2) : V.Part}
      %Equal.sym(Maybe<&2, Y.Seen>, Y.Index.reach(Ix(x2), ks), Some{y2}, e2) : {V.Part.seen(Some{y1}, u => V.Part.of(Y.Rest.names(Sh.Shelf.defs(x), V.Marks.of(ks)))) == V.Part.seen(_, u => V.Part.of(Y.Rest.names(Sh.Shelf.defs(x2), V.Marks.of(ks)))) : V.Part}
      Equal.cong(Maybe<&2, Y.Seen>, V.Part, q => V.Part.seen(q, u => V.Part.of(Nil{})), Some{y1}, Some{y2}, ys)

# the part of names that do not go is the same after the change
def part_same(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Marks(), +x: Sh.Shelf, +p: Sp.Shelf.For<x, Before(i, w)>, +x2: Sh.Shelf, +p2: Sp.Shelf.For<x2, After(i, w, c)>,
  +e: Fl.Fits(Sl.Instance.open(i), w), +hn: {Y.Marks.has(Sl.Change.name(c), g) == True{} : Bool}, +wk: Eu.Walk<x, Sl.Change.name(c), g>, +ks: Names(), +hk: {Y.Names.meet(ks, g) == False{} : Bool}) ->
  {V.Names.part(ks, x) == V.Names.part(ks, x2) : V.Part}:
  part_from(i, w, c, g, x, p, x2, p2, e, hn, wk, ks, hk, Lp.reached(x, Before(i, w), p, ks), Lp.reached(x2, After(i, w, c), p2, ks))

# What is known, in a part of the book
# ------------------------------------
#
# The defs of the names ks are known in ds. ks is in the closed names cs, so they are known in the defs of cs, and so in
# each book with these defs of cs.

def into_step(h: Bool, a: Bool, +ds: Defs(), +ks: Names(), +cs: Names(), +i: Nat, +hw: Rc.Closed.in(ds, cs), +hc: {Th.Names.within(ks, cs) == True{} : Bool}, +n: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -r: Defs(),
  eh: {Pb.kept(ds, i, cs) == h : Bool}, ea: {Th.Names.has(ks, n) == a : Bool}, ehn: {Th.Names.has(cs, n) == h : Bool}, x: Sp.Known.if(a, ds, i),
  more: Sp.KnownsIn(D.Defs.keep(ds, cs), ks, Pb.rank.if(h, Pb.rank(ds, i, cs)), r)) -> Sp.KnownsIn(D.Defs.keep(ds, cs), ks, Pb.rank(ds, i, cs), D.Defs.keep.if(h, Bk.Def{n, T, v, o}, r)):
  match h a:
    case True{} True{}:
      %Equal.sym(Bool, Th.Names.has(ks, n), True{}, ea) : Sp.And<Sp.Known.if(_, D.Defs.keep(ds, cs), Pb.rank(ds, i, cs)), Sp.KnownsIn(D.Defs.keep(ds, cs), ks, 1n+Pb.rank(ds, i, cs), r)>
      Sp.And{Pk.known_into(ds, i, cs, eh, hw, x), more}
    case True{} False{}:
      %Equal.sym(Bool, Th.Names.has(ks, n), False{}, ea) : Sp.And<Sp.Known.if(_, D.Defs.keep(ds, cs), Pb.rank(ds, i, cs)), Sp.KnownsIn(D.Defs.keep(ds, cs), ks, 1n+Pb.rank(ds, i, cs), r)>
      Sp.And{Unit{}, more}
    case False{} True{}:
      K.ft(Sp.KnownsIn(D.Defs.keep(ds, cs), ks, Pb.rank(ds, i, cs), r), Equal.trans(Bool, True{}, Th.Names.has(cs, n), False{}, Equal.sym(Bool, Th.Names.has(cs, n), True{}, Pk.within_has(ks, cs, n, hc, ea)), ehn))
    case False{} False{}:
      more

def into(+ds: Defs(), rest: Defs(), +ks: Names(), +cs: Names(), +i: Nat, +hw: Rc.Closed.in(ds, cs), +hc: {Th.Names.within(ks, cs) == True{} : Bool}, +e: {Pa.drop(ds, i) == rest : Defs()},
  xs: Sp.KnownsIn(ds, ks, i, rest)) -> Sp.KnownsIn(D.Defs.keep(ds, cs), ks, Pb.rank(ds, i, cs), D.Defs.keep(rest, cs)):
  match rest xs:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+n, +T, +v, +o}, +r} Sp.And{x, more}:
      into_step(Th.Names.has(cs, n), Th.Names.has(ks, n), ds, ks, cs, i, hw, hc, n, T, v, o, D.Defs.keep(r, cs), Pa.kept_drop(ds, i, cs, n, T, v, o, r, e), {==}, {==}, x,
        (%Pa.rank_drop(ds, i, cs, n, T, v, o, r, e) : Sp.KnownsIn(D.Defs.keep(ds, cs), ks, _, D.Defs.keep(r, cs));
         into(ds, r, ks, cs, 1n+i, hw, hc, Pa.drop_next(ds, i, Bk.Def{n, T, v, o}, r, e), more)))

type Onto<-a: Bool, -h: Bool, -ds: Defs(), -ks: Names(), -cs: Names(), -i: Nat, -r: Defs()> is Data:
  Onto{x: Sp.Known.if(a, ds, i), more: Sp.KnownsIn(D.Defs.keep(ds, cs), ks, Pb.rank.if(h, Pb.rank(ds, i, cs)), D.Defs.keep(r, cs))}

def onto_step(h: Bool, a: Bool, +ds: Defs(), +ks: Names(), +cs: Names(), +i: Nat, +hw: Rc.Closed.in(ds, cs), +hc: {Th.Names.within(ks, cs) == True{} : Bool}, +n: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -r: Defs(),
  eh: {Pb.kept(ds, i, cs) == h : Bool}, ea: {Th.Names.has(ks, n) == a : Bool}, ehn: {Th.Names.has(cs, n) == h : Bool},
  xs: Sp.KnownsIn(D.Defs.keep(ds, cs), ks, Pb.rank(ds, i, cs), D.Defs.keep.if(h, Bk.Def{n, T, v, o}, D.Defs.keep(r, cs)))) -> Onto<a, h, ds, ks, cs, i, r>:
  match h a xs:
    case True{} True{} Sp.And{x, more}:
      Onto{Pk.known_onto(ds, i, cs, eh, hw, (%ea : Sp.Known.if(_, D.Defs.keep(ds, cs), Pb.rank(ds, i, cs)); x)), more}
    case True{} False{} Sp.And{_, more}:
      Onto{Unit{}, more}
    case False{} True{} _:
      K.ft(Onto<True{}, False{}, ds, ks, cs, i, r>, Equal.trans(Bool, True{}, Th.Names.has(cs, n), False{}, Equal.sym(Bool, Th.Names.has(cs, n), True{}, Pk.within_has(ks, cs, n, hc, ea)), ehn))
    case False{} False{} more:
      Onto{Unit{}, more}

def onto_next(-a: Bool, -h: Bool, -ds: Defs(), -ks: Names(), -cs: Names(), -i: Nat, -r: Defs(), -R: Data, x: Onto<a, h, ds, ks, cs, i, r>,
  go: Sp.KnownsIn(D.Defs.keep(ds, cs), ks, Pb.rank.if(h, Pb.rank(ds, i, cs)), D.Defs.keep(r, cs)) -> R) -> Sp.And<Sp.Known.if(a, ds, i), R>:
  match x:
    case Onto{x, more}:
      Sp.And{x, go(more)}

def onto(+ds: Defs(), rest: Defs(), +ks: Names(), +cs: Names(), +i: Nat, +hw: Rc.Closed.in(ds, cs), +hc: {Th.Names.within(ks, cs) == True{} : Bool}, +e: {Pa.drop(ds, i) == rest : Defs()},
  xs: Sp.KnownsIn(D.Defs.keep(ds, cs), ks, Pb.rank(ds, i, cs), D.Defs.keep(rest, cs))) -> Sp.KnownsIn(ds, ks, i, rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      onto_next(Th.Names.has(ks, n), Th.Names.has(cs, n), ds, ks, cs, i, r, Sp.KnownsIn(ds, ks, 1n+i, r),
        onto_step(Th.Names.has(cs, n), Th.Names.has(ks, n), ds, ks, cs, i, hw, hc, n, T, v, o, r, Pa.kept_drop(ds, i, cs, n, T, v, o, r, e), {==}, {==}, xs),
        more => onto(ds, r, ks, cs, 1n+i, hw, hc, Pa.drop_next(ds, i, Bk.Def{n, T, v, o}, r, e),
          (%Equal.sym(Nat, Pb.rank(ds, 1n+i, cs), Pb.rank.if(Th.Names.has(cs, n), Pb.rank(ds, i, cs)), Pa.rank_drop(ds, i, cs, n, T, v, o, r, e)) : Sp.KnownsIn(D.Defs.keep(ds, cs), ks, _, D.Defs.keep(r, cs)); more)))

# what is known of ks in a book stays known in each book with the same defs of the closed names cs
def knowns_same(+ds: Defs(), +ds2: Defs(), +ks: Names(), +cs: Names(), +hw: Rc.Closed.in(ds, cs), +hc: {Th.Names.within(ks, cs) == True{} : Bool},
  +ek: {D.Defs.keep(ds2, cs) == D.Defs.keep(ds, cs) : Defs()}, xs: Sp.KnownsIn(ds, ks, 0n, ds)) -> Sp.KnownsIn(ds2, ks, 0n, ds2):
  +a = into(ds, ds, ks, cs, 0n, hw, hc, Pa.drop_zero(ds), xs)
  +hw2 : Rc.Closed.in(ds2, cs) = (%Equal.sym(Defs(), D.Defs.keep(ds2, cs), D.Defs.keep(ds, cs), ek) : {Sl.Defs.within(_, cs) == True{} : Bool}; hw)
  onto(ds2, ds2, ks, cs, 0n, hw2, hc, Pa.drop_zero(ds2),
    (%Equal.sym(Nat, Pb.rank(ds2, 0n, cs), 0n, Pa.rank_zero(ds2, cs)) : Sp.KnownsIn(D.Defs.keep(ds2, cs), ks, _, D.Defs.keep(ds2, cs));
     %Equal.sym(Defs(), D.Defs.keep(ds2, cs), D.Defs.keep(ds, cs), ek) : Sp.KnownsIn(_, ks, 0n, _);
     %Pa.rank_zero(ds, cs) : Sp.KnownsIn(D.Defs.keep(ds, cs), ks, _, D.Defs.keep(ds, cs)); a))

# The holes after the change
# --------------------------

def ne_sym(+k: Name(), +n: Name(), h: {Sd.Name.is_eq(k, n) == False{} : Bool}) -> {Sd.Name.is_eq(n, k) == False{} : Bool}:
  Np.name.sym(k, n, h)

def drop_if(b: Bool, +j: Name(), +rest: Names(), +n: Name(), +k: Name(), eb: {Sd.Name.is_eq(j, n) == b : Bool}, hk: {Sd.Name.is_eq(k, n) == False{} : Bool},
  ih: {Th.Names.has(Sl.Names.drop(rest, n), k) == Th.Names.has(rest, k) : Bool}) -> {Th.Names.has(Sl.Names.drop.if(b, j, Sl.Names.drop(rest, n)), k) == Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(rest, k)) : Bool}:
  match b:
    case True{}:
      %Equal.sym(Name(), j, n, Np.name.eq(j, n, eb)) : {Th.Names.has(Sl.Names.drop(rest, n), k) == Bool.or(Sd.Name.is_eq(_, k), Th.Names.has(rest, k)) : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, ne_sym(k, n, hk)) : {Th.Names.has(Sl.Names.drop(rest, n), k) == Bool.or(_, Th.Names.has(rest, k)) : Bool}
      ih
    case False{}:
      %Equal.sym(Bool, Th.Names.has(Sl.Names.drop(rest, n), k), Th.Names.has(rest, k), ih) : {Bool.or(Sd.Name.is_eq(j, k), _) == Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(rest, k)) : Bool}
      {==}

# a name that does not go is in the names after one goes as it was before
def drop_has(ks: Names(), +n: Name(), +k: Name(), +hk: {Sd.Name.is_eq(k, n) == False{} : Bool}) -> {Th.Names.has(Sl.Names.drop(ks, n), k) == Th.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      drop_if(Sd.Name.is_eq(j, n), j, rest, n, k, {==}, hk, drop_has(rest, n, k, hk))

def or_assoc(a: Bool, +b: Bool, +c: Bool) -> {Bool.or(Bool.or(a, b), c) == Bool.or(a, Bool.or(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def append_has(a: Names(), +b: Names(), +k: Name()) -> {Th.Names.has(List.append(&2, Name(), a, b), k) == Bool.or(Th.Names.has(a, k), Th.Names.has(b, k)) : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Equal.sym(Bool, Th.Names.has(List.append(&2, Name(), rest, b), k), Bool.or(Th.Names.has(rest, k), Th.Names.has(b, k)), append_has(rest, b, k)) :
        {Bool.or(Sd.Name.is_eq(j, k), _) == Bool.or(Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(rest, k)), Th.Names.has(b, k)) : Bool}
      Equal.sym(Bool, Bool.or(Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(rest, k)), Th.Names.has(b, k)), Bool.or(Sd.Name.is_eq(j, k), Bool.or(Th.Names.has(rest, k), Th.Names.has(b, k))), or_assoc(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), Th.Names.has(b, k)))

def put_has(b: Bool, +ks: Names(), +n: Name(), +k: Name(), +hk: {Sd.Name.is_eq(k, n) == False{} : Bool}) -> {Th.Names.has(Sl.Names.put(ks, n, b), k) == Th.Names.has(ks, k) : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Th.Names.has(List.append(&2, Name(), Sl.Names.drop(ks, n), [n]), k), Bool.or(Th.Names.has(Sl.Names.drop(ks, n), k), Th.Names.has([n], k)), append_has(Sl.Names.drop(ks, n), [n], k)) :
        {_ == Th.Names.has(ks, k) : Bool}
      %Equal.sym(Bool, Th.Names.has(Sl.Names.drop(ks, n), k), Th.Names.has(ks, k), drop_has(ks, n, k, hk)) : {Bool.or(_, Th.Names.has([n], k)) == Th.Names.has(ks, k) : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, ne_sym(k, n, hk)) : {Bool.or(Th.Names.has(ks, k), Bool.or(_, False{})) == Th.Names.has(ks, k) : Bool}
      K.or.f(Th.Names.has(ks, k))
    case False{}:
      drop_has(ks, n, k, hk)

# a name that is not the changed one is a hole after the change when it was before
def open_same(i: D.Instance, c: Sl.Change, +k: Name(), +hk: {Sd.Name.is_eq(k, Sl.Change.name(c)) == False{} : Bool}) ->
  {Th.Names.has(Sl.Instance.open(Sl.Instance.change(i, c)), k) == Th.Names.has(Sl.Instance.open(i), k) : Bool}:
  match i c:
    case D.Instance{ds, +open} Sl.Change.put{+d, +b}:
      put_has(b, open, L.Def.name(d), k, hk)
    case D.Instance{+ds, +open} Sl.Change.before{+d, +j, +b}:
      put_has(b, open, L.Def.name(d), k, hk)
    case D.Instance{ds, +open} Sl.Change.drop{+j}:
      drop_has(open, j, k, hk)

# A part that does not meet the names that go
# ------------------------------------------

def ne_if(b: Bool, +j: Name(), +n: Name(), +g: Marks(), eb: {Sd.Name.is_eq(j, n) == b : Bool}, hj: {Y.Marks.has(j, g) == False{} : Bool}, hn: {Y.Marks.has(n, g) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      +t = Equal.trans(Bool, Y.Marks.has(n, g), Y.Marks.has(j, g), False{}, Equal.sym(Bool, Y.Marks.has(j, g), Y.Marks.has(n, g), Equal.cong(Name(), Bool, z => Y.Marks.has(z, g), j, n, Np.name.eq(j, n, eb))), hj)
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Y.Marks.has(n, g), False{}, Equal.sym(Bool, Y.Marks.has(n, g), True{}, hn), t))
    case False{}:
      {==}

# the name n, which goes, is not one of names that do not meet what goes
def meet_not(ks: Names(), +g: Marks(), +n: Name(), +h: {Y.Names.meet(ks, g) == False{} : Bool}, +hn: {Y.Marks.has(n, g) == True{} : Bool}) -> {Th.Names.has(ks, n) == False{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +hj = Ck.or_then_l(Y.Marks.has(j, g), u => Y.Names.meet(rest, g), h)
      %Equal.sym(Bool, Sd.Name.is_eq(j, n), False{}, ne_if(Sd.Name.is_eq(j, n), j, n, g, {==}, hj, hn)) : {Bool.or(_, Th.Names.has(rest, n)) == False{} : Bool}
      meet_not(rest, g, n, Ck.or_then_r(Y.Marks.has(j, g), u => Y.Names.meet(rest, g), h), hn)

def ne_in(b: Bool, +k: Name(), +n: Name(), +cs: Names(), eb: {Sd.Name.is_eq(k, n) == b : Bool}, hk: {Th.Names.has(cs, k) == True{} : Bool}, hn: {Th.Names.has(cs, n) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      +t = Equal.trans(Bool, Th.Names.has(cs, k), Th.Names.has(cs, n), False{}, Equal.cong(Name(), Bool, z => Th.Names.has(cs, z), k, n, Np.name.eq(k, n, eb)), hn)
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Th.Names.has(cs, k), False{}, Equal.sym(Bool, Th.Names.has(cs, k), True{}, hk), t))
    case False{}:
      {==}

def choices_if(b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Defs(), +cs: Names(), +i: D.Instance, +c: Sl.Change, eb: {Th.Names.has(cs, k) == b : Bool}, +hc: {Th.Names.has(cs, Sl.Change.name(c)) == False{} : Bool},
  ih: {V.Choices.of(D.Defs.keep(r, cs), Sl.Instance.open(Sl.Instance.change(i, c))) == V.Choices.of(D.Defs.keep(r, cs), Sl.Instance.open(i)) : List<&2, Sl.Choice>}) ->
  {V.Choices.of(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, D.Defs.keep(r, cs)), Sl.Instance.open(Sl.Instance.change(i, c))) == V.Choices.of(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, D.Defs.keep(r, cs)), Sl.Instance.open(i)) : List<&2, Sl.Choice>}:
  match b:
    case True{}:
      +o2 = Sl.Instance.open(Sl.Instance.change(i, c))
      %Equal.sym(List<&2, Sl.Choice>, V.Choices.of(D.Defs.keep(r, cs), o2), V.Choices.of(D.Defs.keep(r, cs), Sl.Instance.open(i)), ih) :
        {V.Choices.if(Th.Names.has(o2, k), k, v, _) == V.Choices.if(Th.Names.has(Sl.Instance.open(i), k), k, v, V.Choices.of(D.Defs.keep(r, cs), Sl.Instance.open(i))) : List<&2, Sl.Choice>}
      %Equal.sym(Bool, Th.Names.has(o2, k), Th.Names.has(Sl.Instance.open(i), k), open_same(i, c, k, ne_in(Sd.Name.is_eq(k, Sl.Change.name(c)), k, Sl.Change.name(c), cs, {==}, eb, hc))) :
        {V.Choices.if(_, k, v, V.Choices.of(D.Defs.keep(r, cs), Sl.Instance.open(i))) == V.Choices.if(Th.Names.has(Sl.Instance.open(i), k), k, v, V.Choices.of(D.Defs.keep(r, cs), Sl.Instance.open(i))) : List<&2, Sl.Choice>}
      {==}
    case False{}:
      ih

# the choices of the defs of names that the change does not touch are the same
def choices_keep(f: Defs(), +cs: Names(), +i: D.Instance, +c: Sl.Change, +hc: {Th.Names.has(cs, Sl.Change.name(c)) == False{} : Bool}) ->
  {V.Choices.of(D.Defs.keep(f, cs), Sl.Instance.open(Sl.Instance.change(i, c))) == V.Choices.of(D.Defs.keep(f, cs), Sl.Instance.open(i)) : List<&2, Sl.Choice>}:
  match f:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      choices_if(Th.Names.has(cs, k), k, T, v, o, r, cs, i, c, {==}, hc, choices_keep(r, cs, i, c, hc))

# The job of a run that stays
# ---------------------------

def Job.part(j: V.Job) -> V.Part:
  match j:
    case V.Job{_, p, _, _, _, _}:
      p

def Job.choices(j: V.Job) -> List<&2, Sl.Choice>:
  match j:
    case V.Job{_, _, _, _, cs, _}:
      cs

def Made2(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +p: V.Part, +ks: Names(), +old: V.Part, +step: Nat) -> V.Job:
  +i2 = Sl.Instance.change(i, c)
  +w2 = Fl.Next(i, w, c)
  V.Job{ks, p, old, step, H.Chosen(i2, w2, Sp.Part.ks(p)), Fd.Fit(i2, H.Kept(i2, w2, Sp.Part.ks(p)))}

# the job for the names ks, which do not meet what goes, is the same after the change
def job_after(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Marks(), +x0: Sh.Shelf, +p0: Sp.Shelf.For<x0, Before(i, w)>, +x2: Sh.Shelf, +p2: Sp.Shelf.For<x2, After(i, w, c)>,
  +e: Fl.Fits(Sl.Instance.open(i), w), +hn: {Y.Marks.has(Sl.Change.name(c), g) == True{} : Bool}, +wk: Eu.Walk<Sh.Shelf.users(x0), Sl.Change.name(c), g>,
  +ks: Names(), +pp: V.Part, +old: V.Part, +step: Nat, +fit: Bool, +hka: {Y.Names.meet(ks, g) == False{} : Bool}, +hkp: {Y.Names.meet(Sp.Part.ks(pp), g) == False{} : Bool},
  +ej: {V.Job{ks, pp, old, step, Nil{}, fit} == Sp.Job.over(ks, old, step, i, x0) : V.Job}) -> {V.Job{ks, pp, old, step, Nil{}, fit} == Sp.Job.over(ks, old, step, Sl.Instance.change(i, c), x2) : V.Job}:
  +x = Sh.Shelf.users(x0)
  +p : Sp.Shelf.For<x, Before(i, w)> = Sp.For.users{x0, p0, {==}}
  +i2 = Sl.Instance.change(i, c)
  +w2 = Fl.Next(i, w, c)
  +j : V.Job = V.Job{ks, pp, old, step, Nil{}, fit}
  +P0 = Pt.P(x0, ks)
  +e0 = Equal.trans(V.Job, j, Sp.Job.over(ks, old, step, i, x0), Fd.Made(i, w, x0, ks, old, step), ej, Fd.job_is(i, w, x0, p0, ks, old, step))
  +eP = Equal.trans(V.Part, Pt.P(x2, ks), V.Names.part(ks, x), P0, Equal.sym(V.Part, V.Names.part(ks, x), Pt.P(x2, ks), part_same(i, w, c, g, x, p, x2, p2, e, hn, wk, ks, hka)), Ln.part_users(ks, x0))
  +epp = Equal.cong(V.Job, V.Part, q => Job.part(q), j, Fd.Made(i, w, x0, ks, old, step), e0)
  +hkc : {Y.Names.meet(Sp.Part.ks(P0), g) == False{} : Bool} = (%epp : {Y.Names.meet(Sp.Part.ks(_), g) == False{} : Bool}; hkp)
  +C0 = Sp.Part.ks(P0)
  +hC = meet_not(C0, g, Sl.Change.name(c), hkc, hn)
  +K0 = H.Kept(i, w, C0)
  +enil = Equal.cong(V.Job, List<&2, Sl.Choice>, q => Job.choices(q), j, Fd.Made(i, w, x0, ks, old, step), e0)
  +same : {Fd.Made(i, w, x0, ks, old, step) == Fd.Made(i2, w2, x2, ks, old, step) : V.Job} =
    (%Equal.sym(V.Part, Pt.P(x2, ks), P0, eP) : {Fd.Made(i, w, x0, ks, old, step) == Made2(i, w, c, _, ks, old, step) : V.Job};
     %Equal.sym(Defs(), H.Kept(i2, w2, C0), K0, Fl.change_keep(i, w, c, C0, hC, e)) :
       {Fd.Made(i, w, x0, ks, old, step) == V.Job{ks, P0, old, step, H.Of(_, Sl.Instance.open(i2)), Fd.Fit(i2, _)} : V.Job};
     %Equal.sym(List<&2, Sl.Choice>, H.Of(K0, Sl.Instance.open(i2)), H.Of(K0, Sl.Instance.open(i)), choices_keep(Before(i, w), C0, i, c, hC)) :
       {Fd.Made(i, w, x0, ks, old, step) == V.Job{ks, P0, old, step, _, Bool.and(V.Index.fits(List.length(&2, Bk.Def, K0)), Sl.Choices.fit(_, Sl.Instance.open(i2), Sl.Defs.names(K0)))} : V.Job};
     %enil : {V.Job{ks, P0, old, step, _, Bool.and(V.Index.fits(List.length(&2, Bk.Def, K0)), Sl.Choices.fit(_, Sl.Instance.open(i), Sl.Defs.names(K0)))} ==
       V.Job{ks, P0, old, step, _, Bool.and(V.Index.fits(List.length(&2, Bk.Def, K0)), Sl.Choices.fit(_, Sl.Instance.open(i2), Sl.Defs.names(K0)))} : V.Job};
     {==})
  Equal.trans(V.Job, j, Fd.Made(i2, w2, x2, ks, old, step), Sp.Job.over(ks, old, step, i2, x2), Equal.trans(V.Job, j, Fd.Made(i, w, x0, ks, old, step), Fd.Made(i2, w2, x2, ks, old, step), e0, same),
    Equal.sym(V.Job, Sp.Job.over(ks, old, step, i2, x2), Fd.Made(i2, w2, x2, ks, old, step), Fd.job_is(i2, w2, x2, p2, ks, old, step)))

# the core hears the same of a job whose part reads the same defs
def heard_if(b: Bool, +p: V.Part, +old: V.Part, +step: Nat, +x: Sh.Shelf, +x2: Sh.Shelf, eb: {V.Part.book(p, x2) == V.Part.book(p, x) : Defs()}) ->
  {V.Job.heard.if(b, p, old, step, x2) == V.Job.heard.if(b, p, old, step, x) : V.Heard}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Defs(), V.Part.book(p, x2), V.Part.book(p, x), eb) : {V.Part.heard(V.Sizes.of(step, _), _, old) == V.Part.heard(V.Sizes.of(step, V.Part.book(p, x)), V.Part.book(p, x), old) : V.Heard}
      {==}

def heard_after(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Marks(), +x0: Sh.Shelf, +p0: Sp.Shelf.For<x0, Before(i, w)>, +x2: Sh.Shelf, +p2: Sp.Shelf.For<x2, After(i, w, c)>,
  +e: Fl.Fits(Sl.Instance.open(i), w), +hn: {Y.Marks.has(Sl.Change.name(c), g) == True{} : Bool}, +wk: Eu.Walk<Sh.Shelf.users(x0), Sl.Change.name(c), g>,
  +ks: Names(), +pp: V.Part, +old: V.Part, +step: Nat, +fit: Bool, +hka: {Y.Names.meet(ks, g) == False{} : Bool}, +hkp: {Y.Names.meet(Sp.Part.ks(pp), g) == False{} : Bool},
  +ej: {V.Job{ks, pp, old, step, Nil{}, fit} == Sp.Job.over(ks, old, step, i, x0) : V.Job}) ->
  {V.Job.heard(V.Job{ks, pp, old, step, Nil{}, fit}, x2) == V.Job.heard(V.Job{ks, pp, old, step, Nil{}, fit}, x0) : V.Heard}:
  +x = Sh.Shelf.users(x0)
  +p : Sp.Shelf.For<x, Before(i, w)> = Sp.For.users{x0, p0, {==}}
  +j : V.Job = V.Job{ks, pp, old, step, Nil{}, fit}
  +P0 = Pt.P(x0, ks)
  +P2 = Pt.P(x2, ks)
  +e0 = Equal.trans(V.Job, j, Sp.Job.over(ks, old, step, i, x0), Fd.Made(i, w, x0, ks, old, step), ej, Fd.job_is(i, w, x0, p0, ks, old, step))
  +eP = Equal.trans(V.Part, P2, V.Names.part(ks, x), P0, Equal.sym(V.Part, V.Names.part(ks, x), P2, part_same(i, w, c, g, x, p, x2, p2, e, hn, wk, ks, hka)), Ln.part_users(ks, x0))
  +epp = Equal.cong(V.Job, V.Part, q => Job.part(q), j, Fd.Made(i, w, x0, ks, old, step), e0)
  +C0 = Sp.Part.ks(P0)
  +hC = meet_not(C0, g, Sl.Change.name(c), (%epp : {Y.Names.meet(Sp.Part.ks(_), g) == False{} : Bool}; hkp), hn)
  +t1 = Equal.cong(V.Part, Defs(), q => V.Part.book(q, x2), pp, P0, epp)
  +t2 = Equal.cong(V.Part, Defs(), q => V.Part.book(q, x2), P0, P2, Equal.sym(V.Part, P2, P0, eP))
  +t3 = Pt.book_is(x2, After(i, w, c), p2, ks)
  +t4 = Equal.cong(V.Part, Defs(), q => D.Defs.keep(After(i, w, c), Sp.Part.ks(q)), P2, P0, eP)
  +t5 = Fl.change_keep(i, w, c, C0, hC, e)
  +t6 = Equal.sym(Defs(), V.Part.book(P0, x0), D.Defs.keep(Before(i, w), C0), Pt.book_is(x0, Before(i, w), p0, ks))
  +t7 = Equal.cong(V.Part, Defs(), q => V.Part.book(q, x0), P0, pp, Equal.sym(V.Part, pp, P0, epp))
  +eb = Equal.trans(Defs(), V.Part.book(pp, x2), V.Part.book(P0, x2), V.Part.book(pp, x0), t1,
    Equal.trans(Defs(), V.Part.book(P0, x2), V.Part.book(P2, x2), V.Part.book(pp, x0), t2,
      Equal.trans(Defs(), V.Part.book(P2, x2), D.Defs.keep(After(i, w, c), Sp.Part.ks(P2)), V.Part.book(pp, x0), t3,
        Equal.trans(Defs(), D.Defs.keep(After(i, w, c), Sp.Part.ks(P2)), D.Defs.keep(After(i, w, c), C0), V.Part.book(pp, x0), t4,
          Equal.trans(Defs(), D.Defs.keep(After(i, w, c), C0), D.Defs.keep(Before(i, w), C0), V.Part.book(pp, x0), t5,
            Equal.trans(Defs(), D.Defs.keep(Before(i, w), C0), V.Part.book(P0, x0), V.Part.book(pp, x0), t6, t7))))))
  heard_if(Y.Names.in(V.Part.ks(pp), V.Part.s(old)), pp, old, step, x0, x2, eb)

# A closed part with the names that its defs name
# ------------------------------------------------
#
# A part of the shelf has all that its defs name, but for names that no def has. With these names it is closed.

def Mof(+ds: Defs(), ls: Names()) -> Names():
  match ls:
    case Nil{}:
      Nil{}
    case Con{+l, rest}:
      Re.Join(Y.Refs.list(Re.Spec(ds, l)), Mof(ds, rest))

def mof_at_if(b: Bool, +l: Name(), +k: Name(), +ds: Defs(), +rest: Names(), eb: {Sd.Name.is_eq(l, k) == b : Bool}, hk: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool},
  go: {Th.Names.has(rest, k) == True{} : Bool} -> O.In(Y.Refs.list(Re.Spec(ds, k)), Mof(ds, rest))) -> O.In(Y.Refs.list(Re.Spec(ds, k)), Re.Join(Y.Refs.list(Re.Spec(ds, l)), Mof(ds, rest))):
  match b:
    case True{}:
      %Equal.sym(Name(), l, k, Np.name.eq(l, k, eb)) : O.In(Y.Refs.list(Re.Spec(ds, k)), Re.Join(Y.Refs.list(Re.Spec(ds, _)), Mof(ds, rest)))
      Re.in_join_l(Y.Refs.list(Re.Spec(ds, k)), Y.Refs.list(Re.Spec(ds, k)), Mof(ds, rest), O.in_self(Y.Refs.list(Re.Spec(ds, k))))
    case False{}:
      Re.in_join_r(Y.Refs.list(Re.Spec(ds, k)), Y.Refs.list(Re.Spec(ds, l)), Mof(ds, rest), go(hk))

# what a name of ls names is in Mof
def mof_at(ls: Names(), +ds: Defs(), +k: Name(), hk: {Th.Names.has(ls, k) == True{} : Bool}) -> O.In(Y.Refs.list(Re.Spec(ds, k)), Mof(ds, ls)):
  match ls:
    case Nil{}:
      K.ff(O.In(Y.Refs.list(Re.Spec(ds, k)), Nil{}), hk)
    case Con{+l, +rest}:
      mof_at_if(Sd.Name.is_eq(l, k), l, k, ds, rest, {==}, hk, y => mof_at(rest, ds, k, y))

def all_join(a: Names(), +b: Names(), +xs: Defs(), +ks: Names(), +ha: {Si.All(a, xs, ks) == True{} : Bool}, +hb: {Si.All(b, xs, ks) == True{} : Bool}) -> {Si.All(Re.Join(a, b), xs, ks) == True{} : Bool}:
  match a:
    case Nil{}:
      hb
    case Con{+k, +rest}:
      +w = Th.Names.within(Y.Refs.list(Re.Spec(xs, k)), ks)
      K.and.i(w, Si.All(Re.Join(rest, b), xs, ks), K.and.l(w, Si.All(rest, xs, ks), ha), all_join(rest, b, xs, ks, K.and.r(w, Si.All(rest, xs, ks), ha), hb))

# the names of the part name what is in the part with the names they name
def all_part(ls: Names(), +ds: Defs(), +cs: Names(), +h: O.In(ls, cs)) -> {Si.All(ls, ds, Re.Join(cs, Mof(ds, cs))) == True{} : Bool}:
  match ls:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +ks = Re.Join(cs, Mof(ds, cs))
      +hl = K.and.l(Th.Names.has(cs, l), Th.Names.within(rest, cs), h)
      K.and.i(Th.Names.within(Y.Refs.list(Re.Spec(ds, l)), ks), Si.All(rest, ds, ks),
        Re.in_join_r(Y.Refs.list(Re.Spec(ds, l)), cs, Mof(ds, cs), mof_at(cs, ds, l, hl)),
        all_part(rest, ds, cs, K.and.r(Th.Names.has(cs, l), Th.Names.within(rest, cs), h)))

def not_not(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def none_refs(m: Re.Found(), +ds: Defs(), +r: Name(), +ks: Names(), em: {Re.Spec(ds, r) == m : Re.Found()}, hd: {Th.Names.has(Re.Ks(ds), r) == False{} : Bool}) -> {Th.Names.within(Y.Refs.list(m), ks) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+js}:
      K.ft({Th.Names.within(js, ks) == True{} : Bool}, Equal.trans(Bool, True{}, Th.Names.has(Re.Ks(ds), r), False{}, Equal.sym(Bool, Th.Names.has(Re.Ks(ds), r), True{}, Re.spec_some(ds, r, js, em)), hd))

def ref_all(a: Bool, +ds: Defs(), +cs: Names(), +r: Name(), ea: {Th.Names.has(cs, r) == a : Bool}, hc: {Bool.or(a, Bool.not(Th.Names.has(Re.Ks(ds), r))) == True{} : Bool}) ->
  {Th.Names.within(Y.Refs.list(Re.Spec(ds, r)), Re.Join(cs, Mof(ds, cs))) == True{} : Bool}:
  match a:
    case True{}:
      Re.in_join_r(Y.Refs.list(Re.Spec(ds, r)), cs, Mof(ds, cs), mof_at(cs, ds, r, ea))
    case False{}:
      none_refs(Re.Spec(ds, r), ds, r, Re.Join(cs, Mof(ds, cs)), {==}, not_not(Th.Names.has(Re.Ks(ds), r), hc))

# a name that a name of the part names is in the part, or no def has it
def refs_all(rs: Names(), +ds: Defs(), +cs: Names(), +hc: Re.Cov(rs, cs, ds)) -> {Si.All(rs, ds, Re.Join(cs, Mof(ds, cs))) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +one = R.Cover.one(r, cs, Re.Ks(ds))
      K.and.i(Th.Names.within(Y.Refs.list(Re.Spec(ds, r)), Re.Join(cs, Mof(ds, cs))), Si.All(rest, ds, Re.Join(cs, Mof(ds, cs))),
        ref_all(Th.Names.has(cs, r), ds, cs, r, {==}, K.and.l(one, R.Cover(rest, cs, Re.Ks(ds)), hc)),
        refs_all(rest, ds, cs, K.and.r(one, R.Cover(rest, cs, Re.Ks(ds)), hc)))

def all_names(ls: Names(), +ds: Defs(), +cs: Names(), +h: O.In(ls, cs), +c: Re.AllClosed(D.Defs.keep(ds, cs), cs, ds)) -> {Si.All(Mof(ds, ls), ds, Re.Join(cs, Mof(ds, cs))) == True{} : Bool}:
  match ls:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +hl = K.and.l(Th.Names.has(cs, l), Th.Names.within(rest, cs), h)
      all_join(Y.Refs.list(Re.Spec(ds, l)), Mof(ds, rest), ds, Re.Join(cs, Mof(ds, cs)), refs_all(Y.Refs.list(Re.Spec(ds, l)), ds, cs, Re.spec_cover(ds, l, cs, ds, hl, c)),
        all_names(rest, ds, cs, K.and.r(Th.Names.has(cs, l), Th.Names.within(rest, cs), h), c))

# the part with the names its defs name is closed
def closed_ext(+ds: Defs(), +cs: Names(), +c: Re.AllClosed(D.Defs.keep(ds, cs), cs, ds)) -> Rc.Closed.in(ds, Re.Join(cs, Mof(ds, cs))):
  +ks = Re.Join(cs, Mof(ds, cs))
  Si.kept(ds, ks, all_join(cs, Mof(ds, cs), ds, ks, all_part(cs, ds, cs, O.in_self(cs)), all_names(cs, ds, cs, O.in_self(cs), c)))

# what names of names that do not go name does not go
def meet_mof(ls: Names(), +i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +p: Sp.Shelf.For<x, Before(i, w)>, +n: Name(), +g: Marks(), +wk: Eu.Walk<x, n, g>,
  +h: {Y.Names.meet(ls, g) == False{} : Bool}) -> {Y.Names.meet(Mof(Before(i, w), ls), g) == False{} : Bool}:
  match ls:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +hl = Ck.or_then_l(Y.Marks.has(l, g), u => Y.Names.meet(rest, g), h)
      +a : {Y.Names.meet(Y.Refs.list(Re.Spec(Before(i, w), l)), g) == False{} : Bool} =
        (%Sf.serves(x, Before(i, w), p, l) : {Y.Names.meet(Y.Refs.list(_), g) == False{} : Bool};
         refs_apart(Eu.Refs(Eu.Rf(x), l), x, Before(i, w), p, n, g, wk, l, hl, O.in_self(Eu.Refs(Eu.Rf(x), l))))
      meet_append(Y.Refs.list(Re.Spec(Before(i, w), l)), Mof(Before(i, w), rest), g, a, meet_mof(rest, i, w, x, p, n, g, wk, Ck.or_then_r(Y.Marks.has(l, g), u => Y.Names.meet(rest, g), h)))

# what is known of names in a part that does not meet what goes is known after the change
def knowns_after(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Marks(), +x0: Sh.Shelf, +p0: Sp.Shelf.For<x0, Before(i, w)>,
  +e: Fl.Fits(Sl.Instance.open(i), w), +hn: {Y.Marks.has(Sl.Change.name(c), g) == True{} : Bool}, +wk: Eu.Walk<Sh.Shelf.users(x0), Sl.Change.name(c), g>,
  +ks: Names(), +os: Names(), +hkc: {Y.Names.meet(Pt.C(x0, ks), g) == False{} : Bool}, +ho: O.In(os, Pt.C(x0, ks)), xs: Sp.KnownsIn(Before(i, w), os, 0n, Before(i, w))) ->
  Sp.KnownsIn(After(i, w, c), os, 0n, After(i, w, c)):
  +x = Sh.Shelf.users(x0)
  +p : Sp.Shelf.For<x, Before(i, w)> = Sp.For.users{x0, p0, {==}}
  +C0 = Pt.C(x0, ks)
  +M = Mof(Before(i, w), C0)
  +C1 = Re.Join(C0, M)
  +hw = closed_ext(Before(i, w), C0, Pt.closed(x0, Before(i, w), p0, ks))
  +hm = meet_append(C0, M, g, hkc, meet_mof(C0, i, w, x, p, Sl.Change.name(c), g, wk, hkc))
  +hc1 = meet_not(C1, g, Sl.Change.name(c), hm, hn)
  knowns_same(Before(i, w), After(i, w, c), os, C1, hw, Re.in_join_l(os, C0, M, ho), Fl.change_keep(i, w, c, C1, hc1, e), xs)

# The runs that stay
# ------------------

# what a run that stays heard: a fresh core, since one that the core that stays heard does not stay
def heard_kept(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Marks(), +x0: Sh.Shelf, +p0: Sp.Shelf.For<x0, Before(i, w)>, +x2: Sh.Shelf, +p2: Sp.Shelf.For<x2, After(i, w, c)>,
  +e: Fl.Fits(Sl.Instance.open(i), w), +hn: {Y.Marks.has(Sl.Change.name(c), g) == True{} : Bool}, +wk: Eu.Walk<Sh.Shelf.users(x0), Sl.Change.name(c), g>,
  +ks: Names(), +pp: V.Part, +old: V.Part, +step: Nat, +fit: Bool, +why: List<&2, V.Why>, +sure: Bool, +hka: {Y.Names.meet(ks, g) == False{} : Bool}, +hkp: {Y.Names.meet(Sp.Part.ks(pp), g) == False{} : Bool},
  +ej: {V.Job{ks, pp, old, step, Nil{}, fit} == Sp.Job.over(ks, old, step, i, x0) : V.Job}, +kp: Bool, +hf: {kp == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  hs: {Bool.not(Bool.and(V.Job.stays(V.Job{ks, pp, old, step, Nil{}, fit}), kp)) == True{} : Bool}, eh: Sp.Heard.Of<i, w, x0, V.Job{ks, pp, old, step, Nil{}, fit}, V.Heard{why, sure}>) ->
  Sp.Heard.Of<Sl.Instance.change(i, c), Fl.Next(i, w, c), x2, V.Job{ks, pp, old, step, Nil{}, fit}, V.Heard{why, sure}>:
  match eh:
    case Sp.Heard.fresh{e1}:
      +j : V.Job = V.Job{ks, pp, old, step, Nil{}, fit}
      Sp.Heard.fresh{Equal.trans(V.Heard, V.Job.heard(j, x2), V.Job.heard(j, x0), V.Heard{why, sure}, heard_after(i, w, c, g, x0, p0, x2, p2, e, hn, wk, ks, pp, old, step, fit, hka, hkp, ej), e1)}
    case Sp.Heard.kept{_, fits, stays, _, _, _, _}:
      +j : V.Job = V.Job{ks, pp, old, step, Nil{}, fit}
      +t : {Bool.not(Bool.and(True{}, True{})) == True{} : Bool} =
        (%stays : {Bool.not(Bool.and(_, True{})) == True{} : Bool};
         %Equal.trans(Bool, kp, V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))), True{}, hf, fits) : {Bool.not(Bool.and(V.Job.stays(j), _)) == True{} : Bool}; hs)
      K.ff(Sp.Heard.Of<Sl.Instance.change(i, c), Fl.Next(i, w, c), x2, j, V.Heard{why, sure}>, t)

def failed_after(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Marks(), +x0: Sh.Shelf, +p0: Sp.Shelf.For<x0, Before(i, w)>, +x2: Sh.Shelf, +p2: Sp.Shelf.For<x2, After(i, w, c)>,
  +e: Fl.Fits(Sl.Instance.open(i), w), +hn: {Y.Marks.has(Sl.Change.name(c), g) == True{} : Bool}, +wk: Eu.Walk<Sh.Shelf.users(x0), Sl.Change.name(c), g>,
  +ks: Names(), +pp: V.Part, +old: V.Part, +step: Nat, +fit: Bool, +why: List<&2, V.Why>, +sure: Bool, +hka: {Y.Names.meet(ks, g) == False{} : Bool}, +hkp: {Y.Names.meet(Sp.Part.ks(pp), g) == False{} : Bool},
  +kp: Bool, +hf: {kp == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool}, hs: {Bool.not(Bool.and(V.Job.stays(V.Job{ks, pp, old, step, Nil{}, fit}), kp)) == True{} : Bool},
  ok: Sp.Failed.Ok(i, w, x0, V.Failed{V.Job{ks, pp, old, step, Nil{}, fit}, why, sure})) -> Sp.Failed.Ok(Sl.Instance.change(i, c), Fl.Next(i, w, c), x2, V.Failed{V.Job{ks, pp, old, step, Nil{}, fit}, why, sure}):
  match ok:
    case Sp.And{Sp.And{+ej, Sp.And{mc, Sp.And{+hin, kn}}}, +eh}:
      +j : V.Job = V.Job{ks, pp, old, step, Nil{}, fit}
      +e0 = Equal.trans(V.Job, j, Sp.Job.over(ks, old, step, i, x0), Fd.Made(i, w, x0, ks, old, step), ej, Fd.job_is(i, w, x0, p0, ks, old, step))
      +epp = Equal.cong(V.Job, V.Part, q => Job.part(q), j, Fd.Made(i, w, x0, ks, old, step), e0)
      +hkc : {Y.Names.meet(Pt.C(x0, ks), g) == False{} : Bool} = (%epp : {Y.Names.meet(Sp.Part.ks(_), g) == False{} : Bool}; hkp)
      +ho : O.In(Sp.Part.ks(old), Pt.C(x0, ks)) = (%epp : {Th.Names.within(Sp.Part.ks(old), Sp.Part.ks(_)) == True{} : Bool}; hin)
      Sp.And{Sp.And{job_after(i, w, c, g, x0, p0, x2, p2, e, hn, wk, ks, pp, old, step, fit, hka, hkp, ej),
          Sp.And{mc, Sp.And{hin, knowns_after(i, w, c, g, x0, p0, e, hn, wk, ks, Sp.Part.ks(old), hkc, ho, kn)}}},
        heard_kept(i, w, c, g, x0, p0, x2, p2, e, hn, wk, ks, pp, old, step, fit, why, sure, hka, hkp, ej, kp, hf, hs, eh)}

def Ok2(+i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +x2: Sh.Shelf, f: V.Failed) -> Data:
  Sp.Failed.Ok(Sl.Instance.change(i, c), Fl.Next(i, w, c), x2, f)

def stay_if(a: Bool, b: Bool, d: Bool, +i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Marks(), +x0: Sh.Shelf, +p0: Sp.Shelf.For<x0, Before(i, w)>, +x2: Sh.Shelf, +p2: Sp.Shelf.For<x2, After(i, w, c)>,
  +e: Fl.Fits(Sl.Instance.open(i), w), +hn: {Y.Marks.has(Sl.Change.name(c), g) == True{} : Bool}, +wk: Eu.Walk<Sh.Shelf.users(x0), Sl.Change.name(c), g>, +kp: Bool, +hf: {kp == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  +ks: Names(), +pks: Names(), +ps: Marks(), +old: V.Part, +step: Nat, +fit: Bool, +why: List<&2, V.Why>, +sure: Bool, -rest: List<&2, V.Failed>,
  ea: {Y.Names.meet(ks, g) == a : Bool}, eb: {Y.Names.meet(pks, g) == b : Bool}, ed: {Bool.not(Bool.and(V.Job.stays(V.Job{ks, V.Part{pks, ps}, old, step, Nil{}, fit}), kp)) == d : Bool},
  ok: Sp.Failed.Ok(i, w, x0, V.Failed{V.Job{ks, V.Part{pks, ps}, old, step, Nil{}, fit}, why, sure}),
  r: Sp.Every(V.Failed, rest, f => Ok2(i, w, c, x2, f))) -> Sp.Every(V.Failed, E.Fails.if(Bool.and(Bool.not(Bool.or(a, b)), d), V.Failed{V.Job{ks, V.Part{pks, ps}, old, step, Nil{}, fit}, why, sure}, rest), f => Ok2(i, w, c, x2, f)):
  match a b d:
    case False{} False{} True{}:
      Sp.And{failed_after(i, w, c, g, x0, p0, x2, p2, e, hn, wk, ks, V.Part{pks, ps}, old, step, fit, why, sure, ea, eb, kp, hf, ed, ok), r}
    case False{} False{} False{}:
      r
    case True{} _ _:
      r
    case False{} True{} _:
      r

def chosen_if(cs: List<&2, Sl.Choice>, +i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Marks(), +x0: Sh.Shelf, +p0: Sp.Shelf.For<x0, Before(i, w)>, +x2: Sh.Shelf, +p2: Sp.Shelf.For<x2, After(i, w, c)>,
  +e: Fl.Fits(Sl.Instance.open(i), w), +hn: {Y.Marks.has(Sl.Change.name(c), g) == True{} : Bool}, +wk: Eu.Walk<Sh.Shelf.users(x0), Sl.Change.name(c), g>, +kp: Bool, +hf: {kp == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  +ks: Names(), +pks: Names(), +ps: Marks(), +old: V.Part, +step: Nat, +fit: Bool, +why: List<&2, V.Why>, +sure: Bool, -rest: List<&2, V.Failed>,
  ok: Sp.Failed.Ok(i, w, x0, V.Failed{V.Job{ks, V.Part{pks, ps}, old, step, cs, fit}, why, sure}), r: Sp.Every(V.Failed, rest, f => Ok2(i, w, c, x2, f))) ->
  Sp.Every(V.Failed, E.Fails.if(E.Failed.stays(V.Failed{V.Job{ks, V.Part{pks, ps}, old, step, cs, fit}, why, sure}, g, kp), V.Failed{V.Job{ks, V.Part{pks, ps}, old, step, cs, fit}, why, sure}, rest), f => Ok2(i, w, c, x2, f)):
  match cs:
    case Nil{}:
      stay_if(Y.Names.meet(ks, g), Y.Names.meet(pks, g), Bool.not(Bool.and(V.Job.stays(V.Job{ks, V.Part{pks, ps}, old, step, Nil{}, fit}), kp)), i, w, c, g, x0, p0, x2, p2, e, hn, wk, kp, hf, ks, pks, ps, old, step, fit, why, sure, rest, {==}, {==}, {==}, ok, r)
    case Con{_, _}:
      r

# each run that stays is one of the book after the change
def fails_after(fs: List<&2, V.Failed>, +i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +g: Marks(), +x0: Sh.Shelf, +p0: Sp.Shelf.For<x0, Before(i, w)>, +x2: Sh.Shelf, +p2: Sp.Shelf.For<x2, After(i, w, c)>,
  +e: Fl.Fits(Sl.Instance.open(i), w), +hn: {Y.Marks.has(Sl.Change.name(c), g) == True{} : Bool}, +wk: Eu.Walk<Sh.Shelf.users(x0), Sl.Change.name(c), g>, +kp: Bool, +hf: {kp == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x0, f))) -> Sp.Every(V.Failed, E.Fails.less(fs, g, kp), f => Ok2(i, w, c, x2, f)):
  match fs ok:
    case Nil{} _:
      Unit{}
    case Con{V.Failed{V.Job{+ks, V.Part{+pks, +ps}, +old, +step, +cs, +fit}, +why, +sure}, +rest} Sp.And{a, b}:
      chosen_if(cs, i, w, c, g, x0, p0, x2, p2, e, hn, wk, kp, hf, ks, pks, ps, old, step, fit, why, sure, E.Fails.less(rest, g, kp), a, fails_after(rest, i, w, c, g, x0, p0, x2, p2, e, hn, wk, kp, hf, b))

# the runs that the edit keeps are runs of the book after it
def kept_ok(m: Maybe<&2, Marks()>, +i: D.Instance, +w: List<&2, Bk.Term>, +c: Sl.Change, +x0: Sh.Shelf, +p0: Sp.Shelf.For<x0, Before(i, w)>, +x2: Sh.Shelf, +p2: Sp.Shelf.For<x2, After(i, w, c)>,
  +e: Fl.Fits(Sl.Instance.open(i), w), em: {Sh.Shelf.gone(Sh.Shelf.users(x0), Sl.Change.name(c)) == m : Maybe<&2, Marks()>}, +kp: Bool, +hf: {kp == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool}, fs: List<&2, V.Failed>,
  ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x0, f))) -> Sp.Every(V.Failed, E.Fails.kept(fs, m, kp), f => Ok2(i, w, c, x2, f)):
  match m:
    case Some{+g}:
      +x = Sh.Shelf.users(x0)
      +n = Sl.Change.name(c)
      +wk = Eu.walk(x, n, g, em)
      fails_after(fs, i, w, c, g, x0, p0, x2, p2, e, Eu.gone_n(x, n, g, wk, Eu.Rf(x), {==}), wk, kp, hf, ok)
    case None{}:
      Unit{}

# The runs that go, and the ones that stay
# ----------------------------------------

def went_if(b: Bool, -f: V.Failed, -rest: List<&2, V.Failed>, -P: V.Failed -> Data, a: P(f), r: Sp.Every(V.Failed, rest, P)) -> Sp.Every(V.Failed, E.Fails.if(b, f, rest), P):
  match b:
    case True{}:
      Sp.And{a, r}
    case False{}:
      r

def went_ok(fs: List<&2, V.Failed>, +g: Marks(), +kp: Bool, -P: V.Failed -> Data, ok: Sp.Every(V.Failed, fs, P)) -> Sp.Every(V.Failed, E.Fails.went(fs, g, kp), P):
  match fs ok:
    case Nil{} _:
      Unit{}
    case Con{+f, +rest} Sp.And{a, b}:
      went_if(Bool.not(E.Failed.stays(f, g, kp)), f, E.Fails.went(rest, g, kp), P, a, went_ok(rest, g, kp, P, b))

def gone_ok(m: Maybe<&2, Marks()>, fs: List<&2, V.Failed>, +kp: Bool, -P: V.Failed -> Data, ok: Sp.Every(V.Failed, fs, P)) -> Sp.Every(V.Failed, E.Fails.gone(fs, m, kp), P):
  match m:
    case Some{+g}:
      went_ok(fs, g, kp, P, ok)
    case None{}:
      ok

def split_if(st: Bool, cl: Bool, +f: V.Failed, +r: List<&2, V.Failed>, +g: Marks(), +kp: Bool, +js: Names(), +c: V.Part, ec: {V.Failed.clears(f, js, c) == cl : Bool},
  h: {Bool.or(cl, V.Fails.clear(r, js, c)) == True{} : Bool},
  ih: {V.Fails.clear(r, js, c) == True{} : Bool} -> {Bool.or(V.Fails.clear(E.Fails.went(r, g, kp), js, c), V.Fails.clear(E.Fails.less(r, g, kp), js, c)) == True{} : Bool}) ->
  {Bool.or(V.Fails.clear(E.Fails.if(Bool.not(st), f, E.Fails.went(r, g, kp)), js, c), V.Fails.clear(E.Fails.if(st, f, E.Fails.less(r, g, kp)), js, c)) == True{} : Bool}:
  match st cl:
    case True{} True{}:
      %Equal.sym(Bool, V.Failed.clears(f, js, c), True{}, ec) : {Bool.or(V.Fails.clear(E.Fails.went(r, g, kp), js, c), Bool.or(_, V.Fails.clear(E.Fails.less(r, g, kp), js, c))) == True{} : Bool}
      K.or.t(V.Fails.clear(E.Fails.went(r, g, kp), js, c))
    case False{} True{}:
      %Equal.sym(Bool, V.Failed.clears(f, js, c), True{}, ec) : {Bool.or(Bool.or(_, V.Fails.clear(E.Fails.went(r, g, kp), js, c)), V.Fails.clear(E.Fails.less(r, g, kp), js, c)) == True{} : Bool}
      {==}
    case True{} False{}:
      %Equal.sym(Bool, V.Failed.clears(f, js, c), False{}, ec) : {Bool.or(V.Fails.clear(E.Fails.went(r, g, kp), js, c), Bool.or(_, V.Fails.clear(E.Fails.less(r, g, kp), js, c))) == True{} : Bool}
      ih(h)
    case False{} False{}:
      %Equal.sym(Bool, V.Failed.clears(f, js, c), False{}, ec) : {Bool.or(Bool.or(_, V.Fails.clear(E.Fails.went(r, g, kp), js, c)), V.Fails.clear(E.Fails.less(r, g, kp), js, c)) == True{} : Bool}
      ih(h)

# a run that told of the names either goes, and leaves parts, or stays
def clear_split(fs: List<&2, V.Failed>, +g: Marks(), +kp: Bool, +js: Names(), +c: V.Part, h: {V.Fails.clear(fs, js, c) == True{} : Bool}) ->
  {Bool.or(V.Fails.clear(E.Fails.went(fs, g, kp), js, c), V.Fails.clear(E.Fails.less(fs, g, kp), js, c)) == True{} : Bool}:
  match fs:
    case Nil{}:
      K.ff({False{} == True{} : Bool}, h)
    case Con{+f, +r}:
      split_if(E.Failed.stays(f, g, kp), V.Failed.clears(f, js, c), f, r, g, kp, js, c, {==}, h, y => clear_split(r, g, kp, js, c, y))

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../rest.bend as Y
import ./solver_out.bend as O
import ./solver_reach.bend as Re
import ./shelf_tree.bend as Tr
import ../../../Shared/proofs/split.bend as By
import ./ones_known.bend as On
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/lin.bend as L1
import ./terms.bend as Te

# The shelf has the book
# ======================
#
# A shelf that is made of a book, or changed from such a one by bodies and new defs, has the book (Ok). Its tree is in
# ./shelf_tree.bend.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Way() -> Data:
  List<&2, Bool>

def Ats() -> Data:
  Nm.Trie<List<&2, List<&2, Bool>>>

# the set of names, as the solver makes it
def all_marks(ks: Names()) -> {V.Marks.of(ks) == Tr.Marks(ks) : Nm.Trie<Bool>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.cong(Nm.Trie<Bool>, Nm.Trie<Bool>, s => Nm.Trie.set(Bool, j, Some{True{}}, s), V.Marks.of(rest), Tr.Marks(rest), all_marks(rest))

# Bodies and new defs
# -------------------

def News() -> Data:
  List<&2, Sh.New>

def Choices() -> Data:
  List<&2, Sl.Choice>

# the names of what changes
def Places(+cs: Choices(), +new: News()) -> Names():
  Re.Join(Sh.News.places(new), Sh.Choices.names(cs))
def join_no_l(a: Names(), +b: Names(), +k: Name(), +h: K.No(Th.Names.has(Re.Join(a, b), k))) -> K.No(Th.Names.has(a, k)):
  match a:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, K.or.l(Sd.Name.is_eq(j, k), Th.Names.has(Re.Join(rest, b), k), h)) : K.No(Bool.or(_, Th.Names.has(rest, k)))
      join_no_l(rest, b, k, K.or.r(Sd.Name.is_eq(j, k), Th.Names.has(Re.Join(rest, b), k), h))

def join_no_r(a: Names(), +b: Names(), +k: Name(), +h: K.No(Th.Names.has(Re.Join(a, b), k))) -> K.No(Th.Names.has(b, k)):
  match a:
    case Nil{}:
      h
    case Con{+j, +rest}:
      join_no_r(rest, b, k, K.or.r(Sd.Name.is_eq(j, k), Th.Names.has(Re.Join(rest, b), k), h))

def or_no_r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

def or_no_l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ft({a == False{} : Bool}, h)
    case False{}:
      {==}

# a def of another name gets no new body
def choice_no(cs: Choices(), +k: Name(), +v: Bk.Term, +h: {Th.Names.has(Sh.Choices.names(cs), k) == False{} : Bool}) -> {Sh.Choice.get(cs, k, v) == v : Bk.Term}:
  match cs:
    case Nil{}:
      {==}
    case Con{Sl.Choice{+j, +w}, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, or_no_l(Sd.Name.is_eq(j, k), Th.Names.has(Sh.Choices.names(rest), k), h)) : {D.World.body.if(_, w, Sh.Choice.get(rest, k, v)) == v : Bk.Term}
      choice_no(rest, k, v, or_no_r(Sd.Name.is_eq(j, k), Th.Names.has(Sh.Choices.names(rest), k), h))

# and no new def before it
def news_no(new: News(), +k: Name(), +r: Defs(), +h: K.No(Th.Names.has(Sh.News.places(new), k))) -> {Sh.News.put(new, k, r) == r : Defs()}:
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{+d, +j}, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, K.or.l(Sd.Name.is_eq(j, k), Th.Names.has(Sh.News.places(rest), k), h)) : {Sh.News.put.if(_, d, Sh.News.put(rest, k, r)) == r : Defs()}
      news_no(rest, k, r, K.or.r(Sd.Name.is_eq(j, k), Th.Names.has(Sh.News.places(rest), k), h))

def put_app(new: News(), +k: Name(), +x: Defs(), +m: Defs()) -> {Tr.Onto(Sh.News.put(new, k, x), m) == Sh.News.put(new, k, Tr.Onto(x, m)) : Defs()}:
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{+d, +j}, +rest}:
      By.bool(Sd.Name.is_eq(j, k), b => {Tr.Onto(Sh.News.put.if(b, d, Sh.News.put(rest, k, x)), m) == Sh.News.put.if(b, d, Sh.News.put(rest, k, Tr.Onto(x, m))) : Defs()}, (%put_app(rest, k, x, m) : {Con{d, Tr.Onto(Sh.News.put(rest, k, x), m)} == Con{d, _} : Defs()}; {==}), put_app(rest, k, x, m))

def with_app(ds: Defs(), +cs: Choices(), +new: News(), +m: Defs()) -> {Tr.Onto(Sh.Defs.with(ds, cs, new), Sh.Defs.with(m, cs, new)) == Sh.Defs.with(Tr.Onto(ds, m), cs, new) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +d = {Bk.Def{k, T, Sh.Choice.get(cs, k, v), o} : Bk.Def}
      %with_app(rest, cs, new, m) : {Tr.Onto(Sh.News.put(new, k, Con{d, Sh.Defs.with(rest, cs, new)}), Sh.Defs.with(m, cs, new)) == Sh.News.put(new, k, Con{d, _}) : Defs()}
      put_app(new, k, Con{d, Sh.Defs.with(rest, cs, new)}, Sh.Defs.with(m, cs, new))
def with_none(ds: Defs(), +cs: Choices(), +new: News(), +m: Defs(), +h: K.Yes(Tr.NoneIn(ds, Places(cs, new)))) -> {Tr.Onto(ds, Sh.Defs.with(m, cs, new)) == Sh.Defs.with(Tr.Onto(ds, m), cs, new) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +t4 = Th.Names.has(Places(cs, new), k)
      -t3 = Tr.Onto(rest, Sh.Defs.with(m, cs, new))
      +t2: Bk.Def = Bk.Def{k, T, v, o}
      +t1 = Sh.Defs.with(Tr.Onto(rest, m), cs, new)
      +hk = K.not.t(t4, K.and.l(Bool.not(t4), Tr.NoneIn(rest, Places(cs, new)), h))
      %Equal.sym(Bk.Term, Sh.Choice.get(cs, k, v), v, choice_no(cs, k, v, join_no_r(Sh.News.places(new), Sh.Choices.names(cs), k, hk))) : {Con{t2, t3} == Sh.News.put(new, k, Con{Bk.Def{k, T, _, o}, t1}) : Defs()}
      %Equal.sym(Defs(), Sh.News.put(new, k, Con{t2, t1}), Con{t2, t1}, news_no(new, k, Con{t2, t1}, join_no_l(Sh.News.places(new), Sh.Choices.names(cs), k, hk))) :
        {Con{t2, t3} == _ : Defs()}
      %with_none(rest, cs, new, m, K.and.r(Bool.not(t4), Tr.NoneIn(rest, Places(cs, new)), h)) : {Con{t2, t3} == Con{t2, _} : Defs()}
      {==}

def with_no_tree(t: Sh.Tree, +cs: Choices(), +new: News(), +m: Defs(), h: Tr.Fit(t, Sh.Ways.none{}, Places(cs, new))) -> {Sh.Tree.defs(t, Sh.Defs.with(m, cs, new)) == Sh.Defs.with(Sh.Tree.defs(t, m), cs, new) : Defs()}:
  match t h:
    case Sh.Tree.leaf{ds} h:
      with_none(ds, cs, new, m, h)
    case Sh.Tree.node{+l, +r} Tuple{a, b}:
      Tr.take_two(Sh.Tree.defs(r, Sh.Defs.with(m, cs, new)), Sh.Defs.with(Sh.Tree.defs(r, m), cs, new), Sh.Defs.with(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), cs, new), x => Sh.Tree.defs(l, x), with_no_tree(r, cs, new, m, b), with_no_tree(l, cs, new, Sh.Tree.defs(r, m), a))

def tree_with(t: Sh.Tree, w: Sh.Ways, +cs: Choices(), +new: News(), +m: Defs(), h: Tr.Fit(t, w, Places(cs, new))) -> {Sh.Tree.defs(Sh.Tree.with(t, w, cs, new), Sh.Defs.with(m, cs, new)) == Sh.Defs.with(Sh.Tree.defs(t, m), cs, new) : Defs()}:
  match t w h:
    case t Sh.Ways.none{} h:
      with_no_tree(t, cs, new, m, h)
    case Sh.Tree.leaf{ds} Sh.Ways.here{} _:
      with_app(ds, cs, new, m)
    case Sh.Tree.leaf{ds} Sh.Ways.node{_, _} _:
      with_app(ds, cs, new, m)
    case Sh.Tree.node{+l, +r} Sh.Ways.here{} Tuple{a, b}:
      Tr.take_two(Sh.Tree.defs(Sh.Tree.with(r, w, cs, new), Sh.Defs.with(m, cs, new)), Sh.Defs.with(Sh.Tree.defs(r, m), cs, new), Sh.Defs.with(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), cs, new), x => Sh.Tree.defs(Sh.Tree.with(l, w, cs, new), x),
        tree_with(r, w, cs, new, m, b), tree_with(l, w, cs, new, Sh.Tree.defs(r, m), a))
    case Sh.Tree.node{+l, +r} Sh.Ways.node{+u, +v} Tuple{a, b}:
      Tr.take_two(Sh.Tree.defs(Sh.Tree.with(r, v, cs, new), Sh.Defs.with(m, cs, new)), Sh.Defs.with(Sh.Tree.defs(r, m), cs, new), Sh.Defs.with(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), cs, new), x => Sh.Tree.defs(Sh.Tree.with(l, u, cs, new), x),
        tree_with(r, v, cs, new, m, b), tree_with(l, u, cs, new, Sh.Tree.defs(r, m), a))

def put_all(new: News(), +k: Name(), +r: Defs(), +old: Ats(), +at: Ats(), +p: Way(), +i: Tr.In<Sh.At.get(old, k), p>, +h: Tr.AllIn(r, Sh.At.news(new, old, at), p)) -> Tr.AllIn(Sh.News.put(new, k, r), Sh.At.news(new, old, at), p):
  match new:
    case Nil{}:
      h
    case Con{Sh.New{+d, +j}, +rest}:
      +t1 = Sh.At.put(at, Sh.Def.name(d), Sh.At.get(old, j))
      +mid = t1
      By.bool.of(Sd.Name.is_eq(j, k), b => Tr.AllIn(Sh.News.put.if(b, d, Sh.News.put(rest, k, r)), Sh.At.news(rest, old, mid), p), e => (Tr.ext_in(t1, Sh.At.news(rest, old, mid), Sh.Def.name(d), p, Tr.ext_news(rest, old, mid), Tr.put_in(at, Sh.Def.name(d), Sh.At.get(old, j), p, (%Equal.sym(Name(), j, k, Np.name.eq(j, k, e)) : Tr.In<Sh.At.get(old, _), p>; i))), put_all(rest, k, r, old, mid, p, i, h)), e => put_all(rest, k, r, old, mid, p, i, h))

def with_all(ds: Defs(), +cs: Choices(), +new: News(), +at: Ats(), +p: Way(), h: Tr.AllIn(ds, at, p)) -> Tr.AllIn(Sh.Defs.with(ds, cs, new), Sh.At.news(new, at, at), p):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Tuple{+i, more}:
      put_all(new, k, Con{Bk.Def{k, T, Sh.Choice.get(cs, k, v), o}, Sh.Defs.with(rest, cs, new)}, at, at, p, i, (Tr.ext_in(at, Sh.At.news(new, at, at), k, p, Tr.ext_news(new, at, at), i), with_all(rest, cs, new, at, p, more)))

def with_inv(t: Sh.Tree, w: Sh.Ways, +cs: Choices(), +new: News(), +back: Way(), +at: Ats(), h: Tr.Inv(t, back, at)) -> Tr.Inv(Sh.Tree.with(t, w, cs, new), back, Sh.At.news(new, at, at)):
  match t w h:
    case +t Sh.Ways.none{} h:
      Tr.inv_ext(t, back, at, Sh.At.news(new, at, at), Tr.ext_news(new, at, at), h)
    case Sh.Tree.leaf{ds} Sh.Ways.here{} h:
      with_all(ds, cs, new, at, Sh.Way.back(back, Nil{}), h)
    case Sh.Tree.leaf{ds} Sh.Ways.node{_, _} h:
      with_all(ds, cs, new, at, Sh.Way.back(back, Nil{}), h)
    case Sh.Tree.node{l, r} Sh.Ways.here{} Tuple{a, b}:
      (with_inv(l, w, cs, new, Con{False{}, back}, at, a), with_inv(r, w, cs, new, Con{True{}, back}, at, b))
    case Sh.Tree.node{l, r} Sh.Ways.node{u, v} Tuple{a, b}:
      (with_inv(l, u, cs, new, Con{False{}, back}, at, a), with_inv(r, v, cs, new, Con{True{}, back}, at, b))

# The index
# ---------

# the names of the defs of the name k, before the ones that a table has
def Spec2(ds: Defs(), +k: Name(), m: Re.Found()) -> Re.Found():
  match ds:
    case Nil{}:
      m
    case Con{Bk.Def{+n, +T, +v, _}, rest}:
      Re.Spec.if(Sd.Name.is_eq(n, k), Re.Ns(T, v), Spec2(rest, k, m))

def At2(x: Y.Index, +k: Name()) -> Re.Found():
  Nm.Trie.get(Names(), k, Re.Ix.refs(x))

def defs_get(ds: Defs(), +x: Y.Index, +k: Name()) -> {At2(Y.Index.defs(ds, x), k) == Spec2(ds, k, At2(x, k)) : Re.Found()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, _}, +rest}:
      +mid = Y.Index.defs(rest, x)
      %Equal.sym(Names(), Y.Def.refs(T, v), Re.Ns(T, v), Re.ns_is(T, v)) : {At2(Y.Index.put(n, _, mid), k) == Re.Spec.if(Sd.Name.is_eq(n, k), Re.Ns(T, v), Spec2(rest, k, At2(x, k))) : Re.Found()}
      %Equal.sym(Nm.Trie<List<&2, List<&2, Word(8n)>>>, Re.Ix.refs(Y.Index.put(n, Re.Ns(T, v), mid)), Nm.Trie.set(Names(), n, Some{Re.Join(Re.Ns(T, v), Y.Refs.list(Nm.Trie.get(Names(), n, Re.Ix.refs(mid))))}, Re.Ix.refs(mid)), Re.put_refs(mid, n, Re.Ns(T, v))) :
        {Nm.Trie.get(Names(), k, _) == Re.Spec.if(Sd.Name.is_eq(n, k), Re.Ns(T, v), Spec2(rest, k, At2(x, k))) : Re.Found()}
      Re.spec_put(Sd.Name.is_eq(n, k), n, k, Re.Ns(T, v), Re.Ix.refs(mid), Spec2(rest, k, At2(x, k)), {==}, defs_get(rest, x, k))

def spec_two(ds: Defs(), +k: Name()) -> {Spec2(ds, k, None{}) == Re.Spec(ds, k) : Re.Found()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, _}, +rest}:
      Equal.cong(Re.Found(), Re.Found(), m => Re.Spec.if(Sd.Name.is_eq(n, k), Re.Ns(T, v), m), Spec2(rest, k, None{}), Re.Spec(rest, k), spec_two(rest, k))

def list_two(ds: Defs(), +k: Name()) -> {Y.Refs.list(Spec2(ds, k, Some{Nil{}})) == Y.Refs.list(Re.Spec(ds, k)) : Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, _}, +rest}:
      By.bool(Sd.Name.is_eq(n, k), b => {Y.Refs.list(Re.Spec.if(b, Re.Ns(T, v), Spec2(rest, k, Some{Nil{}}))) == Y.Refs.list(Re.Spec.if(b, Re.Ns(T, v), Re.Spec(rest, k))) : Names()}, (%list_two(rest, k) : {Re.Join(Re.Ns(T, v), Y.Refs.list(Spec2(rest, k, Some{Nil{}}))) == Re.Join(Re.Ns(T, v), _) : Names()}; {==}), list_two(rest, k))

# a name that is emptied first has the same names after, when a def has it
def some_two(ds: Defs(), +k: Name(), h: K.Yes(Te.has.names(ds, k))) -> {Spec2(ds, k, Some{Nil{}}) == Re.Spec(ds, k) : Re.Found()}:
  match ds:
    case Nil{}:
      K.ff({Some{ds} == None{} : Re.Found()}, h)
    case Con{Bk.Def{+n, +T, +v, _}, +rest}:
      By.bool(Sd.Name.is_eq(n, k), b => @h2: K.Yes(Bool.or(b, Te.has.names(rest, k))) -> {Re.Spec.if(b, Re.Ns(T, v), Spec2(rest, k, Some{Nil{}})) == Re.Spec.if(b, Re.Ns(T, v), Re.Spec(rest, k)) : Re.Found()}, h2 => (%list_two(rest, k) : {Some{Re.Join(Re.Ns(T, v), Y.Refs.list(Spec2(rest, k, Some{Nil{}})))} == Some{Re.Join(Re.Ns(T, v), _)} : Re.Found()}; {==}), h2 => some_two(rest, k, h2))(h)

def Pick(b: Bool, x: Re.Found(), y: Re.Found()) -> Re.Found():
  match b:
    case True{}:
      x
    case False{}:
      y

def turn(+a: Name(), +b: Name(), h: {Sd.Name.is_eq(a, b) == False{} : Bool}) -> {Sd.Name.is_eq(b, a) == False{} : Bool}:
  Np.name.sym(a, b, h)

# the defs of one name change only its names
def one_if(a: Bool, b: Bool, +n: Name(), +k: Name(), +j: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), +m: Re.Found(), +ea: {Sd.Name.is_eq(k, n) == a : Bool}, +eb: {Sd.Name.is_eq(k, j) == b : Bool}, ih: {Spec2(D.Defs.keep(rest, [k]), j, m) == Pick(b, Spec2(rest, j, m), m) : Re.Found()})
  -> {Spec2(D.Defs.keep.if(Bool.or(a, False{}), Bk.Def{n, T, v, o}, D.Defs.keep(rest, [k])), j, m) == Pick(b, Re.Spec.if(Sd.Name.is_eq(n, j), Re.Ns(T, v), Spec2(rest, j, m)), m) : Re.Found()}:
  match a b:
    case True{} True{}:
      Equal.cong(Re.Found(), Re.Found(), x => Re.Spec.if(Sd.Name.is_eq(n, j), Re.Ns(T, v), x), Spec2(D.Defs.keep(rest, [k]), j, m), Spec2(rest, j, m), ih)
    case True{} False{}:
      %Np.name.eq(k, n, ea) : {Re.Spec.if(Sd.Name.is_eq(_, j), Re.Ns(T, v), Spec2(D.Defs.keep(rest, [k]), j, m)) == m : Re.Found()}
      %Equal.sym(Bool, Sd.Name.is_eq(k, j), b, eb) : {Re.Spec.if(_, Re.Ns(T, v), Spec2(D.Defs.keep(rest, [k]), j, m)) == m : Re.Found()}
      ih
    case False{} True{}:
      %Np.name.eq(k, j, eb) : {Spec2(D.Defs.keep(rest, [k]), _, m) == Re.Spec.if(Sd.Name.is_eq(n, _), Re.Ns(T, v), Spec2(rest, _, m)) : Re.Found()}
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), a, turn(k, n, ea)) : {Spec2(D.Defs.keep(rest, [k]), k, m) == Re.Spec.if(_, Re.Ns(T, v), Spec2(rest, k, m)) : Re.Found()}
      (%Equal.sym(Name(), k, j, Np.name.eq(k, j, eb)) : {Spec2(D.Defs.keep(rest, [k]), _, m) == Spec2(rest, _, m) : Re.Found()}; ih)
    case False{} False{}:
      ih

def pick_same(b: Bool, -m: Re.Found()) -> {m == Pick(b, m, m) : Re.Found()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def spec_one(ds: Defs(), +k: Name(), +j: Name(), +m: Re.Found()) -> {Spec2(D.Defs.keep(ds, [k]), j, m) == Pick(Sd.Name.is_eq(k, j), Spec2(ds, j, m), m) : Re.Found()}:
  match ds:
    case Nil{}:
      pick_same(Sd.Name.is_eq(k, j), m)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      one_if(Sd.Name.is_eq(k, n), Sd.Name.is_eq(k, j), n, k, j, T, v, o, rest, m, {==}, {==}, spec_one(rest, k, j, m))

def drop_refs(+k: Name(), x: Y.Index) -> {Re.Ix.refs(Y.Index.drop(k, x)) == Nm.Trie.set(Names(), k, Some{Nil{}}, Re.Ix.refs(x)) : Nm.Trie<List<&2, List<&2, Word(8n)>>>}:
  match x:
    case Y.Index{_, _}:
      {==}

# Index.again with the defs of a book
def Again(ks: Names(), +D0: Defs(), x: Y.Index) -> Y.Index:
  match ks:
    case Nil{}:
      x
    case Con{+k, rest}:
      Again(rest, D0, Y.Index.again(k, D.Defs.keep(D0, [k]), x))

def again_if(b: Bool, +D0: Defs(), +k: Name(), +x: Y.Index, +j: Name(), +e: {Sd.Name.is_eq(k, j) == b : Bool}) -> {Pick(b, Spec2(D0, j, At2(Y.Index.drop(k, x), j)), At2(Y.Index.drop(k, x), j)) == Pick(b, Spec2(D0, j, Some{Nil{}}), At2(x, j)) : Re.Found()}:
  match b:
    case True{}:
      %Np.name.eq(k, j, e) : {Spec2(D0, _, At2(Y.Index.drop(k, x), _)) == Spec2(D0, _, Some{Nil{}}) : Re.Found()}
      %Equal.sym(Nm.Trie<List<&2, List<&2, Word(8n)>>>, Re.Ix.refs(Y.Index.drop(k, x)), Nm.Trie.set(Names(), k, Some{Nil{}}, Re.Ix.refs(x)), drop_refs(k, x)) : {Spec2(D0, k, Nm.Trie.get(Names(), k, _)) == Spec2(D0, k, Some{Nil{}}) : Re.Found()}
      %Equal.sym(Re.Found(), Nm.Trie.get(Names(), k, Nm.Trie.set(Names(), k, Some{Nil{}}, Re.Ix.refs(x))), Some{Nil{}}, Np.get.same(Names(), k, Some{Nil{}}, Re.Ix.refs(x))) : {Spec2(D0, k, _) == Spec2(D0, k, Some{Nil{}}) : Re.Found()}
      {==}
    case False{}:
      %Equal.sym(Nm.Trie<List<&2, List<&2, Word(8n)>>>, Re.Ix.refs(Y.Index.drop(k, x)), Nm.Trie.set(Names(), k, Some{Nil{}}, Re.Ix.refs(x)), drop_refs(k, x)) : {Nm.Trie.get(Names(), j, _) == At2(x, j) : Re.Found()}
      Np.get.other(Names(), j, k, Some{Nil{}}, Re.Ix.refs(x), turn(k, j, e))

def pick_two(a: Bool, b: Bool, -s: Re.Found(), -m: Re.Found()) -> {Pick(b, s, Pick(a, s, m)) == Pick(Bool.or(a, b), s, m) : Re.Found()}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def again_all(ks: Names(), +D0: Defs(), +x: Y.Index, +j: Name()) -> {At2(Again(ks, D0, x), j) == Pick(Th.Names.has(ks, j), Spec2(D0, j, Some{Nil{}}), At2(x, j)) : Re.Found()}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +x1 = Y.Index.again(k, D.Defs.keep(D0, [k]), x)
      %pick_two(Sd.Name.is_eq(k, j), Th.Names.has(rest, j), Spec2(D0, j, Some{Nil{}}), At2(x, j)) : {At2(Again(rest, D0, x1), j) == _ : Re.Found()}
      %{(+m = At2(Y.Index.drop(k, x), j); Equal.trans(Re.Found(), At2(Y.Index.again(k, D.Defs.keep(D0, [k]), x), j), Spec2(D.Defs.keep(D0, [k]), j, m), Pick(Sd.Name.is_eq(k, j), Spec2(D0, j, Some{Nil{}}), At2(x, j)), defs_get(D.Defs.keep(D0, [k]), Y.Index.drop(k, x), j), Equal.trans(Re.Found(), Spec2(D.Defs.keep(D0, [k]), j, m), Pick(Sd.Name.is_eq(k, j), Spec2(D0, j, m), m), Pick(Sd.Name.is_eq(k, j), Spec2(D0, j, Some{Nil{}}), At2(x, j)), spec_one(D0, k, j, m), again_if(Sd.Name.is_eq(k, j), D0, k, x, j, {==})))) : {At2(Y.Index.again(k, D.Defs.keep(D0, [k]), x), j) == Pick(Sd.Name.is_eq(k, j), Spec2(D0, j, Some{Nil{}}), At2(x, j)) : Re.Found()}} : {At2(Again(rest, D0, x1), j) == Pick(Th.Names.has(rest, j), Spec2(D0, j, Some{Nil{}}), _) : Re.Found()}
      again_all(rest, D0, x1, j)

# Index.again of the shelf takes the defs from the new tree
def again_is(ks: Names(), +t: Sh.Tree, +at: Ats(), +D0: Defs(), +ed: {Sh.Tree.defs(t, Nil{}) == D0 : Defs()}, +inv: Tr.Inv(t, Nil{}, at), +x: Y.Index) -> {Sh.Index.again(ks, t, at, x) == Again(ks, D0, x) : Y.Index}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      -t1 = Sh.Tree.take(t, Sh.Ways.of([k], at), V.Marks.of([k]), Nil{})
      %Equal.sym(Defs(), t1, D.Defs.keep(D0, [k]),
        (%ed : {t1 == D.Defs.keep(_, [k]) : Defs()}; Tr.tree_take(t, Sh.Ways.of([k], at), [k], Nil{}, Tr.fit(t, Nil{}, [k], at, inv)))) :
        {Sh.Index.again(rest, t, at, Y.Index.again(k, _, x)) == Again(rest, D0, Y.Index.again(k, D.Defs.keep(D0, [k]), x)) : Y.Index}
      again_is(rest, t, at, D0, ed, inv, Y.Index.again(k, D.Defs.keep(D0, [k]), x))

# The names of the new book
# -------------------------

def Ks(ds: Defs()) -> Names():
  Sl.Defs.names(ds)

def put_has(new: News(), +k: Name(), +r: Defs(), +j: Name(), +h: K.Yes(Th.Names.has(Ks(r), j))) -> K.Yes(Th.Names.has(Ks(Sh.News.put(new, k, r)), j)):
  match new:
    case Nil{}:
      h
    case Con{Sh.New{+d, +i}, +rest}:
      {\{True: \{Bk.Def: n => _ => _ => _ => Bo.or.r(Sd.Name.is_eq(n, j), Th.Names.has(Ks(Sh.News.put(rest, k, r)), j), put_has(rest, k, r, j, h)); \{}}; \{False: _ => put_has(rest, k, r, j, h); \{}}} : @b2: Bool -> @+d2: Bk.Def -> K.Yes(Th.Names.has(Ks(Sh.News.put.if(b2, d2, Sh.News.put(rest, k, r))), j))}(Sd.Name.is_eq(i, k), d)

# what a book names it names with the changes too
def with_has(ds: Defs(), +cs: Choices(), +new: News(), +j: Name(), h: K.Yes(Th.Names.has(Ks(ds), j))) -> K.Yes(Th.Names.has(Ks(Sh.Defs.with(ds, cs, new)), j)):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      put_has(new, k, Con{Bk.Def{k, T, Sh.Choice.get(cs, k, v), o}, Sh.Defs.with(rest, cs, new)}, j, K.or_map(Sd.Name.is_eq(k, j), Th.Names.has(Ks(rest), j), Th.Names.has(Ks(Sh.Defs.with(rest, cs, new)), j), h, y => with_has(rest, cs, new, j, y)))

# some new def of the name j stands before the def k
def Puts(new: News(), +k: Name(), +j: Name()) -> Bool:
  match new:
    case Nil{}:
      False{}
    case Con{Sh.New{d, i}, rest}:
      Bool.or(Bool.and(Sd.Name.is_eq(i, k), Te.is_eq.name(d, j)), Puts(rest, k, j))

def puts_put(new: News(), +k: Name(), +r: Defs(), +j: Name(), h: K.Yes(Puts(new, k, j))) -> K.Yes(Th.Names.has(Ks(Sh.News.put(new, k, r)), j)):
  match new:
    case Nil{}:
      K.ff(K.Yes(Th.Names.has(Ks(r), j)), h)
    case Con{Sh.New{+d, +i}, +rest}:
      -t1 = Th.Names.has(Ks(Sh.News.put(rest, k, r)), j)
      {\{True: \{True: \{Bk.Def: n => _ => _ => _ => eb2 => h2 => Bo.or.l(Sd.Name.is_eq(n, j), t1, eb2); \{}}; \{False: \{Bk.Def: n => _ => _ => _ => eb2 => h2 => Bo.or.r(Sd.Name.is_eq(n, j), t1, puts_put(rest, k, r, j, h2)); \{}}; \{}}}; \{False: _ => _ => eb2 => h2 => puts_put(rest, k, r, j, h2); \{}}} : @a2: Bool -> @b2: Bool -> @+d2: Bk.Def -> @eb2: {Te.is_eq.name(d2, j) == b2 : Bool} -> @h2: K.Yes(Bool.or(Bool.and(a2, b2), Puts(rest, k, j))) -> K.Yes(Th.Names.has(Ks(Sh.News.put.if(a2, d2, Sh.News.put(rest, k, r))), j))}(Sd.Name.is_eq(i, k), Te.is_eq.name(d, j), d, {==}, h)

def puts_with(ds: Defs(), +cs: Choices(), +new: News(), +k: Name(), +j: Name(), h: K.Yes(Th.Names.has(Ks(ds), k)), +hp: K.Yes(Puts(new, k, j))) -> K.Yes(Th.Names.has(Ks(Sh.Defs.with(ds, cs, new)), j)):
  match ds:
    case Nil{}:
      K.ff(K.Yes(Th.Names.has(ds, j)), h)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      +t2 = Sh.Defs.with(rest, cs, new)
      +t1: Bk.Def = Bk.Def{n, T, Sh.Choice.get(cs, n, v), o}
      By.bool.of(Sd.Name.is_eq(n, k), b => @h2: K.Yes(Bool.or(b, Th.Names.has(Ks(rest), k))) -> K.Yes(Th.Names.has(Ks(Sh.News.put(new, n, Con{t1, t2})), j)), e => h2 => puts_put(new, n, Con{t1, t2}, j, (%Equal.sym(Name(), n, k, Np.name.eq(n, k, e)) : K.Yes(Puts(new, _, j)); hp)), e => h2 => put_has(new, n, Con{t1, t2}, j, (%Equal.sym(Bk.Def, t1, t1, {==}) : K.Yes(Th.Names.has(Ks(Con{_, t2}), j)); Bo.or.r(Sd.Name.is_eq(n, j), Th.Names.has(Ks(t2), j), puts_with(rest, cs, new, k, j, h2, hp)))))(h)

type Put<-ns: Names(), -new: News(), -j: Name()> is Data:
  Put{k: Name(), hk: K.Yes(Th.Names.has(ns, k)), hp: K.Yes(Puts(new, k, j))}

def put_at(new: News(), +ns: Names(), +j: Name(), +hn: K.Yes(Th.Names.within(Sh.News.places(new), ns)), h: K.Yes(Th.Names.has(Sh.News.names(new), j))) -> Put<ns, new, j>:
  match new:
    case Nil{}:
      K.ff(Put<ns, new, j>, h)
    case Con{Sh.New{+d, +i}, +rest}:
      +t1 = Te.is_eq.name(d, j)
      By.bool.of(t1, b => @h2: K.Yes(Bool.or(b, Th.Names.has(Sh.News.names(rest), j))) -> Put<ns, Con{Sh.New{d, i}, rest}, j>, eb => h2 => Put{i, K.and.l(Th.Names.has(ns, i), Th.Names.within(Sh.News.places(rest), ns), hn), Bo.or.l(Bool.and(Sd.Name.is_eq(i, i), t1), Puts(rest, i, j), K.and.i(Sd.Name.is_eq(i, i), t1, Np.name.refl(i), eb))}, eb => h2 => {\{Put: +k => hk => hp => Put{k, hk, Bo.or.r(Bool.and(Sd.Name.is_eq(i, k), t1), Puts(rest, k, j), hp)}; \{}} : @x2: Put<ns, rest, j> -> Put<ns, Con{Sh.New{d, i}, rest}, j>}(put_at(rest, ns, j, K.and.r(Th.Names.has(ns, i), Th.Names.within(Sh.News.places(rest), ns), hn), h2)))(h)

# the names of what changes in the index
def Fresh(+cs: Choices(), +new: News()) -> Names():
  Re.Join(Sh.News.names(new), Sh.Choices.names(cs))

def or_three(a: Bool, -x: Bool, -b: Bool, -c: Bool, h: {x == Bool.or(b, c) : Bool}) -> {Bool.or(a, x) == Bool.or(Bool.or(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def join_or(a: Names(), +b: Names(), +k: Name()) -> {Th.Names.has(Re.Join(a, b), k) == Bool.or(Th.Names.has(a, k), Th.Names.has(b, k)) : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      or_three(Sd.Name.is_eq(j, k), Th.Names.has(Re.Join(rest, b), k), Th.Names.has(rest, k), Th.Names.has(b, k), join_or(rest, b, k))

# What did not change
# -------------------

def spec_new_if(b: Bool, +d: Bk.Def, +r: Defs(), +j: Name(), e: K.No(Te.is_eq.name(d, j))) -> {Re.Spec(Sh.News.put.if(b, d, r), j) == Re.Spec(r, j) : Re.Found()}:
  match b d:
    case True{} Bk.Def{+n, +T, +v, _}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, j), False{}, e) : {Re.Spec.if(_, Re.Ns(T, v), Re.Spec(r, j)) == Re.Spec(r, j) : Re.Found()}
      {==}
    case False{} _:
      {==}

def spec_put_no(new: News(), +k: Name(), +r: Defs(), +j: Name(), +h: K.No(Th.Names.has(Sh.News.names(new), j))) -> {Re.Spec(Sh.News.put(new, k, r), j) == Re.Spec(r, j) : Re.Found()}:
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{+d, +i}, +rest}:
      %spec_put_no(rest, k, r, j, K.or.r(Te.is_eq.name(d, j), Th.Names.has(Sh.News.names(rest), j), h)) : {Re.Spec(Sh.News.put.if(Sd.Name.is_eq(i, k), d, Sh.News.put(rest, k, r)), j) == _ : Re.Found()}
      spec_new_if(Sd.Name.is_eq(i, k), d, Sh.News.put(rest, k, r), j, K.or.l(Te.is_eq.name(d, j), Th.Names.has(Sh.News.names(rest), j), h))

def spec_with(ds: Defs(), +cs: Choices(), +new: News(), +j: Name(), +h: K.No(Th.Names.has(Fresh(cs, new), j))) -> {Re.Spec(Sh.Defs.with(ds, cs, new), j) == Re.Spec(ds, j) : Re.Found()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +t2 = Sh.Choice.get(cs, k, v)
      +t1 = Sh.Defs.with(rest, cs, new)
      +r = {Con{Bk.Def{k, T, t2, o}, t1} : Defs()}
      %By.bool.of(Sd.Name.is_eq(k, j), b => {Re.Spec.if(b, Re.Ns(T, t2), Re.Spec(t1, j)) == Re.Spec.if(b, Re.Ns(T, v), Re.Spec(rest, j)) : Re.Found()}, +e => (%Equal.sym(Bk.Term, t2, v, choice_no(cs, k, v, (%Equal.sym(Name(), k, j, Np.name.eq(k, j, e)) : K.No(Th.Names.has(Sh.Choices.names(cs), _)); join_no_r(Sh.News.names(new), Sh.Choices.names(cs), j, h)))) : {Re.Spec.if(True{}, Re.Ns(T, _), Re.Spec(t1, j)) == Re.Spec.if(True{}, Re.Ns(T, v), Re.Spec(rest, j)) : Re.Found()}; Equal.cong(Re.Found(), Re.Found(), x => Re.Spec.if(True{}, Re.Ns(T, v), x), Re.Spec(t1, j), Re.Spec(rest, j), spec_with(rest, cs, new, j, h))), e => spec_with(rest, cs, new, j, h)) : {Re.Spec(Sh.News.put(new, k, r), j) == _ : Re.Found()}
      spec_put_no(new, k, r, j, join_no_l(Sh.News.names(new), Sh.Choices.names(cs), j, h))

# The looks that the index allows
# -------------------------------

def L(ds: Defs()) -> Nat:
  Re.Left(ds, Nil{})

def defs_n(ds: Defs(), +x: Y.Index) -> {Re.Ix.n(Y.Index.defs(ds, x)) == Nat.add(L(ds), Re.Ix.n(x)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, _}, +rest}:
      +mid = Y.Index.defs(rest, x)
      +js = Re.Ns(T, v)
      %Equal.sym(Names(), Y.Def.refs(T, v), js, Re.ns_is(T, v)) : {Re.Ix.n(Y.Index.put(n, _, mid)) == 1n+Nat.add(Nat.add(Re.Len(js), L(rest)), Re.Ix.n(x)) : Nat}
      %Equal.sym(Nat, Re.Ix.n(Y.Index.put(n, js, mid)), Nat.add(Re.Len(js), 1n+Re.Ix.n(mid)), Re.put_n(mid, n, js)) : {_ == 1n+Nat.add(Nat.add(Re.Len(js), L(rest)), Re.Ix.n(x)) : Nat}
      %Equal.sym(Nat, Re.Ix.n(mid), Nat.add(L(rest), Re.Ix.n(x)), defs_n(rest, x)) : {Nat.add(Re.Len(js), 1n+_) == 1n+Nat.add(Nat.add(Re.Len(js), L(rest)), Re.Ix.n(x)) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.add(Re.Len(js), L(rest)), Re.Ix.n(x)), Nat.add(Re.Len(js), Nat.add(L(rest), Re.Ix.n(x))), K.add.assoc(Re.Len(js), L(rest), Re.Ix.n(x))) : {Nat.add(Re.Len(js), 1n+Nat.add(L(rest), Re.Ix.n(x))) == 1n+_ : Nat}
      K.add.succ(Re.Len(js), Nat.add(L(rest), Re.Ix.n(x)))

def two_cost(a: Bool, b: Bool, +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Defs(), +l: Nat, +l2: Nat, +ih: Re.LeP(l, Nat.add(L(kept), l2))) ->
  Re.LeP(Re.Cost(b, Re.Ns(T, v), l), Nat.add(L(D.Defs.keep.if(Bool.or(a, False{}), Bk.Def{n, T, v, o}, kept)), Re.Cost(Bool.or(a, b), Re.Ns(T, v), l2))):
  match a b:
    case True{} True{}:
      +js = Re.Ns(T, v)
      %Equal.sym(Nat, Nat.add(Nat.add(Sd.Names.len(js), L(kept)), l2), Nat.add(Sd.Names.len(js), Nat.add(L(kept), l2)), K.add.assoc(Sd.Names.len(js), L(kept), l2)) : Re.LeP(l, 1n+_)
      K.le.succ(l, Nat.add(Sd.Names.len(js), Nat.add(L(kept), l2)), K.le.trans(l, Nat.add(L(kept), l2), Nat.add(Sd.Names.len(js), Nat.add(L(kept), l2)), ih, L1.le.up(Sd.Names.len(js), Nat.add(L(kept), l2))))
    case True{} False{}:
      +js = Re.Ns(T, v)
      %Equal.sym(Nat, Nat.add(Nat.add(Sd.Names.len(js), L(kept)), l2), Nat.add(Sd.Names.len(js), Nat.add(L(kept), l2)), K.add.assoc(Sd.Names.len(js), L(kept), l2)) : Re.LeP(1n+Nat.add(Sd.Names.len(js), l), 1n+_)
      K.le.mono(Sd.Names.len(js), l, Nat.add(L(kept), l2), ih)
    case False{} True{}:
      ih
    case False{} False{}:
      +js = Re.Ns(T, v)
      -t1 = Nat.add(Sd.Names.len(js), l2)
      %Equal.sym(Nat, Nat.add(L(kept), 1n+t1), 1n+Nat.add(L(kept), t1), K.add.succ(L(kept), t1)) : Re.LeP(1n+Nat.add(Sd.Names.len(js), l), _)
      %Equal.sym(Nat, Nat.add(L(kept), t1), Nat.add(Sd.Names.len(js), Nat.add(L(kept), l2)), K.add.swap(Sd.Names.len(js), L(kept), l2)) : Re.LeP(1n+Nat.add(Sd.Names.len(js), l), 1n+_)
      K.le.mono(Sd.Names.len(js), l, Nat.add(L(kept), l2), ih)

def left_two(ds: Defs(), +k: Name(), +out: Names()) -> Re.LeP(Re.Left(ds, out), Nat.add(L(D.Defs.keep(ds, [k])), Re.Left(ds, Con{k, out}))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      two_cost(Sd.Name.is_eq(k, n), Th.Names.has(out, n), n, T, v, o, D.Defs.keep(rest, [k]), Re.Left(rest, out), Re.Left(rest, Con{k, out}), left_two(rest, k, out))

def drop_n(+k: Name(), x: Y.Index) -> {Re.Ix.n(Y.Index.drop(k, x)) == Re.Ix.n(x) : Nat}:
  match x:
    case Y.Index{_, _}:
      {==}

def again_n(ks: Names(), +D0: Defs(), +out: Names(), +x: Y.Index, h: Re.LeP(Re.Left(D0, Re.Join(ks, out)), Re.Ix.n(x))) -> Re.LeP(Re.Left(D0, out), Re.Ix.n(Again(ks, D0, x))):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      +one = D.Defs.keep(D0, [k])
      +a = Re.Left(D0, Con{k, Re.Join(rest, out)})
      again_n(rest, D0, out, Y.Index.again(k, one, x), (%Equal.sym(Nat, Re.Ix.n(Y.Index.again(k, one, x)), Nat.add(L(one), Re.Ix.n(x)), (%drop_n(k, x) : {Re.Ix.n(Y.Index.again(k, one, x)) == Nat.add(L(one), _) : Nat}; defs_n(one, Y.Index.drop(k, x)))) : Re.LeP(Re.Left(D0, Re.Join(rest, out)), _);
        K.le.trans(Re.Left(D0, Re.Join(rest, out)), Nat.add(L(one), a), Nat.add(L(one), Re.Ix.n(x)), left_two(D0, k, Re.Join(rest, out)), K.le.mono(L(one), a, Re.Ix.n(x), h))))

def new_cost(b: Bool, +d: Bk.Def, +r: Defs(), +out: Names(), e: {Th.Names.has(out, Sh.Def.name(d)) == True{} : Bool}) -> {Re.Left(Sh.News.put.if(b, d, r), out) == Re.Left(r, out) : Nat}:
  match b d:
    case True{} Bk.Def{+n, +T, +v, _}:
      %Equal.sym(Bool, Th.Names.has(out, n), b, e) : {Re.Cost(_, Re.Ns(T, v), Re.Left(r, out)) == Re.Left(r, out) : Nat}
      {==}
    case False{} _:
      {==}

def left_news(new: News(), +k: Name(), +r: Defs(), +out: Names(), +h: O.In(Sh.News.names(new), out)) -> {Re.Left(Sh.News.put(new, k, r), out) == Re.Left(r, out) : Nat}:
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{+d, +i}, +rest}:
      Equal.trans(Nat, Re.Left(Sh.News.put.if(Sd.Name.is_eq(i, k), d, Sh.News.put(rest, k, r)), out), Re.Left(Sh.News.put(rest, k, r), out), Re.Left(r, out),
        new_cost(Sd.Name.is_eq(i, k), d, Sh.News.put(rest, k, r), out, K.and.l(Th.Names.has(out, Sh.Def.name(d)), Th.Names.within(Sh.News.names(rest), out), h)), left_news(rest, k, r, out, K.and.r(Th.Names.has(out, Sh.Def.name(d)), Th.Names.within(Sh.News.names(rest), out), h)))

def not_in(a: Bool, -b: Bool, e: {b == False{} : Bool}, go: {a == True{} : Bool} -> {b == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ft({a == False{} : Bool}, Equal.trans(Bool, a, b, False{}, Equal.sym(Bool, b, a, go({==})), e))
    case False{}:
      {==}

def le_up(a: Nat, +b: Nat) -> Re.LeP(b, Nat.add(a, b)):
  match a:
    case 0n:
      K.le.refl(b)
    case 1n++p:
      K.le.succ(b, Nat.add(p, b), le_up(p, b))

def body_cost(b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +cs: Choices(), +out: Names(), +l: Nat, +l2: Nat, +e: {Th.Names.has(out, k) == b : Bool}, +h: O.In(Sh.Choices.names(cs), out), +ih: Re.LeP(l, l2)) -> Re.LeP(Re.Cost(b, Re.Ns(T, Sh.Choice.get(cs, k, v)), l), 1n+Nat.add(Re.Len(Re.Ns(T, v)), l2)):
  match b:
    case True{}:
      K.le.succ(l, Nat.add(Re.Len(Re.Ns(T, v)), l2), K.le.trans(l, l2, Nat.add(Re.Len(Re.Ns(T, v)), l2), ih, le_up(Re.Len(Re.Ns(T, v)), l2)))
    case False{}:
      %Equal.sym(Bk.Term, Sh.Choice.get(cs, k, v), v, choice_no(cs, k, v, not_in(Th.Names.has(Sh.Choices.names(cs), k), Th.Names.has(out, k), e, y => O.has_in(Sh.Choices.names(cs), out, k, h, y)))) : Re.LeP(1n+Nat.add(Re.Len(Re.Ns(T, _)), l), 1n+Nat.add(Re.Len(Re.Ns(T, v)), l2))
      K.le.mono(Re.Len(Re.Ns(T, v)), l, l2, ih)

def left_with(ds: Defs(), +cs: Choices(), +new: News(), +out: Names(), +hc: O.In(Sh.Choices.names(cs), out), +hn: O.In(Sh.News.names(new), out)) -> Re.LeP(Re.Left(Sh.Defs.with(ds, cs, new), out), L(ds)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +r = {Con{Bk.Def{k, T, Sh.Choice.get(cs, k, v), o}, Sh.Defs.with(rest, cs, new)} : Defs()}
      %Equal.sym(Nat, Re.Left(Sh.News.put(new, k, r), out), Re.Left(r, out), left_news(new, k, r, out, hn)) : Re.LeP(_, 1n+Nat.add(Re.Len(Re.Ns(T, v)), L(rest)))
      body_cost(Th.Names.has(out, k), k, T, v, cs, out, Re.Left(Sh.Defs.with(rest, cs, new), out), L(rest), {==}, hc, left_with(rest, cs, new, out, hc, hn))

# A def that goes
# ---------------

def Less(ds: Defs(), +n: Name()) -> Defs():
  Sl.Defs.drop(ds, [n])

def less_app(ds: Defs(), +n: Name(), +m: Defs()) -> {Tr.Onto(Less(ds, n), Less(m, n)) == Less(Tr.Onto(ds, m), n) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      By.bool(Th.Names.has([n], k), b => {Tr.Onto(Sl.Defs.drop.if(b, Bk.Def{k, T, v, o}, Less(rest, n)), Less(m, n)) == Sl.Defs.drop.if(b, Bk.Def{k, T, v, o}, Less(Tr.Onto(rest, m), n)) : Defs()}, less_app(rest, n, m), (%less_app(rest, n, m) : {Con{Bk.Def{k, T, v, o}, Tr.Onto(Less(rest, n), Less(m, n))} == Con{Bk.Def{k, T, v, o}, _} : Defs()}; {==}))

def less_none(ds: Defs(), +n: Name(), +m: Defs(), +h: K.Yes(Tr.NoneIn(ds, [n]))) -> {Tr.Onto(ds, Less(m, n)) == Less(Tr.Onto(ds, m), n) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +t1 = Th.Names.has([n], k)
      %Equal.sym(Bool, t1, False{}, K.not.t(t1, K.and.l(Bool.not(t1), Tr.NoneIn(rest, [n]), h))) : {Con{Bk.Def{k, T, v, o}, Tr.Onto(rest, Less(m, n))} == Sl.Defs.drop.if(_, Bk.Def{k, T, v, o}, Less(Tr.Onto(rest, m), n)) : Defs()}
      %less_none(rest, n, m, K.and.r(Bool.not(t1), Tr.NoneIn(rest, [n]), h)) : {Con{Bk.Def{k, T, v, o}, Tr.Onto(rest, Less(m, n))} == Con{Bk.Def{k, T, v, o}, _} : Defs()}
      {==}

def less_no_tree(t: Sh.Tree, +n: Name(), +m: Defs(), h: Tr.Fit(t, Sh.Ways.none{}, [n])) -> {Sh.Tree.defs(t, Less(m, n)) == Less(Sh.Tree.defs(t, m), n) : Defs()}:
  match t h:
    case Sh.Tree.leaf{ds} h:
      less_none(ds, n, m, h)
    case Sh.Tree.node{+l, +r} Tuple{a, b}:
      Tr.take_two(Sh.Tree.defs(r, Less(m, n)), Less(Sh.Tree.defs(r, m), n), Less(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), n), x => Sh.Tree.defs(l, x), less_no_tree(r, n, m, b), less_no_tree(l, n, Sh.Tree.defs(r, m), a))

def tree_less(t: Sh.Tree, w: Sh.Ways, +n: Name(), +m: Defs(), h: Tr.Fit(t, w, [n])) -> {Sh.Tree.defs(Sh.Tree.less(t, w, n), Less(m, n)) == Less(Sh.Tree.defs(t, m), n) : Defs()}:
  match t w h:
    case t Sh.Ways.none{} h:
      less_no_tree(t, n, m, h)
    case Sh.Tree.leaf{ds} Sh.Ways.here{} _:
      less_app(ds, n, m)
    case Sh.Tree.leaf{ds} Sh.Ways.node{_, _} _:
      less_app(ds, n, m)
    case Sh.Tree.node{+l, +r} Sh.Ways.here{} Tuple{a, b}:
      Tr.take_two(Sh.Tree.defs(Sh.Tree.less(r, w, n), Less(m, n)), Less(Sh.Tree.defs(r, m), n), Less(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), n), x => Sh.Tree.defs(Sh.Tree.less(l, w, n), x),
        tree_less(r, w, n, m, b), tree_less(l, w, n, Sh.Tree.defs(r, m), a))
    case Sh.Tree.node{+l, +r} Sh.Ways.node{+u, +v} Tuple{a, b}:
      Tr.take_two(Sh.Tree.defs(Sh.Tree.less(r, v, n), Less(m, n)), Less(Sh.Tree.defs(r, m), n), Less(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), n), x => Sh.Tree.defs(Sh.Tree.less(l, u, n), x),
        tree_less(r, v, n, m, b), tree_less(l, u, n, Sh.Tree.defs(r, m), a))

# the ways of the other names stay
def AtLess(+n: Name(), +at: Ats()) -> Ats():
  Nm.Trie.set(List<&2, List<&2, Bool>>, n, None{}, at)

def in_less(+n: Name(), +at: Ats(), +k: Name(), +p: Way(), ne: K.No(Th.Names.has([n], k)), i: Tr.In<Sh.At.get(at, k), p>) -> Tr.In<Sh.At.get(AtLess(n, at), k), p>:
  %Equal.sym(Maybe<&2, List<&2, Way()>>, Nm.Trie.get(List<&2, List<&2, Bool>>, k, AtLess(n, at)), Nm.Trie.get(List<&2, List<&2, Bool>>, k, at), Np.get.other(List<&2, List<&2, Bool>>, k, n, None{}, at, turn(n, k, K.or.l(Sd.Name.is_eq(n, k), False{}, ne)))) : Tr.In<Sh.At.list(_), p>
  i

def less_all(ds: Defs(), +n: Name(), +at: Ats(), +p: Way(), h: Tr.AllIn(ds, at, p)) -> Tr.AllIn(Less(ds, n), AtLess(n, at), p):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Tuple{i, +more}:
      By.bool(Th.Names.has([n], k), b => @e: {Th.Names.has([n], Sh.Def.name(Bk.Def{k, T, v, o})) == b : Bool} -> Tr.AllIn(Sl.Defs.drop.if(b, Bk.Def{k, T, v, o}, Less(rest, n)), AtLess(n, at), p), e => less_all(rest, n, at, p, more), e => (in_less(n, at, Sh.Def.name(Bk.Def{k, T, v, o}), p, e, i), less_all(rest, n, at, p, more)))({==})

def none_all(ds: Defs(), +n: Name(), +at: Ats(), +p: Way(), +hn: K.Yes(Tr.NoneIn(ds, [n])), h: Tr.AllIn(ds, at, p)) -> Tr.AllIn(ds, AtLess(n, at), p):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{+d, +rest} Tuple{i, more}:
      +t1 = Th.Names.has([n], Sh.Def.name(d))
      (in_less(n, at, Sh.Def.name(d), p, K.not.t(t1, K.and.l(Bool.not(t1), Tr.NoneIn(rest, [n]), hn)), i),
        none_all(rest, n, at, p, K.and.r(Bool.not(t1), Tr.NoneIn(rest, [n]), hn), more))

def none_inv(t: Sh.Tree, +n: Name(), +back: Way(), +at: Ats(), f: Tr.Fit(t, Sh.Ways.none{}, [n]), h: Tr.Inv(t, back, at)) -> Tr.Inv(t, back, AtLess(n, at)):
  match t f h:
    case Sh.Tree.leaf{ds} f h:
      none_all(ds, n, at, Sh.Way.back(back, Nil{}), f, h)
    case Sh.Tree.node{l, r} Tuple{f, g} Tuple{a, b}:
      (none_inv(l, n, Con{False{}, back}, at, f, a), none_inv(r, n, Con{True{}, back}, at, g, b))

def less_inv(t: Sh.Tree, w: Sh.Ways, +n: Name(), +back: Way(), +at: Ats(), f: Tr.Fit(t, w, [n]), h: Tr.Inv(t, back, at)) -> Tr.Inv(Sh.Tree.less(t, w, n), back, AtLess(n, at)):
  match t w f h:
    case t Sh.Ways.none{} f h:
      none_inv(t, n, back, at, f, h)
    case Sh.Tree.leaf{ds} Sh.Ways.here{} _ h:
      less_all(ds, n, at, Sh.Way.back(back, Nil{}), h)
    case Sh.Tree.leaf{ds} Sh.Ways.node{_, _} _ h:
      less_all(ds, n, at, Sh.Way.back(back, Nil{}), h)
    case Sh.Tree.node{l, r} Sh.Ways.here{} Tuple{f, g} Tuple{a, b}:
      (less_inv(l, w, n, Con{False{}, back}, at, f, a), less_inv(r, w, n, Con{True{}, back}, at, g, b))
    case Sh.Tree.node{l, r} Sh.Ways.node{u, v} Tuple{f, g} Tuple{a, b}:
      (less_inv(l, u, n, Con{False{}, back}, at, f, a), less_inv(r, v, n, Con{True{}, back}, at, g, b))

# what the other defs name stays
def Cut(b: Bool, m: Re.Found()) -> Re.Found():
  match b:
    case True{}:
      None{}
    case False{}:
      m

def spec_less(ds: Defs(), +n: Name(), +j: Name()) -> {Re.Spec(Less(ds, n), j) == Cut(Sd.Name.is_eq(n, j), Re.Spec(ds, j)) : Re.Found()}:
  match ds:
    case Nil{}:
      By.bool(Sd.Name.is_eq(n, j), b => {None{} == Cut(b, None{}) : Re.Found()}, {==}, {==})
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +t4 = Sd.Name.is_eq(k, j)
      +t3 = Sd.Name.is_eq(n, j)
      -t2 = Re.Spec(rest, j)
      -t1 = Cut(t3, Re.Spec.if(t4, Re.Ns(T, v), t2))
      By.bool.of(Sd.Name.is_eq(n, k), a => {Re.Spec(Sl.Defs.drop.if(Bool.or(a, False{}), Bk.Def{k, T, v, o}, Less(rest, n)), j) == t1 : Re.Found()}, +ea => Equal.trans(Re.Found(), Re.Spec(Less(rest, n), j), Cut(t3, t2), t1, spec_less(rest, n, j), {\{True: _ => e2 => {==}; \{False: \{False: e2 => {==}; \{True: e2 => K.ft({t2 == Some{Re.Join(Re.Ns(T, v), Y.Refs.list(t2))} : Re.Found()}, e2); \{}}}; \{}}} : @c2: Bool -> @b2: Bool -> @e2: {b2 == c2 : Bool} -> {Cut(c2, t2) == Cut(c2, Re.Spec.if(b2, Re.Ns(T, v), t2)) : Re.Found()}}(t3, t4, (%Np.name.eq(n, k, ea) : {Sd.Name.is_eq(_, j) == t3 : Bool}; {==}))), ea => (%Equal.sym(Re.Found(), Re.Spec(Less(rest, n), j), Cut(t3, t2), spec_less(rest, n, j)) : {Re.Spec.if(t4, Re.Ns(T, v), _) == t1 : Re.Found()}; {\{False: _ => no2 => {==}; \{True: \{False: no2 => {==}; \{True: no2 => K.ft({Some{Re.Join(Re.Ns(T, v), Nil{})} == None{} : Re.Found()}, no2({==})); \{}}}; \{}}} : @c3: Bool -> @b3: Bool -> @no2: (K.Yes(c3) -> K.No(b3)) -> {Re.Spec.if(b3, Re.Ns(T, v), Cut(c3, t2)) == Cut(c3, Re.Spec.if(b3, Re.Ns(T, v), t2)) : Re.Found()}}(t3, t4, y => (%Np.name.eq(n, j, y) : K.No(Sd.Name.is_eq(k, _)); turn(n, k, ea)))))

def refs_less(b: Bool, +n: Name(), +refs: Nm.Trie<Names()>, +j: Name(), +e: {Sd.Name.is_eq(n, j) == b : Bool}) -> {Nm.Trie.get(Names(), j, Nm.Trie.set(Names(), n, None{}, refs)) == Cut(b, Nm.Trie.get(Names(), j, refs)) : Re.Found()}:
  match b:
    case True{}:
      %Np.name.eq(n, j, e) : {Nm.Trie.get(Names(), _, Nm.Trie.set(Names(), n, None{}, refs)) == None{} : Re.Found()}
      Np.get.same(Names(), n, None{}, refs)
    case False{}:
      Np.get.other(Names(), j, n, None{}, refs, turn(n, j, e))

def x_less(x: Sh.Shelf, +n: Name(), +j: Name()) -> {At2(Sh.Shelf.x(Sh.Shelf.less(x, n)), j) == Cut(Sd.Name.is_eq(n, j), At2(Sh.Shelf.x(x), j)) : Re.Found()}:
  match x:
    case Sh.Shelf{_, _, Y.Index{+refs, _}, _}:
      refs_less(Sd.Name.is_eq(n, j), n, refs, j, {==})

def less_cost(b: Bool, +d: Bk.Def, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Defs(), +l: Nat, +ih: Re.LeP(L(r), l)) -> Re.LeP(L(Sl.Defs.drop.if(b, Bk.Def{k, T, v, o}, r)), 1n+Nat.add(Re.Len(Re.Ns(T, v)), l)):
  match b:
    case True{}:
      +js = Re.Ns(T, v)
      K.le.succ(L(r), Nat.add(Re.Len(js), l), K.le.trans(L(r), l, Nat.add(Re.Len(js), l), ih, le_up(Re.Len(js), l)))
    case False{}:
      K.le.mono(Re.Len(Re.Ns(T, v)), L(r), l, ih)

def less_left(ds: Defs(), +n: Name()) -> Re.LeP(L(Less(ds, n)), L(ds)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      less_cost(Th.Names.has([n], k), Bk.Def{k, T, v, o}, k, T, v, o, Less(rest, n), L(rest), less_left(rest, n))

# A def at the end
# ----------------

def add_app(ds: Defs(), +m: Defs(), +d: Bk.Def) -> {Tr.Onto(ds, Sl.Defs.add(m, d)) == Sl.Defs.add(Tr.Onto(ds, m), d) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      %add_app(rest, m, d) : {Con{e, Tr.Onto(rest, Sl.Defs.add(m, d))} == Con{e, _} : Defs()}
      {==}

def add_tree(t: Sh.Tree, +m: Defs(), +d: Bk.Def) -> {Sh.Tree.defs(t, Sl.Defs.add(m, d)) == Sl.Defs.add(Sh.Tree.defs(t, m), d) : Defs()}:
  match t:
    case Sh.Tree.leaf{ds}:
      add_app(ds, m, d)
    case Sh.Tree.node{+l, +r}:
      Tr.take_two(Sh.Tree.defs(r, Sl.Defs.add(m, d)), Sl.Defs.add(Sh.Tree.defs(r, m), d), Sl.Defs.add(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), d), x => Sh.Tree.defs(l, x), add_tree(r, m, d), add_tree(l, Sh.Tree.defs(r, m), d))

def spec_add(ds: Defs(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +j: Name(), +h: K.No(Sd.Name.is_eq(n, j))) -> {Re.Spec(Sl.Defs.add(ds, Bk.Def{n, T, v, o}), j) == Re.Spec(ds, j) : Re.Found()}:
  match ds:
    case Nil{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, j), False{}, h) : {Re.Spec.if(_, Re.Ns(T, v), None{}) == None{} : Re.Found()}
      {==}
    case Con{Bk.Def{+k, +S, +u, _}, +rest}:
      Equal.cong(Re.Found(), Re.Found(), m => Re.Spec.if(Sd.Name.is_eq(k, j), Re.Ns(S, u), m), Re.Spec(Sl.Defs.add(rest, Bk.Def{n, T, v, o}), j), Re.Spec(rest, j), spec_add(rest, n, T, v, o, j, h))

def add_has(ds: Defs(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +j: Name(), +h: K.Yes(Sd.Name.is_eq(n, j))) -> K.Yes(Th.Names.has(Ks(Sl.Defs.add(ds, Bk.Def{n, T, v, o})), j)):
  match ds:
    case Nil{}:
      Bo.or.l(Sd.Name.is_eq(n, j), False{}, h)
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      Bo.or.r(Sd.Name.is_eq(k, j), Th.Names.has(Ks(Sl.Defs.add(rest, Bk.Def{n, T, v, o})), j), add_has(rest, n, T, v, o, j, h))

def cost_up(b: Bool, +js: Names(), +l: Nat, +l2: Nat, +ih: Re.LeP(l, l2)) -> Re.LeP(Re.Cost(b, js, l), 1n+Nat.add(Re.Len(js), l2)):
  match b:
    case True{}:
      K.le.succ(l, Nat.add(Re.Len(js), l2), K.le.trans(l, l2, Nat.add(Re.Len(js), l2), ih, le_up(Re.Len(js), l2)))
    case False{}:
      K.le.mono(Re.Len(js), l, l2, ih)

def left_add(ds: Defs(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +out: Names(), +h: {Th.Names.has(out, n) == True{} : Bool}) -> Re.LeP(Re.Left(Sl.Defs.add(ds, Bk.Def{n, T, v, o}), out), L(ds)):
  match ds:
    case Nil{}:
      %Equal.sym(Bool, Th.Names.has(out, n), True{}, h) : Re.LeP(Re.Cost(_, Re.Ns(T, v), 0n), 0n)
      {==}
    case Con{Bk.Def{+k, +S, +u, _}, +rest}:
      cost_up(Th.Names.has(out, k), Re.Ns(S, u), Re.Left(Sl.Defs.add(rest, Bk.Def{n, T, v, o}), out), L(rest), left_add(rest, n, T, v, o, out, h))

# A shelf with its book
# ---------------------

type Ok<-x: Sh.Shelf, -ds: Defs()> is Data:
  Ok{t: Sh.Tree, at: Ats(), ix: Y.Index, by: Maybe<&2, Nm.Trie<Names()>>, e: {x == Sh.Shelf{t, at, ix, by} : Sh.Shelf}, ed: {Sh.Tree.defs(t, Nil{}) == ds : Defs()}, inv: Tr.Inv(t, Nil{}, at)}

def ended_is(y: Sh.Ended, +n: Name(), +at: Ats(), +ix: Y.Index, +by: Maybe<&2, Nm.Trie<Names()>>) -> {Sh.Shelf.ended(y, n, at, ix, by) == Sh.Shelf.at(Tr.Et(y), Sh.At.put(at, n, [Tr.Ew(y)]), ix, by, [n]) : Sh.Shelf}:
  match y:
    case Sh.Ended{_, _}:
      {==}

def end_book(+t: Sh.Tree, +ds0: Defs(), +d: Bk.Def, ed: {Sh.Tree.defs(t, Nil{}) == ds0 : Defs()}) -> {Sh.Tree.defs(Tr.Et(Sh.Tree.end(t, d)), Nil{}) == Sl.Defs.add(ds0, d) : Defs()}:
  -t1 = Sh.Tree.defs(Tr.Et(Sh.Tree.end(t, d)), Nil{})
  %ed : {t1 == Sl.Defs.add(_, d) : Defs()}
  %add_tree(t, Nil{}, d) : {t1 == _ : Defs()}
  Tr.end_defs(t, d, Nil{})

def EndAt(+t: Sh.Tree, +d: Bk.Def, +at: Ats()) -> Ats():
  Sh.At.put(at, Sh.Def.name(d), [Tr.Ew(Sh.Tree.end(t, d))])

def end_ways(+t: Sh.Tree, +d: Bk.Def, +at: Ats(), +inv: Tr.Inv(t, Nil{}, at)) -> Tr.Inv(Tr.Et(Sh.Tree.end(t, d)), Nil{}, EndAt(t, d, at)):
  +w = Tr.Ew(Sh.Tree.end(t, d))
  Tr.end_inv(t, d, Nil{}, EndAt(t, d, at), Tr.inv_ext(t, Nil{}, at, EndAt(t, d, at), Tr.ext_put(at, Sh.Def.name(d), [w]), inv), Tr.put_in(at, Sh.Def.name(d), [w], w, Tr.In.first{Nil{}, {==}}))

def shelf_ok_go(-x: Sh.Shelf, -ds0a: Defs(), p: Sp.Shelf.For<x, ds0a>, +ds: Defs(), +ea: {ds == ds0a : Defs()}) -> Ok<x, ds>:
  match p:
    case Sp.For.of{e}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.of(ds), (%Equal.sym(Defs(), ds, ds0a, ea) : {x == Sh.Shelf.of(_) : Sh.Shelf}; e)) : Ok<_, ds>
      Ok{Sh.Tree.of(ds), Sh.At.of(Sh.Tree.of(ds), Nil{}, Nm.Trie.empty{}), Y.Index.of(ds), None{}, {==}, Tr.tree_of(ds), Tr.of_inv(Sh.Tree.of(ds), Nil{}, Nm.Trie.empty{})}
    case Sp.For.with{+x0, +ds0, +cs, +new, p, _, _, ex, ed}:
      -t6 = Sh.Defs.with(ds0, cs, new)
      -t1 = Sh.Shelf.with(x0, cs, new)
      %Equal.sym(Sh.Shelf, x, t1, ex) : Ok<_, ds>
      %Equal.sym(Defs(), ds, t6, (%ed : {ds == _ : Defs()}; ea)) : Ok<t1, _>
      {\{Ok: +t => +at => +ix => +by => e2 => ed2 => +inv => (+w = Sh.Ways.of(Places(cs, new), at); +t2 = Sh.Tree.with(t, w, cs, new); +at2 = Sh.At.news(new, at, at); +t7 = Sh.Index.again(Fresh(cs, new), t2, at2, ix); %Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, by}, e2) : Ok<Sh.Shelf.with(_, cs, new), t6>; Ok{t2, at2, t7, Sh.By.with(by, Fresh(cs, new), t7), {==}, (%ed2 : {Sh.Tree.defs(t2, Nil{}) == Sh.Defs.with(_, cs, new) : Defs()}; tree_with(t, w, cs, new, Nil{}, Tr.fit(t, Nil{}, Places(cs, new), at, inv))), with_inv(t, w, cs, new, Nil{}, at, inv)}); \{}} : @h2: Ok<x0, ds0> -> Ok<t1, t6>}(shelf_ok_go(x0, ds0, p, ds0, {==}))
    case Sp.For.less{+x0, +ds0, +n, p, ex, ed}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.less(x0, n), ex) : Ok<_, ds>
      %Equal.sym(Defs(), ds, Less(ds0, n), (%ed : {ds == _ : Defs()}; ea)) : Ok<Sh.Shelf.less(x0, n), _>
      {\{Ok: +t3 => +at3 => \{Y.Index: +refs => +m => +by2 => e3 => ed3 => +inv2 => (+w2 = Sh.Ways.of([n], at3); +f = Tr.fit(t3, Nil{}, [n], at3, inv2); %Equal.sym(Sh.Shelf, x0, Sh.Shelf{t3, at3, Y.Index{refs, m}, by2}, e3) : Ok<Sh.Shelf.less(_, n), Less(ds0, n)>; Ok{Sh.Tree.less(t3, w2, n), AtLess(n, at3), Y.Index{Nm.Trie.set(Names(), n, None{}, refs), m}, by2, {==}, (%ed3 : {Sh.Tree.defs(Sh.Tree.less(t3, w2, n), Nil{}) == Less(_, n) : Defs()}; tree_less(t3, w2, n, Nil{}, f)), less_inv(t3, w2, n, Nil{}, at3, f, inv2)}); \{}}; \{}} : @h3: Ok<x0, ds0> -> Ok<Sh.Shelf.less(x0, n), Less(ds0, n)>}(shelf_ok_go(x0, ds0, p, ds0, {==}))
    case Sp.For.end{+x0, +ds0, +d, p, ex, ed}:
      -t8 = Sl.Defs.add(ds0, d)
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.end(x0, d), ex) : Ok<_, ds>
      %Equal.sym(Defs(), ds, t8, (%ed : {ds == _ : Defs()}; ea)) : Ok<Sh.Shelf.end(x0, d), _>
      {\{Ok: +t4 => +at4 => +ix2 => +by3 => e4 => ed4 => inv3 => (+y = Sh.Tree.end(t4, d); +n2 = Sh.Def.name(d); +x2 = Sh.Index.again([n2], Tr.Et(y), EndAt(t4, d, at4), ix2); %Equal.sym(Sh.Shelf, x0, Sh.Shelf{t4, at4, ix2, by3}, e4) : Ok<Sh.Shelf.end(_, d), t8>; %Equal.sym(Sh.Shelf, Sh.Shelf.ended(y, n2, at4, ix2, by3), Sh.Shelf.at(Tr.Et(y), EndAt(t4, d, at4), ix2, by3, [n2]), ended_is(y, n2, at4, ix2, by3)) : Ok<_, t8>; Ok{Tr.Et(y), EndAt(t4, d, at4), x2, Sh.By.with(by3, [n2], x2), {==}, end_book(t4, ds0, d, ed4), end_ways(t4, d, at4, inv3)}); \{}} : @h4: Ok<x0, ds0> -> Ok<Sh.Shelf.end(x0, d), t8>}(shelf_ok_go(x0, ds0, p, ds0, {==}))
    case Sp.For.users{+x0, p, ex}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.users(x0), ex) : Ok<_, ds>
      {\{Ok: +t5 => +at5 => +ix3 => +by4 => e5 => ed5 => inv4 => (%Equal.sym(Sh.Shelf, x0, Sh.Shelf{t5, at5, ix3, by4}, e5) : Ok<Sh.Shelf.users(_), ds>; Ok{t5, at5, ix3, Sh.Users.of(by4, ix3, u2 => Sl.Defs.names(Sh.Tree.defs(t5, Nil{}))), {==}, ed5, inv4}); \{}} : @h5: Ok<x0, ds> -> Ok<Sh.Shelf.users(x0), ds>}(shelf_ok_go(x0, ds0a, p, ds, ea))

def shelf_ok(-x: Sh.Shelf, +ds: Defs(), p: Sp.Shelf.For<x, ds>) -> Ok<x, ds>:
  shelf_ok_go(x, ds, p, ds, {==})

# the shelf gives the defs of the names, as the book has them
def take(-x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +ks: Names()) -> {Sh.Shelf.take(x, ks, V.Marks.of(ks)) == D.Defs.keep(ds, ks) : Defs()}:
  {\{Ok: +t => +at => ix => by => e => ed => inv => (%Equal.sym(Sh.Shelf, x, Sh.Shelf{t, at, ix, by}, e) : {Sh.Shelf.take(_, ks, V.Marks.of(ks)) == D.Defs.keep(ds, ks) : Defs()}; %ed : {Sh.Tree.take(t, Sh.Ways.of(ks, at), V.Marks.of(ks), Nil{}) == D.Defs.keep(_, ks) : Defs()}; %Equal.sym(Nm.Trie<Bool>, V.Marks.of(ks), Tr.Marks(ks), all_marks(ks)) : {Sh.Tree.take(t, Sh.Ways.of(ks, at), _, Nil{}) == D.Defs.keep(Sh.Tree.defs(t, Nil{}), ks) : Defs()}; Tr.tree_take(t, Sh.Ways.of(ks, at), ks, Nil{}, Tr.fit(t, Nil{}, ks, at, inv))); \{}} : @h2: Ok<x, ds> -> {Sh.Shelf.take(x, ks, V.Marks.of(ks)) == D.Defs.keep(ds, ks) : Defs()}}(shelf_ok(x, ds, p))

def ok_defs(-x: Sh.Shelf, -ds: Defs(), h: Ok<x, ds>) -> {Sh.Shelf.defs(x) == ds : Defs()}:
  match h:
    case Ok{+t, +at, +ix, +by, e, ed, _}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf{t, at, ix, by}, e) : {Sh.Shelf.defs(_) == ds : Defs()}
      ed

def defs(-x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>) -> {Sh.Shelf.defs(x) == ds : Defs()}:
  ok_defs(x, ds, shelf_ok(x, ds, p))

def index_with(-x0: Sh.Shelf, +ds0: Defs(), +cs: Choices(), +new: News(), h: Ok<x0, ds0>) -> {Sh.Shelf.x(Sh.Shelf.with(x0, cs, new)) == Again(Fresh(cs, new), Sh.Defs.with(ds0, cs, new), Sh.Shelf.x(x0)) : Y.Index}:
  match h:
    case Ok{+t, +at, +ix, +by, e, ed, +inv}:
      +w = Sh.Ways.of(Places(cs, new), at)
      +t2 = Sh.Tree.with(t, w, cs, new)
      %Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, by}, e) : {Sh.Shelf.x(Sh.Shelf.with(_, cs, new)) == Again(Fresh(cs, new), Sh.Defs.with(ds0, cs, new), Sh.Shelf.x(_)) : Y.Index}
      again_is(Fresh(cs, new), t2, Sh.At.news(new, at, at), Sh.Defs.with(ds0, cs, new), (%ed : {Sh.Tree.defs(t2, Nil{}) == Sh.Defs.with(_, cs, new) : Defs()}; tree_with(t, w, cs, new, Nil{}, Tr.fit(t, Nil{}, Places(cs, new), at, inv))), with_inv(t, w, cs, new, Nil{}, at, inv), ix)

def index_end(-x0: Sh.Shelf, +ds0: Defs(), +d: Bk.Def, h: Ok<x0, ds0>) -> {Sh.Shelf.x(Sh.Shelf.end(x0, d)) == Again([Sh.Def.name(d)], Sl.Defs.add(ds0, d), Sh.Shelf.x(x0)) : Y.Index}:
  match h:
    case Ok{+t, +at, +ix, +by, e, ed, +inv}:
      +y = Sh.Tree.end(t, d)
      +n = Sh.Def.name(d)
      %Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, by}, e) : {Sh.Shelf.x(Sh.Shelf.end(_, d)) == Again([n], Sl.Defs.add(ds0, d), Sh.Shelf.x(_)) : Y.Index}
      %Equal.sym(Sh.Shelf, Sh.Shelf.ended(y, n, at, ix, by), Sh.Shelf.at(Tr.Et(y), EndAt(t, d, at), ix, by, [n]), ended_is(y, n, at, ix, by)) : {Sh.Shelf.x(_) == Again([n], Sl.Defs.add(ds0, d), ix) : Y.Index}
      again_is([n], Tr.Et(y), EndAt(t, d, at), Sl.Defs.add(ds0, d), end_book(t, ds0, d, ed), end_ways(t, d, at, inv), ix)

def users_x(x: Sh.Shelf) -> {Sh.Shelf.x(Sh.Shelf.users(x)) == Sh.Shelf.x(x) : Y.Index}:
  match x:
    case Sh.Shelf{_, _, _, _}:
      {==}

def pick_if(b: Bool, +D0: Defs(), +ds0: Defs(), +j: Name(), t: K.Yes(b) -> K.Yes(Th.Names.has(Ks(D0), j)), f: K.No(b) -> {Re.Spec(D0, j) == Re.Spec(ds0, j) : Re.Found()}) -> {Pick(b, Spec2(D0, j, Some{Nil{}}), Re.Spec(ds0, j)) == Re.Spec(D0, j) : Re.Found()}:
  match b:
    case True{}:
      some_two(D0, j, t({==}))
    case False{}:
      Equal.sym(Re.Found(), Re.Spec(D0, j), Re.Spec(ds0, j), f({==}))

# the index of the shelf has for each name what the defs of this name name
def serves_go(-x: Sh.Shelf, -ds0a: Defs(), p: Sp.Shelf.For<x, ds0a>, +ds: Defs(), +ea: {ds == ds0a : Defs()}, +j: Name()) -> {At2(Sh.Shelf.x(x), j) == Re.Spec(ds, j) : Re.Found()}:
  match p:
    case Sp.For.of{e}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.of(ds), (%Equal.sym(Defs(), ds, ds0a, ea) : {x == Sh.Shelf.of(_) : Sh.Shelf}; e)) : {At2(Sh.Shelf.x(_), j) == Re.Spec(ds, j) : Re.Found()}
      %spec_two(ds, j) : {At2(Y.Index.of(ds), j) == _ : Re.Found()}
      (%Np.to.get(Names(), y3 => {y3 == None{} : Re.Found()}, j, Nm.Trie.empty{}, {==}) : {At2(Y.Index.of(ds), j) == Spec2(ds, j, _) : Re.Found()}; defs_get(ds, Y.Index{Nm.Trie.empty{}, 0n}, j))
    case Sp.For.with{+x0, +ds0, +cs, +new, +p, +hc, +hn, ex, ed}:
      +t3 = Sh.Shelf.x(x0)
      -t2 = Sh.Shelf.with(x0, cs, new)
      -t1 = K.Yes(Th.Names.has(Ks(Sh.Defs.with(ds0, cs, new)), j))
      +D0 = Sh.Defs.with(ds0, cs, new)
      +ks = Fresh(cs, new)
      %Equal.sym(Sh.Shelf, x, t2, ex) : {At2(Sh.Shelf.x(_), j) == Re.Spec(ds, j) : Re.Found()}
      %Equal.sym(Defs(), ds, D0, (%ed : {ds == _ : Defs()}; ea)) : {At2(Sh.Shelf.x(t2), j) == Re.Spec(_, j) : Re.Found()}
      %Equal.sym(Y.Index, Sh.Shelf.x(t2), Again(ks, D0, t3), index_with(x0, ds0, cs, new, shelf_ok(x0, ds0, p))) : {At2(_, j) == Re.Spec(D0, j) : Re.Found()}
      %Equal.sym(Re.Found(), At2(Again(ks, D0, t3), j), Pick(Th.Names.has(ks, j), Spec2(D0, j, Some{Nil{}}), At2(t3, j)), again_all(ks, D0, t3, j)) : {_ == Re.Spec(D0, j) : Re.Found()}
      %Equal.sym(Re.Found(), At2(t3, j), Re.Spec(ds0, j), serves_go(x0, ds0, p, ds0, {==}, j)) : {Pick(Th.Names.has(ks, j), Spec2(D0, j, Some{Nil{}}), _) == Re.Spec(D0, j) : Re.Found()}
      pick_if(Th.Names.has(ks, j), D0, ds0, j, y => By.bool(Th.Names.has(Sh.News.names(new), j), a => @h2: K.Yes(Bool.or(a, Th.Names.has(Sh.Choices.names(cs), j))) -> @f: (K.Yes(a) -> t1) -> t1, h2 => f => f(h2), h2 => f => with_has(ds0, cs, new, j, O.has_in(Sh.Choices.names(cs), Ks(ds0), j, hc, h2)))((%join_or(Sh.News.names(new), Sh.Choices.names(cs), j) : K.Yes(_); y))(y2 => {\{Put: k => hk => hp => puts_with(ds0, cs, new, k, j, hk, hp); \{}} : @x2: Put<Ks(ds0), new, j> -> t1}(put_at(new, Ks(ds0), j, hn, y2))), y => spec_with(ds0, cs, new, j, y))
    case Sp.For.less{+x0, +ds0, +n, p, ex, ed}:
      -t4 = At2(Sh.Shelf.x(Sh.Shelf.less(x0, n)), j)
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.less(x0, n), ex) : {At2(Sh.Shelf.x(_), j) == Re.Spec(ds, j) : Re.Found()}
      %Equal.sym(Defs(), ds, Less(ds0, n), (%ed : {ds == _ : Defs()}; ea)) : {t4 == Re.Spec(_, j) : Re.Found()}
      %Equal.sym(Re.Found(), Re.Spec(Less(ds0, n), j), Cut(Sd.Name.is_eq(n, j), Re.Spec(ds0, j)), spec_less(ds0, n, j)) : {t4 == _ : Re.Found()}
      %serves_go(x0, ds0, p, ds0, {==}, j) : {t4 == Cut(Sd.Name.is_eq(n, j), _) : Re.Found()}
      x_less(x0, n, j)
    case Sp.For.end{+x0, +ds0, Bk.Def{+n, +T, +v, +o}, +p, ex, ed}:
      +t5 = Sh.Shelf.x(x0)
      +d : Bk.Def = Bk.Def{n, T, v, o}
      +D0 = Sl.Defs.add(ds0, d)
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.end(x0, d), ex) : {At2(Sh.Shelf.x(_), j) == Re.Spec(ds, j) : Re.Found()}
      %Equal.sym(Defs(), ds, D0, (%ed : {ds == _ : Defs()}; ea)) : {At2(Sh.Shelf.x(Sh.Shelf.end(x0, d)), j) == Re.Spec(_, j) : Re.Found()}
      %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.end(x0, d)), Again([n], D0, t5), index_end(x0, ds0, d, shelf_ok(x0, ds0, p))) : {At2(_, j) == Re.Spec(D0, j) : Re.Found()}
      %Equal.sym(Re.Found(), At2(Again([n], D0, t5), j), Pick(Th.Names.has([n], j), Spec2(D0, j, Some{Nil{}}), At2(t5, j)), again_all([n], D0, t5, j)) : {_ == Re.Spec(D0, j) : Re.Found()}
      %Equal.sym(Re.Found(), At2(t5, j), Re.Spec(ds0, j), serves_go(x0, ds0, p, ds0, {==}, j)) : {Pick(Th.Names.has([n], j), Spec2(D0, j, Some{Nil{}}), _) == Re.Spec(D0, j) : Re.Found()}
      pick_if(Th.Names.has([n], j), D0, ds0, j, y => add_has(ds0, n, T, v, o, j, By.bool(Sd.Name.is_eq(n, j), b => @h: K.Yes(Bool.or(b, False{})) -> K.Yes(b), h => {==}, h => h)(y)), y => spec_add(ds0, n, T, v, o, j, K.or.l(Sd.Name.is_eq(n, j), False{}, y)))
    case Sp.For.users{+x0, p, ex}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.users(x0), ex) : {At2(Sh.Shelf.x(_), j) == Re.Spec(ds, j) : Re.Found()}
      %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.users(x0)), Sh.Shelf.x(x0), users_x(x0)) : {At2(_, j) == Re.Spec(ds, j) : Re.Found()}
      serves_go(x0, ds0a, p, ds, ea, j)

def serves(-x: Sh.Shelf, +ds: Defs(), p: Sp.Shelf.For<x, ds>, +j: Name()) -> {At2(Sh.Shelf.x(x), j) == Re.Spec(ds, j) : Re.Found()}:
  serves_go(x, ds, p, ds, {==}, j)

def n_less(x: Sh.Shelf, -n: Name()) -> {Re.Ix.n(Sh.Shelf.x(Sh.Shelf.less(x, n))) == Re.Ix.n(Sh.Shelf.x(x)) : Nat}:
  match x:
    case Sh.Shelf{_, _, Y.Index{_, _}, _}:
      {==}

# and it allows enough looks for all defs
def enough_go(-x: Sh.Shelf, -ds0a: Defs(), p: Sp.Shelf.For<x, ds0a>, +ds: Defs(), +ea: {ds == ds0a : Defs()}) -> Re.LeP(L(ds), Re.Ix.n(Sh.Shelf.x(x))):
  match p:
    case Sp.For.of{e}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.of(ds), Equal.trans(Sh.Shelf, x, Sh.Shelf.of(ds0a), Sh.Shelf.of(ds), e, Equal.cong(Defs(), Sh.Shelf, u => Sh.Shelf.of(u), ds0a, ds, Equal.sym(Defs(), ds, ds0a, ea)))) : Re.LeP(L(ds), Re.Ix.n(Sh.Shelf.x(_)))
      %Equal.sym(Nat, Re.Ix.n(Y.Index.of(ds)), Nat.add(L(ds), 0n), defs_n(ds, Y.Index{Nm.Trie.empty{}, 0n})) : Re.LeP(L(ds), _)
      K.le.add(L(ds), 0n)
    case Sp.For.with{+x0, +ds0, +cs, +new, +p, _, _, ex, ed}:
      +D0 = Sh.Defs.with(ds0, cs, new)
      +ks = Fresh(cs, new)
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.with(x0, cs, new), ex) : Re.LeP(L(ds), Re.Ix.n(Sh.Shelf.x(_)))
      %Equal.sym(Defs(), ds, D0, Equal.trans(Defs(), ds, ds0a, D0, ea, ed)) : Re.LeP(L(_), Re.Ix.n(Sh.Shelf.x(Sh.Shelf.with(x0, cs, new))))
      %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.with(x0, cs, new)), Again(ks, D0, Sh.Shelf.x(x0)), index_with(x0, ds0, cs, new, shelf_ok(x0, ds0, p))) : Re.LeP(L(D0), Re.Ix.n(_))
      again_n(ks, D0, Nil{}, Sh.Shelf.x(x0), K.le.trans(Re.Left(D0, Re.Join(ks, Nil{})), L(ds0), Re.Ix.n(Sh.Shelf.x(x0)),
        left_with(ds0, cs, new, Re.Join(ks, Nil{}), Re.in_join_l(Sh.Choices.names(cs), ks, Nil{}, Re.in_join_r(Sh.Choices.names(cs), Sh.News.names(new), Sh.Choices.names(cs), O.in_self(Sh.Choices.names(cs)))),
          Re.in_join_l(Sh.News.names(new), ks, Nil{}, Re.in_join_l(Sh.News.names(new), Sh.News.names(new), Sh.Choices.names(cs), O.in_self(Sh.News.names(new))))), enough_go(x0, ds0, p, ds0, {==})))
    case Sp.For.less{+x0, +ds0, +n, p, ex, ed}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.less(x0, n), ex) : Re.LeP(L(ds), Re.Ix.n(Sh.Shelf.x(_)))
      %Equal.sym(Defs(), ds, Less(ds0, n), Equal.trans(Defs(), ds, ds0a, Less(ds0, n), ea, ed)) : Re.LeP(L(_), Re.Ix.n(Sh.Shelf.x(Sh.Shelf.less(x0, n))))
      %Equal.sym(Nat, Re.Ix.n(Sh.Shelf.x(Sh.Shelf.less(x0, n))), Re.Ix.n(Sh.Shelf.x(x0)), n_less(x0, n)) : Re.LeP(L(Less(ds0, n)), _)
      K.le.trans(L(Less(ds0, n)), L(ds0), Re.Ix.n(Sh.Shelf.x(x0)), less_left(ds0, n), enough_go(x0, ds0, p, ds0, {==}))
    case Sp.For.end{+x0, +ds0, Bk.Def{+n, +T, +v, +o}, +p, ex, ed}:
      +d : Bk.Def = Bk.Def{n, T, v, o}
      +D0 = Sl.Defs.add(ds0, d)
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.end(x0, d), ex) : Re.LeP(L(ds), Re.Ix.n(Sh.Shelf.x(_)))
      %Equal.sym(Defs(), ds, D0, Equal.trans(Defs(), ds, ds0a, D0, ea, ed)) : Re.LeP(L(_), Re.Ix.n(Sh.Shelf.x(Sh.Shelf.end(x0, d))))
      %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.end(x0, d)), Again([n], D0, Sh.Shelf.x(x0)), index_end(x0, ds0, d, shelf_ok(x0, ds0, p))) : Re.LeP(L(D0), Re.Ix.n(_))
      again_n([n], D0, Nil{}, Sh.Shelf.x(x0), K.le.trans(Re.Left(D0, [n]), L(ds0), Re.Ix.n(Sh.Shelf.x(x0)), left_add(ds0, n, T, v, o, [n], (%Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Bool.or(_, False{}) == True{} : Bool}; {==})), enough_go(x0, ds0, p, ds0, {==})))
    case Sp.For.users{+x0, p, ex}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.users(x0), ex) : Re.LeP(L(ds), Re.Ix.n(Sh.Shelf.x(_)))
      %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.users(x0)), Sh.Shelf.x(x0), users_x(x0)) : Re.LeP(L(ds), Re.Ix.n(_))
      enough_go(x0, ds0a, p, ds, ea)

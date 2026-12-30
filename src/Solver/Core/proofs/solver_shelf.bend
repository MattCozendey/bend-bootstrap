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
import ./solver_names.bend as N
import ./solver_out.bend as O
import ./solver_reach.bend as Re
import ./shelf_tree.bend as Tr
import ./ctx.bend as Ctx

# The shelf has the book
# ======================
#
# A shelf that is made of a book, or changed from such a one by bodies and new defs, has the book (Ok). Its tree is in
# ./shelf_tree.bend.

def Way() -> Data:
  List<&2, Bool>

def Ats() -> Data:
  Nm.Trie<List<&2, List<&2, Bool>>>

# the set of names, as the solver makes it
def all_marks(ks: Ctx.Names()) -> {V.Marks.of(ks) == Tr.Marks(ks) : Nm.Trie<Bool>}:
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
def Places(+cs: Choices(), +new: News()) -> Ctx.Names():
  Re.Join(Sh.News.places(new), Sh.Choices.names(cs))

def or_no_l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def or_no_r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

def join_no_l(a: Ctx.Names(), +b: Ctx.Names(), +k: Ctx.Name(), +h: {Th.Names.has(Re.Join(a, b), k) == False{} : Bool}) -> {Th.Names.has(a, k) == False{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, or_no_l(Sd.Name.is_eq(j, k), Th.Names.has(Re.Join(rest, b), k), h)) : {Bool.or(_, Th.Names.has(rest, k)) == False{} : Bool}
      join_no_l(rest, b, k, or_no_r(Sd.Name.is_eq(j, k), Th.Names.has(Re.Join(rest, b), k), h))

def join_no_r(a: Ctx.Names(), +b: Ctx.Names(), +k: Ctx.Name(), +h: {Th.Names.has(Re.Join(a, b), k) == False{} : Bool}) -> {Th.Names.has(b, k) == False{} : Bool}:
  match a:
    case Nil{}:
      h
    case Con{+j, +rest}:
      join_no_r(rest, b, k, or_no_r(Sd.Name.is_eq(j, k), Th.Names.has(Re.Join(rest, b), k), h))

# a def of another name gets no new body
def choice_no(cs: Choices(), +k: Ctx.Name(), +v: Bk.Term, +h: {Th.Names.has(Sh.Choices.names(cs), k) == False{} : Bool}) -> {Sh.Choice.get(cs, k, v) == v : Bk.Term}:
  match cs:
    case Nil{}:
      {==}
    case Con{Sl.Choice{+j, +w}, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, or_no_l(Sd.Name.is_eq(j, k), Th.Names.has(Sh.Choices.names(rest), k), h)) : {D.World.body.if(_, w, Sh.Choice.get(rest, k, v)) == v : Bk.Term}
      choice_no(rest, k, v, or_no_r(Sd.Name.is_eq(j, k), Th.Names.has(Sh.Choices.names(rest), k), h))

# and no new def before it
def news_no(new: News(), +k: Ctx.Name(), +r: Ctx.Defs(), +h: {Th.Names.has(Sh.News.places(new), k) == False{} : Bool}) -> {Sh.News.put(new, k, r) == r : Ctx.Defs()}:
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{+d, +j}, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, or_no_l(Sd.Name.is_eq(j, k), Th.Names.has(Sh.News.places(rest), k), h)) : {Sh.News.put.if(_, d, Sh.News.put(rest, k, r)) == r : Ctx.Defs()}
      news_no(rest, k, r, or_no_r(Sd.Name.is_eq(j, k), Th.Names.has(Sh.News.places(rest), k), h))

def put_app_if(b: Bool, -d: Bk.Def, -x: Ctx.Defs(), -m: Ctx.Defs(), -y: Ctx.Defs(), h: {Tr.Onto(x, m) == y : Ctx.Defs()}) -> {Tr.Onto(Sh.News.put.if(b, d, x), m) == Sh.News.put.if(b, d, y) : Ctx.Defs()}:
  match b:
    case True{}:
      Equal.cong(Ctx.Defs(), Ctx.Defs(), z => Con{d, z}, Tr.Onto(x, m), y, h)
    case False{}:
      h

def put_app(new: News(), +k: Ctx.Name(), +x: Ctx.Defs(), +m: Ctx.Defs()) -> {Tr.Onto(Sh.News.put(new, k, x), m) == Sh.News.put(new, k, Tr.Onto(x, m)) : Ctx.Defs()}:
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{+d, +j}, +rest}:
      put_app_if(Sd.Name.is_eq(j, k), d, Sh.News.put(rest, k, x), m, Sh.News.put(rest, k, Tr.Onto(x, m)), put_app(rest, k, x, m))

def with_app(ds: Ctx.Defs(), +cs: Choices(), +new: News(), +m: Ctx.Defs()) -> {Tr.Onto(Sh.Defs.with(ds, cs, new), Sh.Defs.with(m, cs, new)) == Sh.Defs.with(Tr.Onto(ds, m), cs, new) : Ctx.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +d = {Bk.Def{k, T, Sh.Choice.get(cs, k, v), o} : Bk.Def}
      Equal.trans(Ctx.Defs(), Tr.Onto(Sh.News.put(new, k, Con{d, Sh.Defs.with(rest, cs, new)}), Sh.Defs.with(m, cs, new)), Sh.News.put(new, k, Con{d, Tr.Onto(Sh.Defs.with(rest, cs, new), Sh.Defs.with(m, cs, new))}), Sh.News.put(new, k, Con{d, Sh.Defs.with(Tr.Onto(rest, m), cs, new)}),
        put_app(new, k, Con{d, Sh.Defs.with(rest, cs, new)}, Sh.Defs.with(m, cs, new)),
        Equal.cong(Ctx.Defs(), Ctx.Defs(), z => Sh.News.put(new, k, Con{d, z}), Tr.Onto(Sh.Defs.with(rest, cs, new), Sh.Defs.with(m, cs, new)), Sh.Defs.with(Tr.Onto(rest, m), cs, new), with_app(rest, cs, new, m)))

def with_none(ds: Ctx.Defs(), +cs: Choices(), +new: News(), +m: Ctx.Defs(), +h: {Tr.NoneIn(ds, Places(cs, new)) == True{} : Bool}) -> {Tr.Onto(ds, Sh.Defs.with(m, cs, new)) == Sh.Defs.with(Tr.Onto(ds, m), cs, new) : Ctx.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +hk = Ctx.not_true(Th.Names.has(Places(cs, new), k), K.and.l(Bool.not(Th.Names.has(Places(cs, new), k)), Tr.NoneIn(rest, Places(cs, new)), h))
      %Equal.sym(Bk.Term, Sh.Choice.get(cs, k, v), v, choice_no(cs, k, v, join_no_r(Sh.News.places(new), Sh.Choices.names(cs), k, hk))) : {Con{Bk.Def{k, T, v, o}, Tr.Onto(rest, Sh.Defs.with(m, cs, new))} == Sh.News.put(new, k, Con{Bk.Def{k, T, _, o}, Sh.Defs.with(Tr.Onto(rest, m), cs, new)}) : Ctx.Defs()}
      %Equal.sym(Ctx.Defs(), Sh.News.put(new, k, Con{Bk.Def{k, T, v, o}, Sh.Defs.with(Tr.Onto(rest, m), cs, new)}), Con{Bk.Def{k, T, v, o}, Sh.Defs.with(Tr.Onto(rest, m), cs, new)}, news_no(new, k, Con{Bk.Def{k, T, v, o}, Sh.Defs.with(Tr.Onto(rest, m), cs, new)}, join_no_l(Sh.News.places(new), Sh.Choices.names(cs), k, hk))) :
        {Con{Bk.Def{k, T, v, o}, Tr.Onto(rest, Sh.Defs.with(m, cs, new))} == _ : Ctx.Defs()}
      Equal.cong(Ctx.Defs(), Ctx.Defs(), z => Con{Bk.Def{k, T, v, o}, z}, Tr.Onto(rest, Sh.Defs.with(m, cs, new)), Sh.Defs.with(Tr.Onto(rest, m), cs, new), with_none(rest, cs, new, m, K.and.r(Bool.not(Th.Names.has(Places(cs, new), k)), Tr.NoneIn(rest, Places(cs, new)), h)))

def with_no_tree(t: Sh.Tree, +cs: Choices(), +new: News(), +m: Ctx.Defs(), h: Tr.Fit(t, Sh.Ways.none{}, Places(cs, new))) -> {Sh.Tree.defs(t, Sh.Defs.with(m, cs, new)) == Sh.Defs.with(Sh.Tree.defs(t, m), cs, new) : Ctx.Defs()}:
  match t h:
    case Sh.Tree.leaf{ds} h:
      with_none(ds, cs, new, m, h)
    case Sh.Tree.node{+l, +r} Tuple{a, b}:
      Tr.take_two(Sh.Tree.defs(r, Sh.Defs.with(m, cs, new)), Sh.Defs.with(Sh.Tree.defs(r, m), cs, new), Sh.Defs.with(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), cs, new), x => Sh.Tree.defs(l, x), with_no_tree(r, cs, new, m, b), with_no_tree(l, cs, new, Sh.Tree.defs(r, m), a))

def tree_with(t: Sh.Tree, w: Sh.Ways, +cs: Choices(), +new: News(), +m: Ctx.Defs(), h: Tr.Fit(t, w, Places(cs, new))) -> {Sh.Tree.defs(Sh.Tree.with(t, w, cs, new), Sh.Defs.with(m, cs, new)) == Sh.Defs.with(Sh.Tree.defs(t, m), cs, new) : Ctx.Defs()}:
  match t w h:
    case t Sh.Ways.none{} h:
      with_no_tree(t, cs, new, m, h)
    case Sh.Tree.leaf{ds} Sh.Ways.here{} _:
      with_app(ds, cs, new, m)
    case Sh.Tree.leaf{ds} Sh.Ways.node{_, _} _:
      with_app(ds, cs, new, m)
    case Sh.Tree.node{+l, +r} Sh.Ways.here{} Tuple{a, b}:
      Tr.take_two(Sh.Tree.defs(Sh.Tree.with(r, Sh.Ways.here{}, cs, new), Sh.Defs.with(m, cs, new)), Sh.Defs.with(Sh.Tree.defs(r, m), cs, new), Sh.Defs.with(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), cs, new), x => Sh.Tree.defs(Sh.Tree.with(l, Sh.Ways.here{}, cs, new), x),
        tree_with(r, Sh.Ways.here{}, cs, new, m, b), tree_with(l, Sh.Ways.here{}, cs, new, Sh.Tree.defs(r, m), a))
    case Sh.Tree.node{+l, +r} Sh.Ways.node{+u, +v} Tuple{a, b}:
      Tr.take_two(Sh.Tree.defs(Sh.Tree.with(r, v, cs, new), Sh.Defs.with(m, cs, new)), Sh.Defs.with(Sh.Tree.defs(r, m), cs, new), Sh.Defs.with(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), cs, new), x => Sh.Tree.defs(Sh.Tree.with(l, u, cs, new), x),
        tree_with(r, v, cs, new, m, b), tree_with(l, u, cs, new, Sh.Tree.defs(r, m), a))

# The ways of the new tree
# ------------------------

def put_all_if(b: Bool, +d: Bk.Def, -r: Ctx.Defs(), +old: Ats(), +at: Ats(), +at2: Ats(), +j: Ctx.Name(), +k: Ctx.Name(), +p: Way(), e: {Sd.Name.is_eq(j, k) == b : Bool}, x: Tr.Ext<Sh.At.put(at, Sh.Def.name(d), Sh.At.get(old, j)), at2>, +i: Tr.In<Sh.At.get(old, k), p>, h: Tr.AllIn(r, at2, p)) -> Tr.AllIn(Sh.News.put.if(b, d, r), at2, p):
  match b:
    case True{}:
      (Tr.ext_in(Sh.At.put(at, Sh.Def.name(d), Sh.At.get(old, j)), at2, Sh.Def.name(d), p, x, Tr.put_in(at, Sh.Def.name(d), Sh.At.get(old, j), p, (%Equal.sym(Ctx.Name(), j, k, Np.name.eq(j, k, e)) : Tr.In<Sh.At.get(old, _), p>; i))), h)
    case False{}:
      h

def put_all(new: News(), +k: Ctx.Name(), +r: Ctx.Defs(), +old: Ats(), +at: Ats(), +p: Way(), +i: Tr.In<Sh.At.get(old, k), p>, h: Tr.AllIn(r, Sh.At.news(new, old, at), p)) -> Tr.AllIn(Sh.News.put(new, k, r), Sh.At.news(new, old, at), p):
  match new:
    case Nil{}:
      h
    case Con{Sh.New{+d, +j}, +rest}:
      +mid = Sh.At.put(at, Sh.Def.name(d), Sh.At.get(old, j))
      put_all_if(Sd.Name.is_eq(j, k), d, Sh.News.put(rest, k, r), old, at, Sh.At.news(rest, old, mid), j, k, p, {==}, Tr.ext_news(rest, old, mid), i, put_all(rest, k, r, old, mid, p, i, h))

def with_all(ds: Ctx.Defs(), +cs: Choices(), +new: News(), +at: Ats(), +p: Way(), h: Tr.AllIn(ds, at, p)) -> Tr.AllIn(Sh.Defs.with(ds, cs, new), Sh.At.news(new, at, at), p):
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
      (with_inv(l, Sh.Ways.here{}, cs, new, Con{False{}, back}, at, a), with_inv(r, Sh.Ways.here{}, cs, new, Con{True{}, back}, at, b))
    case Sh.Tree.node{l, r} Sh.Ways.node{u, v} Tuple{a, b}:
      (with_inv(l, u, cs, new, Con{False{}, back}, at, a), with_inv(r, v, cs, new, Con{True{}, back}, at, b))

# The index
# ---------

# the names of the defs of the name k, before the ones that a table has
def Spec2(ds: Ctx.Defs(), +k: Ctx.Name(), m: Re.Found()) -> Re.Found():
  match ds:
    case Nil{}:
      m
    case Con{Bk.Def{+n, +T, +v, _}, rest}:
      Re.Spec.if(Sd.Name.is_eq(n, k), Re.Ns(T, v), Spec2(rest, k, m))

def At2(x: Y.Index, +k: Ctx.Name()) -> Re.Found():
  Nm.Trie.get(Ctx.Names(), k, Re.Ix.refs(x))

def defs_get(ds: Ctx.Defs(), +x: Y.Index, +k: Ctx.Name()) -> {At2(Y.Index.defs(ds, x), k) == Spec2(ds, k, At2(x, k)) : Re.Found()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      +mid = Y.Index.defs(rest, x)
      %Equal.sym(Ctx.Names(), Y.Def.refs(T, v), Re.Ns(T, v), Re.ns_is(T, v)) : {At2(Y.Index.put(n, _, mid), k) == Re.Spec.if(Sd.Name.is_eq(n, k), Re.Ns(T, v), Spec2(rest, k, At2(x, k))) : Re.Found()}
      %Equal.sym(Nm.Trie<List<&2, List<&2, Word(8n)>>>, Re.Ix.refs(Y.Index.put(n, Re.Ns(T, v), mid)), Nm.Trie.set(Ctx.Names(), n, Some{Re.Join(Re.Ns(T, v), Y.Refs.list(Nm.Trie.get(Ctx.Names(), n, Re.Ix.refs(mid))))}, Re.Ix.refs(mid)), Re.put_refs(mid, n, Re.Ns(T, v))) :
        {Nm.Trie.get(Ctx.Names(), k, _) == Re.Spec.if(Sd.Name.is_eq(n, k), Re.Ns(T, v), Spec2(rest, k, At2(x, k))) : Re.Found()}
      Re.spec_put(Sd.Name.is_eq(n, k), n, k, Re.Ns(T, v), Re.Ix.refs(mid), Spec2(rest, k, At2(x, k)), {==}, defs_get(rest, x, k))

def spec_two(ds: Ctx.Defs(), +k: Ctx.Name()) -> {Spec2(ds, k, None{}) == Re.Spec(ds, k) : Re.Found()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, _}, +rest}:
      Equal.cong(Re.Found(), Re.Found(), m => Re.Spec.if(Sd.Name.is_eq(n, k), Re.Ns(T, v), m), Spec2(rest, k, None{}), Re.Spec(rest, k), spec_two(rest, k))

def list_if(b: Bool, -js: Ctx.Names(), -m: Re.Found(), -m2: Re.Found(), h: {Y.Refs.list(m) == Y.Refs.list(m2) : Ctx.Names()}) -> {Y.Refs.list(Re.Spec.if(b, js, m)) == Y.Refs.list(Re.Spec.if(b, js, m2)) : Ctx.Names()}:
  match b:
    case True{}:
      Equal.cong(Ctx.Names(), Ctx.Names(), x => Re.Join(js, x), Y.Refs.list(m), Y.Refs.list(m2), h)
    case False{}:
      h

def list_two(ds: Ctx.Defs(), +k: Ctx.Name()) -> {Y.Refs.list(Spec2(ds, k, Some{Nil{}})) == Y.Refs.list(Re.Spec(ds, k)) : Ctx.Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, _}, +rest}:
      list_if(Sd.Name.is_eq(n, k), Re.Ns(T, v), Spec2(rest, k, Some{Nil{}}), Re.Spec(rest, k), list_two(rest, k))

def some_if(b: Bool, -js: Ctx.Names(), -m: Re.Found(), -m2: Re.Found(), -r: Bool, l: {Y.Refs.list(m) == Y.Refs.list(m2) : Ctx.Names()}, h: {Bool.or(b, r) == True{} : Bool}, go: {r == True{} : Bool} -> {m == m2 : Re.Found()}) -> {Re.Spec.if(b, js, m) == Re.Spec.if(b, js, m2) : Re.Found()}:
  match b:
    case True{}:
      Equal.cong(Ctx.Names(), Re.Found(), x => Some{Re.Join(js, x)}, Y.Refs.list(m), Y.Refs.list(m2), l)
    case False{}:
      go(h)

# a name that is emptied first has the same names after, when a def has it
def some_two(ds: Ctx.Defs(), +k: Ctx.Name(), h: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}) -> {Spec2(ds, k, Some{Nil{}}) == Re.Spec(ds, k) : Re.Found()}:
  match ds:
    case Nil{}:
      K.ff({Some{Nil{}} == None{} : Re.Found()}, h)
    case Con{Bk.Def{+n, +T, +v, _}, +rest}:
      some_if(Sd.Name.is_eq(n, k), Re.Ns(T, v), Spec2(rest, k, Some{Nil{}}), Re.Spec(rest, k), Th.Names.has(Sl.Defs.names(rest), k), list_two(rest, k), h, y => some_two(rest, k, y))

def Pick(b: Bool, x: Re.Found(), y: Re.Found()) -> Re.Found():
  match b:
    case True{}:
      x
    case False{}:
      y

def turn(+a: Ctx.Name(), +b: Ctx.Name(), h: {Sd.Name.is_eq(a, b) == False{} : Bool}) -> {Sd.Name.is_eq(b, a) == False{} : Bool}:
  Np.name.sym(a, b, h)

# the defs of one name change only its names
def one_if(a: Bool, b: Bool, +n: Ctx.Name(), +k: Ctx.Name(), +j: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Ctx.Defs(), +m: Re.Found(), +ea: {Sd.Name.is_eq(k, n) == a : Bool}, +eb: {Sd.Name.is_eq(k, j) == b : Bool}, ih: {Spec2(D.Defs.keep(rest, [k]), j, m) == Pick(b, Spec2(rest, j, m), m) : Re.Found()})
  -> {Spec2(D.Defs.keep.if(Bool.or(a, False{}), Bk.Def{n, T, v, o}, D.Defs.keep(rest, [k])), j, m) == Pick(b, Re.Spec.if(Sd.Name.is_eq(n, j), Re.Ns(T, v), Spec2(rest, j, m)), m) : Re.Found()}:
  match a b:
    case True{} True{}:
      Equal.cong(Re.Found(), Re.Found(), x => Re.Spec.if(Sd.Name.is_eq(n, j), Re.Ns(T, v), x), Spec2(D.Defs.keep(rest, [k]), j, m), Spec2(rest, j, m), ih)
    case True{} False{}:
      %Np.name.eq(k, n, ea) : {Re.Spec.if(Sd.Name.is_eq(_, j), Re.Ns(T, v), Spec2(D.Defs.keep(rest, [k]), j, m)) == m : Re.Found()}
      %Equal.sym(Bool, Sd.Name.is_eq(k, j), False{}, eb) : {Re.Spec.if(_, Re.Ns(T, v), Spec2(D.Defs.keep(rest, [k]), j, m)) == m : Re.Found()}
      ih
    case False{} True{}:
      %Np.name.eq(k, j, eb) : {Spec2(D.Defs.keep(rest, [k]), _, m) == Re.Spec.if(Sd.Name.is_eq(n, _), Re.Ns(T, v), Spec2(rest, _, m)) : Re.Found()}
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, turn(k, n, ea)) : {Spec2(D.Defs.keep(rest, [k]), k, m) == Re.Spec.if(_, Re.Ns(T, v), Spec2(rest, k, m)) : Re.Found()}
      (%Equal.sym(Ctx.Name(), k, j, Np.name.eq(k, j, eb)) : {Spec2(D.Defs.keep(rest, [k]), _, m) == Spec2(rest, _, m) : Re.Found()}; ih)
    case False{} False{}:
      ih

def pick_same(b: Bool, -m: Re.Found()) -> {m == Pick(b, m, m) : Re.Found()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def spec_one(ds: Ctx.Defs(), +k: Ctx.Name(), +j: Ctx.Name(), +m: Re.Found()) -> {Spec2(D.Defs.keep(ds, [k]), j, m) == Pick(Sd.Name.is_eq(k, j), Spec2(ds, j, m), m) : Re.Found()}:
  match ds:
    case Nil{}:
      pick_same(Sd.Name.is_eq(k, j), m)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      one_if(Sd.Name.is_eq(k, n), Sd.Name.is_eq(k, j), n, k, j, T, v, o, rest, m, {==}, {==}, spec_one(rest, k, j, m))

def drop_refs(+k: Ctx.Name(), x: Y.Index) -> {Re.Ix.refs(Y.Index.drop(k, x)) == Nm.Trie.set(Ctx.Names(), k, Some{Nil{}}, Re.Ix.refs(x)) : Nm.Trie<List<&2, List<&2, Word(8n)>>>}:
  match x:
    case Y.Index{_, _}:
      {==}

def again_if(b: Bool, +D0: Ctx.Defs(), +k: Ctx.Name(), +x: Y.Index, +j: Ctx.Name(), +e: {Sd.Name.is_eq(k, j) == b : Bool}) -> {Pick(b, Spec2(D0, j, At2(Y.Index.drop(k, x), j)), At2(Y.Index.drop(k, x), j)) == Pick(b, Spec2(D0, j, Some{Nil{}}), At2(x, j)) : Re.Found()}:
  match b:
    case True{}:
      %Np.name.eq(k, j, e) : {Spec2(D0, _, At2(Y.Index.drop(k, x), _)) == Spec2(D0, _, Some{Nil{}}) : Re.Found()}
      %Equal.sym(Nm.Trie<List<&2, List<&2, Word(8n)>>>, Re.Ix.refs(Y.Index.drop(k, x)), Nm.Trie.set(Ctx.Names(), k, Some{Nil{}}, Re.Ix.refs(x)), drop_refs(k, x)) : {Spec2(D0, k, Nm.Trie.get(Ctx.Names(), k, _)) == Spec2(D0, k, Some{Nil{}}) : Re.Found()}
      %Equal.sym(Re.Found(), Nm.Trie.get(Ctx.Names(), k, Nm.Trie.set(Ctx.Names(), k, Some{Nil{}}, Re.Ix.refs(x))), Some{Nil{}}, Np.get.same(Ctx.Names(), k, Some{Nil{}}, Re.Ix.refs(x))) : {Spec2(D0, k, _) == Spec2(D0, k, Some{Nil{}}) : Re.Found()}
      {==}
    case False{}:
      %Equal.sym(Nm.Trie<List<&2, List<&2, Word(8n)>>>, Re.Ix.refs(Y.Index.drop(k, x)), Nm.Trie.set(Ctx.Names(), k, Some{Nil{}}, Re.Ix.refs(x)), drop_refs(k, x)) : {Nm.Trie.get(Ctx.Names(), j, _) == At2(x, j) : Re.Found()}
      Np.get.other(Ctx.Names(), j, k, Some{Nil{}}, Re.Ix.refs(x), turn(k, j, e))

def again_one(+D0: Ctx.Defs(), +k: Ctx.Name(), +x: Y.Index, +j: Ctx.Name()) -> {At2(Y.Index.again(k, D.Defs.keep(D0, [k]), x), j) == Pick(Sd.Name.is_eq(k, j), Spec2(D0, j, Some{Nil{}}), At2(x, j)) : Re.Found()}:
  +m = At2(Y.Index.drop(k, x), j)
  Equal.trans(Re.Found(), At2(Y.Index.again(k, D.Defs.keep(D0, [k]), x), j), Spec2(D.Defs.keep(D0, [k]), j, m), Pick(Sd.Name.is_eq(k, j), Spec2(D0, j, Some{Nil{}}), At2(x, j)), defs_get(D.Defs.keep(D0, [k]), Y.Index.drop(k, x), j),
    Equal.trans(Re.Found(), Spec2(D.Defs.keep(D0, [k]), j, m), Pick(Sd.Name.is_eq(k, j), Spec2(D0, j, m), m), Pick(Sd.Name.is_eq(k, j), Spec2(D0, j, Some{Nil{}}), At2(x, j)), spec_one(D0, k, j, m), again_if(Sd.Name.is_eq(k, j), D0, k, x, j, {==})))

# Index.again with the defs of a book
def Again(ks: Ctx.Names(), +D0: Ctx.Defs(), x: Y.Index) -> Y.Index:
  match ks:
    case Nil{}:
      x
    case Con{+k, rest}:
      Again(rest, D0, Y.Index.again(k, D.Defs.keep(D0, [k]), x))

def pick_two(a: Bool, b: Bool, -s: Re.Found(), -m: Re.Found()) -> {Pick(b, s, Pick(a, s, m)) == Pick(Bool.or(a, b), s, m) : Re.Found()}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def again_all(ks: Ctx.Names(), +D0: Ctx.Defs(), +x: Y.Index, +j: Ctx.Name()) -> {At2(Again(ks, D0, x), j) == Pick(Th.Names.has(ks, j), Spec2(D0, j, Some{Nil{}}), At2(x, j)) : Re.Found()}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +x1 = Y.Index.again(k, D.Defs.keep(D0, [k]), x)
      %pick_two(Sd.Name.is_eq(k, j), Th.Names.has(rest, j), Spec2(D0, j, Some{Nil{}}), At2(x, j)) : {At2(Again(rest, D0, x1), j) == _ : Re.Found()}
      %again_one(D0, k, x, j) : {At2(Again(rest, D0, x1), j) == Pick(Th.Names.has(rest, j), Spec2(D0, j, Some{Nil{}}), _) : Re.Found()}
      again_all(rest, D0, x1, j)

# Index.again of the shelf takes the defs from the new tree
def again_is(ks: Ctx.Names(), +t: Sh.Tree, +at: Ats(), +D0: Ctx.Defs(), +ed: {Sh.Tree.defs(t, Nil{}) == D0 : Ctx.Defs()}, +inv: Tr.Inv(t, Nil{}, at), +x: Y.Index) -> {Sh.Index.again(ks, t, at, x) == Again(ks, D0, x) : Y.Index}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      %Equal.sym(Ctx.Defs(), Sh.Tree.take(t, Sh.Ways.of([k], at), V.Marks.of([k]), Nil{}), D.Defs.keep(D0, [k]),
        (%ed : {Sh.Tree.take(t, Sh.Ways.of([k], at), V.Marks.of([k]), Nil{}) == D.Defs.keep(_, [k]) : Ctx.Defs()}; Tr.tree_take(t, Sh.Ways.of([k], at), [k], Nil{}, Tr.fit(t, Nil{}, [k], at, inv)))) :
        {Sh.Index.again(rest, t, at, Y.Index.again(k, _, x)) == Again(rest, D0, Y.Index.again(k, D.Defs.keep(D0, [k]), x)) : Y.Index}
      again_is(rest, t, at, D0, ed, inv, Y.Index.again(k, D.Defs.keep(D0, [k]), x))

# The names of the new book
# -------------------------

def Ks(ds: Ctx.Defs()) -> Ctx.Names():
  Sl.Defs.names(ds)

def has_def(b: Bool, +d: Bk.Def, -r: Ctx.Defs(), +j: Ctx.Name(), h: {Th.Names.has(Ks(r), j) == True{} : Bool}) -> {Th.Names.has(Ks(Sh.News.put.if(b, d, r)), j) == True{} : Bool}:
  match b d:
    case True{} Bk.Def{+n, _, _, _}:
      O.or_right(Sd.Name.is_eq(n, j), Th.Names.has(Ks(r), j), h)
    case False{} _:
      h

def put_has(new: News(), +k: Ctx.Name(), +r: Ctx.Defs(), +j: Ctx.Name(), +h: {Th.Names.has(Ks(r), j) == True{} : Bool}) -> {Th.Names.has(Ks(Sh.News.put(new, k, r)), j) == True{} : Bool}:
  match new:
    case Nil{}:
      h
    case Con{Sh.New{+d, +i}, +rest}:
      has_def(Sd.Name.is_eq(i, k), d, Sh.News.put(rest, k, r), j, put_has(rest, k, r, j, h))

# what a book names it names with the changes too
def with_has(ds: Ctx.Defs(), +cs: Choices(), +new: News(), +j: Ctx.Name(), h: {Th.Names.has(Ks(ds), j) == True{} : Bool}) -> {Th.Names.has(Ks(Sh.Defs.with(ds, cs, new)), j) == True{} : Bool}:
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      put_has(new, k, Con{Bk.Def{k, T, Sh.Choice.get(cs, k, v), o}, Sh.Defs.with(rest, cs, new)}, j, Re.join_if(Sd.Name.is_eq(k, j), Th.Names.has(Ks(rest), j), Th.Names.has(Ks(Sh.Defs.with(rest, cs, new)), j), h, y => with_has(rest, cs, new, j, y)))

# some new def of the name j stands before the def k
def Puts(new: News(), +k: Ctx.Name(), +j: Ctx.Name()) -> Bool:
  match new:
    case Nil{}:
      False{}
    case Con{Sh.New{d, i}, rest}:
      Bool.or(Bool.and(Sd.Name.is_eq(i, k), Sd.Name.is_eq(Sh.Def.name(d), j)), Puts(rest, k, j))

def puts_if(a: Bool, b: Bool, -c: Bool, +d: Bk.Def, -r: Ctx.Defs(), +j: Ctx.Name(), eb: {Sd.Name.is_eq(Sh.Def.name(d), j) == b : Bool}, h: {Bool.or(Bool.and(a, b), c) == True{} : Bool}, go: {c == True{} : Bool} -> {Th.Names.has(Ks(r), j) == True{} : Bool})
  -> {Th.Names.has(Ks(Sh.News.put.if(a, d, r)), j) == True{} : Bool}:
  match a b d:
    case True{} True{} Bk.Def{+n, _, _, _}:
      N.or.l(Sd.Name.is_eq(n, j), Th.Names.has(Ks(r), j), eb)
    case True{} False{} Bk.Def{+n, _, _, _}:
      O.or_right(Sd.Name.is_eq(n, j), Th.Names.has(Ks(r), j), go(h))
    case False{} _ _:
      go(h)

def puts_put(new: News(), +k: Ctx.Name(), +r: Ctx.Defs(), +j: Ctx.Name(), h: {Puts(new, k, j) == True{} : Bool}) -> {Th.Names.has(Ks(Sh.News.put(new, k, r)), j) == True{} : Bool}:
  match new:
    case Nil{}:
      K.ff({Th.Names.has(Ks(r), j) == True{} : Bool}, h)
    case Con{Sh.New{+d, +i}, +rest}:
      puts_if(Sd.Name.is_eq(i, k), Sd.Name.is_eq(Sh.Def.name(d), j), Puts(rest, k, j), d, Sh.News.put(rest, k, r), j, {==}, h, y => puts_put(rest, k, r, j, y))

def puts_with_if(b: Bool, +n: Ctx.Name(), +k: Ctx.Name(), +j: Ctx.Name(), +new: News(), +x: Ctx.Defs(), -c: Bool, e: {Sd.Name.is_eq(n, k) == b : Bool}, hp: {Puts(new, k, j) == True{} : Bool}, h: {Bool.or(b, c) == True{} : Bool},
  go: {c == True{} : Bool} -> {Puts(new, k, j) == True{} : Bool} -> {Th.Names.has(Ks(x), j) == True{} : Bool}) -> {Th.Names.has(Ks(Sh.News.put(new, n, x)), j) == True{} : Bool}:
  match b:
    case True{}:
      puts_put(new, n, x, j, (%Equal.sym(Ctx.Name(), n, k, Np.name.eq(n, k, e)) : {Puts(new, _, j) == True{} : Bool}; hp))
    case False{}:
      put_has(new, n, x, j, go(h, hp))

def tail_has(-d: Bk.Def, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -r: Ctx.Defs(), +j: Ctx.Name(), e: {d == Bk.Def{n, T, v, o} : Bk.Def}, h: {Th.Names.has(Ks(r), j) == True{} : Bool}) -> {Th.Names.has(Ks(Con{d, r}), j) == True{} : Bool}:
  %Equal.sym(Bk.Def, d, Bk.Def{n, T, v, o}, e) : {Th.Names.has(Ks(Con{_, r}), j) == True{} : Bool}
  O.or_right(Sd.Name.is_eq(n, j), Th.Names.has(Ks(r), j), h)

def puts_with(ds: Ctx.Defs(), +cs: Choices(), +new: News(), +k: Ctx.Name(), +j: Ctx.Name(), h: {Th.Names.has(Ks(ds), k) == True{} : Bool}, hp: {Puts(new, k, j) == True{} : Bool}) -> {Th.Names.has(Ks(Sh.Defs.with(ds, cs, new)), j) == True{} : Bool}:
  match ds:
    case Nil{}:
      K.ff({Th.Names.has(Nil{}, j) == True{} : Bool}, h)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      puts_with_if(Sd.Name.is_eq(n, k), n, k, j, new, Con{Bk.Def{n, T, Sh.Choice.get(cs, n, v), o}, Sh.Defs.with(rest, cs, new)}, Th.Names.has(Ks(rest), k), {==}, hp, h,
        y => z => tail_has(Bk.Def{n, T, Sh.Choice.get(cs, n, v), o}, n, T, Sh.Choice.get(cs, n, v), o, Sh.Defs.with(rest, cs, new), j, {==}, puts_with(rest, cs, new, k, j, y, z)))

type Put<-ns: Ctx.Names(), -new: News(), -j: Ctx.Name()> is Data:
  Put{k: Ctx.Name(), hk: {Th.Names.has(ns, k) == True{} : Bool}, hp: {Puts(new, k, j) == True{} : Bool}}

def put_more(-ns: Ctx.Names(), +d: Bk.Def, +i: Ctx.Name(), +rest: News(), +j: Ctx.Name(), x: Put<ns, rest, j>) -> Put<ns, Con{Sh.New{d, i}, rest}, j>:
  match x:
    case Put{+k, hk, hp}:
      Put{k, hk, O.or_right(Bool.and(Sd.Name.is_eq(i, k), Sd.Name.is_eq(Sh.Def.name(d), j)), Puts(rest, k, j), hp)}

def put_if(b: Bool, -ns: Ctx.Names(), +d: Bk.Def, +i: Ctx.Name(), +rest: News(), +j: Ctx.Name(), eb: {Sd.Name.is_eq(Sh.Def.name(d), j) == b : Bool}, hi: {Th.Names.has(ns, i) == True{} : Bool}, h: {Bool.or(b, Th.Names.has(Sh.News.names(rest), j)) == True{} : Bool},
  go: {Th.Names.has(Sh.News.names(rest), j) == True{} : Bool} -> Put<ns, rest, j>) -> Put<ns, Con{Sh.New{d, i}, rest}, j>:
  match b:
    case True{}:
      Put{i, hi, N.or.l(Bool.and(Sd.Name.is_eq(i, i), Sd.Name.is_eq(Sh.Def.name(d), j)), Puts(rest, i, j), K.and.i(Sd.Name.is_eq(i, i), Sd.Name.is_eq(Sh.Def.name(d), j), Np.name.refl(i), eb))}
    case False{}:
      put_more(ns, d, i, rest, j, go(h))

def put_at(new: News(), +ns: Ctx.Names(), +j: Ctx.Name(), +hn: {Th.Names.within(Sh.News.places(new), ns) == True{} : Bool}, h: {Th.Names.has(Sh.News.names(new), j) == True{} : Bool}) -> Put<ns, new, j>:
  match new:
    case Nil{}:
      K.ff(Put<ns, Nil{}, j>, h)
    case Con{Sh.New{+d, +i}, +rest}:
      put_if(Sd.Name.is_eq(Sh.Def.name(d), j), ns, d, i, rest, j, {==}, K.and.l(Th.Names.has(ns, i), Th.Names.within(Sh.News.places(rest), ns), hn), h, y => put_at(rest, ns, j, K.and.r(Th.Names.has(ns, i), Th.Names.within(Sh.News.places(rest), ns), hn), y))

def put_with(+ds: Ctx.Defs(), +cs: Choices(), +new: News(), +j: Ctx.Name(), x: Put<Ks(ds), new, j>) -> {Th.Names.has(Ks(Sh.Defs.with(ds, cs, new)), j) == True{} : Bool}:
  match x:
    case Put{+k, hk, hp}:
      puts_with(ds, cs, new, k, j, hk, hp)

# the names of what changes in the index
def Fresh(+cs: Choices(), +new: News()) -> Ctx.Names():
  Re.Join(Sh.News.names(new), Sh.Choices.names(cs))

def either(a: Bool, -b: Bool, -c: Bool, h: {Bool.or(a, b) == True{} : Bool}, f: {a == True{} : Bool} -> {c == True{} : Bool}, g: {b == True{} : Bool} -> {c == True{} : Bool}) -> {c == True{} : Bool}:
  match a:
    case True{}:
      f(h)
    case False{}:
      g(h)

def or_three(a: Bool, -x: Bool, -b: Bool, -c: Bool, h: {x == Bool.or(b, c) : Bool}) -> {Bool.or(a, x) == Bool.or(Bool.or(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def join_or(a: Ctx.Names(), +b: Ctx.Names(), +k: Ctx.Name()) -> {Th.Names.has(Re.Join(a, b), k) == Bool.or(Th.Names.has(a, k), Th.Names.has(b, k)) : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      or_three(Sd.Name.is_eq(j, k), Th.Names.has(Re.Join(rest, b), k), Th.Names.has(rest, k), Th.Names.has(b, k), join_or(rest, b, k))

def fresh_in(+ds: Ctx.Defs(), +cs: Choices(), +new: News(), +hc: {Th.Names.within(Sh.Choices.names(cs), Ks(ds)) == True{} : Bool}, +hn: {Th.Names.within(Sh.News.places(new), Ks(ds)) == True{} : Bool}, +j: Ctx.Name(), h: {Th.Names.has(Fresh(cs, new), j) == True{} : Bool})
  -> {Th.Names.has(Ks(Sh.Defs.with(ds, cs, new)), j) == True{} : Bool}:
  either(Th.Names.has(Sh.News.names(new), j), Th.Names.has(Sh.Choices.names(cs), j), Th.Names.has(Ks(Sh.Defs.with(ds, cs, new)), j), (%join_or(Sh.News.names(new), Sh.Choices.names(cs), j) : {_ == True{} : Bool}; h),
    y => put_with(ds, cs, new, j, put_at(new, Ks(ds), j, hn, y)), y => with_has(ds, cs, new, j, O.has_in(Sh.Choices.names(cs), Ks(ds), j, hc, y)))

# What did not change
# -------------------

def spec_new_if(b: Bool, +d: Bk.Def, +r: Ctx.Defs(), +j: Ctx.Name(), e: {Sd.Name.is_eq(Sh.Def.name(d), j) == False{} : Bool}) -> {Re.Spec(Sh.News.put.if(b, d, r), j) == Re.Spec(r, j) : Re.Found()}:
  match b d:
    case True{} Bk.Def{+n, +T, +v, _}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, j), False{}, e) : {Re.Spec.if(_, Re.Ns(T, v), Re.Spec(r, j)) == Re.Spec(r, j) : Re.Found()}
      {==}
    case False{} _:
      {==}

def spec_put_no(new: News(), +k: Ctx.Name(), +r: Ctx.Defs(), +j: Ctx.Name(), +h: {Th.Names.has(Sh.News.names(new), j) == False{} : Bool}) -> {Re.Spec(Sh.News.put(new, k, r), j) == Re.Spec(r, j) : Re.Found()}:
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{+d, +i}, +rest}:
      Equal.trans(Re.Found(), Re.Spec(Sh.News.put.if(Sd.Name.is_eq(i, k), d, Sh.News.put(rest, k, r)), j), Re.Spec(Sh.News.put(rest, k, r), j), Re.Spec(r, j),
        spec_new_if(Sd.Name.is_eq(i, k), d, Sh.News.put(rest, k, r), j, or_no_l(Sd.Name.is_eq(Sh.Def.name(d), j), Th.Names.has(Sh.News.names(rest), j), h)), spec_put_no(rest, k, r, j, or_no_r(Sd.Name.is_eq(Sh.Def.name(d), j), Th.Names.has(Sh.News.names(rest), j), h)))

def spec_body(b: Bool, +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +cs: Choices(), +j: Ctx.Name(), -m: Re.Found(), -m2: Re.Found(), +e: {Sd.Name.is_eq(k, j) == b : Bool}, h: {Th.Names.has(Sh.Choices.names(cs), j) == False{} : Bool}, ih: {m == m2 : Re.Found()})
  -> {Re.Spec.if(b, Re.Ns(T, Sh.Choice.get(cs, k, v)), m) == Re.Spec.if(b, Re.Ns(T, v), m2) : Re.Found()}:
  match b:
    case True{}:
      %Equal.sym(Bk.Term, Sh.Choice.get(cs, k, v), v, choice_no(cs, k, v, (%Equal.sym(Ctx.Name(), k, j, Np.name.eq(k, j, e)) : {Th.Names.has(Sh.Choices.names(cs), _) == False{} : Bool}; h))) : {Re.Spec.if(True{}, Re.Ns(T, _), m) == Re.Spec.if(True{}, Re.Ns(T, v), m2) : Re.Found()}
      Equal.cong(Re.Found(), Re.Found(), x => Re.Spec.if(True{}, Re.Ns(T, v), x), m, m2, ih)
    case False{}:
      ih

def spec_with(ds: Ctx.Defs(), +cs: Choices(), +new: News(), +j: Ctx.Name(), +h: {Th.Names.has(Fresh(cs, new), j) == False{} : Bool}) -> {Re.Spec(Sh.Defs.with(ds, cs, new), j) == Re.Spec(ds, j) : Re.Found()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +r = {Con{Bk.Def{k, T, Sh.Choice.get(cs, k, v), o}, Sh.Defs.with(rest, cs, new)} : Ctx.Defs()}
      Equal.trans(Re.Found(), Re.Spec(Sh.News.put(new, k, r), j), Re.Spec(r, j), Re.Spec(Con{Bk.Def{k, T, v, o}, rest}, j), spec_put_no(new, k, r, j, join_no_l(Sh.News.names(new), Sh.Choices.names(cs), j, h)),
        spec_body(Sd.Name.is_eq(k, j), k, T, v, cs, j, Re.Spec(Sh.Defs.with(rest, cs, new), j), Re.Spec(rest, j), {==}, join_no_r(Sh.News.names(new), Sh.Choices.names(cs), j, h), spec_with(rest, cs, new, j, h)))

# The looks that the index allows
# -------------------------------

def L(ds: Ctx.Defs()) -> Nat:
  Re.Left(ds, Nil{})

def defs_n(ds: Ctx.Defs(), +x: Y.Index) -> {Re.Ix.n(Y.Index.defs(ds, x)) == Nat.add(L(ds), Re.Ix.n(x)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      +mid = Y.Index.defs(rest, x)
      +js = Re.Ns(T, v)
      %Equal.sym(Ctx.Names(), Y.Def.refs(T, v), js, Re.ns_is(T, v)) : {Re.Ix.n(Y.Index.put(n, _, mid)) == 1n+Nat.add(Nat.add(Re.Len(js), L(rest)), Re.Ix.n(x)) : Nat}
      %Equal.sym(Nat, Re.Ix.n(Y.Index.put(n, js, mid)), Nat.add(Re.Len(js), 1n+Re.Ix.n(mid)), Re.put_n(mid, n, js)) : {_ == 1n+Nat.add(Nat.add(Re.Len(js), L(rest)), Re.Ix.n(x)) : Nat}
      %Equal.sym(Nat, Re.Ix.n(mid), Nat.add(L(rest), Re.Ix.n(x)), defs_n(rest, x)) : {Nat.add(Re.Len(js), 1n+_) == 1n+Nat.add(Nat.add(Re.Len(js), L(rest)), Re.Ix.n(x)) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.add(Re.Len(js), L(rest)), Re.Ix.n(x)), Nat.add(Re.Len(js), Nat.add(L(rest), Re.Ix.n(x))), K.add.assoc(Re.Len(js), L(rest), Re.Ix.n(x))) : {Nat.add(Re.Len(js), 1n+Nat.add(L(rest), Re.Ix.n(x))) == 1n+_ : Nat}
      K.add.succ(Re.Len(js), Nat.add(L(rest), Re.Ix.n(x)))

def drop_n(+k: Ctx.Name(), x: Y.Index) -> {Re.Ix.n(Y.Index.drop(k, x)) == Re.Ix.n(x) : Nat}:
  match x:
    case Y.Index{_, _}:
      {==}

def one_n(+ds: Ctx.Defs(), +k: Ctx.Name(), +x: Y.Index) -> {Re.Ix.n(Y.Index.again(k, ds, x)) == Nat.add(L(ds), Re.Ix.n(x)) : Nat}:
  %drop_n(k, x) : {Re.Ix.n(Y.Index.again(k, ds, x)) == Nat.add(L(ds), _) : Nat}
  defs_n(ds, Y.Index.drop(k, x))

def le_up(a: Nat, +b: Nat) -> Re.LeP(b, Nat.add(a, b)):
  match a:
    case 0n:
      K.le.refl(b)
    case 1n++p:
      K.le.succ(b, Nat.add(p, b), le_up(p, b))

def two_cost(a: Bool, b: Bool, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Ctx.Defs(), +l: Nat, +l2: Nat, +ih: Re.LeP(l, Nat.add(L(kept), l2))) ->
  Re.LeP(Re.Cost(b, Re.Ns(T, v), l), Nat.add(L(D.Defs.keep.if(Bool.or(a, False{}), Bk.Def{n, T, v, o}, kept)), Re.Cost(Bool.or(a, b), Re.Ns(T, v), l2))):
  match a b:
    case True{} True{}:
      +js = Re.Ns(T, v)
      %Equal.sym(Nat, Nat.add(Nat.add(Re.Len(js), L(kept)), l2), Nat.add(Re.Len(js), Nat.add(L(kept), l2)), K.add.assoc(Re.Len(js), L(kept), l2)) : Re.LeP(l, 1n+_)
      K.le.succ(l, Nat.add(Re.Len(js), Nat.add(L(kept), l2)), K.le.trans(l, Nat.add(L(kept), l2), Nat.add(Re.Len(js), Nat.add(L(kept), l2)), ih, le_up(Re.Len(js), Nat.add(L(kept), l2))))
    case True{} False{}:
      +js = Re.Ns(T, v)
      %Equal.sym(Nat, Nat.add(Nat.add(Re.Len(js), L(kept)), l2), Nat.add(Re.Len(js), Nat.add(L(kept), l2)), K.add.assoc(Re.Len(js), L(kept), l2)) : Re.LeP(1n+Nat.add(Re.Len(js), l), 1n+_)
      K.le.mono(Re.Len(js), l, Nat.add(L(kept), l2), ih)
    case False{} True{}:
      ih
    case False{} False{}:
      +js = Re.Ns(T, v)
      %Equal.sym(Nat, Nat.add(L(kept), 1n+Nat.add(Re.Len(js), l2)), 1n+Nat.add(L(kept), Nat.add(Re.Len(js), l2)), K.add.succ(L(kept), Nat.add(Re.Len(js), l2))) : Re.LeP(1n+Nat.add(Re.Len(js), l), _)
      %Equal.sym(Nat, Nat.add(L(kept), Nat.add(Re.Len(js), l2)), Nat.add(Re.Len(js), Nat.add(L(kept), l2)), K.add.swap(Re.Len(js), L(kept), l2)) : Re.LeP(1n+Nat.add(Re.Len(js), l), 1n+_)
      K.le.mono(Re.Len(js), l, Nat.add(L(kept), l2), ih)

def left_two(ds: Ctx.Defs(), +k: Ctx.Name(), +out: Ctx.Names()) -> Re.LeP(Re.Left(ds, out), Nat.add(L(D.Defs.keep(ds, [k])), Re.Left(ds, Con{k, out}))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      two_cost(Sd.Name.is_eq(k, n), Th.Names.has(out, n), n, T, v, o, D.Defs.keep(rest, [k]), Re.Left(rest, out), Re.Left(rest, Con{k, out}), left_two(rest, k, out))

def again_n(ks: Ctx.Names(), +D0: Ctx.Defs(), +out: Ctx.Names(), +x: Y.Index, h: Re.LeP(Re.Left(D0, Re.Join(ks, out)), Re.Ix.n(x))) -> Re.LeP(Re.Left(D0, out), Re.Ix.n(Again(ks, D0, x))):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      +one = D.Defs.keep(D0, [k])
      +a = Re.Left(D0, Con{k, Re.Join(rest, out)})
      again_n(rest, D0, out, Y.Index.again(k, one, x), (%Equal.sym(Nat, Re.Ix.n(Y.Index.again(k, one, x)), Nat.add(L(one), Re.Ix.n(x)), one_n(one, k, x)) : Re.LeP(Re.Left(D0, Re.Join(rest, out)), _);
        K.le.trans(Re.Left(D0, Re.Join(rest, out)), Nat.add(L(one), a), Nat.add(L(one), Re.Ix.n(x)), left_two(D0, k, Re.Join(rest, out)), K.le.mono(L(one), a, Re.Ix.n(x), h))))

def new_cost(b: Bool, +d: Bk.Def, +r: Ctx.Defs(), +out: Ctx.Names(), e: {Th.Names.has(out, Sh.Def.name(d)) == True{} : Bool}) -> {Re.Left(Sh.News.put.if(b, d, r), out) == Re.Left(r, out) : Nat}:
  match b d:
    case True{} Bk.Def{+n, +T, +v, _}:
      %Equal.sym(Bool, Th.Names.has(out, n), True{}, e) : {Re.Cost(_, Re.Ns(T, v), Re.Left(r, out)) == Re.Left(r, out) : Nat}
      {==}
    case False{} _:
      {==}

def left_news(new: News(), +k: Ctx.Name(), +r: Ctx.Defs(), +out: Ctx.Names(), +h: O.In(Sh.News.names(new), out)) -> {Re.Left(Sh.News.put(new, k, r), out) == Re.Left(r, out) : Nat}:
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{+d, +i}, +rest}:
      Equal.trans(Nat, Re.Left(Sh.News.put.if(Sd.Name.is_eq(i, k), d, Sh.News.put(rest, k, r)), out), Re.Left(Sh.News.put(rest, k, r), out), Re.Left(r, out),
        new_cost(Sd.Name.is_eq(i, k), d, Sh.News.put(rest, k, r), out, K.and.l(Th.Names.has(out, Sh.Def.name(d)), Th.Names.within(Sh.News.names(rest), out), h)), left_news(rest, k, r, out, K.and.r(Th.Names.has(out, Sh.Def.name(d)), Th.Names.within(Sh.News.names(rest), out), h)))

def not_in(a: Bool, -b: Bool, e: {b == False{} : Bool}, go: {a == True{} : Bool} -> {b == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, go({==})), e))
    case False{}:
      {==}

def body_cost(b: Bool, +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +cs: Choices(), +out: Ctx.Names(), +l: Nat, +l2: Nat, +e: {Th.Names.has(out, k) == b : Bool}, +h: O.In(Sh.Choices.names(cs), out), +ih: Re.LeP(l, l2)) -> Re.LeP(Re.Cost(b, Re.Ns(T, Sh.Choice.get(cs, k, v)), l), 1n+Nat.add(Re.Len(Re.Ns(T, v)), l2)):
  match b:
    case True{}:
      K.le.succ(l, Nat.add(Re.Len(Re.Ns(T, v)), l2), K.le.trans(l, l2, Nat.add(Re.Len(Re.Ns(T, v)), l2), ih, le_up(Re.Len(Re.Ns(T, v)), l2)))
    case False{}:
      %Equal.sym(Bk.Term, Sh.Choice.get(cs, k, v), v, choice_no(cs, k, v, not_in(Th.Names.has(Sh.Choices.names(cs), k), Th.Names.has(out, k), e, y => O.has_in(Sh.Choices.names(cs), out, k, h, y)))) : Re.LeP(1n+Nat.add(Re.Len(Re.Ns(T, _)), l), 1n+Nat.add(Re.Len(Re.Ns(T, v)), l2))
      K.le.mono(Re.Len(Re.Ns(T, v)), l, l2, ih)

def left_with(ds: Ctx.Defs(), +cs: Choices(), +new: News(), +out: Ctx.Names(), +hc: O.In(Sh.Choices.names(cs), out), +hn: O.In(Sh.News.names(new), out)) -> Re.LeP(Re.Left(Sh.Defs.with(ds, cs, new), out), L(ds)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +r = {Con{Bk.Def{k, T, Sh.Choice.get(cs, k, v), o}, Sh.Defs.with(rest, cs, new)} : Ctx.Defs()}
      %Equal.sym(Nat, Re.Left(Sh.News.put(new, k, r), out), Re.Left(r, out), left_news(new, k, r, out, hn)) : Re.LeP(_, 1n+Nat.add(Re.Len(Re.Ns(T, v)), L(rest)))
      body_cost(Th.Names.has(out, k), k, T, v, cs, out, Re.Left(Sh.Defs.with(rest, cs, new), out), L(rest), {==}, hc, left_with(rest, cs, new, out, hc, hn))

# A def that goes
# ---------------

def Less(ds: Ctx.Defs(), +n: Ctx.Name()) -> Ctx.Defs():
  Sl.Defs.drop(ds, [n])

def less_app_if(b: Bool, +d: Bk.Def, -a: Ctx.Defs(), -m: Ctx.Defs(), -y: Ctx.Defs(), h: {Tr.Onto(a, m) == y : Ctx.Defs()}) -> {Tr.Onto(Sl.Defs.drop.if(b, d, a), m) == Sl.Defs.drop.if(b, d, y) : Ctx.Defs()}:
  match b:
    case True{}:
      h
    case False{}:
      Equal.cong(Ctx.Defs(), Ctx.Defs(), z => Con{d, z}, Tr.Onto(a, m), y, h)

def less_app(ds: Ctx.Defs(), +n: Ctx.Name(), +m: Ctx.Defs()) -> {Tr.Onto(Less(ds, n), Less(m, n)) == Less(Tr.Onto(ds, m), n) : Ctx.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      less_app_if(Th.Names.has([n], k), Bk.Def{k, T, v, o}, Less(rest, n), Less(m, n), Less(Tr.Onto(rest, m), n), less_app(rest, n, m))

def less_none(ds: Ctx.Defs(), +n: Ctx.Name(), +m: Ctx.Defs(), +h: {Tr.NoneIn(ds, [n]) == True{} : Bool}) -> {Tr.Onto(ds, Less(m, n)) == Less(Tr.Onto(ds, m), n) : Ctx.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %Equal.sym(Bool, Th.Names.has([n], k), False{}, Ctx.not_true(Th.Names.has([n], k), K.and.l(Bool.not(Th.Names.has([n], k)), Tr.NoneIn(rest, [n]), h))) : {Con{Bk.Def{k, T, v, o}, Tr.Onto(rest, Less(m, n))} == Sl.Defs.drop.if(_, Bk.Def{k, T, v, o}, Less(Tr.Onto(rest, m), n)) : Ctx.Defs()}
      Equal.cong(Ctx.Defs(), Ctx.Defs(), z => Con{Bk.Def{k, T, v, o}, z}, Tr.Onto(rest, Less(m, n)), Less(Tr.Onto(rest, m), n), less_none(rest, n, m, K.and.r(Bool.not(Th.Names.has([n], k)), Tr.NoneIn(rest, [n]), h)))

def less_no_tree(t: Sh.Tree, +n: Ctx.Name(), +m: Ctx.Defs(), h: Tr.Fit(t, Sh.Ways.none{}, [n])) -> {Sh.Tree.defs(t, Less(m, n)) == Less(Sh.Tree.defs(t, m), n) : Ctx.Defs()}:
  match t h:
    case Sh.Tree.leaf{ds} h:
      less_none(ds, n, m, h)
    case Sh.Tree.node{+l, +r} Tuple{a, b}:
      Tr.take_two(Sh.Tree.defs(r, Less(m, n)), Less(Sh.Tree.defs(r, m), n), Less(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), n), x => Sh.Tree.defs(l, x), less_no_tree(r, n, m, b), less_no_tree(l, n, Sh.Tree.defs(r, m), a))

def tree_less(t: Sh.Tree, w: Sh.Ways, +n: Ctx.Name(), +m: Ctx.Defs(), h: Tr.Fit(t, w, [n])) -> {Sh.Tree.defs(Sh.Tree.less(t, w, n), Less(m, n)) == Less(Sh.Tree.defs(t, m), n) : Ctx.Defs()}:
  match t w h:
    case t Sh.Ways.none{} h:
      less_no_tree(t, n, m, h)
    case Sh.Tree.leaf{ds} Sh.Ways.here{} _:
      less_app(ds, n, m)
    case Sh.Tree.leaf{ds} Sh.Ways.node{_, _} _:
      less_app(ds, n, m)
    case Sh.Tree.node{+l, +r} Sh.Ways.here{} Tuple{a, b}:
      Tr.take_two(Sh.Tree.defs(Sh.Tree.less(r, Sh.Ways.here{}, n), Less(m, n)), Less(Sh.Tree.defs(r, m), n), Less(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), n), x => Sh.Tree.defs(Sh.Tree.less(l, Sh.Ways.here{}, n), x),
        tree_less(r, Sh.Ways.here{}, n, m, b), tree_less(l, Sh.Ways.here{}, n, Sh.Tree.defs(r, m), a))
    case Sh.Tree.node{+l, +r} Sh.Ways.node{+u, +v} Tuple{a, b}:
      Tr.take_two(Sh.Tree.defs(Sh.Tree.less(r, v, n), Less(m, n)), Less(Sh.Tree.defs(r, m), n), Less(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), n), x => Sh.Tree.defs(Sh.Tree.less(l, u, n), x),
        tree_less(r, v, n, m, b), tree_less(l, u, n, Sh.Tree.defs(r, m), a))

# the ways of the other names stay
def AtLess(+n: Ctx.Name(), +at: Ats()) -> Ats():
  Nm.Trie.set(List<&2, List<&2, Bool>>, n, None{}, at)

def in_less(+n: Ctx.Name(), +at: Ats(), +k: Ctx.Name(), +p: Way(), ne: {Th.Names.has([n], k) == False{} : Bool}, i: Tr.In<Sh.At.get(at, k), p>) -> Tr.In<Sh.At.get(AtLess(n, at), k), p>:
  %Equal.sym(Maybe<&2, List<&2, Way()>>, Nm.Trie.get(List<&2, List<&2, Bool>>, k, AtLess(n, at)), Nm.Trie.get(List<&2, List<&2, Bool>>, k, at), Np.get.other(List<&2, List<&2, Bool>>, k, n, None{}, at, turn(n, k, or_no_l(Sd.Name.is_eq(n, k), False{}, ne)))) : Tr.In<Sh.At.list(_), p>
  i

def less_all_if(b: Bool, +d: Bk.Def, +n: Ctx.Name(), -r: Ctx.Defs(), +at: Ats(), +p: Way(), e: {Th.Names.has([n], Sh.Def.name(d)) == b : Bool}, i: Tr.In<Sh.At.get(at, Sh.Def.name(d)), p>, h: Tr.AllIn(r, AtLess(n, at), p)) -> Tr.AllIn(Sl.Defs.drop.if(b, d, r), AtLess(n, at), p):
  match b:
    case True{}:
      h
    case False{}:
      (in_less(n, at, Sh.Def.name(d), p, e, i), h)

def less_all(ds: Ctx.Defs(), +n: Ctx.Name(), +at: Ats(), +p: Way(), h: Tr.AllIn(ds, at, p)) -> Tr.AllIn(Less(ds, n), AtLess(n, at), p):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Tuple{i, more}:
      less_all_if(Th.Names.has([n], k), Bk.Def{k, T, v, o}, n, Less(rest, n), at, p, {==}, i, less_all(rest, n, at, p, more))

def none_all(ds: Ctx.Defs(), +n: Ctx.Name(), +at: Ats(), +p: Way(), +hn: {Tr.NoneIn(ds, [n]) == True{} : Bool}, h: Tr.AllIn(ds, at, p)) -> Tr.AllIn(ds, AtLess(n, at), p):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{+d, +rest} Tuple{i, more}:
      (in_less(n, at, Sh.Def.name(d), p, Ctx.not_true(Th.Names.has([n], Sh.Def.name(d)), K.and.l(Bool.not(Th.Names.has([n], Sh.Def.name(d))), Tr.NoneIn(rest, [n]), hn)), i),
        none_all(rest, n, at, p, K.and.r(Bool.not(Th.Names.has([n], Sh.Def.name(d))), Tr.NoneIn(rest, [n]), hn), more))

def none_inv(t: Sh.Tree, +n: Ctx.Name(), +back: Way(), +at: Ats(), f: Tr.Fit(t, Sh.Ways.none{}, [n]), h: Tr.Inv(t, back, at)) -> Tr.Inv(t, back, AtLess(n, at)):
  match t f h:
    case Sh.Tree.leaf{ds} f h:
      none_all(ds, n, at, Sh.Way.back(back, Nil{}), f, h)
    case Sh.Tree.node{l, r} Tuple{f, g} Tuple{a, b}:
      (none_inv(l, n, Con{False{}, back}, at, f, a), none_inv(r, n, Con{True{}, back}, at, g, b))

def less_inv(t: Sh.Tree, w: Sh.Ways, +n: Ctx.Name(), +back: Way(), +at: Ats(), f: Tr.Fit(t, w, [n]), h: Tr.Inv(t, back, at)) -> Tr.Inv(Sh.Tree.less(t, w, n), back, AtLess(n, at)):
  match t w f h:
    case t Sh.Ways.none{} f h:
      none_inv(t, n, back, at, f, h)
    case Sh.Tree.leaf{ds} Sh.Ways.here{} _ h:
      less_all(ds, n, at, Sh.Way.back(back, Nil{}), h)
    case Sh.Tree.leaf{ds} Sh.Ways.node{_, _} _ h:
      less_all(ds, n, at, Sh.Way.back(back, Nil{}), h)
    case Sh.Tree.node{l, r} Sh.Ways.here{} Tuple{f, g} Tuple{a, b}:
      (less_inv(l, Sh.Ways.here{}, n, Con{False{}, back}, at, f, a), less_inv(r, Sh.Ways.here{}, n, Con{True{}, back}, at, g, b))
    case Sh.Tree.node{l, r} Sh.Ways.node{u, v} Tuple{f, g} Tuple{a, b}:
      (less_inv(l, u, n, Con{False{}, back}, at, f, a), less_inv(r, v, n, Con{True{}, back}, at, g, b))

# what the other defs name stays
def Cut(b: Bool, m: Re.Found()) -> Re.Found():
  match b:
    case True{}:
      None{}
    case False{}:
      m

def cut_none(b: Bool) -> {None{} == Cut(b, None{}) : Re.Found()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cut_same(c: Bool, b: Bool, -js: Ctx.Names(), -m: Re.Found(), e: {b == c : Bool}) -> {Cut(c, m) == Cut(c, Re.Spec.if(b, js, m)) : Re.Found()}:
  match c b:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      K.ft({m == Some{Re.Join(js, Y.Refs.list(m))} : Re.Found()}, e)

def cut_out(c: Bool, b: Bool, -js: Ctx.Names(), -m: Re.Found(), no: {c == True{} : Bool} -> {b == False{} : Bool}) -> {Re.Spec.if(b, js, Cut(c, m)) == Cut(c, Re.Spec.if(b, js, m)) : Re.Found()}:
  match c b:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      K.ft({Some{Re.Join(js, Nil{})} == None{} : Re.Found()}, no({==}))

def spec_less_if(a: Bool, +n: Ctx.Name(), +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Ctx.Defs(), +j: Ctx.Name(), +ea: {Sd.Name.is_eq(n, k) == a : Bool}, ih: {Re.Spec(Less(rest, n), j) == Cut(Sd.Name.is_eq(n, j), Re.Spec(rest, j)) : Re.Found()}) ->
  {Re.Spec(Sl.Defs.drop.if(Bool.or(a, False{}), Bk.Def{k, T, v, o}, Less(rest, n)), j) == Cut(Sd.Name.is_eq(n, j), Re.Spec.if(Sd.Name.is_eq(k, j), Re.Ns(T, v), Re.Spec(rest, j))) : Re.Found()}:
  match a:
    case True{}:
      Equal.trans(Re.Found(), Re.Spec(Less(rest, n), j), Cut(Sd.Name.is_eq(n, j), Re.Spec(rest, j)), Cut(Sd.Name.is_eq(n, j), Re.Spec.if(Sd.Name.is_eq(k, j), Re.Ns(T, v), Re.Spec(rest, j))), ih,
        cut_same(Sd.Name.is_eq(n, j), Sd.Name.is_eq(k, j), Re.Ns(T, v), Re.Spec(rest, j), (%Np.name.eq(n, k, ea) : {Sd.Name.is_eq(_, j) == Sd.Name.is_eq(n, j) : Bool}; {==})))
    case False{}:
      %Equal.sym(Re.Found(), Re.Spec(Less(rest, n), j), Cut(Sd.Name.is_eq(n, j), Re.Spec(rest, j)), ih) : {Re.Spec.if(Sd.Name.is_eq(k, j), Re.Ns(T, v), _) == Cut(Sd.Name.is_eq(n, j), Re.Spec.if(Sd.Name.is_eq(k, j), Re.Ns(T, v), Re.Spec(rest, j))) : Re.Found()}
      cut_out(Sd.Name.is_eq(n, j), Sd.Name.is_eq(k, j), Re.Ns(T, v), Re.Spec(rest, j), y => (%Np.name.eq(n, j, y) : {Sd.Name.is_eq(k, _) == False{} : Bool}; turn(n, k, ea)))

def spec_less(ds: Ctx.Defs(), +n: Ctx.Name(), +j: Ctx.Name()) -> {Re.Spec(Less(ds, n), j) == Cut(Sd.Name.is_eq(n, j), Re.Spec(ds, j)) : Re.Found()}:
  match ds:
    case Nil{}:
      cut_none(Sd.Name.is_eq(n, j))
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      spec_less_if(Sd.Name.is_eq(n, k), n, k, T, v, o, rest, j, {==}, spec_less(rest, n, j))

def refs_less(b: Bool, +n: Ctx.Name(), +refs: Nm.Trie<Ctx.Names()>, +j: Ctx.Name(), +e: {Sd.Name.is_eq(n, j) == b : Bool}) -> {Nm.Trie.get(Ctx.Names(), j, Nm.Trie.set(Ctx.Names(), n, None{}, refs)) == Cut(b, Nm.Trie.get(Ctx.Names(), j, refs)) : Re.Found()}:
  match b:
    case True{}:
      %Np.name.eq(n, j, e) : {Nm.Trie.get(Ctx.Names(), _, Nm.Trie.set(Ctx.Names(), n, None{}, refs)) == None{} : Re.Found()}
      Np.get.same(Ctx.Names(), n, None{}, refs)
    case False{}:
      Np.get.other(Ctx.Names(), j, n, None{}, refs, turn(n, j, e))

def x_less(x: Sh.Shelf, +n: Ctx.Name(), +j: Ctx.Name()) -> {At2(Sh.Shelf.x(Sh.Shelf.less(x, n)), j) == Cut(Sd.Name.is_eq(n, j), At2(Sh.Shelf.x(x), j)) : Re.Found()}:
  match x:
    case Sh.Shelf{t, at, Y.Index{+refs, m}, by}:
      refs_less(Sd.Name.is_eq(n, j), n, refs, j, {==})

def n_less(x: Sh.Shelf, -n: Ctx.Name()) -> {Re.Ix.n(Sh.Shelf.x(Sh.Shelf.less(x, n))) == Re.Ix.n(Sh.Shelf.x(x)) : Nat}:
  match x:
    case Sh.Shelf{t, at, Y.Index{refs, m}, by}:
      {==}

def less_cost(b: Bool, +d: Bk.Def, +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Ctx.Defs(), +l: Nat, +ih: Re.LeP(L(r), l)) -> Re.LeP(L(Sl.Defs.drop.if(b, Bk.Def{k, T, v, o}, r)), 1n+Nat.add(Re.Len(Re.Ns(T, v)), l)):
  match b:
    case True{}:
      +js = Re.Ns(T, v)
      K.le.succ(L(r), Nat.add(Re.Len(js), l), K.le.trans(L(r), l, Nat.add(Re.Len(js), l), ih, le_up(Re.Len(js), l)))
    case False{}:
      K.le.mono(Re.Len(Re.Ns(T, v)), L(r), l, ih)

def less_left(ds: Ctx.Defs(), +n: Ctx.Name()) -> Re.LeP(L(Less(ds, n)), L(ds)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      less_cost(Th.Names.has([n], k), Bk.Def{k, T, v, o}, k, T, v, o, Less(rest, n), L(rest), less_left(rest, n))

# A def at the end
# ----------------

def add_app(ds: Ctx.Defs(), +m: Ctx.Defs(), +d: Bk.Def) -> {Tr.Onto(ds, Sl.Defs.add(m, d)) == Sl.Defs.add(Tr.Onto(ds, m), d) : Ctx.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Equal.cong(Ctx.Defs(), Ctx.Defs(), z => Con{e, z}, Tr.Onto(rest, Sl.Defs.add(m, d)), Sl.Defs.add(Tr.Onto(rest, m), d), add_app(rest, m, d))

def add_tree(t: Sh.Tree, +m: Ctx.Defs(), +d: Bk.Def) -> {Sh.Tree.defs(t, Sl.Defs.add(m, d)) == Sl.Defs.add(Sh.Tree.defs(t, m), d) : Ctx.Defs()}:
  match t:
    case Sh.Tree.leaf{ds}:
      add_app(ds, m, d)
    case Sh.Tree.node{+l, +r}:
      Tr.take_two(Sh.Tree.defs(r, Sl.Defs.add(m, d)), Sl.Defs.add(Sh.Tree.defs(r, m), d), Sl.Defs.add(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), d), x => Sh.Tree.defs(l, x), add_tree(r, m, d), add_tree(l, Sh.Tree.defs(r, m), d))

def spec_add(ds: Ctx.Defs(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +j: Ctx.Name(), +h: {Sd.Name.is_eq(n, j) == False{} : Bool}) -> {Re.Spec(Sl.Defs.add(ds, Bk.Def{n, T, v, o}), j) == Re.Spec(ds, j) : Re.Found()}:
  match ds:
    case Nil{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, j), False{}, h) : {Re.Spec.if(_, Re.Ns(T, v), None{}) == None{} : Re.Found()}
      {==}
    case Con{Bk.Def{+k, +S, +u, _}, +rest}:
      Equal.cong(Re.Found(), Re.Found(), m => Re.Spec.if(Sd.Name.is_eq(k, j), Re.Ns(S, u), m), Re.Spec(Sl.Defs.add(rest, Bk.Def{n, T, v, o}), j), Re.Spec(rest, j), spec_add(rest, n, T, v, o, j, h))

def add_has(ds: Ctx.Defs(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +j: Ctx.Name(), +h: {Sd.Name.is_eq(n, j) == True{} : Bool}) -> {Th.Names.has(Ks(Sl.Defs.add(ds, Bk.Def{n, T, v, o})), j) == True{} : Bool}:
  match ds:
    case Nil{}:
      Tr.or.l(Sd.Name.is_eq(n, j), False{}, h)
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      Tr.or.r(Sd.Name.is_eq(k, j), Th.Names.has(Ks(Sl.Defs.add(rest, Bk.Def{n, T, v, o})), j), add_has(rest, n, T, v, o, j, h))

def only_one(b: Bool, h: {Bool.or(b, False{}) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def cost_up(b: Bool, +js: Ctx.Names(), +l: Nat, +l2: Nat, +ih: Re.LeP(l, l2)) -> Re.LeP(Re.Cost(b, js, l), 1n+Nat.add(Re.Len(js), l2)):
  match b:
    case True{}:
      K.le.succ(l, Nat.add(Re.Len(js), l2), K.le.trans(l, l2, Nat.add(Re.Len(js), l2), ih, le_up(Re.Len(js), l2)))
    case False{}:
      K.le.mono(Re.Len(js), l, l2, ih)

def left_add(ds: Ctx.Defs(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +out: Ctx.Names(), +h: {Th.Names.has(out, n) == True{} : Bool}) -> Re.LeP(Re.Left(Sl.Defs.add(ds, Bk.Def{n, T, v, o}), out), L(ds)):
  match ds:
    case Nil{}:
      %Equal.sym(Bool, Th.Names.has(out, n), True{}, h) : Re.LeP(Re.Cost(_, Re.Ns(T, v), 0n), 0n)
      {==}
    case Con{Bk.Def{+k, +S, +u, _}, +rest}:
      cost_up(Th.Names.has(out, k), Re.Ns(S, u), Re.Left(Sl.Defs.add(rest, Bk.Def{n, T, v, o}), out), L(rest), left_add(rest, n, T, v, o, out, h))

def name_self(+n: Ctx.Name()) -> {Bool.or(Sd.Name.is_eq(n, n), False{}) == True{} : Bool}:
  Tr.or.l(Sd.Name.is_eq(n, n), False{}, Np.name.refl(n))

# A shelf with its book
# ---------------------

type Ok<-x: Sh.Shelf, -ds: Ctx.Defs()> is Data:
  Ok{t: Sh.Tree, at: Ats(), ix: Y.Index, by: Maybe<&2, Nm.Trie<Ctx.Names()>>, e: {x == Sh.Shelf{t, at, ix, by} : Sh.Shelf}, ed: {Sh.Tree.defs(t, Nil{}) == ds : Ctx.Defs()}, inv: Tr.Inv(t, Nil{}, at)}

def ok_with(-x0: Sh.Shelf, +ds0: Ctx.Defs(), +cs: Choices(), +new: News(), h: Ok<x0, ds0>) -> Ok<Sh.Shelf.with(x0, cs, new), Sh.Defs.with(ds0, cs, new)>:
  match h:
    case Ok{+t, +at, +ix, +by, e, ed, +inv}:
      +w = Sh.Ways.of(Places(cs, new), at)
      +t2 = Sh.Tree.with(t, w, cs, new)
      +at2 = Sh.At.news(new, at, at)
      %Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, by}, e) : Ok<Sh.Shelf.with(_, cs, new), Sh.Defs.with(ds0, cs, new)>
      Ok{t2, at2, Sh.Index.again(Fresh(cs, new), t2, at2, ix), Sh.By.with(by, Fresh(cs, new), Sh.Index.again(Fresh(cs, new), t2, at2, ix)), {==}, (%ed : {Sh.Tree.defs(t2, Nil{}) == Sh.Defs.with(_, cs, new) : Ctx.Defs()}; tree_with(t, w, cs, new, Nil{}, Tr.fit(t, Nil{}, Places(cs, new), at, inv))), with_inv(t, w, cs, new, Nil{}, at, inv)}

def ok_less(-x0: Sh.Shelf, +ds0: Ctx.Defs(), +n: Ctx.Name(), h: Ok<x0, ds0>) -> Ok<Sh.Shelf.less(x0, n), Less(ds0, n)>:
  match h:
    case Ok{+t, +at, Y.Index{+refs, +m}, +by, e, ed, +inv}:
      +w = Sh.Ways.of([n], at)
      +f = Tr.fit(t, Nil{}, [n], at, inv)
      %Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, Y.Index{refs, m}, by}, e) : Ok<Sh.Shelf.less(_, n), Less(ds0, n)>
      Ok{Sh.Tree.less(t, w, n), AtLess(n, at), Y.Index{Nm.Trie.set(Ctx.Names(), n, None{}, refs), m}, by, {==}, (%ed : {Sh.Tree.defs(Sh.Tree.less(t, w, n), Nil{}) == Less(_, n) : Ctx.Defs()}; tree_less(t, w, n, Nil{}, f)), less_inv(t, w, n, Nil{}, at, f, inv)}

def ended_is(y: Sh.Ended, +n: Ctx.Name(), +at: Ats(), +ix: Y.Index, +by: Maybe<&2, Nm.Trie<Ctx.Names()>>) -> {Sh.Shelf.ended(y, n, at, ix, by) == Sh.Shelf.at(Tr.Et(y), Sh.At.put(at, n, [Tr.Ew(y)]), ix, by, [n]) : Sh.Shelf}:
  match y:
    case Sh.Ended{t, way}:
      {==}

def end_book(+t: Sh.Tree, +ds0: Ctx.Defs(), +d: Bk.Def, ed: {Sh.Tree.defs(t, Nil{}) == ds0 : Ctx.Defs()}) -> {Sh.Tree.defs(Tr.Et(Sh.Tree.end(t, d)), Nil{}) == Sl.Defs.add(ds0, d) : Ctx.Defs()}:
  %ed : {Sh.Tree.defs(Tr.Et(Sh.Tree.end(t, d)), Nil{}) == Sl.Defs.add(_, d) : Ctx.Defs()}
  Equal.trans(Ctx.Defs(), Sh.Tree.defs(Tr.Et(Sh.Tree.end(t, d)), Nil{}), Sh.Tree.defs(t, [d]), Sl.Defs.add(Sh.Tree.defs(t, Nil{}), d), Tr.end_defs(t, d, Nil{}), add_tree(t, Nil{}, d))

def EndAt(+t: Sh.Tree, +d: Bk.Def, +at: Ats()) -> Ats():
  Sh.At.put(at, Sh.Def.name(d), [Tr.Ew(Sh.Tree.end(t, d))])

def end_ways(+t: Sh.Tree, +d: Bk.Def, +at: Ats(), +inv: Tr.Inv(t, Nil{}, at)) -> Tr.Inv(Tr.Et(Sh.Tree.end(t, d)), Nil{}, EndAt(t, d, at)):
  +w = Tr.Ew(Sh.Tree.end(t, d))
  Tr.end_inv(t, d, Nil{}, EndAt(t, d, at), Tr.inv_ext(t, Nil{}, at, EndAt(t, d, at), Tr.ext_put(at, Sh.Def.name(d), [w]), inv), Tr.put_in(at, Sh.Def.name(d), [w], w, Tr.In.first{Nil{}, {==}}))

def ok_end(-x0: Sh.Shelf, +ds0: Ctx.Defs(), +d: Bk.Def, h: Ok<x0, ds0>) -> Ok<Sh.Shelf.end(x0, d), Sl.Defs.add(ds0, d)>:
  match h:
    case Ok{+t, +at, +ix, +by, e, ed, +inv}:
      +y = Sh.Tree.end(t, d)
      +n = Sh.Def.name(d)
      +x2 = Sh.Index.again([n], Tr.Et(y), EndAt(t, d, at), ix)
      %Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, by}, e) : Ok<Sh.Shelf.end(_, d), Sl.Defs.add(ds0, d)>
      %Equal.sym(Sh.Shelf, Sh.Shelf.ended(y, n, at, ix, by), Sh.Shelf.at(Tr.Et(y), EndAt(t, d, at), ix, by, [n]), ended_is(y, n, at, ix, by)) : Ok<_, Sl.Defs.add(ds0, d)>
      Ok{Tr.Et(y), EndAt(t, d, at), x2, Sh.By.with(by, [n], x2), {==}, end_book(t, ds0, d, ed), end_ways(t, d, at, inv)}

def ok_users(-x0: Sh.Shelf, -ds: Ctx.Defs(), h: Ok<x0, ds>) -> Ok<Sh.Shelf.users(x0), ds>:
  match h:
    case Ok{+t, +at, +ix, +by, e, ed, inv}:
      %Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, by}, e) : Ok<Sh.Shelf.users(_), ds>
      Ok{t, at, ix, Sh.Users.of(by, ix, u => Sl.Defs.names(Sh.Tree.defs(t, Nil{}))), {==}, ed, inv}

def shelf_ok_go(-x: Sh.Shelf, -ds0a: Ctx.Defs(), p: Sp.Shelf.For<x, ds0a>, +ds: Ctx.Defs(), +ea: {ds == ds0a : Ctx.Defs()}) -> Ok<x, ds>:
  match p:
    case Sp.For.of{e}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.of(ds), Equal.trans(Sh.Shelf, x, Sh.Shelf.of(ds0a), Sh.Shelf.of(ds), e, Equal.cong(Ctx.Defs(), Sh.Shelf, u => Sh.Shelf.of(u), ds0a, ds, Equal.sym(Ctx.Defs(), ds, ds0a, ea)))) : Ok<_, ds>
      Ok{Sh.Tree.of(ds), Sh.At.of(Sh.Tree.of(ds), Nil{}, Nm.Trie.empty{}), Y.Index.of(ds), None{}, {==}, Tr.tree_of(ds), Tr.of_inv(Sh.Tree.of(ds), Nil{}, Nm.Trie.empty{})}
    case Sp.For.with{+x0, +ds0, +cs, +new, p, _, _, ex, ed}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.with(x0, cs, new), ex) : Ok<_, ds>
      %Equal.sym(Ctx.Defs(), ds, Sh.Defs.with(ds0, cs, new), Equal.trans(Ctx.Defs(), ds, ds0a, Sh.Defs.with(ds0, cs, new), ea, ed)) : Ok<Sh.Shelf.with(x0, cs, new), _>
      ok_with(x0, ds0, cs, new, shelf_ok_go(x0, ds0, p, ds0, {==}))
    case Sp.For.less{+x0, +ds0, +n, p, ex, ed}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.less(x0, n), ex) : Ok<_, ds>
      %Equal.sym(Ctx.Defs(), ds, Less(ds0, n), Equal.trans(Ctx.Defs(), ds, ds0a, Less(ds0, n), ea, ed)) : Ok<Sh.Shelf.less(x0, n), _>
      ok_less(x0, ds0, n, shelf_ok_go(x0, ds0, p, ds0, {==}))
    case Sp.For.end{+x0, +ds0, +d, p, ex, ed}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.end(x0, d), ex) : Ok<_, ds>
      %Equal.sym(Ctx.Defs(), ds, Sl.Defs.add(ds0, d), Equal.trans(Ctx.Defs(), ds, ds0a, Sl.Defs.add(ds0, d), ea, ed)) : Ok<Sh.Shelf.end(x0, d), _>
      ok_end(x0, ds0, d, shelf_ok_go(x0, ds0, p, ds0, {==}))
    case Sp.For.users{+x0, p, ex}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.users(x0), ex) : Ok<_, ds>
      ok_users(x0, ds, shelf_ok_go(x0, ds0a, p, ds, ea))

def shelf_ok(-x: Sh.Shelf, +ds: Ctx.Defs(), p: Sp.Shelf.For<x, ds>) -> Ok<x, ds>:
  shelf_ok_go(x, ds, p, ds, {==})

def ok_take(-x: Sh.Shelf, +ds: Ctx.Defs(), +ks: Ctx.Names(), h: Ok<x, ds>) -> {Sh.Shelf.take(x, ks, V.Marks.of(ks)) == D.Defs.keep(ds, ks) : Ctx.Defs()}:
  match h:
    case Ok{+t, +at, +ix, +by, e, ed, +inv}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf{t, at, ix, by}, e) : {Sh.Shelf.take(_, ks, V.Marks.of(ks)) == D.Defs.keep(ds, ks) : Ctx.Defs()}
      %ed : {Sh.Tree.take(t, Sh.Ways.of(ks, at), V.Marks.of(ks), Nil{}) == D.Defs.keep(_, ks) : Ctx.Defs()}
      %Equal.sym(Nm.Trie<Bool>, V.Marks.of(ks), Tr.Marks(ks), all_marks(ks)) : {Sh.Tree.take(t, Sh.Ways.of(ks, at), _, Nil{}) == D.Defs.keep(Sh.Tree.defs(t, Nil{}), ks) : Ctx.Defs()}
      Tr.tree_take(t, Sh.Ways.of(ks, at), ks, Nil{}, Tr.fit(t, Nil{}, ks, at, inv))

def ok_defs(-x: Sh.Shelf, -ds: Ctx.Defs(), h: Ok<x, ds>) -> {Sh.Shelf.defs(x) == ds : Ctx.Defs()}:
  match h:
    case Ok{+t, +at, +ix, +by, e, ed, _}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf{t, at, ix, by}, e) : {Sh.Shelf.defs(_) == ds : Ctx.Defs()}
      ed

# the shelf gives the defs of the names, as the book has them
def take(-x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>, +ks: Ctx.Names()) -> {Sh.Shelf.take(x, ks, V.Marks.of(ks)) == D.Defs.keep(ds, ks) : Ctx.Defs()}:
  ok_take(x, ds, ks, shelf_ok(x, ds, p))

def defs(-x: Sh.Shelf, +ds: Ctx.Defs(), +p: Sp.Shelf.For<x, ds>) -> {Sh.Shelf.defs(x) == ds : Ctx.Defs()}:
  ok_defs(x, ds, shelf_ok(x, ds, p))

def index_with(-x0: Sh.Shelf, +ds0: Ctx.Defs(), +cs: Choices(), +new: News(), h: Ok<x0, ds0>) -> {Sh.Shelf.x(Sh.Shelf.with(x0, cs, new)) == Again(Fresh(cs, new), Sh.Defs.with(ds0, cs, new), Sh.Shelf.x(x0)) : Y.Index}:
  match h:
    case Ok{+t, +at, +ix, +by, e, ed, +inv}:
      +w = Sh.Ways.of(Places(cs, new), at)
      +t2 = Sh.Tree.with(t, w, cs, new)
      %Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, by}, e) : {Sh.Shelf.x(Sh.Shelf.with(_, cs, new)) == Again(Fresh(cs, new), Sh.Defs.with(ds0, cs, new), Sh.Shelf.x(_)) : Y.Index}
      again_is(Fresh(cs, new), t2, Sh.At.news(new, at, at), Sh.Defs.with(ds0, cs, new), (%ed : {Sh.Tree.defs(t2, Nil{}) == Sh.Defs.with(_, cs, new) : Ctx.Defs()}; tree_with(t, w, cs, new, Nil{}, Tr.fit(t, Nil{}, Places(cs, new), at, inv))), with_inv(t, w, cs, new, Nil{}, at, inv), ix)

def index_end(-x0: Sh.Shelf, +ds0: Ctx.Defs(), +d: Bk.Def, h: Ok<x0, ds0>) -> {Sh.Shelf.x(Sh.Shelf.end(x0, d)) == Again([Sh.Def.name(d)], Sl.Defs.add(ds0, d), Sh.Shelf.x(x0)) : Y.Index}:
  match h:
    case Ok{+t, +at, +ix, +by, e, ed, +inv}:
      +y = Sh.Tree.end(t, d)
      +n = Sh.Def.name(d)
      %Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, by}, e) : {Sh.Shelf.x(Sh.Shelf.end(_, d)) == Again([n], Sl.Defs.add(ds0, d), Sh.Shelf.x(_)) : Y.Index}
      %Equal.sym(Sh.Shelf, Sh.Shelf.ended(y, n, at, ix, by), Sh.Shelf.at(Tr.Et(y), EndAt(t, d, at), ix, by, [n]), ended_is(y, n, at, ix, by)) : {Sh.Shelf.x(_) == Again([n], Sl.Defs.add(ds0, d), ix) : Y.Index}
      again_is([n], Tr.Et(y), EndAt(t, d, at), Sl.Defs.add(ds0, d), end_book(t, ds0, d, ed), end_ways(t, d, at, inv), ix)

def users_x(x: Sh.Shelf) -> {Sh.Shelf.x(Sh.Shelf.users(x)) == Sh.Shelf.x(x) : Y.Index}:
  match x:
    case Sh.Shelf{t, at, ix, by}:
      {==}

def pick_if(b: Bool, +D0: Ctx.Defs(), +ds0: Ctx.Defs(), +j: Ctx.Name(), t: {b == True{} : Bool} -> {Th.Names.has(Ks(D0), j) == True{} : Bool}, f: {b == False{} : Bool} -> {Re.Spec(D0, j) == Re.Spec(ds0, j) : Re.Found()}) -> {Pick(b, Spec2(D0, j, Some{Nil{}}), Re.Spec(ds0, j)) == Re.Spec(D0, j) : Re.Found()}:
  match b:
    case True{}:
      some_two(D0, j, t({==}))
    case False{}:
      Equal.sym(Re.Found(), Re.Spec(D0, j), Re.Spec(ds0, j), f({==}))

def empty_get(+j: Ctx.Name()) -> {Nm.Trie.get(Ctx.Names(), j, Nm.Trie.empty{}) == None{} : Re.Found()}:
  Np.to.get(Ctx.Names(), y => {y == None{} : Re.Found()}, j, Nm.Trie.empty{}, {==})

def of_get(+ds: Ctx.Defs(), +j: Ctx.Name()) -> {At2(Y.Index.of(ds), j) == Spec2(ds, j, None{}) : Re.Found()}:
  %empty_get(j) : {At2(Y.Index.of(ds), j) == Spec2(ds, j, _) : Re.Found()}
  defs_get(ds, Y.Index{Nm.Trie.empty{}, 0n}, j)

# the index of the shelf has for each name what the defs of this name name
def serves_go(-x: Sh.Shelf, -ds0a: Ctx.Defs(), p: Sp.Shelf.For<x, ds0a>, +ds: Ctx.Defs(), +ea: {ds == ds0a : Ctx.Defs()}, +j: Ctx.Name()) -> {At2(Sh.Shelf.x(x), j) == Re.Spec(ds, j) : Re.Found()}:
  match p:
    case Sp.For.of{e}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.of(ds), Equal.trans(Sh.Shelf, x, Sh.Shelf.of(ds0a), Sh.Shelf.of(ds), e, Equal.cong(Ctx.Defs(), Sh.Shelf, u => Sh.Shelf.of(u), ds0a, ds, Equal.sym(Ctx.Defs(), ds, ds0a, ea)))) : {At2(Sh.Shelf.x(_), j) == Re.Spec(ds, j) : Re.Found()}
      Equal.trans(Re.Found(), At2(Y.Index.of(ds), j), Spec2(ds, j, None{}), Re.Spec(ds, j), of_get(ds, j), spec_two(ds, j))
    case Sp.For.with{+x0, +ds0, +cs, +new, +p, +hc, +hn, ex, ed}:
      +D0 = Sh.Defs.with(ds0, cs, new)
      +ks = Fresh(cs, new)
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.with(x0, cs, new), ex) : {At2(Sh.Shelf.x(_), j) == Re.Spec(ds, j) : Re.Found()}
      %Equal.sym(Ctx.Defs(), ds, D0, Equal.trans(Ctx.Defs(), ds, ds0a, D0, ea, ed)) : {At2(Sh.Shelf.x(Sh.Shelf.with(x0, cs, new)), j) == Re.Spec(_, j) : Re.Found()}
      %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.with(x0, cs, new)), Again(ks, D0, Sh.Shelf.x(x0)), index_with(x0, ds0, cs, new, shelf_ok(x0, ds0, p))) : {At2(_, j) == Re.Spec(D0, j) : Re.Found()}
      %Equal.sym(Re.Found(), At2(Again(ks, D0, Sh.Shelf.x(x0)), j), Pick(Th.Names.has(ks, j), Spec2(D0, j, Some{Nil{}}), At2(Sh.Shelf.x(x0), j)), again_all(ks, D0, Sh.Shelf.x(x0), j)) : {_ == Re.Spec(D0, j) : Re.Found()}
      %Equal.sym(Re.Found(), At2(Sh.Shelf.x(x0), j), Re.Spec(ds0, j), serves_go(x0, ds0, p, ds0, {==}, j)) : {Pick(Th.Names.has(ks, j), Spec2(D0, j, Some{Nil{}}), _) == Re.Spec(D0, j) : Re.Found()}
      pick_if(Th.Names.has(ks, j), D0, ds0, j, y => fresh_in(ds0, cs, new, hc, hn, j, y), y => spec_with(ds0, cs, new, j, y))
    case Sp.For.less{+x0, +ds0, +n, p, ex, ed}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.less(x0, n), ex) : {At2(Sh.Shelf.x(_), j) == Re.Spec(ds, j) : Re.Found()}
      %Equal.sym(Ctx.Defs(), ds, Less(ds0, n), Equal.trans(Ctx.Defs(), ds, ds0a, Less(ds0, n), ea, ed)) : {At2(Sh.Shelf.x(Sh.Shelf.less(x0, n)), j) == Re.Spec(_, j) : Re.Found()}
      %Equal.sym(Re.Found(), Re.Spec(Less(ds0, n), j), Cut(Sd.Name.is_eq(n, j), Re.Spec(ds0, j)), spec_less(ds0, n, j)) : {At2(Sh.Shelf.x(Sh.Shelf.less(x0, n)), j) == _ : Re.Found()}
      %serves_go(x0, ds0, p, ds0, {==}, j) : {At2(Sh.Shelf.x(Sh.Shelf.less(x0, n)), j) == Cut(Sd.Name.is_eq(n, j), _) : Re.Found()}
      x_less(x0, n, j)
    case Sp.For.end{+x0, +ds0, Bk.Def{+n, +T, +v, +o}, +p, ex, ed}:
      +d : Bk.Def = Bk.Def{n, T, v, o}
      +D0 = Sl.Defs.add(ds0, d)
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.end(x0, d), ex) : {At2(Sh.Shelf.x(_), j) == Re.Spec(ds, j) : Re.Found()}
      %Equal.sym(Ctx.Defs(), ds, D0, Equal.trans(Ctx.Defs(), ds, ds0a, D0, ea, ed)) : {At2(Sh.Shelf.x(Sh.Shelf.end(x0, d)), j) == Re.Spec(_, j) : Re.Found()}
      %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.end(x0, d)), Again([n], D0, Sh.Shelf.x(x0)), index_end(x0, ds0, d, shelf_ok(x0, ds0, p))) : {At2(_, j) == Re.Spec(D0, j) : Re.Found()}
      %Equal.sym(Re.Found(), At2(Again([n], D0, Sh.Shelf.x(x0)), j), Pick(Th.Names.has([n], j), Spec2(D0, j, Some{Nil{}}), At2(Sh.Shelf.x(x0), j)), again_all([n], D0, Sh.Shelf.x(x0), j)) : {_ == Re.Spec(D0, j) : Re.Found()}
      %Equal.sym(Re.Found(), At2(Sh.Shelf.x(x0), j), Re.Spec(ds0, j), serves_go(x0, ds0, p, ds0, {==}, j)) : {Pick(Th.Names.has([n], j), Spec2(D0, j, Some{Nil{}}), _) == Re.Spec(D0, j) : Re.Found()}
      pick_if(Th.Names.has([n], j), D0, ds0, j, y => add_has(ds0, n, T, v, o, j, only_one(Sd.Name.is_eq(n, j), y)), y => spec_add(ds0, n, T, v, o, j, or_no_l(Sd.Name.is_eq(n, j), False{}, y)))
    case Sp.For.users{+x0, p, ex}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.users(x0), ex) : {At2(Sh.Shelf.x(_), j) == Re.Spec(ds, j) : Re.Found()}
      %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.users(x0)), Sh.Shelf.x(x0), users_x(x0)) : {At2(_, j) == Re.Spec(ds, j) : Re.Found()}
      serves_go(x0, ds0a, p, ds, ea, j)

def serves(-x: Sh.Shelf, +ds: Ctx.Defs(), p: Sp.Shelf.For<x, ds>, +j: Ctx.Name()) -> {At2(Sh.Shelf.x(x), j) == Re.Spec(ds, j) : Re.Found()}:
  serves_go(x, ds, p, ds, {==}, j)

# and it allows enough looks for all defs
def enough_go(-x: Sh.Shelf, -ds0a: Ctx.Defs(), p: Sp.Shelf.For<x, ds0a>, +ds: Ctx.Defs(), +ea: {ds == ds0a : Ctx.Defs()}) -> Re.LeP(L(ds), Re.Ix.n(Sh.Shelf.x(x))):
  match p:
    case Sp.For.of{e}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.of(ds), Equal.trans(Sh.Shelf, x, Sh.Shelf.of(ds0a), Sh.Shelf.of(ds), e, Equal.cong(Ctx.Defs(), Sh.Shelf, u => Sh.Shelf.of(u), ds0a, ds, Equal.sym(Ctx.Defs(), ds, ds0a, ea)))) : Re.LeP(L(ds), Re.Ix.n(Sh.Shelf.x(_)))
      %Equal.sym(Nat, Re.Ix.n(Y.Index.of(ds)), Nat.add(L(ds), 0n), defs_n(ds, Y.Index{Nm.Trie.empty{}, 0n})) : Re.LeP(L(ds), _)
      K.le.add(L(ds), 0n)
    case Sp.For.with{+x0, +ds0, +cs, +new, +p, _, _, ex, ed}:
      +D0 = Sh.Defs.with(ds0, cs, new)
      +ks = Fresh(cs, new)
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.with(x0, cs, new), ex) : Re.LeP(L(ds), Re.Ix.n(Sh.Shelf.x(_)))
      %Equal.sym(Ctx.Defs(), ds, D0, Equal.trans(Ctx.Defs(), ds, ds0a, D0, ea, ed)) : Re.LeP(L(_), Re.Ix.n(Sh.Shelf.x(Sh.Shelf.with(x0, cs, new))))
      %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.with(x0, cs, new)), Again(ks, D0, Sh.Shelf.x(x0)), index_with(x0, ds0, cs, new, shelf_ok(x0, ds0, p))) : Re.LeP(L(D0), Re.Ix.n(_))
      again_n(ks, D0, Nil{}, Sh.Shelf.x(x0), K.le.trans(Re.Left(D0, Re.Join(ks, Nil{})), L(ds0), Re.Ix.n(Sh.Shelf.x(x0)),
        left_with(ds0, cs, new, Re.Join(ks, Nil{}), Re.in_join_l(Sh.Choices.names(cs), ks, Nil{}, Re.in_join_r(Sh.Choices.names(cs), Sh.News.names(new), Sh.Choices.names(cs), O.in_self(Sh.Choices.names(cs)))),
          Re.in_join_l(Sh.News.names(new), ks, Nil{}, Re.in_join_l(Sh.News.names(new), Sh.News.names(new), Sh.Choices.names(cs), O.in_self(Sh.News.names(new))))), enough_go(x0, ds0, p, ds0, {==})))
    case Sp.For.less{+x0, +ds0, +n, p, ex, ed}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.less(x0, n), ex) : Re.LeP(L(ds), Re.Ix.n(Sh.Shelf.x(_)))
      %Equal.sym(Ctx.Defs(), ds, Less(ds0, n), Equal.trans(Ctx.Defs(), ds, ds0a, Less(ds0, n), ea, ed)) : Re.LeP(L(_), Re.Ix.n(Sh.Shelf.x(Sh.Shelf.less(x0, n))))
      %Equal.sym(Nat, Re.Ix.n(Sh.Shelf.x(Sh.Shelf.less(x0, n))), Re.Ix.n(Sh.Shelf.x(x0)), n_less(x0, n)) : Re.LeP(L(Less(ds0, n)), _)
      K.le.trans(L(Less(ds0, n)), L(ds0), Re.Ix.n(Sh.Shelf.x(x0)), less_left(ds0, n), enough_go(x0, ds0, p, ds0, {==}))
    case Sp.For.end{+x0, +ds0, Bk.Def{+n, +T, +v, +o}, +p, ex, ed}:
      +d : Bk.Def = Bk.Def{n, T, v, o}
      +D0 = Sl.Defs.add(ds0, d)
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.end(x0, d), ex) : Re.LeP(L(ds), Re.Ix.n(Sh.Shelf.x(_)))
      %Equal.sym(Ctx.Defs(), ds, D0, Equal.trans(Ctx.Defs(), ds, ds0a, D0, ea, ed)) : Re.LeP(L(_), Re.Ix.n(Sh.Shelf.x(Sh.Shelf.end(x0, d))))
      %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.end(x0, d)), Again([n], D0, Sh.Shelf.x(x0)), index_end(x0, ds0, d, shelf_ok(x0, ds0, p))) : Re.LeP(L(D0), Re.Ix.n(_))
      again_n([n], D0, Nil{}, Sh.Shelf.x(x0), K.le.trans(Re.Left(D0, [n]), L(ds0), Re.Ix.n(Sh.Shelf.x(x0)), left_add(ds0, n, T, v, o, [n], name_self(n)), enough_go(x0, ds0, p, ds0, {==})))
    case Sp.For.users{+x0, p, ex}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.users(x0), ex) : Re.LeP(L(ds), Re.Ix.n(Sh.Shelf.x(_)))
      %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.users(x0)), Sh.Shelf.x(x0), users_x(x0)) : Re.LeP(L(ds), Re.Ix.n(_))
      enough_go(x0, ds0a, p, ds, ea)

def enough(-x: Sh.Shelf, +ds: Ctx.Defs(), p: Sp.Shelf.For<x, ds>) -> Re.LeP(L(ds), Re.Ix.n(Sh.Shelf.x(x))):
  enough_go(x, ds, p, ds, {==})

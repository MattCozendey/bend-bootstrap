import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../rest.bend as Y
import ./solver_check.bend as Ck
import ./solver_names.bend as N
import ./solver_out.bend as O
import ./solver_reach.bend as Re

# The shelf has the book
# ======================
#
# A shelf is a tree of the defs, with the ways to the leaves of each name. inv: for each def of a leaf, the way to
# this leaf is one of the ways of its name. So the ways of some names lead to all defs of these names.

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

# Ways
# ----

type In<-ways: List<&2, Way()>, -p: Way()> is Data:
  In.first{rest: List<&2, Way()>, e: {ways == Con{p, rest} : List<&2, Way()>}}
  In.next{q: Way(), rest: List<&2, Way()>, e: {ways == Con{q, rest} : List<&2, Way()>}, i: In<rest, p>}

def in_app_r(a: List<&2, Way()>, +b: List<&2, Way()>, -p: Way(), +i: In<b, p>) -> In<List.append(&2, Way(), a, b), p>:
  match a:
    case Nil{}:
      i
    case Con{q, +rest}:
      In.next{q, List.append(&2, Way(), rest, b), {==}, in_app_r(rest, b, p, i)}

def in_app_l(-a: List<&2, Way()>, +b: List<&2, Way()>, -p: Way(), i: In<a, p>) -> In<List.append(&2, Way(), a, b), p>:
  match i:
    case In.first{rest, e}:
      %Equal.sym(List<&2, Way()>, a, Con{p, rest}, e) : In<List.append(&2, Way(), _, b), p>
      In.first{List.append(&2, Way(), rest, b), {==}}
    case In.next{q, +rest, e, i}:
      %Equal.sym(List<&2, Way()>, a, Con{q, rest}, e) : In<List.append(&2, Way(), _, b), p>
      In.next{q, List.append(&2, Way(), rest, b), {==}, in_app_l(rest, b, p, i)}

def Kid(b: Bool, w: Sh.Ways) -> Sh.Ways:
  match b w:
    case _ Sh.Ways.none{}:
      Sh.Ways.none{}
    case _ Sh.Ways.here{}:
      Sh.Ways.here{}
    case False{} Sh.Ways.node{l, _}:
      l
    case True{} Sh.Ways.node{_, r}:
      r

def Walk(p: Way(), w: Sh.Ways) -> Sh.Ways:
  match p:
    case Nil{}:
      w
    case Con{b, rest}:
      Walk(rest, Kid(b, w))

def On(w: Sh.Ways) -> Bool:
  match w:
    case Sh.Ways.none{}:
      False{}
    case _:
      True{}

def IsOn(w: Sh.Ways, p: Way()) -> Data:
  {On(Walk(p, w)) == True{} : Bool}

def here_on(p: Way()) -> IsOn(Sh.Ways.here{}, p):
  match p:
    case Nil{}:
      {==}
    case Con{False{}, rest}:
      here_on(rest)
    case Con{True{}, rest}:
      here_on(rest)

def none_on(-A: Data, p: Way(), h: IsOn(Sh.Ways.none{}, p)) -> A:
  match p:
    case Nil{}:
      K.ff(A, h)
    case Con{False{}, rest}:
      none_on(A, rest, h)
    case Con{True{}, rest}:
      none_on(A, rest, h)

# to put a way in takes no way away
def put_keeps(q: Way(), w: Sh.Ways, p: Way(), h: IsOn(w, p)) -> IsOn(Sh.Ways.put(q, w), p):
  match q w p:
    case Nil{} _ p:
      here_on(p)
    case Con{_, _} Sh.Ways.here{} p:
      here_on(p)
    case Con{+b, +rest} Sh.Ways.none{} +p:
      none_on(IsOn(Sh.Ways.put(Con{b, rest}, Sh.Ways.none{}), p), p, h)
    case Con{False{}, _} Sh.Ways.node{_, _} Nil{}:
      {==}
    case Con{True{}, _} Sh.Ways.node{_, _} Nil{}:
      {==}
    case Con{False{}, rest} Sh.Ways.node{l, _} Con{False{}, ps}:
      put_keeps(rest, l, ps, h)
    case Con{False{}, _} Sh.Ways.node{_, _} Con{True{}, _}:
      h
    case Con{True{}, _} Sh.Ways.node{_, _} Con{False{}, _}:
      h
    case Con{True{}, rest} Sh.Ways.node{_, r} Con{True{}, ps}:
      put_keeps(rest, r, ps, h)

def put_self(p: Way(), w: Sh.Ways) -> IsOn(Sh.Ways.put(p, w), p):
  match p w:
    case Nil{} _:
      {==}
    case Con{b, rest} Sh.Ways.here{}:
      here_on(Con{b, rest})
    case Con{False{}, rest} Sh.Ways.none{}:
      put_self(rest, Sh.Ways.none{})
    case Con{True{}, rest} Sh.Ways.none{}:
      put_self(rest, Sh.Ways.none{})
    case Con{False{}, rest} Sh.Ways.node{l, _}:
      put_self(rest, l)
    case Con{True{}, rest} Sh.Ways.node{_, r}:
      put_self(rest, r)

def all_keeps(ways: List<&2, Way()>, +w: Sh.Ways, +p: Way(), h: IsOn(w, p)) -> IsOn(Sh.Ways.all(ways, w), p):
  match ways:
    case Nil{}:
      h
    case Con{q, +rest}:
      put_keeps(q, Sh.Ways.all(rest, w), p, all_keeps(rest, w, p, h))

def all_on(-ways: List<&2, Way()>, +w: Sh.Ways, +p: Way(), i: In<ways, p>) -> IsOn(Sh.Ways.all(ways, w), p):
  match i:
    case In.first{rest, e}:
      %Equal.sym(List<&2, Way()>, ways, Con{p, rest}, e) : IsOn(Sh.Ways.all(_, w), p)
      put_self(p, Sh.Ways.all(rest, w))
    case In.next{q, +rest, e, i}:
      %Equal.sym(List<&2, Way()>, ways, Con{q, rest}, e) : IsOn(Sh.Ways.all(_, w), p)
      put_keeps(q, Sh.Ways.all(rest, w), p, all_on(rest, w, p, i))

# the ways of some names lead to each way of one of them
def ways_if(b: Bool, +j: Name(), +rest: Names(), +at: Ats(), +k: Name(), +p: Way(), e: {Sd.Name.is_eq(j, k) == b : Bool}, i: In<Sh.At.get(at, k), p>, h: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool},
  go: {Th.Names.has(rest, k) == True{} : Bool} -> In<Sh.At.get(at, k), p> -> IsOn(Sh.Ways.of(rest, at), p)) -> IsOn(Sh.Ways.all(Sh.At.get(at, j), Sh.Ways.of(rest, at)), p):
  match b:
    case True{}:
      all_on(Sh.At.get(at, j), Sh.Ways.of(rest, at), p, (%Equal.sym(Name(), j, k, Np.name.eq(j, k, e)) : In<Sh.At.get(at, _), p>; i))
    case False{}:
      all_keeps(Sh.At.get(at, j), Sh.Ways.of(rest, at), p, go(h, i))

def ways_on(ks: Names(), +at: Ats(), +k: Name(), +p: Way(), h: {Th.Names.has(ks, k) == True{} : Bool}, i: In<Sh.At.get(at, k), p>) -> IsOn(Sh.Ways.of(ks, at), p):
  match ks:
    case Nil{}:
      K.ff(IsOn(Sh.Ways.none{}, p), h)
    case Con{+j, +rest}:
      ways_if(Sd.Name.is_eq(j, k), j, rest, at, k, p, {==}, i, h, y => z => ways_on(rest, at, k, p, y, z))

# The table of the ways
# ---------------------

# at2 has all ways of at
type Ext<-at: Ats(), -at2: Ats()> is Data:
  Ext.same{e: {at2 == at : Ats()}}
  Ext.put{mid: Ats(), k: Name(), ws: List<&2, Way()>, e: {at2 == Sh.At.put(mid, k, ws) : Ats()}, r: Ext<at, mid>}

def put_same(+at: Ats(), +k: Name(), +ws: List<&2, Way()>) -> {Sh.At.get(Sh.At.put(at, k, ws), k) == List.append(&2, Way(), ws, Sh.At.get(at, k)) : List<&2, Way()>}:
  Equal.cong(Maybe<&2, List<&2, List<&2, Bool>>>, List<&2, Way()>, m => Sh.At.list(m), Nm.Trie.get(List<&2, List<&2, Bool>>, k, Sh.At.put(at, k, ws)), Some{List.append(&2, Way(), ws, Sh.At.get(at, k))},
    Np.get.same(List<&2, List<&2, Bool>>, k, Some{List.append(&2, Way(), ws, Sh.At.get(at, k))}, at))

def put_other(+at: Ats(), +k: Name(), +ws: List<&2, Way()>, +j: Name(), h: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Sh.At.get(Sh.At.put(at, k, ws), j) == Sh.At.get(at, j) : List<&2, Way()>}:
  Equal.cong(Maybe<&2, List<&2, List<&2, Bool>>>, List<&2, Way()>, m => Sh.At.list(m), Nm.Trie.get(List<&2, List<&2, Bool>>, j, Sh.At.put(at, k, ws)), Nm.Trie.get(List<&2, List<&2, Bool>>, j, at),
    Np.get.other(List<&2, List<&2, Bool>>, j, k, Some{List.append(&2, Way(), ws, Sh.At.get(at, k))}, at, h))

def at_put_if(b: Bool, +at: Ats(), +k: Name(), +ws: List<&2, Way()>, +j: Name(), +p: Way(), +e: {Sd.Name.is_eq(j, k) == b : Bool}, i: In<Sh.At.get(at, j), p>) -> In<Sh.At.get(Sh.At.put(at, k, ws), j), p>:
  match b:
    case True{}:
      %Equal.sym(Name(), j, k, Np.name.eq(j, k, e)) : In<Sh.At.get(Sh.At.put(at, k, ws), _), p>
      %Equal.sym(List<&2, Way()>, Sh.At.get(Sh.At.put(at, k, ws), k), List.append(&2, Way(), ws, Sh.At.get(at, k)), put_same(at, k, ws)) : In<_, p>
      in_app_r(ws, Sh.At.get(at, k), p, (%Np.name.eq(j, k, e) : In<Sh.At.get(at, _), p>; i))
    case False{}:
      %Equal.sym(List<&2, Way()>, Sh.At.get(Sh.At.put(at, k, ws), j), Sh.At.get(at, j), put_other(at, k, ws, j, e)) : In<_, p>
      i

def at_put(+at: Ats(), +k: Name(), +ws: List<&2, Way()>, +j: Name(), +p: Way(), i: In<Sh.At.get(at, j), p>) -> In<Sh.At.get(Sh.At.put(at, k, ws), j), p>:
  at_put_if(Sd.Name.is_eq(j, k), at, k, ws, j, p, {==}, i)

def ext_in(-at: Ats(), -at2: Ats(), +j: Name(), +p: Way(), x: Ext<at, at2>, i: In<Sh.At.get(at, j), p>) -> In<Sh.At.get(at2, j), p>:
  match x:
    case Ext.same{e}:
      %Equal.sym(Ats(), at2, at, e) : In<Sh.At.get(_, j), p>
      i
    case Ext.put{+mid, +k, +ws, e, r}:
      %Equal.sym(Ats(), at2, Sh.At.put(mid, k, ws), e) : In<Sh.At.get(_, j), p>
      at_put(mid, k, ws, j, p, ext_in(at, mid, j, p, r, i))

def ext_two(-a: Ats(), -b: Ats(), -c: Ats(), +x: Ext<a, b>, y: Ext<b, c>) -> Ext<a, c>:
  match y:
    case Ext.same{e}:
      %Equal.sym(Ats(), c, b, e) : Ext<a, _>
      x
    case Ext.put{+mid, +k, +ws, e, r}:
      Ext.put{mid, k, ws, e, ext_two(a, b, mid, x, r)}

def ext_put(+at: Ats(), +k: Name(), +ws: List<&2, Way()>) -> Ext<at, Sh.At.put(at, k, ws)>:
  Ext.put{at, k, ws, {==}, Ext.same{{==}}}

def ext_defs(ds: Defs(), +way: Way(), +at: Ats()) -> Ext<at, Sh.At.defs(ds, way, at)>:
  match ds:
    case Nil{}:
      Ext.same{{==}}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      ext_two(at, Sh.At.put(at, k, [way]), Sh.At.defs(rest, way, Sh.At.put(at, k, [way])), ext_put(at, k, [way]), ext_defs(rest, way, Sh.At.put(at, k, [way])))

def ext_of(t: Sh.Tree, +back: Way(), +at: Ats()) -> Ext<at, Sh.At.of(t, back, at)>:
  match t:
    case Sh.Tree.leaf{ds}:
      ext_defs(ds, Sh.Way.back(back, Nil{}), at)
    case Sh.Tree.node{+l, +r}:
      +mid = Sh.At.of(r, Con{True{}, back}, at)
      ext_two(at, mid, Sh.At.of(l, Con{False{}, back}, mid), ext_of(r, Con{True{}, back}, at), ext_of(l, Con{False{}, back}, mid))

def ext_news(new: List<&2, Sh.New>, +old: Ats(), +at: Ats()) -> Ext<at, Sh.At.news(new, old, at)>:
  match new:
    case Nil{}:
      Ext.same{{==}}
    case Con{Sh.New{+d, +k}, +rest}:
      +mid = Sh.At.put(at, Sh.Def.name(d), Sh.At.get(old, k))
      ext_two(at, mid, Sh.At.news(rest, old, mid), ext_put(at, Sh.Def.name(d), Sh.At.get(old, k)), ext_news(rest, old, mid))

# The ways lead to the defs
# -------------------------

def AllIn(ds: Defs(), +at: Ats(), +p: Way()) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{d, rest}:
      Sigma<&2, &2, In<Sh.At.get(at, Sh.Def.name(d)), p>, _ => AllIn(rest, at, p)>

def Inv(t: Sh.Tree, +back: Way(), +at: Ats()) -> Data:
  match t:
    case Sh.Tree.leaf{ds}:
      AllIn(ds, at, Sh.Way.back(back, Nil{}))
    case Sh.Tree.node{l, r}:
      Sigma<&2, &2, Inv(l, Con{False{}, back}, at), _ => Inv(r, Con{True{}, back}, at)>

def all_ext(ds: Defs(), -at: Ats(), -at2: Ats(), +p: Way(), +x: Ext<at, at2>, h: AllIn(ds, at, p)) -> AllIn(ds, at2, p):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{+d, rest} Tuple{i, more}:
      (ext_in(at, at2, Sh.Def.name(d), p, x, i), all_ext(rest, at, at2, p, x, more))

def inv_ext(t: Sh.Tree, +back: Way(), -at: Ats(), -at2: Ats(), +x: Ext<at, at2>, h: Inv(t, back, at)) -> Inv(t, back, at2):
  match t h:
    case Sh.Tree.leaf{ds} h:
      all_ext(ds, at, at2, Sh.Way.back(back, Nil{}), x, h)
    case Sh.Tree.node{l, r} Tuple{a, b}:
      (inv_ext(l, Con{False{}, back}, at, at2, x, a), inv_ext(r, Con{True{}, back}, at, at2, x, b))

def put_in(+at: Ats(), +k: Name(), +ws: List<&2, Way()>, -p: Way(), i: In<ws, p>) -> In<Sh.At.get(Sh.At.put(at, k, ws), k), p>:
  %Equal.sym(List<&2, Way()>, Sh.At.get(Sh.At.put(at, k, ws), k), List.append(&2, Way(), ws, Sh.At.get(at, k)), put_same(at, k, ws)) : In<_, p>
  in_app_l(ws, Sh.At.get(at, k), p, i)

def defs_all(ds: Defs(), +way: Way(), +at: Ats()) -> AllIn(ds, Sh.At.defs(ds, way, at), way):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      +mid = Sh.At.put(at, k, [way])
      (ext_in(mid, Sh.At.defs(rest, way, mid), k, way, ext_defs(rest, way, mid), put_in(at, k, [way], way, In.first{Nil{}, {==}})), defs_all(rest, way, mid))

def of_inv(t: Sh.Tree, +back: Way(), +at: Ats()) -> Inv(t, back, Sh.At.of(t, back, at)):
  match t:
    case Sh.Tree.leaf{ds}:
      defs_all(ds, Sh.Way.back(back, Nil{}), at)
    case Sh.Tree.node{+l, +r}:
      +mid = Sh.At.of(r, Con{True{}, back}, at)
      (of_inv(l, Con{False{}, back}, mid), inv_ext(r, Con{True{}, back}, mid, Sh.At.of(l, Con{False{}, back}, mid), ext_of(l, Con{False{}, back}, mid), of_inv(r, Con{True{}, back}, at)))

# The leaves that a set of names needs
# ------------------------------------

def NoneIn(ds: Defs(), +ks: Names()) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{d, rest}:
      Bool.and(Bool.not(Th.Names.has(ks, Sh.Def.name(d))), NoneIn(rest, ks))

# a leaf that the ways do not lead to has no def of the names
def Fit(t: Sh.Tree, +w: Sh.Ways, +ks: Names()) -> Data:
  match t:
    case Sh.Tree.leaf{ds}:
      {Bool.or(On(w), NoneIn(ds, ks)) == True{} : Bool}
    case Sh.Tree.node{l, r}:
      Sigma<&2, &2, Fit(l, Kid(False{}, w), ks), _ => Fit(r, Kid(True{}, w), ks)>

def leaf_if(b: Bool, +ks: Names(), +at: Ats(), +k: Name(), +p: Way(), -n: Bool, e: {Th.Names.has(ks, k) == b : Bool}, i: In<Sh.At.get(at, k), p>, ih: {Bool.or(On(Walk(p, Sh.Ways.of(ks, at))), n) == True{} : Bool})
  -> {Bool.or(On(Walk(p, Sh.Ways.of(ks, at))), Bool.and(Bool.not(b), n)) == True{} : Bool}:
  match b:
    case True{}:
      N.or.l(On(Walk(p, Sh.Ways.of(ks, at))), False{}, ways_on(ks, at, k, p, e, i))
    case False{}:
      ih

def leaf_fit(ds: Defs(), +ks: Names(), +at: Ats(), +p: Way(), h: AllIn(ds, at, p)) -> {Bool.or(On(Walk(p, Sh.Ways.of(ks, at))), NoneIn(ds, ks)) == True{} : Bool}:
  match ds h:
    case Nil{} _:
      O.or_right(On(Walk(p, Sh.Ways.of(ks, at))), True{}, {==})
    case Con{+d, +rest} Tuple{i, more}:
      leaf_if(Th.Names.has(ks, Sh.Def.name(d)), ks, at, Sh.Def.name(d), p, NoneIn(rest, ks), {==}, i, leaf_fit(rest, ks, at, p, more))

def walk_back(back: Way(), +q: Way(), +w: Sh.Ways) -> {Walk(Sh.Way.back(back, q), w) == Walk(q, Walk(Sh.Way.back(back, Nil{}), w)) : Sh.Ways}:
  match back:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(Sh.Ways, Walk(Sh.Way.back(rest, [b]), w), Kid(b, Walk(Sh.Way.back(rest, Nil{}), w)), walk_back(rest, [b], w)) : {Walk(Sh.Way.back(rest, Con{b, q}), w) == Walk(q, _) : Sh.Ways}
      walk_back(rest, Con{b, q}, w)

def fit(t: Sh.Tree, +back: Way(), +ks: Names(), +at: Ats(), h: Inv(t, back, at)) -> Fit(t, Walk(Sh.Way.back(back, Nil{}), Sh.Ways.of(ks, at)), ks):
  match t h:
    case Sh.Tree.leaf{ds} h:
      leaf_fit(ds, ks, at, Sh.Way.back(back, Nil{}), h)
    case Sh.Tree.node{+l, +r} Tuple{a, b}:
      +w = Sh.Ways.of(ks, at)
      ((%walk_back(back, [False{}], w) : Fit(l, _, ks); fit(l, Con{False{}, back}, ks, at, a)), (%walk_back(back, [True{}], w) : Fit(r, _, ks); fit(r, Con{True{}, back}, ks, at, b)))

# To take the defs of some names
# ------------------------------

def none_if(b: Bool, +d: Bk.Def, +rest: Defs(), +ks: Names(), +m: Defs(), +e: {Th.Names.has(ks, Sh.Def.name(d)) == b : Bool}, h: {Bool.and(Bool.not(b), NoneIn(rest, ks)) == True{} : Bool},
  go: {NoneIn(rest, ks) == True{} : Bool} -> {D.Defs.keep(m, ks) == D.Defs.keep(List.append(&2, Bk.Def, rest, m), ks) : Defs()}) -> {D.Defs.keep(m, ks) == D.Defs.keep(Con{d, List.append(&2, Bk.Def, rest, m)}, ks) : Defs()}:
  match b d:
    case True{} d:
      K.ff({D.Defs.keep(m, ks) == D.Defs.keep(Con{d, List.append(&2, Bk.Def, rest, m)}, ks) : Defs()}, h)
    case False{} Bk.Def{+k, +T, +v, +o}:
      %Equal.sym(Bool, Th.Names.has(ks, k), False{}, e) : {D.Defs.keep(m, ks) == D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(List.append(&2, Bk.Def, rest, m), ks)) : Defs()}
      go(h)

def none_keep(ds: Defs(), +ks: Names(), +m: Defs(), +h: {NoneIn(ds, ks) == True{} : Bool}) -> {D.Defs.keep(m, ks) == D.Defs.keep(List.append(&2, Bk.Def, ds, m), ks) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      none_if(Th.Names.has(ks, Sh.Def.name(d)), d, rest, ks, m, {==}, h, y => none_keep(rest, ks, m, y))

def none_tree(t: Sh.Tree, +ks: Names(), +m: Defs(), h: Fit(t, Sh.Ways.none{}, ks)) -> {D.Defs.keep(m, ks) == D.Defs.keep(Sh.Tree.defs(t, m), ks) : Defs()}:
  match t h:
    case Sh.Tree.leaf{ds} h:
      none_keep(ds, ks, m, h)
    case Sh.Tree.node{+l, +r} Tuple{a, b}:
      Equal.trans(Defs(), D.Defs.keep(m, ks), D.Defs.keep(Sh.Tree.defs(r, m), ks), D.Defs.keep(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), ks), none_tree(r, ks, m, b), none_tree(l, ks, Sh.Tree.defs(r, m), a))

def keep_app(b: Bool, -d: Bk.Def, -a: Defs(), -m: Defs(), -c: Defs(), h: {List.append(&2, Bk.Def, a, m) == c : Defs()}) -> {List.append(&2, Bk.Def, D.Defs.keep.if(b, d, a), m) == D.Defs.keep.if(b, d, c) : Defs()}:
  match b:
    case True{}:
      Equal.cong(Defs(), Defs(), x => Con{d, x}, List.append(&2, Bk.Def, a, m), c, h)
    case False{}:
      h

def part_keep(ds: Defs(), +ks: Names(), +m: Defs()) -> {List.append(&2, Bk.Def, Sh.Defs.part(ds, V.Marks.of(ks)), D.Defs.keep(m, ks)) == D.Defs.keep(List.append(&2, Bk.Def, ds, m), ks) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(ks)), Th.Names.has(ks, k), Ck.marks(ks, k)) : {List.append(&2, Bk.Def, D.Defs.keep.if(_, Bk.Def{k, T, v, o}, Sh.Defs.part(rest, V.Marks.of(ks))), D.Defs.keep(m, ks)) == D.Defs.keep(Con{Bk.Def{k, T, v, o}, List.append(&2, Bk.Def, rest, m)}, ks) : Defs()}
      keep_app(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, Sh.Defs.part(rest, V.Marks.of(ks)), D.Defs.keep(m, ks), D.Defs.keep(List.append(&2, Bk.Def, rest, m), ks), part_keep(rest, ks, m))

def take_two(-a: Defs(), -b: Defs(), -c: Defs(), -f: Defs() -> Defs(), e: {a == b : Defs()}, h: {f(b) == c : Defs()}) -> {f(a) == c : Defs()}:
  %Equal.sym(Defs(), a, b, e) : {f(_) == c : Defs()}
  h

def tree_take(t: Sh.Tree, w: Sh.Ways, +ks: Names(), +m: Defs(), h: Fit(t, w, ks)) -> {Sh.Tree.take(t, w, V.Marks.of(ks), D.Defs.keep(m, ks)) == D.Defs.keep(Sh.Tree.defs(t, m), ks) : Defs()}:
  match t w h:
    case t Sh.Ways.none{} h:
      none_tree(t, ks, m, h)
    case Sh.Tree.leaf{ds} Sh.Ways.here{} _:
      part_keep(ds, ks, m)
    case Sh.Tree.leaf{ds} Sh.Ways.node{_, _} _:
      part_keep(ds, ks, m)
    case Sh.Tree.node{+l, +r} Sh.Ways.here{} Tuple{a, b}:
      +s = V.Marks.of(ks)
      take_two(Sh.Tree.take(r, Sh.Ways.here{}, s, D.Defs.keep(m, ks)), D.Defs.keep(Sh.Tree.defs(r, m), ks), D.Defs.keep(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), ks), x => Sh.Tree.take(l, Sh.Ways.here{}, s, x),
        tree_take(r, Sh.Ways.here{}, ks, m, b), tree_take(l, Sh.Ways.here{}, ks, Sh.Tree.defs(r, m), a))
    case Sh.Tree.node{+l, +r} Sh.Ways.node{+u, +v} Tuple{a, b}:
      +s = V.Marks.of(ks)
      take_two(Sh.Tree.take(r, v, s, D.Defs.keep(m, ks)), D.Defs.keep(Sh.Tree.defs(r, m), ks), D.Defs.keep(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), ks), x => Sh.Tree.take(l, u, s, x),
        tree_take(r, v, ks, m, b), tree_take(l, u, ks, Sh.Tree.defs(r, m), a))

# The tree of a book
# ------------------

def Onto(a: Defs(), b: Defs()) -> Defs():
  List.append(&2, Bk.Def, a, b)

def app_nil(a: Defs()) -> {Onto(a, Nil{}) == a : Defs()}:
  match a:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      Equal.cong(Defs(), Defs(), x => Con{d, x}, Onto(rest, Nil{}), rest, app_nil(rest))

def Built.defs(x: Sh.Built) -> Defs():
  match x:
    case Sh.Built{t, rest}:
      Sh.Tree.defs(t, rest)

def Split.defs(x: Sh.Split) -> Defs():
  match x:
    case Sh.Split{a, b}:
      Onto(a, b)

def split_put(+d: Bk.Def, x: Sh.Split) -> {Split.defs(Sh.Split.put(d, x)) == Con{d, Split.defs(x)} : Defs()}:
  match x:
    case Sh.Split{_, _}:
      {==}

def split_is(n: Nat, ds: Defs()) -> {Split.defs(Sh.Defs.split(n, ds)) == ds : Defs()}:
  match n ds:
    case 0n _:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n++m Con{+d, +rest}:
      Equal.trans(Defs(), Split.defs(Sh.Split.put(d, Sh.Defs.split(m, rest))), Con{d, Split.defs(Sh.Defs.split(m, rest))}, Con{d, rest}, split_put(d, Sh.Defs.split(m, rest)),
        Equal.cong(Defs(), Defs(), x => Con{d, x}, Split.defs(Sh.Defs.split(m, rest)), rest, split_is(m, rest)))

def split_leaf(x: Sh.Split) -> {Built.defs(Sh.Split.leaf(x)) == Split.defs(x) : Defs()}:
  match x:
    case Sh.Split{_, _}:
      {==}

def built_right(+l: Sh.Tree, x: Sh.Built) -> {Built.defs(Sh.Built.right(l, x)) == Sh.Tree.defs(l, Built.defs(x)) : Defs()}:
  match x:
    case Sh.Built{_, _}:
      {==}

def built_left(x: Sh.Built, f: Defs() -> Sh.Built, -all: Defs(), e: {Built.defs(x) == all : Defs()}, go: @+r: Defs() -> {Built.defs(f(r)) == r : Defs()}) -> {Built.defs(Sh.Built.left(x, f)) == all : Defs()}:
  match x:
    case Sh.Built{+l, +rest}:
      %Equal.sym(Defs(), Built.defs(Sh.Built.right(l, f(rest))), Sh.Tree.defs(l, Built.defs(f(rest))), built_right(l, f(rest))) : {_ == all : Defs()}
      %Equal.sym(Defs(), Built.defs(f(rest)), rest, go(rest)) : {Sh.Tree.defs(l, _) == all : Defs()}
      e

def build_is(n: Nat, ds: Defs()) -> {Built.defs(Sh.Tree.build(n, ds)) == ds : Defs()}:
  match n ds:
    case 0n Nil{}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 0n Con{+d, +rest}:
      Equal.trans(Defs(), Built.defs(Sh.Split.leaf(Sh.Defs.split(4n, Con{d, rest}))), Split.defs(Sh.Defs.split(4n, Con{d, rest})), Con{d, rest}, split_leaf(Sh.Defs.split(4n, Con{d, rest})), split_is(4n, Con{d, rest}))
    case 1n++m Con{+d, +rest}:
      built_left(Sh.Tree.build(m, Con{d, rest}), ds => Sh.Tree.build(m, ds), Con{d, rest}, build_is(m, Con{d, rest}), +r => build_is(m, r))

def whole_is(x: Sh.Built) -> {Sh.Tree.defs(Sh.Built.whole(x), Nil{}) == Built.defs(x) : Defs()}:
  match x:
    case Sh.Built{_, Nil{}}:
      {==}
    case Sh.Built{+t, Con{+d, +rest}}:
      Equal.cong(Defs(), Defs(), x => Sh.Tree.defs(t, Con{d, x}), Onto(rest, Nil{}), rest, app_nil(rest))

def tree_of(+ds: Defs()) -> {Sh.Tree.defs(Sh.Tree.of(ds), Nil{}) == ds : Defs()}:
  +n = Sh.Depth(32n, U32.is_le(U32.from_nat(List.length(&2, Bk.Def, ds)), 4), U32.from_nat(List.length(&2, Bk.Def, ds)))
  Equal.trans(Defs(), Sh.Tree.defs(Sh.Built.whole(Sh.Tree.build(n, ds)), Nil{}), Built.defs(Sh.Tree.build(n, ds)), ds, whole_is(Sh.Tree.build(n, ds)), build_is(n, ds))

# Bodies and new defs
# -------------------

def News() -> Data:
  List<&2, Sh.New>

def Choices() -> Data:
  List<&2, Sl.Choice>

# the names of what changes
def Places(+cs: Choices(), +new: News()) -> Names():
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

def join_no_l(a: Names(), +b: Names(), +k: Name(), +h: {Th.Names.has(Re.Join(a, b), k) == False{} : Bool}) -> {Th.Names.has(a, k) == False{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, or_no_l(Sd.Name.is_eq(j, k), Th.Names.has(Re.Join(rest, b), k), h)) : {Bool.or(_, Th.Names.has(rest, k)) == False{} : Bool}
      join_no_l(rest, b, k, or_no_r(Sd.Name.is_eq(j, k), Th.Names.has(Re.Join(rest, b), k), h))

def join_no_r(a: Names(), +b: Names(), +k: Name(), +h: {Th.Names.has(Re.Join(a, b), k) == False{} : Bool}) -> {Th.Names.has(b, k) == False{} : Bool}:
  match a:
    case Nil{}:
      h
    case Con{+j, +rest}:
      join_no_r(rest, b, k, or_no_r(Sd.Name.is_eq(j, k), Th.Names.has(Re.Join(rest, b), k), h))

# a def of another name gets no new body
def choice_no(cs: Choices(), +k: Name(), +v: Bk.Term, +h: {Th.Names.has(Sh.Choices.names(cs), k) == False{} : Bool}) -> {Sh.Choice.get(cs, k, v) == v : Bk.Term}:
  match cs:
    case Nil{}:
      {==}
    case Con{Sl.Choice{+j, +w}, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, or_no_l(Sd.Name.is_eq(j, k), Th.Names.has(Sh.Choices.names(rest), k), h)) : {D.World.body.if(_, w, Sh.Choice.get(rest, k, v)) == v : Bk.Term}
      choice_no(rest, k, v, or_no_r(Sd.Name.is_eq(j, k), Th.Names.has(Sh.Choices.names(rest), k), h))

# and no new def before it
def news_no(new: News(), +k: Name(), +r: Defs(), +h: {Th.Names.has(Sh.News.places(new), k) == False{} : Bool}) -> {Sh.News.put(new, k, r) == r : Defs()}:
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{+d, +j}, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, or_no_l(Sd.Name.is_eq(j, k), Th.Names.has(Sh.News.places(rest), k), h)) : {Sh.News.put.if(_, d, Sh.News.put(rest, k, r)) == r : Defs()}
      news_no(rest, k, r, or_no_r(Sd.Name.is_eq(j, k), Th.Names.has(Sh.News.places(rest), k), h))

def put_app_if(b: Bool, -d: Bk.Def, -x: Defs(), -m: Defs(), -y: Defs(), h: {Onto(x, m) == y : Defs()}) -> {Onto(Sh.News.put.if(b, d, x), m) == Sh.News.put.if(b, d, y) : Defs()}:
  match b:
    case True{}:
      Equal.cong(Defs(), Defs(), z => Con{d, z}, Onto(x, m), y, h)
    case False{}:
      h

def put_app(new: News(), +k: Name(), +x: Defs(), +m: Defs()) -> {Onto(Sh.News.put(new, k, x), m) == Sh.News.put(new, k, Onto(x, m)) : Defs()}:
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{+d, +j}, +rest}:
      put_app_if(Sd.Name.is_eq(j, k), d, Sh.News.put(rest, k, x), m, Sh.News.put(rest, k, Onto(x, m)), put_app(rest, k, x, m))

def with_app(ds: Defs(), +cs: Choices(), +new: News(), +m: Defs()) -> {Onto(Sh.Defs.with(ds, cs, new), Sh.Defs.with(m, cs, new)) == Sh.Defs.with(Onto(ds, m), cs, new) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +d = {Bk.Def{k, T, Sh.Choice.get(cs, k, v), o} : Bk.Def}
      Equal.trans(Defs(), Onto(Sh.News.put(new, k, Con{d, Sh.Defs.with(rest, cs, new)}), Sh.Defs.with(m, cs, new)), Sh.News.put(new, k, Con{d, Onto(Sh.Defs.with(rest, cs, new), Sh.Defs.with(m, cs, new))}), Sh.News.put(new, k, Con{d, Sh.Defs.with(Onto(rest, m), cs, new)}),
        put_app(new, k, Con{d, Sh.Defs.with(rest, cs, new)}, Sh.Defs.with(m, cs, new)),
        Equal.cong(Defs(), Defs(), z => Sh.News.put(new, k, Con{d, z}), Onto(Sh.Defs.with(rest, cs, new), Sh.Defs.with(m, cs, new)), Sh.Defs.with(Onto(rest, m), cs, new), with_app(rest, cs, new, m)))

def not_true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def with_none(ds: Defs(), +cs: Choices(), +new: News(), +m: Defs(), +h: {NoneIn(ds, Places(cs, new)) == True{} : Bool}) -> {Onto(ds, Sh.Defs.with(m, cs, new)) == Sh.Defs.with(Onto(ds, m), cs, new) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +hk = not_true(Th.Names.has(Places(cs, new), k), K.and.l(Bool.not(Th.Names.has(Places(cs, new), k)), NoneIn(rest, Places(cs, new)), h))
      %Equal.sym(Bk.Term, Sh.Choice.get(cs, k, v), v, choice_no(cs, k, v, join_no_r(Sh.News.places(new), Sh.Choices.names(cs), k, hk))) : {Con{Bk.Def{k, T, v, o}, Onto(rest, Sh.Defs.with(m, cs, new))} == Sh.News.put(new, k, Con{Bk.Def{k, T, _, o}, Sh.Defs.with(Onto(rest, m), cs, new)}) : Defs()}
      %Equal.sym(Defs(), Sh.News.put(new, k, Con{Bk.Def{k, T, v, o}, Sh.Defs.with(Onto(rest, m), cs, new)}), Con{Bk.Def{k, T, v, o}, Sh.Defs.with(Onto(rest, m), cs, new)}, news_no(new, k, Con{Bk.Def{k, T, v, o}, Sh.Defs.with(Onto(rest, m), cs, new)}, join_no_l(Sh.News.places(new), Sh.Choices.names(cs), k, hk))) :
        {Con{Bk.Def{k, T, v, o}, Onto(rest, Sh.Defs.with(m, cs, new))} == _ : Defs()}
      Equal.cong(Defs(), Defs(), z => Con{Bk.Def{k, T, v, o}, z}, Onto(rest, Sh.Defs.with(m, cs, new)), Sh.Defs.with(Onto(rest, m), cs, new), with_none(rest, cs, new, m, K.and.r(Bool.not(Th.Names.has(Places(cs, new), k)), NoneIn(rest, Places(cs, new)), h)))

def with_no_tree(t: Sh.Tree, +cs: Choices(), +new: News(), +m: Defs(), h: Fit(t, Sh.Ways.none{}, Places(cs, new))) -> {Sh.Tree.defs(t, Sh.Defs.with(m, cs, new)) == Sh.Defs.with(Sh.Tree.defs(t, m), cs, new) : Defs()}:
  match t h:
    case Sh.Tree.leaf{ds} h:
      with_none(ds, cs, new, m, h)
    case Sh.Tree.node{+l, +r} Tuple{a, b}:
      take_two(Sh.Tree.defs(r, Sh.Defs.with(m, cs, new)), Sh.Defs.with(Sh.Tree.defs(r, m), cs, new), Sh.Defs.with(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), cs, new), x => Sh.Tree.defs(l, x), with_no_tree(r, cs, new, m, b), with_no_tree(l, cs, new, Sh.Tree.defs(r, m), a))

def tree_with(t: Sh.Tree, w: Sh.Ways, +cs: Choices(), +new: News(), +m: Defs(), h: Fit(t, w, Places(cs, new))) -> {Sh.Tree.defs(Sh.Tree.with(t, w, cs, new), Sh.Defs.with(m, cs, new)) == Sh.Defs.with(Sh.Tree.defs(t, m), cs, new) : Defs()}:
  match t w h:
    case t Sh.Ways.none{} h:
      with_no_tree(t, cs, new, m, h)
    case Sh.Tree.leaf{ds} Sh.Ways.here{} _:
      with_app(ds, cs, new, m)
    case Sh.Tree.leaf{ds} Sh.Ways.node{_, _} _:
      with_app(ds, cs, new, m)
    case Sh.Tree.node{+l, +r} Sh.Ways.here{} Tuple{a, b}:
      take_two(Sh.Tree.defs(Sh.Tree.with(r, Sh.Ways.here{}, cs, new), Sh.Defs.with(m, cs, new)), Sh.Defs.with(Sh.Tree.defs(r, m), cs, new), Sh.Defs.with(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), cs, new), x => Sh.Tree.defs(Sh.Tree.with(l, Sh.Ways.here{}, cs, new), x),
        tree_with(r, Sh.Ways.here{}, cs, new, m, b), tree_with(l, Sh.Ways.here{}, cs, new, Sh.Tree.defs(r, m), a))
    case Sh.Tree.node{+l, +r} Sh.Ways.node{+u, +v} Tuple{a, b}:
      take_two(Sh.Tree.defs(Sh.Tree.with(r, v, cs, new), Sh.Defs.with(m, cs, new)), Sh.Defs.with(Sh.Tree.defs(r, m), cs, new), Sh.Defs.with(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), cs, new), x => Sh.Tree.defs(Sh.Tree.with(l, u, cs, new), x),
        tree_with(r, v, cs, new, m, b), tree_with(l, u, cs, new, Sh.Tree.defs(r, m), a))

# The ways of the new tree
# ------------------------

def put_all_if(b: Bool, +d: Bk.Def, -r: Defs(), +old: Ats(), +at: Ats(), +at2: Ats(), +j: Name(), +k: Name(), +p: Way(), e: {Sd.Name.is_eq(j, k) == b : Bool}, x: Ext<Sh.At.put(at, Sh.Def.name(d), Sh.At.get(old, j)), at2>, +i: In<Sh.At.get(old, k), p>, h: AllIn(r, at2, p)) -> AllIn(Sh.News.put.if(b, d, r), at2, p):
  match b:
    case True{}:
      (ext_in(Sh.At.put(at, Sh.Def.name(d), Sh.At.get(old, j)), at2, Sh.Def.name(d), p, x, put_in(at, Sh.Def.name(d), Sh.At.get(old, j), p, (%Equal.sym(Name(), j, k, Np.name.eq(j, k, e)) : In<Sh.At.get(old, _), p>; i))), h)
    case False{}:
      h

def put_all(new: News(), +k: Name(), +r: Defs(), +old: Ats(), +at: Ats(), +p: Way(), +i: In<Sh.At.get(old, k), p>, h: AllIn(r, Sh.At.news(new, old, at), p)) -> AllIn(Sh.News.put(new, k, r), Sh.At.news(new, old, at), p):
  match new:
    case Nil{}:
      h
    case Con{Sh.New{+d, +j}, +rest}:
      +mid = Sh.At.put(at, Sh.Def.name(d), Sh.At.get(old, j))
      put_all_if(Sd.Name.is_eq(j, k), d, Sh.News.put(rest, k, r), old, at, Sh.At.news(rest, old, mid), j, k, p, {==}, ext_news(rest, old, mid), i, put_all(rest, k, r, old, mid, p, i, h))

def with_all(ds: Defs(), +cs: Choices(), +new: News(), +at: Ats(), +p: Way(), h: AllIn(ds, at, p)) -> AllIn(Sh.Defs.with(ds, cs, new), Sh.At.news(new, at, at), p):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Tuple{+i, more}:
      put_all(new, k, Con{Bk.Def{k, T, Sh.Choice.get(cs, k, v), o}, Sh.Defs.with(rest, cs, new)}, at, at, p, i, (ext_in(at, Sh.At.news(new, at, at), k, p, ext_news(new, at, at), i), with_all(rest, cs, new, at, p, more)))

def with_inv(t: Sh.Tree, w: Sh.Ways, +cs: Choices(), +new: News(), +back: Way(), +at: Ats(), h: Inv(t, back, at)) -> Inv(Sh.Tree.with(t, w, cs, new), back, Sh.At.news(new, at, at)):
  match t w h:
    case +t Sh.Ways.none{} h:
      inv_ext(t, back, at, Sh.At.news(new, at, at), ext_news(new, at, at), h)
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
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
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

def list_if(b: Bool, -js: Names(), -m: Re.Found(), -m2: Re.Found(), h: {Y.Refs.list(m) == Y.Refs.list(m2) : Names()}) -> {Y.Refs.list(Re.Spec.if(b, js, m)) == Y.Refs.list(Re.Spec.if(b, js, m2)) : Names()}:
  match b:
    case True{}:
      Equal.cong(Names(), Names(), x => Re.Join(js, x), Y.Refs.list(m), Y.Refs.list(m2), h)
    case False{}:
      h

def list_two(ds: Defs(), +k: Name()) -> {Y.Refs.list(Spec2(ds, k, Some{Nil{}})) == Y.Refs.list(Re.Spec(ds, k)) : Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, _}, +rest}:
      list_if(Sd.Name.is_eq(n, k), Re.Ns(T, v), Spec2(rest, k, Some{Nil{}}), Re.Spec(rest, k), list_two(rest, k))

def some_if(b: Bool, -js: Names(), -m: Re.Found(), -m2: Re.Found(), -r: Bool, l: {Y.Refs.list(m) == Y.Refs.list(m2) : Names()}, h: {Bool.or(b, r) == True{} : Bool}, go: {r == True{} : Bool} -> {m == m2 : Re.Found()}) -> {Re.Spec.if(b, js, m) == Re.Spec.if(b, js, m2) : Re.Found()}:
  match b:
    case True{}:
      Equal.cong(Names(), Re.Found(), x => Some{Re.Join(js, x)}, Y.Refs.list(m), Y.Refs.list(m2), l)
    case False{}:
      go(h)

# a name that is emptied first has the same names after, when a def has it
def some_two(ds: Defs(), +k: Name(), h: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}) -> {Spec2(ds, k, Some{Nil{}}) == Re.Spec(ds, k) : Re.Found()}:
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
      %Equal.sym(Bool, Sd.Name.is_eq(k, j), False{}, eb) : {Re.Spec.if(_, Re.Ns(T, v), Spec2(D.Defs.keep(rest, [k]), j, m)) == m : Re.Found()}
      ih
    case False{} True{}:
      %Np.name.eq(k, j, eb) : {Spec2(D.Defs.keep(rest, [k]), _, m) == Re.Spec.if(Sd.Name.is_eq(n, _), Re.Ns(T, v), Spec2(rest, _, m)) : Re.Found()}
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, turn(k, n, ea)) : {Spec2(D.Defs.keep(rest, [k]), k, m) == Re.Spec.if(_, Re.Ns(T, v), Spec2(rest, k, m)) : Re.Found()}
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

def again_one(+D0: Defs(), +k: Name(), +x: Y.Index, +j: Name()) -> {At2(Y.Index.again(k, D.Defs.keep(D0, [k]), x), j) == Pick(Sd.Name.is_eq(k, j), Spec2(D0, j, Some{Nil{}}), At2(x, j)) : Re.Found()}:
  +m = At2(Y.Index.drop(k, x), j)
  Equal.trans(Re.Found(), At2(Y.Index.again(k, D.Defs.keep(D0, [k]), x), j), Spec2(D.Defs.keep(D0, [k]), j, m), Pick(Sd.Name.is_eq(k, j), Spec2(D0, j, Some{Nil{}}), At2(x, j)), defs_get(D.Defs.keep(D0, [k]), Y.Index.drop(k, x), j),
    Equal.trans(Re.Found(), Spec2(D.Defs.keep(D0, [k]), j, m), Pick(Sd.Name.is_eq(k, j), Spec2(D0, j, m), m), Pick(Sd.Name.is_eq(k, j), Spec2(D0, j, Some{Nil{}}), At2(x, j)), spec_one(D0, k, j, m), again_if(Sd.Name.is_eq(k, j), D0, k, x, j, {==})))

# Index.again with the defs of a book
def Again(ks: Names(), +D0: Defs(), x: Y.Index) -> Y.Index:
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

def again_all(ks: Names(), +D0: Defs(), +x: Y.Index, +j: Name()) -> {At2(Again(ks, D0, x), j) == Pick(Th.Names.has(ks, j), Spec2(D0, j, Some{Nil{}}), At2(x, j)) : Re.Found()}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +x1 = Y.Index.again(k, D.Defs.keep(D0, [k]), x)
      %pick_two(Sd.Name.is_eq(k, j), Th.Names.has(rest, j), Spec2(D0, j, Some{Nil{}}), At2(x, j)) : {At2(Again(rest, D0, x1), j) == _ : Re.Found()}
      %again_one(D0, k, x, j) : {At2(Again(rest, D0, x1), j) == Pick(Th.Names.has(rest, j), Spec2(D0, j, Some{Nil{}}), _) : Re.Found()}
      again_all(rest, D0, x1, j)

# Index.again of the shelf takes the defs from the new tree
def again_is(ks: Names(), +t: Sh.Tree, +at: Ats(), +D0: Defs(), +ed: {Sh.Tree.defs(t, Nil{}) == D0 : Defs()}, +inv: Inv(t, Nil{}, at), +x: Y.Index) -> {Sh.Index.again(ks, t, at, x) == Again(ks, D0, x) : Y.Index}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      %Equal.sym(Defs(), Sh.Tree.take(t, Sh.Ways.of([k], at), V.Marks.of([k]), Nil{}), D.Defs.keep(D0, [k]),
        (%ed : {Sh.Tree.take(t, Sh.Ways.of([k], at), V.Marks.of([k]), Nil{}) == D.Defs.keep(_, [k]) : Defs()}; tree_take(t, Sh.Ways.of([k], at), [k], Nil{}, fit(t, Nil{}, [k], at, inv)))) :
        {Sh.Index.again(rest, t, at, Y.Index.again(k, _, x)) == Again(rest, D0, Y.Index.again(k, D.Defs.keep(D0, [k]), x)) : Y.Index}
      again_is(rest, t, at, D0, ed, inv, Y.Index.again(k, D.Defs.keep(D0, [k]), x))

# The names of the new book
# -------------------------

def Ks(ds: Defs()) -> Names():
  Sl.Defs.names(ds)

def has_def(b: Bool, +d: Bk.Def, -r: Defs(), +j: Name(), h: {Th.Names.has(Ks(r), j) == True{} : Bool}) -> {Th.Names.has(Ks(Sh.News.put.if(b, d, r)), j) == True{} : Bool}:
  match b d:
    case True{} Bk.Def{+n, _, _, _}:
      O.or_right(Sd.Name.is_eq(n, j), Th.Names.has(Ks(r), j), h)
    case False{} _:
      h

def put_has(new: News(), +k: Name(), +r: Defs(), +j: Name(), +h: {Th.Names.has(Ks(r), j) == True{} : Bool}) -> {Th.Names.has(Ks(Sh.News.put(new, k, r)), j) == True{} : Bool}:
  match new:
    case Nil{}:
      h
    case Con{Sh.New{+d, +i}, +rest}:
      has_def(Sd.Name.is_eq(i, k), d, Sh.News.put(rest, k, r), j, put_has(rest, k, r, j, h))

# what a book names it names with the changes too
def with_has(ds: Defs(), +cs: Choices(), +new: News(), +j: Name(), h: {Th.Names.has(Ks(ds), j) == True{} : Bool}) -> {Th.Names.has(Ks(Sh.Defs.with(ds, cs, new)), j) == True{} : Bool}:
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      put_has(new, k, Con{Bk.Def{k, T, Sh.Choice.get(cs, k, v), o}, Sh.Defs.with(rest, cs, new)}, j, Re.join_if(Sd.Name.is_eq(k, j), Th.Names.has(Ks(rest), j), Th.Names.has(Ks(Sh.Defs.with(rest, cs, new)), j), h, y => with_has(rest, cs, new, j, y)))

# some new def of the name j stands before the def k
def Puts(new: News(), +k: Name(), +j: Name()) -> Bool:
  match new:
    case Nil{}:
      False{}
    case Con{Sh.New{d, i}, rest}:
      Bool.or(Bool.and(Sd.Name.is_eq(i, k), Sd.Name.is_eq(Sh.Def.name(d), j)), Puts(rest, k, j))

def puts_if(a: Bool, b: Bool, -c: Bool, +d: Bk.Def, -r: Defs(), +j: Name(), eb: {Sd.Name.is_eq(Sh.Def.name(d), j) == b : Bool}, h: {Bool.or(Bool.and(a, b), c) == True{} : Bool}, go: {c == True{} : Bool} -> {Th.Names.has(Ks(r), j) == True{} : Bool})
  -> {Th.Names.has(Ks(Sh.News.put.if(a, d, r)), j) == True{} : Bool}:
  match a b d:
    case True{} True{} Bk.Def{+n, _, _, _}:
      N.or.l(Sd.Name.is_eq(n, j), Th.Names.has(Ks(r), j), eb)
    case True{} False{} Bk.Def{+n, _, _, _}:
      O.or_right(Sd.Name.is_eq(n, j), Th.Names.has(Ks(r), j), go(h))
    case False{} _ _:
      go(h)

def puts_put(new: News(), +k: Name(), +r: Defs(), +j: Name(), h: {Puts(new, k, j) == True{} : Bool}) -> {Th.Names.has(Ks(Sh.News.put(new, k, r)), j) == True{} : Bool}:
  match new:
    case Nil{}:
      K.ff({Th.Names.has(Ks(r), j) == True{} : Bool}, h)
    case Con{Sh.New{+d, +i}, +rest}:
      puts_if(Sd.Name.is_eq(i, k), Sd.Name.is_eq(Sh.Def.name(d), j), Puts(rest, k, j), d, Sh.News.put(rest, k, r), j, {==}, h, y => puts_put(rest, k, r, j, y))

def puts_with_if(b: Bool, +n: Name(), +k: Name(), +j: Name(), +new: News(), +x: Defs(), -c: Bool, e: {Sd.Name.is_eq(n, k) == b : Bool}, hp: {Puts(new, k, j) == True{} : Bool}, h: {Bool.or(b, c) == True{} : Bool},
  go: {c == True{} : Bool} -> {Puts(new, k, j) == True{} : Bool} -> {Th.Names.has(Ks(x), j) == True{} : Bool}) -> {Th.Names.has(Ks(Sh.News.put(new, n, x)), j) == True{} : Bool}:
  match b:
    case True{}:
      puts_put(new, n, x, j, (%Equal.sym(Name(), n, k, Np.name.eq(n, k, e)) : {Puts(new, _, j) == True{} : Bool}; hp))
    case False{}:
      put_has(new, n, x, j, go(h, hp))

def tail_has(-d: Bk.Def, +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -r: Defs(), +j: Name(), e: {d == Bk.Def{n, T, v, o} : Bk.Def}, h: {Th.Names.has(Ks(r), j) == True{} : Bool}) -> {Th.Names.has(Ks(Con{d, r}), j) == True{} : Bool}:
  %Equal.sym(Bk.Def, d, Bk.Def{n, T, v, o}, e) : {Th.Names.has(Ks(Con{_, r}), j) == True{} : Bool}
  O.or_right(Sd.Name.is_eq(n, j), Th.Names.has(Ks(r), j), h)

def puts_with(ds: Defs(), +cs: Choices(), +new: News(), +k: Name(), +j: Name(), h: {Th.Names.has(Ks(ds), k) == True{} : Bool}, hp: {Puts(new, k, j) == True{} : Bool}) -> {Th.Names.has(Ks(Sh.Defs.with(ds, cs, new)), j) == True{} : Bool}:
  match ds:
    case Nil{}:
      K.ff({Th.Names.has(Nil{}, j) == True{} : Bool}, h)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      puts_with_if(Sd.Name.is_eq(n, k), n, k, j, new, Con{Bk.Def{n, T, Sh.Choice.get(cs, n, v), o}, Sh.Defs.with(rest, cs, new)}, Th.Names.has(Ks(rest), k), {==}, hp, h,
        y => z => tail_has(Bk.Def{n, T, Sh.Choice.get(cs, n, v), o}, n, T, Sh.Choice.get(cs, n, v), o, Sh.Defs.with(rest, cs, new), j, {==}, puts_with(rest, cs, new, k, j, y, z)))

type Put<-ns: Names(), -new: News(), -j: Name()> is Data:
  Put{k: Name(), hk: {Th.Names.has(ns, k) == True{} : Bool}, hp: {Puts(new, k, j) == True{} : Bool}}

def put_more(-ns: Names(), +d: Bk.Def, +i: Name(), +rest: News(), +j: Name(), x: Put<ns, rest, j>) -> Put<ns, Con{Sh.New{d, i}, rest}, j>:
  match x:
    case Put{+k, hk, hp}:
      Put{k, hk, O.or_right(Bool.and(Sd.Name.is_eq(i, k), Sd.Name.is_eq(Sh.Def.name(d), j)), Puts(rest, k, j), hp)}

def put_if(b: Bool, -ns: Names(), +d: Bk.Def, +i: Name(), +rest: News(), +j: Name(), eb: {Sd.Name.is_eq(Sh.Def.name(d), j) == b : Bool}, hi: {Th.Names.has(ns, i) == True{} : Bool}, h: {Bool.or(b, Th.Names.has(Sh.News.names(rest), j)) == True{} : Bool},
  go: {Th.Names.has(Sh.News.names(rest), j) == True{} : Bool} -> Put<ns, rest, j>) -> Put<ns, Con{Sh.New{d, i}, rest}, j>:
  match b:
    case True{}:
      Put{i, hi, N.or.l(Bool.and(Sd.Name.is_eq(i, i), Sd.Name.is_eq(Sh.Def.name(d), j)), Puts(rest, i, j), K.and.i(Sd.Name.is_eq(i, i), Sd.Name.is_eq(Sh.Def.name(d), j), Np.name.refl(i), eb))}
    case False{}:
      put_more(ns, d, i, rest, j, go(h))

def put_at(new: News(), +ns: Names(), +j: Name(), +hn: {Th.Names.within(Sh.News.places(new), ns) == True{} : Bool}, h: {Th.Names.has(Sh.News.names(new), j) == True{} : Bool}) -> Put<ns, new, j>:
  match new:
    case Nil{}:
      K.ff(Put<ns, Nil{}, j>, h)
    case Con{Sh.New{+d, +i}, +rest}:
      put_if(Sd.Name.is_eq(Sh.Def.name(d), j), ns, d, i, rest, j, {==}, K.and.l(Th.Names.has(ns, i), Th.Names.within(Sh.News.places(rest), ns), hn), h, y => put_at(rest, ns, j, K.and.r(Th.Names.has(ns, i), Th.Names.within(Sh.News.places(rest), ns), hn), y))

def put_with(+ds: Defs(), +cs: Choices(), +new: News(), +j: Name(), x: Put<Ks(ds), new, j>) -> {Th.Names.has(Ks(Sh.Defs.with(ds, cs, new)), j) == True{} : Bool}:
  match x:
    case Put{+k, hk, hp}:
      puts_with(ds, cs, new, k, j, hk, hp)

# the names of what changes in the index
def Fresh(+cs: Choices(), +new: News()) -> Names():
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

def join_or(a: Names(), +b: Names(), +k: Name()) -> {Th.Names.has(Re.Join(a, b), k) == Bool.or(Th.Names.has(a, k), Th.Names.has(b, k)) : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      or_three(Sd.Name.is_eq(j, k), Th.Names.has(Re.Join(rest, b), k), Th.Names.has(rest, k), Th.Names.has(b, k), join_or(rest, b, k))

def fresh_in(+ds: Defs(), +cs: Choices(), +new: News(), +hc: {Th.Names.within(Sh.Choices.names(cs), Ks(ds)) == True{} : Bool}, +hn: {Th.Names.within(Sh.News.places(new), Ks(ds)) == True{} : Bool}, +j: Name(), h: {Th.Names.has(Fresh(cs, new), j) == True{} : Bool})
  -> {Th.Names.has(Ks(Sh.Defs.with(ds, cs, new)), j) == True{} : Bool}:
  either(Th.Names.has(Sh.News.names(new), j), Th.Names.has(Sh.Choices.names(cs), j), Th.Names.has(Ks(Sh.Defs.with(ds, cs, new)), j), (%join_or(Sh.News.names(new), Sh.Choices.names(cs), j) : {_ == True{} : Bool}; h),
    y => put_with(ds, cs, new, j, put_at(new, Ks(ds), j, hn, y)), y => with_has(ds, cs, new, j, O.has_in(Sh.Choices.names(cs), Ks(ds), j, hc, y)))

# What did not change
# -------------------

def spec_new_if(b: Bool, +d: Bk.Def, +r: Defs(), +j: Name(), e: {Sd.Name.is_eq(Sh.Def.name(d), j) == False{} : Bool}) -> {Re.Spec(Sh.News.put.if(b, d, r), j) == Re.Spec(r, j) : Re.Found()}:
  match b d:
    case True{} Bk.Def{+n, +T, +v, _}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, j), False{}, e) : {Re.Spec.if(_, Re.Ns(T, v), Re.Spec(r, j)) == Re.Spec(r, j) : Re.Found()}
      {==}
    case False{} _:
      {==}

def spec_put_no(new: News(), +k: Name(), +r: Defs(), +j: Name(), +h: {Th.Names.has(Sh.News.names(new), j) == False{} : Bool}) -> {Re.Spec(Sh.News.put(new, k, r), j) == Re.Spec(r, j) : Re.Found()}:
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{+d, +i}, +rest}:
      Equal.trans(Re.Found(), Re.Spec(Sh.News.put.if(Sd.Name.is_eq(i, k), d, Sh.News.put(rest, k, r)), j), Re.Spec(Sh.News.put(rest, k, r), j), Re.Spec(r, j),
        spec_new_if(Sd.Name.is_eq(i, k), d, Sh.News.put(rest, k, r), j, or_no_l(Sd.Name.is_eq(Sh.Def.name(d), j), Th.Names.has(Sh.News.names(rest), j), h)), spec_put_no(rest, k, r, j, or_no_r(Sd.Name.is_eq(Sh.Def.name(d), j), Th.Names.has(Sh.News.names(rest), j), h)))

def spec_body(b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +cs: Choices(), +j: Name(), -m: Re.Found(), -m2: Re.Found(), +e: {Sd.Name.is_eq(k, j) == b : Bool}, h: {Th.Names.has(Sh.Choices.names(cs), j) == False{} : Bool}, ih: {m == m2 : Re.Found()})
  -> {Re.Spec.if(b, Re.Ns(T, Sh.Choice.get(cs, k, v)), m) == Re.Spec.if(b, Re.Ns(T, v), m2) : Re.Found()}:
  match b:
    case True{}:
      %Equal.sym(Bk.Term, Sh.Choice.get(cs, k, v), v, choice_no(cs, k, v, (%Equal.sym(Name(), k, j, Np.name.eq(k, j, e)) : {Th.Names.has(Sh.Choices.names(cs), _) == False{} : Bool}; h))) : {Re.Spec.if(True{}, Re.Ns(T, _), m) == Re.Spec.if(True{}, Re.Ns(T, v), m2) : Re.Found()}
      Equal.cong(Re.Found(), Re.Found(), x => Re.Spec.if(True{}, Re.Ns(T, v), x), m, m2, ih)
    case False{}:
      ih

def spec_with(ds: Defs(), +cs: Choices(), +new: News(), +j: Name(), +h: {Th.Names.has(Fresh(cs, new), j) == False{} : Bool}) -> {Re.Spec(Sh.Defs.with(ds, cs, new), j) == Re.Spec(ds, j) : Re.Found()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +r = {Con{Bk.Def{k, T, Sh.Choice.get(cs, k, v), o}, Sh.Defs.with(rest, cs, new)} : Defs()}
      Equal.trans(Re.Found(), Re.Spec(Sh.News.put(new, k, r), j), Re.Spec(r, j), Re.Spec(Con{Bk.Def{k, T, v, o}, rest}, j), spec_put_no(new, k, r, j, join_no_l(Sh.News.names(new), Sh.Choices.names(cs), j, h)),
        spec_body(Sd.Name.is_eq(k, j), k, T, v, cs, j, Re.Spec(Sh.Defs.with(rest, cs, new), j), Re.Spec(rest, j), {==}, join_no_r(Sh.News.names(new), Sh.Choices.names(cs), j, h), spec_with(rest, cs, new, j, h)))

# The looks that the index allows
# -------------------------------

def L(ds: Defs()) -> Nat:
  Re.Left(ds, Nil{})

def defs_n(ds: Defs(), +x: Y.Index) -> {Re.Ix.n(Y.Index.defs(ds, x)) == Nat.add(L(ds), Re.Ix.n(x)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      +mid = Y.Index.defs(rest, x)
      +js = Re.Ns(T, v)
      %Equal.sym(Names(), Y.Def.refs(T, v), js, Re.ns_is(T, v)) : {Re.Ix.n(Y.Index.put(n, _, mid)) == 1n+Nat.add(Nat.add(Re.Len(js), L(rest)), Re.Ix.n(x)) : Nat}
      %Equal.sym(Nat, Re.Ix.n(Y.Index.put(n, js, mid)), Nat.add(Re.Len(js), 1n+Re.Ix.n(mid)), Re.put_n(mid, n, js)) : {_ == 1n+Nat.add(Nat.add(Re.Len(js), L(rest)), Re.Ix.n(x)) : Nat}
      %Equal.sym(Nat, Re.Ix.n(mid), Nat.add(L(rest), Re.Ix.n(x)), defs_n(rest, x)) : {Nat.add(Re.Len(js), 1n+_) == 1n+Nat.add(Nat.add(Re.Len(js), L(rest)), Re.Ix.n(x)) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.add(Re.Len(js), L(rest)), Re.Ix.n(x)), Nat.add(Re.Len(js), Nat.add(L(rest), Re.Ix.n(x))), K.add.assoc(Re.Len(js), L(rest), Re.Ix.n(x))) : {Nat.add(Re.Len(js), 1n+Nat.add(L(rest), Re.Ix.n(x))) == 1n+_ : Nat}
      K.add.succ(Re.Len(js), Nat.add(L(rest), Re.Ix.n(x)))

def drop_n(+k: Name(), x: Y.Index) -> {Re.Ix.n(Y.Index.drop(k, x)) == Re.Ix.n(x) : Nat}:
  match x:
    case Y.Index{_, _}:
      {==}

def one_n(+ds: Defs(), +k: Name(), +x: Y.Index) -> {Re.Ix.n(Y.Index.again(k, ds, x)) == Nat.add(L(ds), Re.Ix.n(x)) : Nat}:
  %drop_n(k, x) : {Re.Ix.n(Y.Index.again(k, ds, x)) == Nat.add(L(ds), _) : Nat}
  defs_n(ds, Y.Index.drop(k, x))

def le_up(a: Nat, +b: Nat) -> Re.LeP(b, Nat.add(a, b)):
  match a:
    case 0n:
      K.le.refl(b)
    case 1n++p:
      K.le.succ(b, Nat.add(p, b), le_up(p, b))

def two_cost(a: Bool, b: Bool, +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Defs(), +l: Nat, +l2: Nat, +ih: Re.LeP(l, Nat.add(L(kept), l2))) ->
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

def left_two(ds: Defs(), +k: Name(), +out: Names()) -> Re.LeP(Re.Left(ds, out), Nat.add(L(D.Defs.keep(ds, [k])), Re.Left(ds, Con{k, out}))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      two_cost(Sd.Name.is_eq(k, n), Th.Names.has(out, n), n, T, v, o, D.Defs.keep(rest, [k]), Re.Left(rest, out), Re.Left(rest, Con{k, out}), left_two(rest, k, out))

def again_n(ks: Names(), +D0: Defs(), +out: Names(), +x: Y.Index, h: Re.LeP(Re.Left(D0, Re.Join(ks, out)), Re.Ix.n(x))) -> Re.LeP(Re.Left(D0, out), Re.Ix.n(Again(ks, D0, x))):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      +one = D.Defs.keep(D0, [k])
      +a = Re.Left(D0, Con{k, Re.Join(rest, out)})
      again_n(rest, D0, out, Y.Index.again(k, one, x), (%Equal.sym(Nat, Re.Ix.n(Y.Index.again(k, one, x)), Nat.add(L(one), Re.Ix.n(x)), one_n(one, k, x)) : Re.LeP(Re.Left(D0, Re.Join(rest, out)), _);
        K.le.trans(Re.Left(D0, Re.Join(rest, out)), Nat.add(L(one), a), Nat.add(L(one), Re.Ix.n(x)), left_two(D0, k, Re.Join(rest, out)), K.le.mono(L(one), a, Re.Ix.n(x), h))))

def new_cost(b: Bool, +d: Bk.Def, +r: Defs(), +out: Names(), e: {Th.Names.has(out, Sh.Def.name(d)) == True{} : Bool}) -> {Re.Left(Sh.News.put.if(b, d, r), out) == Re.Left(r, out) : Nat}:
  match b d:
    case True{} Bk.Def{+n, +T, +v, _}:
      %Equal.sym(Bool, Th.Names.has(out, n), True{}, e) : {Re.Cost(_, Re.Ns(T, v), Re.Left(r, out)) == Re.Left(r, out) : Nat}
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
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, go({==})), e))
    case False{}:
      {==}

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

def less_app_if(b: Bool, +d: Bk.Def, -a: Defs(), -m: Defs(), -y: Defs(), h: {Onto(a, m) == y : Defs()}) -> {Onto(Sl.Defs.drop.if(b, d, a), m) == Sl.Defs.drop.if(b, d, y) : Defs()}:
  match b:
    case True{}:
      h
    case False{}:
      Equal.cong(Defs(), Defs(), z => Con{d, z}, Onto(a, m), y, h)

def less_app(ds: Defs(), +n: Name(), +m: Defs()) -> {Onto(Less(ds, n), Less(m, n)) == Less(Onto(ds, m), n) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      less_app_if(Th.Names.has([n], k), Bk.Def{k, T, v, o}, Less(rest, n), Less(m, n), Less(Onto(rest, m), n), less_app(rest, n, m))

def less_none(ds: Defs(), +n: Name(), +m: Defs(), +h: {NoneIn(ds, [n]) == True{} : Bool}) -> {Onto(ds, Less(m, n)) == Less(Onto(ds, m), n) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %Equal.sym(Bool, Th.Names.has([n], k), False{}, not_true(Th.Names.has([n], k), K.and.l(Bool.not(Th.Names.has([n], k)), NoneIn(rest, [n]), h))) : {Con{Bk.Def{k, T, v, o}, Onto(rest, Less(m, n))} == Sl.Defs.drop.if(_, Bk.Def{k, T, v, o}, Less(Onto(rest, m), n)) : Defs()}
      Equal.cong(Defs(), Defs(), z => Con{Bk.Def{k, T, v, o}, z}, Onto(rest, Less(m, n)), Less(Onto(rest, m), n), less_none(rest, n, m, K.and.r(Bool.not(Th.Names.has([n], k)), NoneIn(rest, [n]), h)))

def less_no_tree(t: Sh.Tree, +n: Name(), +m: Defs(), h: Fit(t, Sh.Ways.none{}, [n])) -> {Sh.Tree.defs(t, Less(m, n)) == Less(Sh.Tree.defs(t, m), n) : Defs()}:
  match t h:
    case Sh.Tree.leaf{ds} h:
      less_none(ds, n, m, h)
    case Sh.Tree.node{+l, +r} Tuple{a, b}:
      take_two(Sh.Tree.defs(r, Less(m, n)), Less(Sh.Tree.defs(r, m), n), Less(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), n), x => Sh.Tree.defs(l, x), less_no_tree(r, n, m, b), less_no_tree(l, n, Sh.Tree.defs(r, m), a))

def tree_less(t: Sh.Tree, w: Sh.Ways, +n: Name(), +m: Defs(), h: Fit(t, w, [n])) -> {Sh.Tree.defs(Sh.Tree.less(t, w, n), Less(m, n)) == Less(Sh.Tree.defs(t, m), n) : Defs()}:
  match t w h:
    case t Sh.Ways.none{} h:
      less_no_tree(t, n, m, h)
    case Sh.Tree.leaf{ds} Sh.Ways.here{} _:
      less_app(ds, n, m)
    case Sh.Tree.leaf{ds} Sh.Ways.node{_, _} _:
      less_app(ds, n, m)
    case Sh.Tree.node{+l, +r} Sh.Ways.here{} Tuple{a, b}:
      take_two(Sh.Tree.defs(Sh.Tree.less(r, Sh.Ways.here{}, n), Less(m, n)), Less(Sh.Tree.defs(r, m), n), Less(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), n), x => Sh.Tree.defs(Sh.Tree.less(l, Sh.Ways.here{}, n), x),
        tree_less(r, Sh.Ways.here{}, n, m, b), tree_less(l, Sh.Ways.here{}, n, Sh.Tree.defs(r, m), a))
    case Sh.Tree.node{+l, +r} Sh.Ways.node{+u, +v} Tuple{a, b}:
      take_two(Sh.Tree.defs(Sh.Tree.less(r, v, n), Less(m, n)), Less(Sh.Tree.defs(r, m), n), Less(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), n), x => Sh.Tree.defs(Sh.Tree.less(l, u, n), x),
        tree_less(r, v, n, m, b), tree_less(l, u, n, Sh.Tree.defs(r, m), a))

# the ways of the other names stay
def AtLess(+n: Name(), +at: Ats()) -> Ats():
  Nm.Trie.set(List<&2, List<&2, Bool>>, n, None{}, at)

def in_less(+n: Name(), +at: Ats(), +k: Name(), +p: Way(), ne: {Th.Names.has([n], k) == False{} : Bool}, i: In<Sh.At.get(at, k), p>) -> In<Sh.At.get(AtLess(n, at), k), p>:
  %Equal.sym(Maybe<&2, List<&2, Way()>>, Nm.Trie.get(List<&2, List<&2, Bool>>, k, AtLess(n, at)), Nm.Trie.get(List<&2, List<&2, Bool>>, k, at), Np.get.other(List<&2, List<&2, Bool>>, k, n, None{}, at, turn(n, k, or_no_l(Sd.Name.is_eq(n, k), False{}, ne)))) : In<Sh.At.list(_), p>
  i

def less_all_if(b: Bool, +d: Bk.Def, +n: Name(), -r: Defs(), +at: Ats(), +p: Way(), e: {Th.Names.has([n], Sh.Def.name(d)) == b : Bool}, i: In<Sh.At.get(at, Sh.Def.name(d)), p>, h: AllIn(r, AtLess(n, at), p)) -> AllIn(Sl.Defs.drop.if(b, d, r), AtLess(n, at), p):
  match b:
    case True{}:
      h
    case False{}:
      (in_less(n, at, Sh.Def.name(d), p, e, i), h)

def less_all(ds: Defs(), +n: Name(), +at: Ats(), +p: Way(), h: AllIn(ds, at, p)) -> AllIn(Less(ds, n), AtLess(n, at), p):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Tuple{i, more}:
      less_all_if(Th.Names.has([n], k), Bk.Def{k, T, v, o}, n, Less(rest, n), at, p, {==}, i, less_all(rest, n, at, p, more))

def none_all(ds: Defs(), +n: Name(), +at: Ats(), +p: Way(), +hn: {NoneIn(ds, [n]) == True{} : Bool}, h: AllIn(ds, at, p)) -> AllIn(ds, AtLess(n, at), p):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{+d, +rest} Tuple{i, more}:
      (in_less(n, at, Sh.Def.name(d), p, not_true(Th.Names.has([n], Sh.Def.name(d)), K.and.l(Bool.not(Th.Names.has([n], Sh.Def.name(d))), NoneIn(rest, [n]), hn)), i),
        none_all(rest, n, at, p, K.and.r(Bool.not(Th.Names.has([n], Sh.Def.name(d))), NoneIn(rest, [n]), hn), more))

def none_inv(t: Sh.Tree, +n: Name(), +back: Way(), +at: Ats(), f: Fit(t, Sh.Ways.none{}, [n]), h: Inv(t, back, at)) -> Inv(t, back, AtLess(n, at)):
  match t f h:
    case Sh.Tree.leaf{ds} f h:
      none_all(ds, n, at, Sh.Way.back(back, Nil{}), f, h)
    case Sh.Tree.node{l, r} Tuple{f, g} Tuple{a, b}:
      (none_inv(l, n, Con{False{}, back}, at, f, a), none_inv(r, n, Con{True{}, back}, at, g, b))

def less_inv(t: Sh.Tree, w: Sh.Ways, +n: Name(), +back: Way(), +at: Ats(), f: Fit(t, w, [n]), h: Inv(t, back, at)) -> Inv(Sh.Tree.less(t, w, n), back, AtLess(n, at)):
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

def cut_same(c: Bool, b: Bool, -js: Names(), -m: Re.Found(), e: {b == c : Bool}) -> {Cut(c, m) == Cut(c, Re.Spec.if(b, js, m)) : Re.Found()}:
  match c b:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      K.ft({m == Some{Re.Join(js, Y.Refs.list(m))} : Re.Found()}, e)

def cut_out(c: Bool, b: Bool, -js: Names(), -m: Re.Found(), no: {c == True{} : Bool} -> {b == False{} : Bool}) -> {Re.Spec.if(b, js, Cut(c, m)) == Cut(c, Re.Spec.if(b, js, m)) : Re.Found()}:
  match c b:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      K.ft({Some{Re.Join(js, Nil{})} == None{} : Re.Found()}, no({==}))

def spec_less_if(a: Bool, +n: Name(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), +j: Name(), +ea: {Sd.Name.is_eq(n, k) == a : Bool}, ih: {Re.Spec(Less(rest, n), j) == Cut(Sd.Name.is_eq(n, j), Re.Spec(rest, j)) : Re.Found()}) ->
  {Re.Spec(Sl.Defs.drop.if(Bool.or(a, False{}), Bk.Def{k, T, v, o}, Less(rest, n)), j) == Cut(Sd.Name.is_eq(n, j), Re.Spec.if(Sd.Name.is_eq(k, j), Re.Ns(T, v), Re.Spec(rest, j))) : Re.Found()}:
  match a:
    case True{}:
      Equal.trans(Re.Found(), Re.Spec(Less(rest, n), j), Cut(Sd.Name.is_eq(n, j), Re.Spec(rest, j)), Cut(Sd.Name.is_eq(n, j), Re.Spec.if(Sd.Name.is_eq(k, j), Re.Ns(T, v), Re.Spec(rest, j))), ih,
        cut_same(Sd.Name.is_eq(n, j), Sd.Name.is_eq(k, j), Re.Ns(T, v), Re.Spec(rest, j), (%Np.name.eq(n, k, ea) : {Sd.Name.is_eq(_, j) == Sd.Name.is_eq(n, j) : Bool}; {==})))
    case False{}:
      %Equal.sym(Re.Found(), Re.Spec(Less(rest, n), j), Cut(Sd.Name.is_eq(n, j), Re.Spec(rest, j)), ih) : {Re.Spec.if(Sd.Name.is_eq(k, j), Re.Ns(T, v), _) == Cut(Sd.Name.is_eq(n, j), Re.Spec.if(Sd.Name.is_eq(k, j), Re.Ns(T, v), Re.Spec(rest, j))) : Re.Found()}
      cut_out(Sd.Name.is_eq(n, j), Sd.Name.is_eq(k, j), Re.Ns(T, v), Re.Spec(rest, j), y => (%Np.name.eq(n, j, y) : {Sd.Name.is_eq(k, _) == False{} : Bool}; turn(n, k, ea)))

def spec_less(ds: Defs(), +n: Name(), +j: Name()) -> {Re.Spec(Less(ds, n), j) == Cut(Sd.Name.is_eq(n, j), Re.Spec(ds, j)) : Re.Found()}:
  match ds:
    case Nil{}:
      cut_none(Sd.Name.is_eq(n, j))
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      spec_less_if(Sd.Name.is_eq(n, k), n, k, T, v, o, rest, j, {==}, spec_less(rest, n, j))

def refs_less(b: Bool, +n: Name(), +refs: Nm.Trie<Names()>, +j: Name(), +e: {Sd.Name.is_eq(n, j) == b : Bool}) -> {Nm.Trie.get(Names(), j, Nm.Trie.set(Names(), n, None{}, refs)) == Cut(b, Nm.Trie.get(Names(), j, refs)) : Re.Found()}:
  match b:
    case True{}:
      %Np.name.eq(n, j, e) : {Nm.Trie.get(Names(), _, Nm.Trie.set(Names(), n, None{}, refs)) == None{} : Re.Found()}
      Np.get.same(Names(), n, None{}, refs)
    case False{}:
      Np.get.other(Names(), j, n, None{}, refs, turn(n, j, e))

def x_less(x: Sh.Shelf, +n: Name(), +j: Name()) -> {At2(Sh.Shelf.x(Sh.Shelf.less(x, n)), j) == Cut(Sd.Name.is_eq(n, j), At2(Sh.Shelf.x(x), j)) : Re.Found()}:
  match x:
    case Sh.Shelf{t, at, Y.Index{+refs, m}, by}:
      refs_less(Sd.Name.is_eq(n, j), n, refs, j, {==})

def n_less(x: Sh.Shelf, -n: Name()) -> {Re.Ix.n(Sh.Shelf.x(Sh.Shelf.less(x, n))) == Re.Ix.n(Sh.Shelf.x(x)) : Nat}:
  match x:
    case Sh.Shelf{t, at, Y.Index{refs, m}, by}:
      {==}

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

# A shelf with its book
# ---------------------

type Ok<-x: Sh.Shelf, -ds: Defs()> is Data:
  Ok{t: Sh.Tree, at: Ats(), ix: Y.Index, by: Maybe<&2, Nm.Trie<Names()>>, e: {x == Sh.Shelf{t, at, ix, by} : Sh.Shelf}, ed: {Sh.Tree.defs(t, Nil{}) == ds : Defs()}, inv: Inv(t, Nil{}, at)}

def ok_with(-x0: Sh.Shelf, +ds0: Defs(), +cs: Choices(), +new: News(), h: Ok<x0, ds0>) -> Ok<Sh.Shelf.with(x0, cs, new), Sh.Defs.with(ds0, cs, new)>:
  match h:
    case Ok{+t, +at, +ix, +by, e, ed, +inv}:
      +w = Sh.Ways.of(Places(cs, new), at)
      +t2 = Sh.Tree.with(t, w, cs, new)
      +at2 = Sh.At.news(new, at, at)
      %Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, by}, e) : Ok<Sh.Shelf.with(_, cs, new), Sh.Defs.with(ds0, cs, new)>
      Ok{t2, at2, Sh.Index.again(Fresh(cs, new), t2, at2, ix), Sh.By.with(by, Fresh(cs, new), Sh.Index.again(Fresh(cs, new), t2, at2, ix)), {==}, (%ed : {Sh.Tree.defs(t2, Nil{}) == Sh.Defs.with(_, cs, new) : Defs()}; tree_with(t, w, cs, new, Nil{}, fit(t, Nil{}, Places(cs, new), at, inv))), with_inv(t, w, cs, new, Nil{}, at, inv)}

def ok_less(-x0: Sh.Shelf, +ds0: Defs(), +n: Name(), h: Ok<x0, ds0>) -> Ok<Sh.Shelf.less(x0, n), Less(ds0, n)>:
  match h:
    case Ok{+t, +at, Y.Index{+refs, +m}, +by, e, ed, +inv}:
      +w = Sh.Ways.of([n], at)
      +f = fit(t, Nil{}, [n], at, inv)
      %Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, Y.Index{refs, m}, by}, e) : Ok<Sh.Shelf.less(_, n), Less(ds0, n)>
      Ok{Sh.Tree.less(t, w, n), AtLess(n, at), Y.Index{Nm.Trie.set(Names(), n, None{}, refs), m}, by, {==}, (%ed : {Sh.Tree.defs(Sh.Tree.less(t, w, n), Nil{}) == Less(_, n) : Defs()}; tree_less(t, w, n, Nil{}, f)), less_inv(t, w, n, Nil{}, at, f, inv)}

def ok_users(-x0: Sh.Shelf, -ds: Defs(), h: Ok<x0, ds>) -> Ok<Sh.Shelf.users(x0), ds>:
  match h:
    case Ok{+t, +at, +ix, +by, e, ed, inv}:
      %Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, by}, e) : Ok<Sh.Shelf.users(_), ds>
      Ok{t, at, ix, Sh.Users.of(by, ix, u => Sl.Defs.names(Sh.Tree.defs(t, Nil{}))), {==}, ed, inv}

def shelf_ok_go(-x: Sh.Shelf, -ds0a: Defs(), p: Sp.Shelf.For<x, ds0a>, +ds: Defs(), +ea: {ds == ds0a : Defs()}) -> Ok<x, ds>:
  match p:
    case Sp.For.of{e}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.of(ds), Equal.trans(Sh.Shelf, x, Sh.Shelf.of(ds0a), Sh.Shelf.of(ds), e, Equal.cong(Defs(), Sh.Shelf, u => Sh.Shelf.of(u), ds0a, ds, Equal.sym(Defs(), ds, ds0a, ea)))) : Ok<_, ds>
      Ok{Sh.Tree.of(ds), Sh.At.of(Sh.Tree.of(ds), Nil{}, Nm.Trie.empty{}), Y.Index.of(ds), None{}, {==}, tree_of(ds), of_inv(Sh.Tree.of(ds), Nil{}, Nm.Trie.empty{})}
    case Sp.For.with{+x0, +ds0, +cs, +new, p, _, _, ex, ed}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.with(x0, cs, new), ex) : Ok<_, ds>
      %Equal.sym(Defs(), ds, Sh.Defs.with(ds0, cs, new), Equal.trans(Defs(), ds, ds0a, Sh.Defs.with(ds0, cs, new), ea, ed)) : Ok<Sh.Shelf.with(x0, cs, new), _>
      ok_with(x0, ds0, cs, new, shelf_ok_go(x0, ds0, p, ds0, {==}))
    case Sp.For.less{+x0, +ds0, +n, p, ex, ed}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.less(x0, n), ex) : Ok<_, ds>
      %Equal.sym(Defs(), ds, Less(ds0, n), Equal.trans(Defs(), ds, ds0a, Less(ds0, n), ea, ed)) : Ok<Sh.Shelf.less(x0, n), _>
      ok_less(x0, ds0, n, shelf_ok_go(x0, ds0, p, ds0, {==}))
    case Sp.For.users{+x0, p, ex}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.users(x0), ex) : Ok<_, ds>
      ok_users(x0, ds, shelf_ok_go(x0, ds0a, p, ds, ea))

def shelf_ok(-x: Sh.Shelf, +ds: Defs(), p: Sp.Shelf.For<x, ds>) -> Ok<x, ds>:
  shelf_ok_go(x, ds, p, ds, {==})

def ok_take(-x: Sh.Shelf, +ds: Defs(), +ks: Names(), h: Ok<x, ds>) -> {Sh.Shelf.take(x, ks, V.Marks.of(ks)) == D.Defs.keep(ds, ks) : Defs()}:
  match h:
    case Ok{+t, +at, +ix, +by, e, ed, +inv}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf{t, at, ix, by}, e) : {Sh.Shelf.take(_, ks, V.Marks.of(ks)) == D.Defs.keep(ds, ks) : Defs()}
      %ed : {Sh.Tree.take(t, Sh.Ways.of(ks, at), V.Marks.of(ks), Nil{}) == D.Defs.keep(_, ks) : Defs()}
      tree_take(t, Sh.Ways.of(ks, at), ks, Nil{}, fit(t, Nil{}, ks, at, inv))

def ok_defs(-x: Sh.Shelf, -ds: Defs(), h: Ok<x, ds>) -> {Sh.Shelf.defs(x) == ds : Defs()}:
  match h:
    case Ok{+t, +at, +ix, +by, e, ed, _}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf{t, at, ix, by}, e) : {Sh.Shelf.defs(_) == ds : Defs()}
      ed

# the shelf gives the defs of the names, as the book has them
def take(-x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +ks: Names()) -> {Sh.Shelf.take(x, ks, V.Marks.of(ks)) == D.Defs.keep(ds, ks) : Defs()}:
  ok_take(x, ds, ks, shelf_ok(x, ds, p))

def defs(-x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>) -> {Sh.Shelf.defs(x) == ds : Defs()}:
  ok_defs(x, ds, shelf_ok(x, ds, p))

def index_with(-x0: Sh.Shelf, +ds0: Defs(), +cs: Choices(), +new: News(), h: Ok<x0, ds0>) -> {Sh.Shelf.x(Sh.Shelf.with(x0, cs, new)) == Again(Fresh(cs, new), Sh.Defs.with(ds0, cs, new), Sh.Shelf.x(x0)) : Y.Index}:
  match h:
    case Ok{+t, +at, +ix, +by, e, ed, +inv}:
      +w = Sh.Ways.of(Places(cs, new), at)
      +t2 = Sh.Tree.with(t, w, cs, new)
      %Equal.sym(Sh.Shelf, x0, Sh.Shelf{t, at, ix, by}, e) : {Sh.Shelf.x(Sh.Shelf.with(_, cs, new)) == Again(Fresh(cs, new), Sh.Defs.with(ds0, cs, new), Sh.Shelf.x(_)) : Y.Index}
      again_is(Fresh(cs, new), t2, Sh.At.news(new, at, at), Sh.Defs.with(ds0, cs, new), (%ed : {Sh.Tree.defs(t2, Nil{}) == Sh.Defs.with(_, cs, new) : Defs()}; tree_with(t, w, cs, new, Nil{}, fit(t, Nil{}, Places(cs, new), at, inv))), with_inv(t, w, cs, new, Nil{}, at, inv), ix)

def users_x(x: Sh.Shelf) -> {Sh.Shelf.x(Sh.Shelf.users(x)) == Sh.Shelf.x(x) : Y.Index}:
  match x:
    case Sh.Shelf{t, at, ix, by}:
      {==}

def pick_if(b: Bool, +D0: Defs(), +ds0: Defs(), +j: Name(), t: {b == True{} : Bool} -> {Th.Names.has(Ks(D0), j) == True{} : Bool}, f: {b == False{} : Bool} -> {Re.Spec(D0, j) == Re.Spec(ds0, j) : Re.Found()}) -> {Pick(b, Spec2(D0, j, Some{Nil{}}), Re.Spec(ds0, j)) == Re.Spec(D0, j) : Re.Found()}:
  match b:
    case True{}:
      some_two(D0, j, t({==}))
    case False{}:
      Equal.sym(Re.Found(), Re.Spec(D0, j), Re.Spec(ds0, j), f({==}))

def empty_get(+j: Name()) -> {Nm.Trie.get(Names(), j, Nm.Trie.empty{}) == None{} : Re.Found()}:
  Np.to.get(Names(), y => {y == None{} : Re.Found()}, j, Nm.Trie.empty{}, {==})

def of_get(+ds: Defs(), +j: Name()) -> {At2(Y.Index.of(ds), j) == Spec2(ds, j, None{}) : Re.Found()}:
  %empty_get(j) : {At2(Y.Index.of(ds), j) == Spec2(ds, j, _) : Re.Found()}
  defs_get(ds, Y.Index{Nm.Trie.empty{}, 0n}, j)

# the index of the shelf has for each name what the defs of this name name
def serves_go(-x: Sh.Shelf, -ds0a: Defs(), p: Sp.Shelf.For<x, ds0a>, +ds: Defs(), +ea: {ds == ds0a : Defs()}, +j: Name()) -> {At2(Sh.Shelf.x(x), j) == Re.Spec(ds, j) : Re.Found()}:
  match p:
    case Sp.For.of{e}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.of(ds), Equal.trans(Sh.Shelf, x, Sh.Shelf.of(ds0a), Sh.Shelf.of(ds), e, Equal.cong(Defs(), Sh.Shelf, u => Sh.Shelf.of(u), ds0a, ds, Equal.sym(Defs(), ds, ds0a, ea)))) : {At2(Sh.Shelf.x(_), j) == Re.Spec(ds, j) : Re.Found()}
      Equal.trans(Re.Found(), At2(Y.Index.of(ds), j), Spec2(ds, j, None{}), Re.Spec(ds, j), of_get(ds, j), spec_two(ds, j))
    case Sp.For.with{+x0, +ds0, +cs, +new, +p, +hc, +hn, ex, ed}:
      +D0 = Sh.Defs.with(ds0, cs, new)
      +ks = Fresh(cs, new)
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.with(x0, cs, new), ex) : {At2(Sh.Shelf.x(_), j) == Re.Spec(ds, j) : Re.Found()}
      %Equal.sym(Defs(), ds, D0, Equal.trans(Defs(), ds, ds0a, D0, ea, ed)) : {At2(Sh.Shelf.x(Sh.Shelf.with(x0, cs, new)), j) == Re.Spec(_, j) : Re.Found()}
      %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.with(x0, cs, new)), Again(ks, D0, Sh.Shelf.x(x0)), index_with(x0, ds0, cs, new, shelf_ok(x0, ds0, p))) : {At2(_, j) == Re.Spec(D0, j) : Re.Found()}
      %Equal.sym(Re.Found(), At2(Again(ks, D0, Sh.Shelf.x(x0)), j), Pick(Th.Names.has(ks, j), Spec2(D0, j, Some{Nil{}}), At2(Sh.Shelf.x(x0), j)), again_all(ks, D0, Sh.Shelf.x(x0), j)) : {_ == Re.Spec(D0, j) : Re.Found()}
      %Equal.sym(Re.Found(), At2(Sh.Shelf.x(x0), j), Re.Spec(ds0, j), serves_go(x0, ds0, p, ds0, {==}, j)) : {Pick(Th.Names.has(ks, j), Spec2(D0, j, Some{Nil{}}), _) == Re.Spec(D0, j) : Re.Found()}
      pick_if(Th.Names.has(ks, j), D0, ds0, j, y => fresh_in(ds0, cs, new, hc, hn, j, y), y => spec_with(ds0, cs, new, j, y))
    case Sp.For.less{+x0, +ds0, +n, p, ex, ed}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.less(x0, n), ex) : {At2(Sh.Shelf.x(_), j) == Re.Spec(ds, j) : Re.Found()}
      %Equal.sym(Defs(), ds, Less(ds0, n), Equal.trans(Defs(), ds, ds0a, Less(ds0, n), ea, ed)) : {At2(Sh.Shelf.x(Sh.Shelf.less(x0, n)), j) == Re.Spec(_, j) : Re.Found()}
      %Equal.sym(Re.Found(), Re.Spec(Less(ds0, n), j), Cut(Sd.Name.is_eq(n, j), Re.Spec(ds0, j)), spec_less(ds0, n, j)) : {At2(Sh.Shelf.x(Sh.Shelf.less(x0, n)), j) == _ : Re.Found()}
      %serves_go(x0, ds0, p, ds0, {==}, j) : {At2(Sh.Shelf.x(Sh.Shelf.less(x0, n)), j) == Cut(Sd.Name.is_eq(n, j), _) : Re.Found()}
      x_less(x0, n, j)
    case Sp.For.users{+x0, p, ex}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.users(x0), ex) : {At2(Sh.Shelf.x(_), j) == Re.Spec(ds, j) : Re.Found()}
      %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.users(x0)), Sh.Shelf.x(x0), users_x(x0)) : {At2(_, j) == Re.Spec(ds, j) : Re.Found()}
      serves_go(x0, ds0a, p, ds, ea, j)

def serves(-x: Sh.Shelf, +ds: Defs(), p: Sp.Shelf.For<x, ds>, +j: Name()) -> {At2(Sh.Shelf.x(x), j) == Re.Spec(ds, j) : Re.Found()}:
  serves_go(x, ds, p, ds, {==}, j)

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
    case Sp.For.users{+x0, p, ex}:
      %Equal.sym(Sh.Shelf, x, Sh.Shelf.users(x0), ex) : Re.LeP(L(ds), Re.Ix.n(Sh.Shelf.x(_)))
      %Equal.sym(Y.Index, Sh.Shelf.x(Sh.Shelf.users(x0)), Sh.Shelf.x(x0), users_x(x0)) : Re.LeP(L(ds), Re.Ix.n(_))
      enough_go(x0, ds0a, p, ds, ea)

def enough(-x: Sh.Shelf, +ds: Defs(), p: Sp.Shelf.For<x, ds>) -> Re.LeP(L(ds), Re.Ix.n(Sh.Shelf.x(x))):
  enough_go(x, ds, p, ds, {==})

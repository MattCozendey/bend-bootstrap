import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../small.bend as Sb

# The tree of a book
# ==================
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

# The names as a set
# ------------------

def Marks(ks: Names()) -> Nm.Trie<Bool>:
  Sb.Names.all(ks, Nm.Trie.empty{})

def or.l(-a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {Bool.or(_, b) == True{} : Bool}
  {==}

def or.r(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def is_marked(m: Maybe<&2, Bool>) -> Bool:
  Maybe.is_some(&2, Bool, m)

def marks_put(b: Bool, +j: Name(), +k: Name(), +s: Nm.Trie<Bool>, -r: Bool, ih: {Y.Marks.has(k, s) == r : Bool}, +e: {Sd.Name.is_eq(j, k) == b : Bool}) ->
  {Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{True{}}, s)) == Bool.or(b, r) : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Y.Marks.has(_, Nm.Trie.set(Bool, j, Some{True{}}, s)) == True{} : Bool}
      Equal.cong(Maybe<&2, Bool>, Bool, m => is_marked(m), Nm.Trie.get(Bool, j, Nm.Trie.set(Bool, j, Some{True{}}, s)), Some{True{}}, Np.get.same(Bool, j, Some{True{}}, s))
    case False{}:
      Equal.trans(Bool, Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{True{}}, s)), Y.Marks.has(k, s), r,
        Equal.cong(Maybe<&2, Bool>, Bool, m => is_marked(m), Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, j, Some{True{}}, s)), Nm.Trie.get(Bool, k, s),
          Np.get.other(Bool, k, j, Some{True{}}, s, Np.name.sym(j, k, e))), ih)

def marks(ks: Names(), +k: Name()) -> {Y.Marks.has(k, Marks(ks)) == Th.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      Np.to.get(Bool, m => {is_marked(m) == False{} : Bool}, k, Nm.Trie.empty{}, {==})
    case Con{+j, +rest}:
      marks_put(Sd.Name.is_eq(j, k), j, k, Marks(rest), Th.Names.has(rest, k), marks(rest, k), {==})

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
      or.l(On(Walk(p, Sh.Ways.of(ks, at))), False{}, ways_on(ks, at, k, p, e, i))
    case False{}:
      ih

def leaf_fit(ds: Defs(), +ks: Names(), +at: Ats(), +p: Way(), h: AllIn(ds, at, p)) -> {Bool.or(On(Walk(p, Sh.Ways.of(ks, at))), NoneIn(ds, ks)) == True{} : Bool}:
  match ds h:
    case Nil{} _:
      or.r(On(Walk(p, Sh.Ways.of(ks, at))), True{}, {==})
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

def part_keep(ds: Defs(), +ks: Names(), +m: Defs()) -> {List.append(&2, Bk.Def, Sh.Defs.part(ds, Marks(ks)), D.Defs.keep(m, ks)) == D.Defs.keep(List.append(&2, Bk.Def, ds, m), ks) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %Equal.sym(Bool, Y.Marks.has(k, Marks(ks)), Th.Names.has(ks, k), marks(ks, k)) : {List.append(&2, Bk.Def, D.Defs.keep.if(_, Bk.Def{k, T, v, o}, Sh.Defs.part(rest, Marks(ks))), D.Defs.keep(m, ks)) == D.Defs.keep(Con{Bk.Def{k, T, v, o}, List.append(&2, Bk.Def, rest, m)}, ks) : Defs()}
      keep_app(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, Sh.Defs.part(rest, Marks(ks)), D.Defs.keep(m, ks), D.Defs.keep(List.append(&2, Bk.Def, rest, m), ks), part_keep(rest, ks, m))

def take_two(-a: Defs(), -b: Defs(), -c: Defs(), -f: Defs() -> Defs(), e: {a == b : Defs()}, h: {f(b) == c : Defs()}) -> {f(a) == c : Defs()}:
  %Equal.sym(Defs(), a, b, e) : {f(_) == c : Defs()}
  h

def tree_take(t: Sh.Tree, w: Sh.Ways, +ks: Names(), +m: Defs(), h: Fit(t, w, ks)) -> {Sh.Tree.take(t, w, Marks(ks), D.Defs.keep(m, ks)) == D.Defs.keep(Sh.Tree.defs(t, m), ks) : Defs()}:
  match t w h:
    case t Sh.Ways.none{} h:
      none_tree(t, ks, m, h)
    case Sh.Tree.leaf{ds} Sh.Ways.here{} _:
      part_keep(ds, ks, m)
    case Sh.Tree.leaf{ds} Sh.Ways.node{_, _} _:
      part_keep(ds, ks, m)
    case Sh.Tree.node{+l, +r} Sh.Ways.here{} Tuple{a, b}:
      +s = Marks(ks)
      take_two(Sh.Tree.take(r, Sh.Ways.here{}, s, D.Defs.keep(m, ks)), D.Defs.keep(Sh.Tree.defs(r, m), ks), D.Defs.keep(Sh.Tree.defs(l, Sh.Tree.defs(r, m)), ks), x => Sh.Tree.take(l, Sh.Ways.here{}, s, x),
        tree_take(r, Sh.Ways.here{}, ks, m, b), tree_take(l, Sh.Ways.here{}, ks, Sh.Tree.defs(r, m), a))
    case Sh.Tree.node{+l, +r} Sh.Ways.node{+u, +v} Tuple{a, b}:
      +s = Marks(ks)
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

# A def at the end
# ----------------

def Et(x: Sh.Ended) -> Sh.Tree:
  match x:
    case Sh.Ended{t, _}:
      t

def Ew(x: Sh.Ended) -> Way():
  match x:
    case Sh.Ended{_, way}:
      way

def app_one(ds: Defs(), +d: Bk.Def, +m: Defs()) -> {Onto(Onto(ds, [d]), m) == Onto(ds, Con{d, m}) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Equal.cong(Defs(), Defs(), z => Con{e, z}, Onto(Onto(rest, [d]), m), Onto(rest, Con{d, m}), app_one(rest, d, m))

def right_defs(x: Sh.Ended, +l: Sh.Tree, +m: Defs(), +all: Defs(), e: {Sh.Tree.defs(Et(x), m) == all : Defs()}) -> {Sh.Tree.defs(Et(Sh.Ended.right(l, x)), m) == Sh.Tree.defs(l, all) : Defs()}:
  match x:
    case Sh.Ended{+r, _}:
      Equal.cong(Defs(), Defs(), z => Sh.Tree.defs(l, z), Sh.Tree.defs(r, m), all, e)

def last_defs(b: Bool, +ds: Defs(), +d: Bk.Def, +m: Defs()) -> {Sh.Tree.defs(Et(Sh.Ended.last(b, ds, d)), m) == Onto(ds, Con{d, m}) : Defs()}:
  match b:
    case True{}:
      app_one(ds, d, m)
    case False{}:
      {==}

def end_defs(t: Sh.Tree, +d: Bk.Def, +m: Defs()) -> {Sh.Tree.defs(Et(Sh.Tree.end(t, d)), m) == Sh.Tree.defs(t, Con{d, m}) : Defs()}:
  match t:
    case Sh.Tree.leaf{Nil{}}:
      {==}
    case Sh.Tree.leaf{Con{+e, +rest}}:
      app_one(Con{e, rest}, d, m)
    case Sh.Tree.node{Sh.Tree.leaf{+ds}, Sh.Tree.leaf{Nil{}}}:
      last_defs(Sh.Defs.are_less(64n, ds), ds, d, m)
    case Sh.Tree.node{Sh.Tree.leaf{+ds}, Sh.Tree.leaf{Con{+e, +rest}}}:
      Equal.cong(Defs(), Defs(), z => Onto(ds, z), Onto(Onto(Con{e, rest}, [d]), m), Onto(Con{e, rest}, Con{d, m}), app_one(Con{e, rest}, d, m))
    case Sh.Tree.node{Sh.Tree.leaf{+ds}, Sh.Tree.node{+a, +b}}:
      right_defs(Sh.Tree.end(Sh.Tree.node{a, b}, d), Sh.Tree.leaf{ds}, m, Sh.Tree.defs(Sh.Tree.node{a, b}, Con{d, m}), end_defs(Sh.Tree.node{a, b}, d, m))
    case Sh.Tree.node{Sh.Tree.node{+a, +b}, +r}:
      right_defs(Sh.Tree.end(r, d), Sh.Tree.node{a, b}, m, Sh.Tree.defs(r, Con{d, m}), end_defs(r, d, m))

def all_end(ds: Defs(), +d: Bk.Def, +at: Ats(), +p: Way(), h: AllIn(ds, at, p), i: In<Sh.At.get(at, Sh.Def.name(d)), p>) -> AllIn(Onto(ds, [d]), at, p):
  match ds h:
    case Nil{} _:
      (i, Unit{})
    case Con{_, +rest} Tuple{j, more}:
      (j, all_end(rest, d, at, p, more, i))

def Leads(x: Sh.Ended, +d: Bk.Def, +back: Way(), +at: Ats()) -> Data:
  In<Sh.At.get(at, Sh.Def.name(d)), Sh.Way.back(back, Ew(x))>

def right_inv(x: Sh.Ended, +l: Sh.Tree, +d: Bk.Def, +back: Way(), +at: Ats(), hl: Inv(l, Con{False{}, back}, at), i: Leads(Sh.Ended.right(l, x), d, back, at), go: Leads(x, d, Con{True{}, back}, at) -> Inv(Et(x), Con{True{}, back}, at)) -> Inv(Et(Sh.Ended.right(l, x)), back, at):
  match x:
    case Sh.Ended{r, way}:
      (hl, go(i))

def last_inv(b: Bool, +ds: Defs(), +d: Bk.Def, +back: Way(), +at: Ats(), h: AllIn(ds, at, Sh.Way.back(back, [False{}])), i: Leads(Sh.Ended.last(b, ds, d), d, back, at)) -> Inv(Et(Sh.Ended.last(b, ds, d)), back, at):
  match b:
    case True{}:
      (all_end(ds, d, at, Sh.Way.back(back, [False{}]), h, i), Unit{})
    case False{}:
      (h, ((i, Unit{}), Unit{}))

# all ways stay, and the new one leads to d
def end_inv(t: Sh.Tree, +d: Bk.Def, +back: Way(), +at: Ats(), h: Inv(t, back, at), i: Leads(Sh.Tree.end(t, d), d, back, at)) -> Inv(Et(Sh.Tree.end(t, d)), back, at):
  match t h:
    case Sh.Tree.leaf{Nil{}} _:
      ((i, Unit{}), Unit{})
    case Sh.Tree.leaf{Con{+e, +rest}} h:
      all_end(Con{e, rest}, d, at, Sh.Way.back(back, Nil{}), h, i)
    case Sh.Tree.node{Sh.Tree.leaf{+ds}, Sh.Tree.leaf{Nil{}}} Tuple{a, _}:
      last_inv(Sh.Defs.are_less(64n, ds), ds, d, back, at, a, i)
    case Sh.Tree.node{Sh.Tree.leaf{+ds}, Sh.Tree.leaf{Con{+e, +rest}}} Tuple{a, h}:
      (a, all_end(Con{e, rest}, d, at, Sh.Way.back(back, [True{}]), h, i))
    case Sh.Tree.node{Sh.Tree.leaf{+ds}, Sh.Tree.node{+a, +b}} Tuple{f, +g}:
      right_inv(Sh.Tree.end(Sh.Tree.node{a, b}, d), Sh.Tree.leaf{ds}, d, back, at, f, i, y => end_inv(Sh.Tree.node{a, b}, d, Con{True{}, back}, at, g, y))
    case Sh.Tree.node{Sh.Tree.node{+a, +b}, +r} Tuple{f, +g}:
      right_inv(Sh.Tree.end(r, d), Sh.Tree.node{a, b}, d, back, at, f, i, y => end_inv(r, d, Con{True{}, back}, at, g, y))

# FACT: the defs of any names, taken from the shelf of ds, are those of ds
def taken(+ds: Defs(), +ks: Names()) -> {Sb.Shelf.names(Sh.Shelf.of(ds), ks) == D.Defs.keep(ds, ks) : Defs()}:
  +t = Sh.Tree.of(ds)
  +at = Sh.At.of(t, Nil{}, Nm.Trie.empty{})
  (%tree_of(ds) : {Sh.Tree.take(t, Sh.Ways.of(ks, at), Marks(ks), Nil{}) == D.Defs.keep(_, ks) : Defs()}; tree_take(t, Sh.Ways.of(ks, at), ks, Nil{}, fit(t, Nil{}, ks, at, of_inv(t, Nil{}, Nm.Trie.empty{}))))

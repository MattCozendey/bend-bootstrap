import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../../Theory/impl.bend as Th
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ../users.bend as U
import ../shelf.bend as Sh
import ./edit_left.bend as Lf
import ./ctx.bend as Ctx

# The walk of who names a name is never none
# ==========================================
#
# Users.go looks once at each name of todo. A name that is new adds the users of it (Users.near), and each name has its
# users once, so 1 look more than all users is enough (go_some). Users.gone walks with them when the first walk has too
# few looks.

def Index() -> Data:
  Nm.Trie<List<&2, List<&2, Word(8n)>>>

def W(t: Index()) -> Nat:
  U.Users.weight(t)

def Lv(v: Maybe<&2, Ctx.Names()>) -> Nat:
  List.length(&2, Ctx.Name(), Y.Refs.list(v))

def Len(js: Ctx.Names()) -> Nat:
  List.length(&2, Ctx.Name(), js)

# Sums
# ----

def swap(a: Nat, +c: Nat, +d: Nat) -> {Nat.add(Nat.add(a, c), d) == Nat.add(Nat.add(a, d), c) : Nat}:
  match a:
    case 0n:
      K.add.comm(c, d)
    case 1n+p:
      %swap(p, c, d) : {1n+Nat.add(Nat.add(p, c), d) == 1n+_ : Nat}
      {==}

def sum_lo(x: Nat, +a: Nat, +c: Nat, +d: Nat, -b: Nat, e: {Nat.add(a, d) == b : Nat}) -> {Nat.add(Nat.add(x, Nat.add(a, c)), d) == Nat.add(x, Nat.add(b, c)) : Nat}:
  match x:
    case 0n:
      %e : {Nat.add(Nat.add(a, c), d) == Nat.add(_, c) : Nat}
      swap(a, c, d)
    case 1n+p:
      %sum_lo(p, a, c, d, b, e) : {1n+Nat.add(Nat.add(p, Nat.add(a, c)), d) == 1n+_ : Nat}
      {==}

def sum_hi(x: Nat, +c: Nat, +a: Nat, +d: Nat, -b: Nat, e: {Nat.add(a, d) == b : Nat}) -> {Nat.add(Nat.add(x, Nat.add(c, a)), d) == Nat.add(x, Nat.add(c, b)) : Nat}:
  match x:
    case 0n:
      %e : {Nat.add(Nat.add(c, a), d) == Nat.add(c, _) : Nat}
      K.add.assoc(c, a, d)
    case 1n+p:
      %sum_hi(p, c, a, d, b, e) : {1n+Nat.add(Nat.add(p, Nat.add(c, a)), d) == 1n+_ : Nat}
      {==}

# Taking a name out of the index
# ------------------------------

def put_node(has: Bool, zero: Bool, +i: U32, +j: Ctx.Name(), +u: Maybe<&2, Ctx.Names()>, +lo: Index(), +hi: Index(), +b: U32, +h: U32, +k: Ctx.Name(),
  elo: {Nat.add(W(Nm.Trie.put(Ctx.Names(), lo, U32.shr(b), h, k, None{})), Lv(Nm.Trie.find(Ctx.Names(), lo, U32.shr(b), h, k))) == W(lo) : Nat},
  ehi: {Nat.add(W(Nm.Trie.put(Ctx.Names(), hi, U32.shr(b), h, k, None{})), Lv(Nm.Trie.find(Ctx.Names(), hi, U32.shr(b), h, k))) == W(hi) : Nat}) ->
  {Nat.add(
    W(Nm.Put.if(Ctx.Names(), has, zero, x => Nm.Trie.node{i, j, None{}, lo, hi}, x => Nm.Trie.node{i, j, u, Nm.Trie.put(Ctx.Names(), lo, U32.shr(b), h, k, None{}), hi}, x => Nm.Trie.node{i, j, u, lo, Nm.Trie.put(Ctx.Names(), hi, U32.shr(b), h, k, None{})})),
    Lv(Nm.Find.if(Ctx.Names(), has, zero, u, x => Nm.Trie.find(Ctx.Names(), lo, U32.shr(b), h, k), x => Nm.Trie.find(Ctx.Names(), hi, U32.shr(b), h, k)))) == W(Nm.Trie.node{i, j, u, lo, hi}) : Nat}:
  match has zero:
    case True{} _:
      K.add.comm(Nat.add(W(lo), W(hi)), Lv(u))
    case False{} True{}:
      sum_lo(Lv(u), W(Nm.Trie.put(Ctx.Names(), lo, U32.shr(b), h, k, None{})), W(hi), Lv(Nm.Trie.find(Ctx.Names(), lo, U32.shr(b), h, k)), W(lo), elo)
    case False{} False{}:
      sum_hi(Lv(u), W(lo), W(Nm.Trie.put(Ctx.Names(), hi, U32.shr(b), h, k, None{})), Lv(Nm.Trie.find(Ctx.Names(), hi, U32.shr(b), h, k)), W(hi), ehi)

# taking k out takes its users out of the sum
def weight_put(t: Index(), +b: U32, +h: U32, +k: Ctx.Name()) -> {Nat.add(W(Nm.Trie.put(Ctx.Names(), t, b, h, k, None{})), Lv(Nm.Trie.find(Ctx.Names(), t, b, h, k))) == W(t) : Nat}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      put_node(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, u, lo, hi, b, h, k, weight_put(lo, U32.shr(b), h, k), weight_put(hi, U32.shr(b), h, k))

def weight_set(+k: Ctx.Name(), t: Index()) -> {Nat.add(W(Nm.Trie.set(Ctx.Names(), k, None{}, t)), Lv(Nm.Trie.get(Ctx.Names(), k, t))) == W(t) : Nat}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      +h = Nm.Name.hash(k)
      weight_put(Nm.Trie.node{i, j, v, lo, hi}, h, h, k)

# The walk
# --------

def near_if(b: Bool, -j: Ctx.Name(), +r: Ctx.Names(), +x: Nat, h: {Nat.is_le(Len(r), x) == True{} : Bool}) -> {Nat.is_le(Len(U.Near.if(b, j, r)), 1n+x) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      K.le.succ(Len(r), x, h)

# the names that Users.near adds are of js
def near_len(js: Ctx.Names(), +k: Ctx.Name(), +refs: Index(), +more: Ctx.Names()) -> {Nat.is_le(Len(U.Users.near(js, k, refs, more)), Nat.add(Len(js), Len(more))) == True{} : Bool}:
  match js:
    case Nil{}:
      K.le.refl(Len(more))
    case Con{+j, +rest}:
      near_if(Th.Names.has(Y.Refs.list(Nm.Trie.get(Ctx.Names(), j, refs)), k), j, U.Users.near(rest, k, refs, more), Nat.add(Len(rest), Len(more)), near_len(rest, k, refs, more))

# by with the names vs taken out: the users of the names that are not found yet
def Rest(by: Index(), vs: Ctx.Names()) -> Index():
  match vs:
    case Nil{}:
      by
    case Con{+v, more}:
      Nm.Trie.set(Ctx.Names(), v, None{}, Rest(by, more))

def Marked(vs: Ctx.Names(), s: Ctx.Marks()) -> Data:
  Sp.Every(Ctx.Name(), vs, v => {Y.Marks.has(v, s) == True{} : Bool})

def or_true(a: Bool) -> {Bool.or(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def marked_put(vs: Ctx.Names(), +k: Ctx.Name(), +s: Ctx.Marks(), m: Marked(vs, s)) -> Marked(vs, Y.Marks.put(k, s)):
  match vs m:
    case Nil{} _:
      Unit{}
    case Con{+v, more} Sp.And{hv, hm}:
      +hv2 : {Y.Marks.has(v, Y.Marks.put(k, s)) == True{} : Bool} = (%Equal.sym(Bool, Y.Marks.has(v, Y.Marks.put(k, s)), Bool.or(Sd.Name.is_eq(k, v), Y.Marks.has(v, s)), Lf.put_is(k, s, v)) : {_ == True{} : Bool}; (%Equal.sym(Bool, Y.Marks.has(v, s), True{}, hv) : {Bool.or(Sd.Name.is_eq(k, v), _) == True{} : Bool}; or_true(Sd.Name.is_eq(k, v))))
      Sp.And{hv2, marked_put(more, k, s, hm)}

def ne_if(b: Bool, +j: Ctx.Name(), +v: Ctx.Name(), +s: Ctx.Marks(), eb: {Sd.Name.is_eq(j, v) == b : Bool}, hj: {Y.Marks.has(j, s) == False{} : Bool}, hv: {Y.Marks.has(v, s) == True{} : Bool}) -> {Sd.Name.is_eq(j, v) == False{} : Bool}:
  match b:
    case True{}:
      +e = Np.name.eq(j, v, eb)
      K.ft({Sd.Name.is_eq(j, v) == False{} : Bool}, (%hv : {_ == False{} : Bool}; (%e : {Y.Marks.has(_, s) == False{} : Bool}; hj)))
    case False{}:
      eb

# a name that is not found still has its users in Rest
def rest_get(vs: Ctx.Names(), +by: Index(), +s: Ctx.Marks(), +j: Ctx.Name(), m: Marked(vs, s), +hj: {Y.Marks.has(j, s) == False{} : Bool}) -> {Nm.Trie.get(Ctx.Names(), j, Rest(by, vs)) == Nm.Trie.get(Ctx.Names(), j, by) : Maybe<&2, Ctx.Names()>}:
  match vs m:
    case Nil{} _:
      {==}
    case Con{+v, +more} Sp.And{hv, hm}:
      Equal.trans(Maybe<&2, Ctx.Names()>, Nm.Trie.get(Ctx.Names(), j, Nm.Trie.set(Ctx.Names(), v, None{}, Rest(by, more))), Nm.Trie.get(Ctx.Names(), j, Rest(by, more)), Nm.Trie.get(Ctx.Names(), j, by),
        Np.get.other(Ctx.Names(), j, v, None{}, Rest(by, more), ne_if(Sd.Name.is_eq(j, v), j, v, s, {==}, hj, hv)), rest_get(more, by, s, j, hm, hj))

# a new name: its users go into todo, and out of Rest
def new_fits(+k: Ctx.Name(), +more: Ctx.Names(), +by: Index(), +refs: Index(), +left: Index(), +m: Nat, h: {Nat.is_le(Nat.add(Len(more), W(left)), m) == True{} : Bool}, el: {Nm.Trie.get(Ctx.Names(), k, left) == Nm.Trie.get(Ctx.Names(), k, by) : Maybe<&2, Ctx.Names()>}) ->
  {Nat.is_le(Nat.add(Len(U.Users.near(U.Users.get(k, by), k, refs, more)), W(Nm.Trie.set(Ctx.Names(), k, None{}, left))), m) == True{} : Bool}:
  +t = Len(U.Users.near(U.Users.get(k, by), k, refs, more))
  +a = Len(U.Users.get(k, by))
  +w = W(Nm.Trie.set(Ctx.Names(), k, None{}, left))
  +ew : {Nat.add(w, a) == W(left) : Nat} = (%el : {Nat.add(w, Lv(_)) == W(left) : Nat}; weight_set(k, left))
  +es : {Nat.add(w, Nat.add(a, Len(more))) == Nat.add(Len(more), W(left)) : Nat} =
    (%K.add.assoc(w, a, Len(more)) : {_ == Nat.add(Len(more), W(left)) : Nat};
      (%ew : {Nat.add(Nat.add(w, a), Len(more)) == Nat.add(Len(more), _) : Nat}; K.add.comm(Nat.add(w, a), Len(more))))
  +hw : {Nat.is_le(Nat.add(w, t), Nat.add(Len(more), W(left))) == True{} : Bool} = (%es : {Nat.is_le(Nat.add(w, t), _) == True{} : Bool}; K.le.mono(w, t, Nat.add(a, Len(more)), near_len(U.Users.get(k, by), k, refs, more)))
  %Equal.sym(Nat, Nat.add(t, w), Nat.add(w, t), K.add.comm(t, w)) : {Nat.is_le(_, m) == True{} : Bool}
  K.le.trans(Nat.add(w, t), Nat.add(Len(more), W(left)), m, hw, h)

def has_put(+k: Ctx.Name(), +s: Ctx.Marks()) -> {Y.Marks.has(k, Y.Marks.put(k, s)) == True{} : Bool}:
  %Equal.sym(Bool, Y.Marks.has(k, Y.Marks.put(k, s)), Bool.or(Sd.Name.is_eq(k, k), Y.Marks.has(k, s)), Lf.put_is(k, s, k)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Bool.or(_, Y.Marks.has(k, s)) == True{} : Bool}
  {==}

def step_some(b: Bool, +k: Ctx.Name(), +more: Ctx.Names(), +s: Ctx.Marks(), +by: Index(), +refs: Index(), +vs: Ctx.Names(), +m: Nat, eb: {Y.Marks.has(k, s) == b : Bool}, h: {Nat.is_le(Nat.add(Len(more), W(Rest(by, vs))), m) == True{} : Bool}, +ms: Marked(vs, s),
  old: @h0: {Nat.is_le(Nat.add(Len(more), W(Rest(by, vs))), m) == True{} : Bool} -> @m0: Marked(vs, Y.Marks.put(k, s)) -> {Maybe.is_some(&2, Ctx.Marks(), U.Users.go(m, more, Y.Marks.put(k, s), by, refs)) == True{} : Bool},
  new: @h0: {Nat.is_le(Nat.add(Len(U.Users.near(U.Users.get(k, by), k, refs, more)), W(Rest(by, Con{k, vs}))), m) == True{} : Bool} -> @m0: Marked(Con{k, vs}, Y.Marks.put(k, s)) -> {Maybe.is_some(&2, Ctx.Marks(), U.Users.go(m, U.Users.near(U.Users.get(k, by), k, refs, more), Y.Marks.put(k, s), by, refs)) == True{} : Bool}) ->
  {Maybe.is_some(&2, Ctx.Marks(), U.Users.go(m, U.Todo.if(b, more, u => U.Users.near(U.Users.get(k, by), k, refs, more)), Y.Marks.put(k, s), by, refs)) == True{} : Bool}:
  match b:
    case True{}:
      old(h, marked_put(vs, k, s, ms))
    case False{}:
      new(new_fits(k, more, by, refs, Rest(by, vs), m, h, rest_get(vs, by, s, k, ms, eb)), Sp.And{has_put(k, s), marked_put(vs, k, s, ms)})

# with as many looks as todo and the users that are left, the walk ends
def go_some(n: Nat, todo: Ctx.Names(), +s: Ctx.Marks(), +by: Index(), +refs: Index(), +vs: Ctx.Names(), h: {Nat.is_le(Nat.add(Len(todo), W(Rest(by, vs))), n) == True{} : Bool}, +ms: Marked(vs, s)) ->
  {Maybe.is_some(&2, Ctx.Marks(), U.Users.go(n, todo, s, by, refs)) == True{} : Bool}:
  match n todo:
    case _ Nil{}:
      {==}
    case 0n Con{_, _}:
      K.ff({Maybe.is_some(&2, Ctx.Marks(), U.Users.go(0n, todo, s, by, refs)) == True{} : Bool}, h)
    case 1n++m Con{+k, +more}:
      step_some(Y.Marks.has(k, s), k, more, s, by, refs, vs, m, {==}, h, ms,
        h0 => m0 => go_some(m, more, Y.Marks.put(k, s), by, refs, vs, h0, m0),
        h0 => m0 => go_some(m, U.Users.near(U.Users.get(k, by), k, refs, more), Y.Marks.put(k, s), by, refs, Con{k, vs}, h0, m0))

# The shelf
# ---------

type Is.Some<-m: Maybe<&2, Ctx.Marks()>> is Data:
  Is.Some{g: Ctx.Marks(), e: {m == Some{g} : Maybe<&2, Ctx.Marks()>}}

def some_of(m: Maybe<&2, Ctx.Marks()>, h: {Maybe.is_some(&2, Ctx.Marks(), m) == True{} : Bool}) -> Is.Some<m>:
  match m:
    case Some{+g}:
      Is.Some{g, {==}}
    case None{}:
      K.ff(Is.Some<None{}>, h)

def gone_if(a: Maybe<&2, Ctx.Marks()>, +k: Ctx.Name(), +by: Index(), +refs: Index(), -n: Nat, ea: {U.Users.go(1n+n, [k], Nm.Trie.empty{}, by, refs) == a : Maybe<&2, Ctx.Marks()>}) ->
  Is.Some<U.Gone.if(U.Users.go(1n+n, [k], Nm.Trie.empty{}, by, refs), u => U.Users.go(1n+U.Users.weight(by), [k], Nm.Trie.empty{}, by, refs))>:
  match a:
    case Some{+g}:
      %Equal.sym(Maybe<&2, Ctx.Marks()>, U.Users.go(1n+n, [k], Nm.Trie.empty{}, by, refs), Some{g}, ea) : Is.Some<U.Gone.if(_, u => U.Users.go(1n+U.Users.weight(by), [k], Nm.Trie.empty{}, by, refs))>
      Is.Some{g, {==}}
    case None{}:
      %Equal.sym(Maybe<&2, Ctx.Marks()>, U.Users.go(1n+n, [k], Nm.Trie.empty{}, by, refs), None{}, ea) : Is.Some<U.Gone.if(_, u => U.Users.go(1n+U.Users.weight(by), [k], Nm.Trie.empty{}, by, refs))>
      some_of(U.Users.go(1n+U.Users.weight(by), [k], Nm.Trie.empty{}, by, refs), go_some(1n+U.Users.weight(by), [k], Nm.Trie.empty{}, by, refs, Nil{}, K.le.refl(U.Users.weight(by)), Unit{}))

def gone_by(+by: Index(), +refs: Index(), +n: Nat, +k: Ctx.Name()) -> Is.Some<U.Users.gone(Some{by}, Y.Index{refs, n}, k)>:
  gone_if(U.Users.go(1n+n, [k], Nm.Trie.empty{}, by, refs), k, by, refs, n, {==})

# once the shelf has the index of who names a name, what goes with a name is known
def gone_some(x: Sh.Shelf, +k: Ctx.Name()) -> Is.Some<Sh.Shelf.gone(Sh.Shelf.users(x), k)>:
  match x:
    case Sh.Shelf{+t, +at, Y.Index{+refs, +n}, Some{+by}}:
      gone_by(by, refs, n, k)
    case Sh.Shelf{+t, +at, Y.Index{+refs, +n}, None{}}:
      gone_by(U.Users.add(True{}, Sl.Defs.names(Sh.Tree.defs(t, Nil{})), refs, Nm.Trie.empty{}), refs, n, k)

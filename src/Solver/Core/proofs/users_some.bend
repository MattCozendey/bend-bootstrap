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
import ../../../Shared/proofs/split.bend as By

# The walk of who names a name is never none
# ==========================================
#
# Users.go looks once at each name of todo. A name that is new adds the users of it (Users.near), and each name has its
# users once, so 1 look more than all users is enough (go_some). Users.gone walks with them when the first walk has too
# few looks.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Index() -> Data:
  Nm.Trie<List<&2, List<&2, Word(8n)>>>

def Marks() -> Data:
  Nm.Trie<Bool>

def W(t: Index()) -> Nat:
  U.Users.weight(t)

def Lv(v: Maybe<&2, Names()>) -> Nat:
  List.length(&2, Name(), Y.Refs.list(v))

def Len(js: Names()) -> Nat:
  List.length(&2, Name(), js)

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

# taking k out takes its users out of the sum
def weight_put(t: Index(), +b: U32, +h: U32, +k: Name()) -> {Nat.add(W(Nm.Trie.put(Names(), t, b, h, k, None{})), Lv(Nm.Trie.find(Names(), t, b, h, k))) == W(t) : Nat}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      {\{True: _ => K.add.comm(Nat.add(W(lo), W(hi)), Lv(u)); \{False: \{True: sum_lo(Lv(u), W(Nm.Trie.put(Names(), lo, U32.shr(b), h, k, None{})), W(hi), Lv(Nm.Trie.find(Names(), lo, U32.shr(b), h, k)), W(lo), weight_put(lo, U32.shr(b), h, k)); \{False: sum_hi(Lv(u), W(lo), W(Nm.Trie.put(Names(), hi, U32.shr(b), h, k, None{})), Lv(Nm.Trie.find(Names(), hi, U32.shr(b), h, k)), W(hi), weight_put(hi, U32.shr(b), h, k)); \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> {Nat.add( W(Nm.Put.if(Names(), has2, zero2, x => Nm.Trie.node{i, j, None{}, lo, hi}, x => Nm.Trie.node{i, j, u, Nm.Trie.put(Names(), lo, U32.shr(b), h, k, None{}), hi}, x => Nm.Trie.node{i, j, u, lo, Nm.Trie.put(Names(), hi, U32.shr(b), h, k, None{})})), Lv(Nm.Find.if(Names(), has2, zero2, u, x => Nm.Trie.find(Names(), lo, U32.shr(b), h, k), x => Nm.Trie.find(Names(), hi, U32.shr(b), h, k)))) == W(Nm.Trie.node{i, j, u, lo, hi}) : Nat}}(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b))

# the names that Users.near adds are of js
def near_len(js: Names(), +k: Name(), +refs: Index(), +more: Names()) -> {Nat.is_le(Len(U.Users.near(js, k, refs, more)), Nat.add(Len(js), Len(more))) == True{} : Bool}:
  match js:
    case Nil{}:
      K.le.refl(Len(more))
    case Con{+j, +rest}:
      By.bool(Th.Names.has(Y.Refs.list(Nm.Trie.get(Names(), j, refs)), k), b => {Nat.is_le(Len(U.Near.if(b, j, U.Users.near(rest, k, refs, more))), 1n+Nat.add(Len(rest), Len(more))) == True{} : Bool}, near_len(rest, k, refs, more), K.le.succ(Len(U.Users.near(rest, k, refs, more)), Nat.add(Len(rest), Len(more)), near_len(rest, k, refs, more)))

# by with the names vs taken out: the users of the names that are not found yet
def Rest(by: Index(), vs: Names()) -> Index():
  match vs:
    case Nil{}:
      by
    case Con{+v, more}:
      Nm.Trie.set(Names(), v, None{}, Rest(by, more))

def Marked(vs: Names(), s: Marks()) -> Data:
  Sp.Every(Name(), vs, v => {Y.Marks.has(v, s) == True{} : Bool})

def marked_put(vs: Names(), +k: Name(), +s: Marks(), m: Marked(vs, s)) -> Marked(vs, Y.Marks.put(k, s)):
  match vs m:
    case Nil{} _:
      Unit{}
    case Con{+v, more} Sp.And{hv, hm}:
      +hv2 : {Y.Marks.has(v, Y.Marks.put(k, s)) == True{} : Bool} = (%Equal.sym(Bool, Y.Marks.has(v, Y.Marks.put(k, s)), Bool.or(Sd.Name.is_eq(k, v), Y.Marks.has(v, s)), Lf.put_is(k, s, v)) : {_ == True{} : Bool}; (%Equal.sym(Bool, Y.Marks.has(v, s), True{}, hv) : {Bool.or(Sd.Name.is_eq(k, v), _) == True{} : Bool}; By.bool(Sd.Name.is_eq(k, v), a => {Bool.or(a, True{}) == True{} : Bool}, {==}, {==})))
      Sp.And{hv2, marked_put(more, k, s, hm)}

# a name that is not found still has its users in Rest
def rest_get(vs: Names(), +by: Index(), +s: Marks(), +j: Name(), m: Marked(vs, s), +hj: {Y.Marks.has(j, s) == False{} : Bool}) -> {Nm.Trie.get(Names(), j, Rest(by, vs)) == Nm.Trie.get(Names(), j, by) : Maybe<&2, Names()>}:
  match vs m:
    case Nil{} _:
      {==}
    case Con{+v, +more} Sp.And{hv, hm}:
      Equal.trans(Maybe<&2, Names()>, Nm.Trie.get(Names(), j, Nm.Trie.set(Names(), v, None{}, Rest(by, more))), Nm.Trie.get(Names(), j, Rest(by, more)), Nm.Trie.get(Names(), j, by),
        Np.get.other(Names(), j, v, None{}, Rest(by, more), By.bool.of(Sd.Name.is_eq(j, v), b => {Sd.Name.is_eq(j, v) == False{} : Bool}, eb => (+e = Np.name.eq(j, v, eb); K.ft({Sd.Name.is_eq(j, v) == False{} : Bool}, (%hv : {_ == False{} : Bool}; (%e : {Y.Marks.has(_, s) == False{} : Bool}; hj)))), eb => eb)), rest_get(more, by, s, j, hm, hj))

# a new name: its users go into todo, and out of Rest
def new_fits(+k: Name(), +more: Names(), +by: Index(), +refs: Index(), +left: Index(), +m: Nat, h: {Nat.is_le(Nat.add(Len(more), W(left)), m) == True{} : Bool}, el: {Nm.Trie.get(Names(), k, left) == Nm.Trie.get(Names(), k, by) : Maybe<&2, Names()>}) ->
  {Nat.is_le(Nat.add(Len(U.Users.near(U.Users.get(k, by), k, refs, more)), W(Nm.Trie.set(Names(), k, None{}, left))), m) == True{} : Bool}:
  +t = Len(U.Users.near(U.Users.get(k, by), k, refs, more))
  +a = Len(U.Users.get(k, by))
  +w = W(Nm.Trie.set(Names(), k, None{}, left))
  +ew : {Nat.add(w, a) == W(left) : Nat} = (%el : {Nat.add(w, Lv(_)) == W(left) : Nat}; {\{Nm.Trie.empty: {==}; \{Nm.Trie.node: +i => +j => +v => +lo => +hi => (+h2 = Nm.Name.hash(k); weight_put(Nm.Trie.node{i, j, v, lo, hi}, h2, h2, k)); \{}}} : @t2: Index() -> {Nat.add(W(Nm.Trie.set(Names(), k, None{}, t2)), Lv(Nm.Trie.get(Names(), k, t2))) == W(t2) : Nat}}(left))
  +es : {Nat.add(w, Nat.add(a, Len(more))) == Nat.add(Len(more), W(left)) : Nat} =
    (%K.add.assoc(w, a, Len(more)) : {_ == Nat.add(Len(more), W(left)) : Nat};
      (%ew : {Nat.add(Nat.add(w, a), Len(more)) == Nat.add(Len(more), _) : Nat}; K.add.comm(Nat.add(w, a), Len(more))))
  +hw : {Nat.is_le(Nat.add(w, t), Nat.add(Len(more), W(left))) == True{} : Bool} = (%es : {Nat.is_le(Nat.add(w, t), _) == True{} : Bool}; K.le.mono(w, t, Nat.add(a, Len(more)), near_len(U.Users.get(k, by), k, refs, more)))
  %Equal.sym(Nat, Nat.add(t, w), Nat.add(w, t), K.add.comm(t, w)) : {Nat.is_le(_, m) == True{} : Bool}
  K.le.trans(Nat.add(w, t), Nat.add(Len(more), W(left)), m, hw, h)

# with as many looks as todo and the users that are left, the walk ends
def go_some(n: Nat, todo: Names(), +s: Marks(), +by: Index(), +refs: Index(), +vs: Names(), +h: {Nat.is_le(Nat.add(Len(todo), W(Rest(by, vs))), n) == True{} : Bool}, +ms: Marked(vs, s)) ->
  {Maybe.is_some(&2, Marks(), U.Users.go(n, todo, s, by, refs)) == True{} : Bool}:
  match n todo:
    case _ Nil{}:
      {==}
    case 0n Con{_, _}:
      K.ff({Maybe.is_some(&2, Marks(), U.Users.go(0n, todo, s, by, refs)) == True{} : Bool}, h)
    case 1n++m Con{+k, +more}:
      By.bool.of(Y.Marks.has(k, s), b => {Maybe.is_some(&2, Marks(), U.Users.go(m, U.Todo.if(b, more, u => U.Users.near(U.Users.get(k, by), k, refs, more)), Y.Marks.put(k, s), by, refs)) == True{} : Bool}, eb => go_some(m, more, Y.Marks.put(k, s), by, refs, vs, h, marked_put(vs, k, s, ms)), eb => go_some(m, U.Users.near(U.Users.get(k, by), k, refs, more), Y.Marks.put(k, s), by, refs, Con{k, vs}, new_fits(k, more, by, refs, Rest(by, vs), m, h, rest_get(vs, by, s, k, ms, eb)), Sp.And{(%Equal.sym(Bool, Y.Marks.has(k, Y.Marks.put(k, s)), Bool.or(Sd.Name.is_eq(k, k), Y.Marks.has(k, s)), Lf.put_is(k, s, k)) : {_ == True{} : Bool}; %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Bool.or(_, Y.Marks.has(k, s)) == True{} : Bool}; {==}), marked_put(vs, k, s, ms)}))

# The shelf
# ---------

type Is.Some<-m: Maybe<&2, Marks()>> is Data:
  Is.Some{g: Marks(), e: {m == Some{g} : Maybe<&2, Marks()>}}

def gone_by(+by: Index(), +refs: Index(), +n: Nat, +k: Name()) -> Is.Some<U.Users.gone(Some{by}, Y.Index{refs, n}, k)>:
  By.maybe.of(Marks(), U.Users.go(1n+n, [k], Nm.Trie.empty{}, by, refs), a => Is.Some<U.Gone.if(U.Users.go(1n+n, [k], Nm.Trie.empty{}, by, refs), u => U.Users.go(1n+U.Users.weight(by), [k], Nm.Trie.empty{}, by, refs))>, ea => (%Equal.sym(Maybe<&2, Marks()>, U.Users.go(1n+n, [k], Nm.Trie.empty{}, by, refs), None{}, ea) : Is.Some<U.Gone.if(_, u => U.Users.go(1n+U.Users.weight(by), [k], Nm.Trie.empty{}, by, refs))>; By.maybe(Marks(), U.Users.go(1n+U.Users.weight(by), [k], Nm.Trie.empty{}, by, refs), m => @h: {Maybe.is_some(&2, Marks(), m) == True{} : Bool} -> Is.Some<m>, h => K.ff(Is.Some<None{}>, h), +g2 => h => Is.Some{g2, {==}})(go_some(1n+U.Users.weight(by), [k], Nm.Trie.empty{}, by, refs, Nil{}, K.le.refl(U.Users.weight(by)), Unit{}))), +g => ea => (%Equal.sym(Maybe<&2, Marks()>, U.Users.go(1n+n, [k], Nm.Trie.empty{}, by, refs), Some{g}, ea) : Is.Some<U.Gone.if(_, u => U.Users.go(1n+U.Users.weight(by), [k], Nm.Trie.empty{}, by, refs))>; Is.Some{g, {==}}))

# once the shelf has the index of who names a name, what goes with a name is known
def gone_some(x: Sh.Shelf, +k: Name()) -> Is.Some<Sh.Shelf.gone(Sh.Shelf.users(x), k)>:
  match x:
    case Sh.Shelf{_, _, Y.Index{+refs, +n}, Some{+by}}:
      gone_by(by, refs, n, k)
    case Sh.Shelf{+t, _, Y.Index{+refs, +n}, None{}}:
      gone_by(U.Users.add(True{}, Sl.Defs.names(Sh.Tree.defs(t, Nil{})), refs, Nm.Trie.empty{}), refs, n, k)

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../share.bend as Sh

# Server: one list for each name is the same book
# ===============================================
#
# Each name in the names so far is under itself (Ok), and stays so as names are added; so each name
# is the list that it is under, and the book with them is the same book.

# whether the value v is the name j, if any
def Val.is(v: Maybe<&2, List<&2, Word(8n)>>, j: List<&2, Word(8n)>) -> Bool:
  match v:
    case Some{w}:
      Sd.Name.is_eq(w, j)
    case None{}:
      True{}

# whether each value of t is the name that it is under
def Trie.is(t: Nm.Trie<List<&2, Word(8n)>>) -> Bool:
  match t:
    case Nm.Trie.empty{}:
      True{}
    case Nm.Trie.node{_, j, v, lo, hi}:
      Bool.and(Val.is(v, j), Bool.and(Trie.is(lo), Trie.is(hi)))

def Ok(s: Sh.Names()) -> Data:
  {Trie.is(s) == True{} : Bool}

def and.i(a: Bool, b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  %Equal.sym(Bool, b, True{}, hb) : {Bool.and(True{}, _) == True{} : Bool}
  {==}

# a node that has the name k is under k
def has.eq(+i: U32, +j: List<&2, Word(8n)>, +h: U32, +k: List<&2, Word(8n)>, e: {Nm.Node.has(i, j, h, k) == True{} : Bool}) -> {j == k : List<&2, Word(8n)>}:
  Np.name.eq(j, k, Np.same.t(U32.is_eq(i, h), j, k, e))

def found.if(has: Bool, zero: Bool, +i: U32, +j: List<&2, Word(8n)>, +u: Maybe<&2, List<&2, Word(8n)>>, +lo: Nm.Trie<List<&2, Word(8n)>>, +hi: Nm.Trie<List<&2, Word(8n)>>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, +v: List<&2, Word(8n)>,
  eh: {Nm.Node.has(i, j, h, k) == has : Bool}, ok: Ok(Nm.Trie.node{i, j, u, lo, hi}),
  rl: @ol: Ok(lo) -> @el: {Nm.Trie.find(List<&2, Word(8n)>, lo, U32.shr(b), h, k) == Some{v} : Maybe<&2, List<&2, Word(8n)>>} -> {v == k : List<&2, Word(8n)>},
  rh: @oh: Ok(hi) -> @ek: {Nm.Trie.find(List<&2, Word(8n)>, hi, U32.shr(b), h, k) == Some{v} : Maybe<&2, List<&2, Word(8n)>>} -> {v == k : List<&2, Word(8n)>},
  e: {Nm.Find.if(List<&2, Word(8n)>, has, zero, u, x => Nm.Trie.find(List<&2, Word(8n)>, lo, U32.shr(b), h, k), x => Nm.Trie.find(List<&2, Word(8n)>, hi, U32.shr(b), h, k)) == Some{v} : Maybe<&2, List<&2, Word(8n)>>}) -> {v == k : List<&2, Word(8n)>}:
  match has zero:
    case True{} _:
      +jk = has.eq(i, j, h, k, eh)
      +vj = Np.name.eq(v, j, (%e : {Val.is(_, j) == True{} : Bool}; Np.and.l(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(hi)), ok)))
      Equal.trans(List<&2, Word(8n)>, v, j, k, vj, jk)
    case False{} True{}:
      rl(Np.and.l(Trie.is(lo), Trie.is(hi), Np.and.r(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(hi)), ok)), e)
    case False{} False{}:
      rh(Np.and.r(Trie.is(lo), Trie.is(hi), Np.and.r(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(hi)), ok)), e)

# so a value that find gives is the name it looks for
def found(t: Nm.Trie<List<&2, Word(8n)>>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, +v: List<&2, Word(8n)>, ok: Ok(t), e: {Nm.Trie.find(List<&2, Word(8n)>, t, b, h, k) == Some{v} : Maybe<&2, List<&2, Word(8n)>>}) -> {v == k : List<&2, Word(8n)>}:
  match t:
    case Nm.Trie.empty{}:
      Np.ft({v == k : List<&2, Word(8n)>}, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => Maybe.is_some(&2, List<&2, Word(8n)>, m), None{}, Some{v}, e))
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      found.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, u, lo, hi, b, h, k, v, {==}, ok,
        ol => el => found(lo, U32.shr(b), h, k, v, ol, el), oh => ek => found(hi, U32.shr(b), h, k, v, oh, ek), e)

def ok.empty() -> Ok(Nm.Trie.empty{}):
  {==}

def put.if(has: Bool, zero: Bool, +i: U32, +j: List<&2, Word(8n)>, +u: Maybe<&2, List<&2, Word(8n)>>, +lo: Nm.Trie<List<&2, Word(8n)>>, +hi: Nm.Trie<List<&2, Word(8n)>>, +b: U32, +h: U32, +k: List<&2, Word(8n)>,
  eh: {Nm.Node.has(i, j, h, k) == has : Bool}, +ok: Ok(Nm.Trie.node{i, j, u, lo, hi}),
  rl: @ol: Ok(lo) -> Ok(Nm.Trie.put(List<&2, Word(8n)>, lo, U32.shr(b), h, k, Some{k})), rh: @oh: Ok(hi) -> Ok(Nm.Trie.put(List<&2, Word(8n)>, hi, U32.shr(b), h, k, Some{k}))) ->
  Ok(Nm.Put.if(List<&2, Word(8n)>, has, zero, x => Nm.Trie.node{i, j, Some{k}, lo, hi}, x => Nm.Trie.node{i, j, u, Nm.Trie.put(List<&2, Word(8n)>, lo, U32.shr(b), h, k, Some{k}), hi}, x => Nm.Trie.node{i, j, u, lo, Nm.Trie.put(List<&2, Word(8n)>, hi, U32.shr(b), h, k, Some{k})})):
  match has zero:
    case True{} _:
      +kj = Equal.sym(List<&2, Word(8n)>, j, k, has.eq(i, j, h, k, eh))
      and.i(Sd.Name.is_eq(k, j), Bool.and(Trie.is(lo), Trie.is(hi)), (%kj : {Sd.Name.is_eq(k, _) == True{} : Bool}; Np.name.refl(k)),
        Np.and.r(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(hi)), ok))
    case False{} True{}:
      +r = Np.and.r(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(hi)), ok)
      and.i(Val.is(u, j), Bool.and(Trie.is(Nm.Trie.put(List<&2, Word(8n)>, lo, U32.shr(b), h, k, Some{k})), Trie.is(hi)), Np.and.l(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(hi)), ok),
        and.i(Trie.is(Nm.Trie.put(List<&2, Word(8n)>, lo, U32.shr(b), h, k, Some{k})), Trie.is(hi), rl(Np.and.l(Trie.is(lo), Trie.is(hi), r)), Np.and.r(Trie.is(lo), Trie.is(hi), r)))
    case False{} False{}:
      +r = Np.and.r(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(hi)), ok)
      and.i(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(Nm.Trie.put(List<&2, Word(8n)>, hi, U32.shr(b), h, k, Some{k}))), Np.and.l(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(hi)), ok),
        and.i(Trie.is(lo), Trie.is(Nm.Trie.put(List<&2, Word(8n)>, hi, U32.shr(b), h, k, Some{k})), Np.and.l(Trie.is(lo), Trie.is(hi), r), rh(Np.and.r(Trie.is(lo), Trie.is(hi), r))))

# a name put under itself keeps each value the name that it is under
def ok.put(t: Nm.Trie<List<&2, Word(8n)>>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, ok: Ok(t)) -> Ok(Nm.Trie.put(List<&2, Word(8n)>, t, b, h, k, Some{k})):
  match t:
    case Nm.Trie.empty{}:
      and.i(Sd.Name.is_eq(k, k), Bool.and(True{}, True{}), Np.name.refl(k), {==})
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      put.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, u, lo, hi, b, h, k, {==}, ok,
        ol => ok.put(lo, U32.shr(b), h, k, ol), oh => ok.put(hi, U32.shr(b), h, k, oh))

def ok.set(+k: List<&2, Word(8n)>, +s: Sh.Names(), o: Ok(s)) -> Ok(Nm.Trie.set(List<&2, Word(8n)>, k, Some{k}, s)):
  ok.put(s, Nm.Name.hash(k), Nm.Name.hash(k), k, o)

def add.if(m: Maybe<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +s: Sh.Names(), o: Ok(s)) -> Ok(Sh.Name.add.if(m, k, s)):
  match m:
    case Some{_}:
      o
    case None{}:
      ok.set(k, s, o)

def name.add(+k: List<&2, Word(8n)>, +s: Sh.Names(), o: Ok(s)) -> Ok(Sh.Name.add(k, s)):
  add.if(Nm.Trie.get(List<&2, Word(8n)>, k, s), k, s, o)

def names.add(ks: List<&2, List<&2, Word(8n)>>, +s: Sh.Names(), o: Ok(s)) -> Ok(Sh.Names.add(ks, s)):
  match ks:
    case Nil{}:
      o
    case Con{+k, +rest}:
      names.add(rest, Sh.Name.add(k, s), name.add(k, s, o))

def term.add(t: Bk.Term, +s: Sh.Names(), o: Ok(s)) -> Ok(Sh.Term.add(t, s)):
  match t:
    case Bk.Term.Var{+i}:
      o
    case Bk.Term.Ref{+k}:
      name.add(k, s, o)
    case Bk.Term.Ann{+x, +T}:
      term.add(x, Sh.Term.add(T, s), term.add(T, s, o))
    case Bk.Term.Let{+q, +v, +f}:
      term.add(v, Sh.Term.add(f, s), term.add(f, s, o))
    case Bk.Term.Typ{+q}:
      term.add(q, s, o)
    case Bk.Term.Min{+a, +b}:
      term.add(a, Sh.Term.add(b, s), term.add(b, s, o))
    case Bk.Term.All{+q, +A, +B}:
      term.add(A, Sh.Term.add(B, s), term.add(B, s, o))
    case Bk.Term.Lam{+q, +f}:
      term.add(f, s, o)
    case Bk.Term.App{+q, +f, +x}:
      term.add(f, Sh.Term.add(x, s), term.add(x, s, o))
    case Bk.Term.Sig{+q, +A, +B}:
      term.add(A, Sh.Term.add(B, s), term.add(B, s, o))
    case Bk.Term.Tup{+q, +a, +b}:
      term.add(a, Sh.Term.add(b, s), term.add(b, s, o))
    case Bk.Term.Prj{+h}:
      term.add(h, s, o)
    case Bk.Term.Enu{+ks}:
      names.add(ks, s, o)
    case Bk.Term.Lab{+k}:
      name.add(k, s, o)
    case Bk.Term.Mat{+k, +h, +m}:
      term.add(h, Sh.Term.add(m, Sh.Name.add(k, s)), term.add(m, Sh.Name.add(k, s), name.add(k, s, o)))
    case Bk.Term.Efq{}:
      o
    case Bk.Term.Eql{+a, +b, +T}:
      term.add(a, Sh.Term.add(b, Sh.Term.add(T, s)), term.add(b, Sh.Term.add(T, s), term.add(T, s, o)))
    case Bk.Term.Rfl{}:
      o
    case Bk.Term.Rwt{+e, +P, +f}:
      term.add(e, Sh.Term.add(P, Sh.Term.add(f, s)), term.add(P, Sh.Term.add(f, s), term.add(f, s, o)))

def defs.add(ds: List<&2, Bk.Def>, +s: Sh.Names(), o: Ok(s)) -> Ok(Sh.Defs.add(ds, s)):
  match ds:
    case Nil{}:
      o
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      defs.add(rest, Sh.Term.add(v, Sh.Term.add(T, Sh.Name.add(k, s))), term.add(v, Sh.Term.add(T, Sh.Name.add(k, s)), term.add(T, Sh.Name.add(k, s), name.add(k, s, o))))

# The same book
# -------------

def of.if(m: Maybe<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +s: Sh.Names(), +o: Ok(s), e: {Nm.Trie.get(List<&2, Word(8n)>, k, s) == m : Maybe<&2, List<&2, Word(8n)>>}) -> {Maybe.default(&2, List<&2, Word(8n)>, m, k) == k : List<&2, Word(8n)>}:
  match m:
    case Some{+v}:
      found(s, Nm.Name.hash(k), Nm.Name.hash(k), k, v, o, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Nm.Trie.find(List<&2, Word(8n)>, s, Nm.Name.hash(k), Nm.Name.hash(k), k), Nm.Trie.get(List<&2, Word(8n)>, k, s), Some{v}, Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Nm.Trie.get(List<&2, Word(8n)>, k, s), Nm.Trie.find(List<&2, Word(8n)>, s, Nm.Name.hash(k), Nm.Name.hash(k), k), Np.get.find(List<&2, Word(8n)>, k, s)), e))
    case None{}:
      {==}

def name.of(+k: List<&2, Word(8n)>, +s: Sh.Names(), +o: Ok(s)) -> {Sh.Name.of(k, s) == k : List<&2, Word(8n)>}:
  of.if(Nm.Trie.get(List<&2, Word(8n)>, k, s), k, s, o, {==})

def names.of(ks: List<&2, List<&2, Word(8n)>>, +s: Sh.Names(), +o: Ok(s)) -> {Sh.Names.of(ks, s) == ks : List<&2, List<&2, Word(8n)>>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Sh.Name.of(k, s), k, name.of(k, s, o)) : {Con{_, Sh.Names.of(rest, s)} == Con{k, rest} : List<&2, List<&2, Word(8n)>>}
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Sh.Names.of(rest, s), rest, names.of(rest, s, o)) : {Con{k, _} == Con{k, rest} : List<&2, List<&2, Word(8n)>>}
      {==}

def term.same(t: Bk.Term, +s: Sh.Names(), +o: Ok(s)) -> {Sh.Term.share(t, s) == t : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      %Equal.sym(List<&2, Word(8n)>, Sh.Name.of(k, s), k, name.of(k, s, o)) : {Bk.Term.Ref{_} == Bk.Term.Ref{k} : Bk.Term}
      {==}
    case Bk.Term.Ann{+x, +T}:
      %Equal.sym(Bk.Term, Sh.Term.share(x, s), x, term.same(x, s, o)) : {Bk.Term.Ann{_, Sh.Term.share(T, s)} == Bk.Term.Ann{x, T} : Bk.Term}
      %Equal.sym(Bk.Term, Sh.Term.share(T, s), T, term.same(T, s, o)) : {Bk.Term.Ann{x, _} == Bk.Term.Ann{x, T} : Bk.Term}
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      %Equal.sym(Bk.Term, Sh.Term.share(v, s), v, term.same(v, s, o)) : {Bk.Term.Let{q, _, Sh.Term.share(f, s)} == Bk.Term.Let{q, v, f} : Bk.Term}
      %Equal.sym(Bk.Term, Sh.Term.share(f, s), f, term.same(f, s, o)) : {Bk.Term.Let{q, v, _} == Bk.Term.Let{q, v, f} : Bk.Term}
      {==}
    case Bk.Term.Typ{+q}:
      %Equal.sym(Bk.Term, Sh.Term.share(q, s), q, term.same(q, s, o)) : {Bk.Term.Typ{_} == Bk.Term.Typ{q} : Bk.Term}
      {==}
    case Bk.Term.Min{+a, +b}:
      %Equal.sym(Bk.Term, Sh.Term.share(a, s), a, term.same(a, s, o)) : {Bk.Term.Min{_, Sh.Term.share(b, s)} == Bk.Term.Min{a, b} : Bk.Term}
      %Equal.sym(Bk.Term, Sh.Term.share(b, s), b, term.same(b, s, o)) : {Bk.Term.Min{a, _} == Bk.Term.Min{a, b} : Bk.Term}
      {==}
    case Bk.Term.All{+q, +A, +B}:
      %Equal.sym(Bk.Term, Sh.Term.share(A, s), A, term.same(A, s, o)) : {Bk.Term.All{q, _, Sh.Term.share(B, s)} == Bk.Term.All{q, A, B} : Bk.Term}
      %Equal.sym(Bk.Term, Sh.Term.share(B, s), B, term.same(B, s, o)) : {Bk.Term.All{q, A, _} == Bk.Term.All{q, A, B} : Bk.Term}
      {==}
    case Bk.Term.Lam{+q, +f}:
      %Equal.sym(Bk.Term, Sh.Term.share(f, s), f, term.same(f, s, o)) : {Bk.Term.Lam{q, _} == Bk.Term.Lam{q, f} : Bk.Term}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      %Equal.sym(Bk.Term, Sh.Term.share(f, s), f, term.same(f, s, o)) : {Bk.Term.App{q, _, Sh.Term.share(x, s)} == Bk.Term.App{q, f, x} : Bk.Term}
      %Equal.sym(Bk.Term, Sh.Term.share(x, s), x, term.same(x, s, o)) : {Bk.Term.App{q, f, _} == Bk.Term.App{q, f, x} : Bk.Term}
      {==}
    case Bk.Term.Sig{+q, +A, +B}:
      %Equal.sym(Bk.Term, Sh.Term.share(A, s), A, term.same(A, s, o)) : {Bk.Term.Sig{q, _, Sh.Term.share(B, s)} == Bk.Term.Sig{q, A, B} : Bk.Term}
      %Equal.sym(Bk.Term, Sh.Term.share(B, s), B, term.same(B, s, o)) : {Bk.Term.Sig{q, A, _} == Bk.Term.Sig{q, A, B} : Bk.Term}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      %Equal.sym(Bk.Term, Sh.Term.share(a, s), a, term.same(a, s, o)) : {Bk.Term.Tup{q, _, Sh.Term.share(b, s)} == Bk.Term.Tup{q, a, b} : Bk.Term}
      %Equal.sym(Bk.Term, Sh.Term.share(b, s), b, term.same(b, s, o)) : {Bk.Term.Tup{q, a, _} == Bk.Term.Tup{q, a, b} : Bk.Term}
      {==}
    case Bk.Term.Prj{+h}:
      %Equal.sym(Bk.Term, Sh.Term.share(h, s), h, term.same(h, s, o)) : {Bk.Term.Prj{_} == Bk.Term.Prj{h} : Bk.Term}
      {==}
    case Bk.Term.Enu{+ks}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Sh.Names.of(ks, s), ks, names.of(ks, s, o)) : {Bk.Term.Enu{_} == Bk.Term.Enu{ks} : Bk.Term}
      {==}
    case Bk.Term.Lab{+k}:
      %Equal.sym(List<&2, Word(8n)>, Sh.Name.of(k, s), k, name.of(k, s, o)) : {Bk.Term.Lab{_} == Bk.Term.Lab{k} : Bk.Term}
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %Equal.sym(List<&2, Word(8n)>, Sh.Name.of(k, s), k, name.of(k, s, o)) : {Bk.Term.Mat{_, Sh.Term.share(h, s), Sh.Term.share(m, s)} == Bk.Term.Mat{k, h, m} : Bk.Term}
      %Equal.sym(Bk.Term, Sh.Term.share(h, s), h, term.same(h, s, o)) : {Bk.Term.Mat{k, _, Sh.Term.share(m, s)} == Bk.Term.Mat{k, h, m} : Bk.Term}
      %Equal.sym(Bk.Term, Sh.Term.share(m, s), m, term.same(m, s, o)) : {Bk.Term.Mat{k, h, _} == Bk.Term.Mat{k, h, m} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      %Equal.sym(Bk.Term, Sh.Term.share(a, s), a, term.same(a, s, o)) : {Bk.Term.Eql{_, Sh.Term.share(b, s), Sh.Term.share(T, s)} == Bk.Term.Eql{a, b, T} : Bk.Term}
      %Equal.sym(Bk.Term, Sh.Term.share(b, s), b, term.same(b, s, o)) : {Bk.Term.Eql{a, _, Sh.Term.share(T, s)} == Bk.Term.Eql{a, b, T} : Bk.Term}
      %Equal.sym(Bk.Term, Sh.Term.share(T, s), T, term.same(T, s, o)) : {Bk.Term.Eql{a, b, _} == Bk.Term.Eql{a, b, T} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %Equal.sym(Bk.Term, Sh.Term.share(e, s), e, term.same(e, s, o)) : {Bk.Term.Rwt{_, Sh.Term.share(P, s), Sh.Term.share(f, s)} == Bk.Term.Rwt{e, P, f} : Bk.Term}
      %Equal.sym(Bk.Term, Sh.Term.share(P, s), P, term.same(P, s, o)) : {Bk.Term.Rwt{e, _, Sh.Term.share(f, s)} == Bk.Term.Rwt{e, P, f} : Bk.Term}
      %Equal.sym(Bk.Term, Sh.Term.share(f, s), f, term.same(f, s, o)) : {Bk.Term.Rwt{e, P, _} == Bk.Term.Rwt{e, P, f} : Bk.Term}
      {==}

def defs.same(ds: List<&2, Bk.Def>, +s: Sh.Names(), +o: Ok(s)) -> {Sh.Defs.share(ds, s) == ds : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +b}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Sh.Name.of(k, s), k, name.of(k, s, o)) : {Con{Bk.Def{_, Sh.Term.share(T, s), Sh.Term.share(v, s), b}, Sh.Defs.share(rest, s)} == Con{Bk.Def{k, T, v, b}, rest} : List<&2, Bk.Def>}
      %Equal.sym(Bk.Term, Sh.Term.share(T, s), T, term.same(T, s, o)) : {Con{Bk.Def{k, _, Sh.Term.share(v, s), b}, Sh.Defs.share(rest, s)} == Con{Bk.Def{k, T, v, b}, rest} : List<&2, Bk.Def>}
      %Equal.sym(Bk.Term, Sh.Term.share(v, s), v, term.same(v, s, o)) : {Con{Bk.Def{k, T, _, b}, Sh.Defs.share(rest, s)} == Con{Bk.Def{k, T, v, b}, rest} : List<&2, Bk.Def>}
      %Equal.sym(List<&2, Bk.Def>, Sh.Defs.share(rest, s), rest, defs.same(rest, s, o)) : {Con{Bk.Def{k, T, v, b}, _} == Con{Bk.Def{k, T, v, b}, rest} : List<&2, Bk.Def>}
      {==}

# LAW: the book with one list for each name is the book
def book.same(+ds: List<&2, Bk.Def>) -> {Sh.Book.share(ds) == ds : List<&2, Bk.Def>}:
  defs.same(ds, Sh.Defs.add(ds, Nm.Trie.empty{}), defs.add(ds, Nm.Trie.empty{}, ok.empty()))

def share.same(r: Maybe<List<&2, Bk.Def>>) -> {Sh.Read.share(r) == r : Maybe<List<&2, Bk.Def>>}:
  match r:
    case Some{+ds}:
      %Equal.sym(List<&2, Bk.Def>, Sh.Book.share(ds), ds, book.same(ds)) : {Some{_} == Some{ds} : Maybe<List<&2, Bk.Def>>}
      {==}
    case None{}:
      {==}

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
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
    case Some{w}: Sd.Name.is_eq(w, j)
    case None{}: True{}

# whether each value of t is the name that it is under
def Trie.is(t: Nm.Trie<List<&2, Word(8n)>>) -> Bool:
  match t:
    case Nm.Trie.empty{}: True{}
    case Nm.Trie.node{_, j, v, lo, hi}: Bool.and(Val.is(v, j), Bool.and(Trie.is(lo), Trie.is(hi)))

def Ok(s: Sh.Names()) -> Data:
  {Trie.is(s) == True{} : Bool}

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
      +vj = Np.name.eq(v, j, (%e : {Val.is(_, j) == True{} : Bool}; K.and.l(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(hi)), ok)))
      Equal.trans(List<&2, Word(8n)>, v, j, k, vj, jk)
    case False{} True{}:
      rl(K.and.l(Trie.is(lo), Trie.is(hi), K.and.r(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(hi)), ok)), e)
    case False{} False{}:
      rh(K.and.r(Trie.is(lo), Trie.is(hi), K.and.r(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(hi)), ok)), e)

# so a value that find gives is the name it looks for
def found(t: Nm.Trie<List<&2, Word(8n)>>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, +v: List<&2, Word(8n)>, ok: Ok(t), e: {Nm.Trie.find(List<&2, Word(8n)>, t, b, h, k) == Some{v} : Maybe<&2, List<&2, Word(8n)>>}) -> {v == k : List<&2, Word(8n)>}:
  match t:
    case Nm.Trie.empty{}:
      K.ff({v == k : List<&2, Word(8n)>}, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => Maybe.is_some(&2, List<&2, Word(8n)>, m), None{}, Some{v}, e))
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      found.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, u, lo, hi, b, h, k, v, {==}, ok,
        ol => el => found(lo, U32.shr(b), h, k, v, ol, el), oh => ek => found(hi, U32.shr(b), h, k, v, oh, ek), e)

def put.if(has: Bool, zero: Bool, +i: U32, +j: List<&2, Word(8n)>, +u: Maybe<&2, List<&2, Word(8n)>>, +lo: Nm.Trie<List<&2, Word(8n)>>, +hi: Nm.Trie<List<&2, Word(8n)>>, +b: U32, +h: U32, +k: List<&2, Word(8n)>,
  eh: {Nm.Node.has(i, j, h, k) == has : Bool}, +ok: Ok(Nm.Trie.node{i, j, u, lo, hi}),
  rl: @ol: Ok(lo) -> Ok(Nm.Trie.put(List<&2, Word(8n)>, lo, U32.shr(b), h, k, Some{k})), rh: @oh: Ok(hi) -> Ok(Nm.Trie.put(List<&2, Word(8n)>, hi, U32.shr(b), h, k, Some{k}))) ->
  Ok(Nm.Put.if(List<&2, Word(8n)>, has, zero, x => Nm.Trie.node{i, j, Some{k}, lo, hi}, x => Nm.Trie.node{i, j, u, Nm.Trie.put(List<&2, Word(8n)>, lo, U32.shr(b), h, k, Some{k}), hi}, x => Nm.Trie.node{i, j, u, lo, Nm.Trie.put(List<&2, Word(8n)>, hi, U32.shr(b), h, k, Some{k})})):
  match has zero:
    case True{} _:
      +kj = Equal.sym(List<&2, Word(8n)>, j, k, has.eq(i, j, h, k, eh))
      Bo.and.i(Sd.Name.is_eq(k, j), Bool.and(Trie.is(lo), Trie.is(hi)), (%kj : {Sd.Name.is_eq(k, _) == True{} : Bool}; Np.name.refl(k)), K.and.r(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(hi)), ok))
    case False{} True{}:
      +r = K.and.r(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(hi)), ok)
      Bo.and.i(Val.is(u, j), Bool.and(Trie.is(Nm.Trie.put(List<&2, Word(8n)>, lo, U32.shr(b), h, k, Some{k})), Trie.is(hi)), K.and.l(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(hi)), ok),
        Bo.and.i(Trie.is(Nm.Trie.put(List<&2, Word(8n)>, lo, U32.shr(b), h, k, Some{k})), Trie.is(hi), rl(K.and.l(Trie.is(lo), Trie.is(hi), r)), K.and.r(Trie.is(lo), Trie.is(hi), r)))
    case False{} False{}:
      +r = K.and.r(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(hi)), ok)
      Bo.and.i(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(Nm.Trie.put(List<&2, Word(8n)>, hi, U32.shr(b), h, k, Some{k}))), K.and.l(Val.is(u, j), Bool.and(Trie.is(lo), Trie.is(hi)), ok),
        Bo.and.i(Trie.is(lo), Trie.is(Nm.Trie.put(List<&2, Word(8n)>, hi, U32.shr(b), h, k, Some{k})), K.and.l(Trie.is(lo), Trie.is(hi), r), rh(K.and.r(Trie.is(lo), Trie.is(hi), r))))

# a name put under itself keeps each value the name that it is under
def ok.put(t: Nm.Trie<List<&2, Word(8n)>>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, ok: Ok(t)) -> Ok(Nm.Trie.put(List<&2, Word(8n)>, t, b, h, k, Some{k})):
  match t:
    case Nm.Trie.empty{}:
      Bo.and.i(Sd.Name.is_eq(k, k), Bool.and(True{}, True{}), Np.name.refl(k), {==})
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      put.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, u, lo, hi, b, h, k, {==}, ok,
        ol => ok.put(lo, U32.shr(b), h, k, ol), oh => ok.put(hi, U32.shr(b), h, k, oh))

def add.if(m: Maybe<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +s: Sh.Names(), o: Ok(s)) -> Ok(Sh.Name.add.if(m, k, s)):
  match m:
    case Some{_}: o
    case None{}: ok.put(s, Nm.Name.hash(k), Nm.Name.hash(k), k, o)

def name.add(+k: List<&2, Word(8n)>, +s: Sh.Names(), o: Ok(s)) -> Ok(Sh.Name.add(k, s)):
  add.if(Nm.Trie.get(List<&2, Word(8n)>, k, s), k, s, o)

def names.add(ks: List<&2, List<&2, Word(8n)>>, +s: Sh.Names(), o: Ok(s)) -> Ok(Sh.Names.add(ks, s)):
  match ks:
    case Nil{}: o
    case Con{+k, +rest}: names.add(rest, Sh.Name.add(k, s), name.add(k, s, o))

def term.add(t: Bk.Term, +s: Sh.Names(), o: Ok(s)) -> Ok(Sh.Term.add(t, s)):
  match t:
    case Bk.Term.Var{_}: o
    case Bk.Term.Ref{+k}: name.add(k, s, o)
    case Bk.Term.Ann{+x, +T}: term.add(x, Sh.Term.add(T, s), term.add(T, s, o))
    case Bk.Term.Let{_, +v, +f}: term.add(v, Sh.Term.add(f, s), term.add(f, s, o))
    case Bk.Term.Typ{+q}: term.add(q, s, o)
    case Bk.Term.Min{+a, +b}: term.add(a, Sh.Term.add(b, s), term.add(b, s, o))
    case Bk.Term.All{_, +A, +B}: term.add(A, Sh.Term.add(B, s), term.add(B, s, o))
    case Bk.Term.Lam{_, +f}: term.add(f, s, o)
    case Bk.Term.App{_, +f, +x}: term.add(f, Sh.Term.add(x, s), term.add(x, s, o))
    case Bk.Term.Sig{_, +A, +B}: term.add(A, Sh.Term.add(B, s), term.add(B, s, o))
    case Bk.Term.Tup{_, +a, +b}: term.add(a, Sh.Term.add(b, s), term.add(b, s, o))
    case Bk.Term.Prj{+h}: term.add(h, s, o)
    case Bk.Term.Enu{+ks}: names.add(ks, s, o)
    case Bk.Term.Lab{+k}: name.add(k, s, o)
    case Bk.Term.Mat{+k, +h, +m}: term.add(h, Sh.Term.add(m, Sh.Name.add(k, s)), term.add(m, Sh.Name.add(k, s), name.add(k, s, o)))
    case Bk.Term.Efq{}: o
    case Bk.Term.Eql{+a, +b, +T}: term.add(a, Sh.Term.add(b, Sh.Term.add(T, s)), term.add(b, Sh.Term.add(T, s), term.add(T, s, o)))
    case Bk.Term.Rfl{}: o
    case Bk.Term.Rwt{+e, +P, +f}: term.add(e, Sh.Term.add(P, Sh.Term.add(f, s)), term.add(P, Sh.Term.add(f, s), term.add(f, s, o)))

def defs.add(ds: List<&2, Bk.Def>, +s: Sh.Names(), o: Ok(s)) -> Ok(Sh.Defs.add(ds, s)):
  match ds:
    case Nil{}: o
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      defs.add(rest, Sh.Term.add(v, Sh.Term.add(T, Sh.Name.add(k, s))), term.add(v, Sh.Term.add(T, Sh.Name.add(k, s)), term.add(T, Sh.Name.add(k, s), name.add(k, s, o))))

# The same book
# -------------

def of.if(m: Maybe<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +s: Sh.Names(), +o: Ok(s), e: {Nm.Trie.get(List<&2, Word(8n)>, k, s) == m : Maybe<&2, List<&2, Word(8n)>>}) -> {Maybe.default(&2, List<&2, Word(8n)>, m, k) == k : List<&2, Word(8n)>}:
  match m:
    case Some{+v}:
      found(s, Nm.Name.hash(k), Nm.Name.hash(k), k, v, o, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Nm.Trie.find(List<&2, Word(8n)>, s, Nm.Name.hash(k), Nm.Name.hash(k), k), Nm.Trie.get(List<&2, Word(8n)>, k, s), Some{v}, Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Nm.Trie.get(List<&2, Word(8n)>, k, s), Nm.Trie.find(List<&2, Word(8n)>, s, Nm.Name.hash(k), Nm.Name.hash(k), k), Np.get.find(List<&2, Word(8n)>, k, s)), e))
    case None{}: {==}

def name.of(+k: List<&2, Word(8n)>, +s: Sh.Names(), +o: Ok(s)) -> {Sh.Name.of(k, s) == k : List<&2, Word(8n)>}:
  of.if(Nm.Trie.get(List<&2, Word(8n)>, k, s), k, s, o, {==})

def names.of(ks: List<&2, List<&2, Word(8n)>>, +s: Sh.Names(), +o: Ok(s)) -> {Sh.Names.of(ks, s) == ks : List<&2, List<&2, Word(8n)>>}:
  match ks:
    case Nil{}: {==}
    case Con{+k, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Sh.Name.of(k, s), k, name.of(k, s, o)) : {Con{_, Sh.Names.of(rest, s)} == Con{k, rest} : List<&2, List<&2, Word(8n)>>}
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Sh.Names.of(rest, s), rest, names.of(rest, s, o)) : {Con{k, _} == Con{k, rest} : List<&2, List<&2, Word(8n)>>}
      {==}

type OkS is Data:
  OkS{s: Sh.Names(), o: Ok(s)}

def ok.s(c: OkS) -> Sh.Names():
  match c:
    case OkS{s, _}: s

def ok.name(c: OkS, +k: List<&2, Word(8n)>) -> {Sh.Name.of(k, ok.s(c)) == k : List<&2, Word(8n)>}:
  match c:
    case OkS{+s, +o}: name.of(k, s, o)

def ok.names(c: OkS, +ks: List<&2, List<&2, Word(8n)>>) -> {Sh.Names.of(ks, ok.s(c)) == ks : List<&2, List<&2, Word(8n)>>}:
  match c:
    case OkS{+s, +o}: names.of(ks, s, o)

def term.same(t: Bk.Term, +s: Sh.Names(), +o: Ok(s)) -> {Sh.Term.share(t, s) == t : Bk.Term}:
  Vt.term.hom_eq_n(~OkS, ~Unit, ~(_ => _ => Unit{}),
    ~(c => _ => x => Sh.Term.share(x, ok.s(c))), ~(_ => _ => x => x),
    ~(_ => _ => i => Bk.Term.Var{i}), ~(_ => _ => i => Bk.Term.Var{i}),
    ~(c => _ => k => Bk.Term.Ref{Sh.Name.of(k, ok.s(c))}), ~(_ => _ => k => Bk.Term.Ref{k}),
    ~(c => k => Sh.Name.of(k, ok.s(c))), ~(_ => k => k),
    ~(c => ks => Sh.Names.of(ks, ok.s(c))), ~(_ => ks => ks),
    ~(_ => _ => {==}), ~(_ => _ => {==}),
    ~(_ => _ => _ => {==}),
    ~(c => _ => k => Equal.cong(List<&2, Word(8n)>, Bk.Term, u => Bk.Term.Ref{u}, Sh.Name.of(k, ok.s(c)), k, ok.name(c, k))),
    ~(c => k => ok.name(c, k)),
    ~(c => ks => ok.names(c, ks)),
    t, OkS{s, o}, Unit{})

def defs.same(ds: List<&2, Bk.Def>, +s: Sh.Names(), +o: Ok(s)) -> {Sh.Defs.share(ds, s) == ds : List<&2, Bk.Def>}:
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+k, +T, +v, +b}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Sh.Name.of(k, s), k, name.of(k, s, o)) : {Con{Bk.Def{_, Sh.Term.share(T, s), Sh.Term.share(v, s), b}, Sh.Defs.share(rest, s)} == Con{Bk.Def{k, T, v, b}, rest} : List<&2, Bk.Def>}
      %Equal.sym(Bk.Term, Sh.Term.share(T, s), T, term.same(T, s, o)) : {Con{Bk.Def{k, _, Sh.Term.share(v, s), b}, Sh.Defs.share(rest, s)} == Con{Bk.Def{k, T, v, b}, rest} : List<&2, Bk.Def>}
      %Equal.sym(Bk.Term, Sh.Term.share(v, s), v, term.same(v, s, o)) : {Con{Bk.Def{k, T, _, b}, Sh.Defs.share(rest, s)} == Con{Bk.Def{k, T, v, b}, rest} : List<&2, Bk.Def>}
      %Equal.sym(List<&2, Bk.Def>, Sh.Defs.share(rest, s), rest, defs.same(rest, s, o)) : {Con{Bk.Def{k, T, v, b}, _} == Con{Bk.Def{k, T, v, b}, rest} : List<&2, Bk.Def>}
      {==}

# LAW: the book with one list for each name is the book
def book.same(+ds: List<&2, Bk.Def>) -> {Sh.Book.share(ds) == ds : List<&2, Bk.Def>}:
  defs.same(ds, Sh.Defs.add(ds, Nm.Trie.empty{}), defs.add(ds, Nm.Trie.empty{}, {==}))

def share.same(r: Maybe<List<&2, Bk.Def>>) -> {Sh.Read.share(r) == r : Maybe<List<&2, Bk.Def>>}:
  match r:
    case Some{+ds}: Equal.cong(List<&2, Bk.Def>, Maybe<List<&2, Bk.Def>>, x => Some{x}, Sh.Book.share(ds), ds, book.same(ds))
    case None{}: {==}

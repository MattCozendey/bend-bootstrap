import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../impl.bend as C
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ./laws.bend as Lp
import ./solver_check.bend as Ck
import ./solver_whole.bend as Wh
import ./solver_shelf.bend as Sf
import ./after.bend as Af
import ./conv_open.bend as Co

# The core that stays
# ===================

def Defs() -> Data:
  List<&2, Bk.Def>

def Bytes() -> Data:
  List<&2, Word(8n)>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# The core that stays has the book
# --------------------------------

# the core c got the book ds, and after that it was only asked
type After<-ds: Defs(), -c: C.Core> is Data:
  After{cs: List<&2, Bytes()>, read: Af.Reads(ds, cs), ec: Af.Is.after(c, cs)}

def stay_after(-c: C.Core, -at: Nm.Trie<U32>, -ds: Defs(), h: Sp.Stay.Ok(V.Stay.kept{c, at}, ds)) -> After<ds, c>:
  match h:
    case Tuple{+cs, Tuple{read, Tuple{ec, _}}}:
      After{cs, read, ec}

def stay_at(-c: C.Core, -at: Nm.Trie<U32>, -ds: Defs(), h: Sp.Stay.Ok(V.Stay.kept{c, at}, ds)) -> {at == V.At.of(ds, 0) : Nm.Trie<U32>}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, ea}}}:
      ea

def after_stay(-c: C.Core, -at: Nm.Trie<U32>, -ds: Defs(), a: After<ds, c>, ea: {at == V.At.of(ds, 0) : Nm.Trie<U32>}) -> Sp.Stay.Ok(V.Stay.kept{c, at}, ds):
  match a:
    case After{cs, read, ec}:
      Tuple{cs, Tuple{read, Tuple{ec, ea}}}

# the new core that gets the book ds
def stay_of(+ds: Defs()) -> Sp.Stay.Ok(V.Stay.of(ds), ds):
  +n = V.Sizes.of(0n, ds)
  Tuple{Sl.Commands.whole(n, ds), Tuple{Wh.whole_read(n, ds), Tuple{Equal.sym(C.Core, L.Core.after(Sl.Commands.whole(n, ds), C.Core.first()), V.Core.book(n, ds, C.Core.first()), Ck.book_sent(n, ds, C.Core.first())), {==}}}}

# the core that stays, or a new one for the book of the shelf, when that book is ds
def stay_or(fits: Bool, st: V.Stay, +x: Sh.Shelf, +ds: Defs(), hx: Is(fits) -> {Sh.Shelf.defs(x) == ds : Defs()}, h: Sp.Stay.Ok(st, ds)) -> Sp.Stay.Ok(V.Stay.or(fits, st, x), ds):
  match fits st:
    case True{} V.Stay.none{}:
      %Equal.sym(Defs(), Sh.Shelf.defs(x), ds, hx({==})) : Sp.Stay.Ok(V.Stay.of(_), ds)
      stay_of(ds)
    case True{} V.Stay.kept{c, at}:
      h
    case False{} _:
      Unit{}

def compiled_stay(+c: V.Compiled, +i: D.Instance, r: Sp.Represents(c, i)) -> Sp.Stay.Ok(V.Compiled.stay(c), Sp.Stay.book(i)):
  match c r:
    case V.Compiled{+j, _, +bad, _, _, V.Tried{+world, +x, _, _, _, _, _}, _, _} Sp.Compiled.Of{ei, _, _, eg, _, _, Sp.Tried.Of{_, ex, _, _, _, _, _}, _, _}:
      %Equal.sym(D.Instance, j, i, ei) : Sp.Stay.Ok(V.Stay.or(V.Instance.fits(_, bad), V.Stay.none{}, x), Sp.Stay.book(i))
      stay_or(V.Instance.fits(i, bad), V.Stay.none{}, x, Sp.Stay.book(i),
        u => (%eg : {Sh.Shelf.defs(x) == D.Instance.fill(i, _) : Defs()}; Sf.defs(x, D.Instance.fill(i, world), ex)), Unit{})

# The index of a name
# -------------------

# each index of the book ds is one that a command can name
def Fit(ds: Defs()) -> Type:
  @+n: Nat -> {Nat.is_lt(n, List.length(&2, Bk.Def, ds)) == True{} : Bool} -> Is(V.Index.fits(n))

# the index m of the name k, in a trie of the defs ds from the index j on
type At.Of<-ds: Defs(), -k: Bytes(), -m: U32, -j: Nat> is Data:
  At.Of{n: Nat, at: Sp.Def.At<ds, n, k>, e: {m == U32.from_nat(Nat.add(n, j)) : U32}}

def no_some(-A: Type, -m: U32, h: {None{} == Some{m} : Maybe<&2, U32>}) -> A:
  K.ff(A, Equal.cong(Maybe<&2, U32>, Bool, x => Maybe.is_some(&2, U32, x), None{}, Some{m}, h))

def or_u32(m: Maybe<&2, U32>, d: U32) -> U32:
  match m:
    case None{}:
      d
    case Some{x}:
      x

def some_eq(-a: U32, -b: U32, h: {Some{a} == Some{b} : Maybe<&2, U32>}) -> {b == a : U32}:
  Equal.sym(U32, a, b, Equal.cong(Maybe<&2, U32>, U32, x => or_u32(x, a), Some{a}, Some{b}, h))

def at_next(+d: Bk.Def, -rest: Defs(), -k: Bytes(), -m: U32, +j: Nat, x: At.Of<rest, k, m, 1n+j>) -> At.Of<Con{d, rest}, k, m, j>:
  match x:
    case At.Of{+n, Sp.Def.At{e, get, name}, e2}:
      At.Of{1n+n, Sp.Def.At{e, get, name}, (%K.add.succ(n, j) : {m == U32.from_nat(_) : U32}; e2)}

def at_name(b: Bool, +k: Bytes(), +n: Bytes(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), +j: Nat, +m: U32, eb: {Sd.Name.is_eq(k, n) == b : Bool},
  h: {Nm.Trie.get(U32, k, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, V.At.of(rest, U32.add(U32.from_nat(j), 1)))) == Some{m} : Maybe<&2, U32>},
  go: {Nm.Trie.get(U32, k, V.At.of(rest, U32.from_nat(1n+j))) == Some{m} : Maybe<&2, U32>} -> At.Of<rest, k, m, 1n+j>) -> At.Of<Con{Bk.Def{n, T, v, o}, rest}, k, m, j>:
  match b:
    case True{}:
      +ek = Np.name.eq(k, n, eb)
      +t = V.At.of(rest, U32.add(U32.from_nat(j), 1))
      +h2 : {Nm.Trie.get(U32, n, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)) == Some{m} : Maybe<&2, U32>} = (%ek : {Nm.Trie.get(U32, _, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)) == Some{m} : Maybe<&2, U32>}; h)
      +e = Equal.trans(Maybe<&2, U32>, Some{U32.from_nat(j)}, Nm.Trie.get(U32, n, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)), Some{m}, Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, n, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)), Some{U32.from_nat(j)}, Np.get.same(U32, n, Some{U32.from_nat(j)}, t)), h2)
      At.Of{0n, Sp.Def.At{Bk.Def{n, T, v, o}, {==}, Equal.sym(Bytes(), k, n, ek)}, some_eq(U32.from_nat(j), m, e)}
    case False{}:
      +t = V.At.of(rest, U32.add(U32.from_nat(j), 1))
      +h2 = Equal.trans(Maybe<&2, U32>, Nm.Trie.get(U32, k, t), Nm.Trie.get(U32, k, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)), Some{m}, Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, k, Nm.Trie.set(U32, n, Some{U32.from_nat(j)}, t)), Nm.Trie.get(U32, k, t), Np.get.other(U32, k, n, Some{U32.from_nat(j)}, t, eb)), h)
      at_next(Bk.Def{n, T, v, o}, rest, k, m, j, go((%Co.add_one(U32.from_nat(j)) : {Nm.Trie.get(U32, k, V.At.of(rest, _)) == Some{m} : Maybe<&2, U32>}; h2)))

def at_of(ds: Defs(), +j: Nat, +k: Bytes(), +m: U32, h: {Nm.Trie.get(U32, k, V.At.of(ds, U32.from_nat(j))) == Some{m} : Maybe<&2, U32>}) -> At.Of<ds, k, m, j>:
  match ds:
    case Nil{}:
      no_some(At.Of<Nil{}, k, m, j>, m, h)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      at_name(Sd.Name.is_eq(k, n), k, n, T, v, o, rest, j, m, {==}, h, h2 => at_of(rest, 1n+j, k, m, h2))

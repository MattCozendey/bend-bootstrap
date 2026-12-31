import Base
import ../../../src/Shared/tree.bend as Tr
import ../../../src/Shared/proofs/tree.bend as Tp
import ../../../src/Shared/proofs/kit.bend as K
import ../../../src/Shared/proofs/list.bend as Ls
import ../../../src/Shared/proofs/num.bend as N
import ../../../src/Shared/proofs/numop.bend as Q
import ../../../src/Shared/proofs/u32.bend as U
import ../../../src/Targets/Wasm/Object/impl.bend as Ob
import ../../../src/Targets/Wasm/Link/impl.bend as Lk
import ../../../src/Solver/Program/compact.bend as Cp
import ./table.bend as T
import ./old.bend as O

# The function table: main put the function u at the way u + 1 of its own tree, and the branch puts it at u of the shared
# one. After the same sets, both read the same number at each function

type Put is Data:
  Put{u: Nat, n: U32}

def Old(xs: List<&2, Put>) -> T.Fns:
  match xs:
    case Nil{}: T.Fns.none{}
    case Con{Put{u, n}, rest}: T.Fns.set(Old(rest), u, n)

def New(xs: List<&2, Put>) -> Tr.Tree<U32>:
  match xs:
    case Nil{}: Tr.Tree.none{}
    case Con{Put{u, n}, rest}: Lk.Fns.set(New(rest), u, n)

# each function is one that a table of main can hold: fewer than 2^32 - 1
def Fit(xs: List<&2, Put>) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{Put{u, _}, rest}: {N.fits(32n, 1n+u) == True{} : Bool} & Fit(rest)

def pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+m: m

def inj(+a: Nat, +b: Nat, fa: {N.fits(32n, a) == True{} : Bool}, fb: {N.fits(32n, b) == True{} : Bool}, e: {U32.from_nat(a) == U32.from_nat(b) : U32}) -> {a == b : Nat}:
  Equal.trans(Nat, a, U32.to_nat(U32.from_nat(a)), b, Equal.sym(Nat, U32.to_nat(U32.from_nat(a)), a, U.to.from(a, fa)),
    Equal.trans(Nat, U32.to_nat(U32.from_nat(a)), U32.to_nat(U32.from_nat(b)), b, Equal.cong(U32, Nat, x => U32.to_nat(x), U32.from_nat(a), U32.from_nat(b), e), U.to.from(b, fb)))

def keys.apart(+u: Nat, +v: Nat, fu: {N.fits(32n, 1n+u) == True{} : Bool}, fv: {N.fits(32n, 1n+v) == True{} : Bool}, +h: {U32.is_eq(U32.from_nat(u), U32.from_nat(v)) == False{} : Bool}) -> {U32.is_eq(T.Key(u), T.Key(v)) == False{} : Bool}:
  T.not.by(U32.is_eq(T.Key(u), T.Key(v)), e =>
    (%Q.eq.same(U32.from_nat(u)) : {_ == False{} : Bool};
     (%Equal.sym(Nat, u, v, Equal.cong(Nat, Nat, x => pred(x), 1n+u, 1n+v, inj(1n+u, 1n+v, fu, fv, Q.eq.of(T.Key(u), T.Key(v), e)))) : {U32.is_eq(U32.from_nat(u), U32.from_nat(_)) == False{} : Bool}; h) : {True{} == False{} : Bool}))

def step(b: Bool, +old: T.Fns, +new: Tr.Tree<U32>, +u: Nat, +n: U32, +v: Nat, +fu: {N.fits(32n, 1n+u) == True{} : Bool}, +fv: {N.fits(32n, 1n+v) == True{} : Bool},
  +e: {U32.is_eq(U32.from_nat(u), U32.from_nat(v)) == b : Bool}, ih: {T.Fns.at(old, v) == Ob.Fns.at(new, v) : U32}) -> {T.Fns.at(T.Fns.set(old, u, n), v) == Ob.Fns.at(Lk.Fns.set(new, u, n), v) : U32}:
  match b:
    case True{}:
      +k = Q.eq.of(U32.from_nat(u), U32.from_nat(v), e)
      Equal.trans(U32, T.Fns.at(T.Fns.set(old, u, n), v), n, Ob.Fns.at(Lk.Fns.set(new, u, n), v),
        (%k : {T.Fns.go(T.Fns.set(old, u, n), U32.inc(_)) == n : U32}; T.set.same(old, u, n, fu)),
        (%k : {n == Tr.Tree.at(~U32, ~0, Lk.Fns.set(new, u, n), _) : U32};
          Equal.sym(U32, Tr.Tree.at(~U32, ~0, Lk.Fns.set(new, u, n), U32.from_nat(u)), n, Tp.tree.same(~U32, ~0, new, U32.from_nat(u), n))))
    case False{}:
      Equal.trans(U32, T.Fns.at(T.Fns.set(old, u, n), v), T.Fns.at(old, v), Ob.Fns.at(Lk.Fns.set(new, u, n), v),
        T.set.other(old, u, v, n, keys.apart(u, v, fu, fv, e)),
        Equal.trans(U32, T.Fns.at(old, v), Ob.Fns.at(new, v), Ob.Fns.at(Lk.Fns.set(new, u, n), v), ih,
          Equal.sym(U32, Ob.Fns.at(Lk.Fns.set(new, u, n), v), Ob.Fns.at(new, v), Tp.tree.other(~U32, ~0, new, U32.from_nat(u), U32.from_nat(v), n, e))))

# LAW: after the same sets, the table of main and the one of the branch give the same number to each function
def same_table(xs: List<&2, Put>, f: Fit(xs), +v: Nat, +fv: {N.fits(32n, 1n+v) == True{} : Bool}) -> {T.Fns.at(Old(xs), v) == Ob.Fns.at(New(xs), v) : U32}:
  match xs f:
    case Nil{} _: {==}
    case Con{Put{+u, +n}, +rest} Tuple{+fu, fr}:
      step(U32.is_eq(U32.from_nat(u), U32.from_nat(v)), Old(rest), New(rest), u, n, v, fu, fv, {==}, same_table(rest, fr, v, fv))

# The parts: main counted those before a part in the list, the branch turns the list around
def Bytes() -> Data:
  List<&2, Word(8n)>

def Len(ps: List<&2, Bytes()>) -> Nat:
  List.length(&2, Bytes(), ps)

def over.eq(i: Nat, n: Nat, h: {Nat.is_lt(i, 1n+n) == False{} : Bool}) -> {Nat.is_eq(i, n) == False{} : Bool}:
  match i n:
    case 0n 0n: K.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+j 1n+m: over.eq(j, m, h)

def over.lt(i: Nat, n: Nat, h: {Nat.is_lt(i, 1n+n) == False{} : Bool}) -> {Nat.is_lt(i, n) == False{} : Bool}:
  match i n:
    case 0n 0n: {==}
    case 0n 1n+_: K.ft({True{} == False{} : Bool}, h)
    case 1n+_ 0n: {==}
    case 1n+j 1n+m: over.lt(j, m, h)

def none(ps: List<&2, Bytes()>, +i: Nat, +h: {Nat.is_lt(i, Len(ps)) == False{} : Bool}) -> {O.Unpack.part(i, ps) == None{} : Maybe<&2, Bytes()>}:
  match ps h:
    case Nil{} _: {==}
    case Con{+p, +rest} +h:
      %Equal.sym(Bool, Nat.is_eq(i, Len(rest)), False{}, over.eq(i, Len(rest), h)) : {O.Unpack.at(_, p, O.Unpack.part(i, rest)) == None{} : Maybe<&2, Bytes()>}
      none(rest, i, over.lt(i, Len(rest), h))

def Here(ps: List<&2, Bytes()>, i: Nat) -> Bool:
  match ps:
    case Nil{}: False{}
    case Con{_, rest}: Nat.is_eq(i, Len(rest))

def some(ps: List<&2, Bytes()>, +i: Nat, b: Bool, +e: {Here(ps, i) == b : Bool}, +later: List<&2, Bytes()>, +h: {Nat.is_lt(i, Len(ps)) == True{} : Bool}) -> {O.Unpack.part(i, ps) == List.get(&2, Bytes(), List.reverse.go(&2, Bytes(), ps, later), i) : Maybe<&2, Bytes()>}:
  match ps b e h:
    case Nil{} _ _ h: K.lt.zero({O.Unpack.part(i, Nil{}) == List.get(&2, Bytes(), later, i) : Maybe<&2, Bytes()>}, i, h)
    case Con{+p, +rest} True{} +e _:
      %Equal.sym(Bool, Nat.is_eq(i, Len(rest)), True{}, e) : {O.Unpack.at(_, p, O.Unpack.part(i, rest)) == List.get(&2, Bytes(), List.reverse.go(&2, Bytes(), rest, Con{p, later}), i) : Maybe<&2, Bytes()>}
      %Equal.sym(Nat, i, Len(rest), K.eq.nat(i, Len(rest), e)) : {Some{p} == List.get(&2, Bytes(), List.reverse.go(&2, Bytes(), rest, Con{p, later}), _) : Maybe<&2, Bytes()>}
      Equal.sym(Maybe<&2, Bytes()>, List.get(&2, Bytes(), List.reverse.go(&2, Bytes(), rest, Con{p, later}), Len(rest)), Some{p}, Ls.get.rev.at(Bytes(), rest, p, later))
    case Con{+p, +rest} False{} +e +h:
      %Equal.sym(Bool, Nat.is_eq(i, Len(rest)), False{}, e) : {O.Unpack.at(_, p, O.Unpack.part(i, rest)) == List.get(&2, Bytes(), List.reverse.go(&2, Bytes(), rest, Con{p, later}), i) : Maybe<&2, Bytes()>}
      some(rest, i, Here(rest, i), {==}, Con{p, later}, K.lt.before(i, Len(rest), h, e))

def part.if(b: Bool, +ps: List<&2, Bytes()>, +i: Nat, +e: {Nat.is_lt(i, Len(ps)) == b : Bool}) -> {O.Unpack.part(i, ps) == Cp.Unpack.part(i, ps) : Maybe<&2, Bytes()>}:
  match b:
    case True{}: some(ps, i, Here(ps, i), {==}, Nil{}, e)
    case False{}:
      Equal.trans(Maybe<&2, Bytes()>, O.Unpack.part(i, ps), None{}, Cp.Unpack.part(i, ps), none(ps, i, e),
        Equal.sym(Maybe<&2, Bytes()>, Cp.Unpack.part(i, ps), None{}, Ls.get.none(Bytes(), List.reverse(&2, Bytes(), ps), i,
          (%Equal.sym(Nat, Len(List.reverse(&2, Bytes(), ps)), Len(ps), Ls.rev.len(Bytes(), ps)) : {Nat.is_le(_, i) == True{} : Bool}; K.lt.not(i, Len(ps), e)))))

# LAW: the part i is the same one, for all i and all parts
def same_part(+ps: List<&2, Bytes()>, +i: Nat) -> {O.Unpack.part(i, ps) == Cp.Unpack.part(i, ps) : Maybe<&2, Bytes()>}:
  part.if(Nat.is_lt(i, Len(ps)), ps, i, {==})

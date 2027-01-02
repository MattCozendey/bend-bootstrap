import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/sums.bend as U
import ../../../Shared/proofs/table.bend as Tb
import ../store.bend as S
import ../solver_laws.bend as Lw
import ./meaning.bend as Mg
import ./state.bend as St
import ./array.bend as Ar
import ./known_terms.bend as Kt
import ./live_theory.bend as Li
import ../../../Shared/proofs/u32.bend as U3
import ./terms.bend as Te

# Names that say the same
# =======================
#
# The names B carry what the names A say when past the number 0 they have the names of A, and maybe more, and cut no
# number that A does not cut. Then a term of the store that stands for T under A stands for T under B (carry). B may cut
# more, all names out of ks: then T must be within ks.

# the names that a term may have: all, or those in a list
type Kept is Data:
  Kept.all{}
  Kept.in{ks: Mg.Names}

def byte(b: Bool) -> Word(8n):
  match b:
    case True{}:
      Sd.Byte.from_u32(0)
    case False{}:
      Sd.Byte.from_u32(1)

# a byte for each name of M: 0 when it is in ks
def Mask(M: Mg.Names, +ks: Mg.Names) -> Mg.Name:
  match M:
    case Nil{}:
      M
    case Con{k, rest}:
      Con{byte(Th.Names.has(ks, k)), Mask(rest, ks)}

# the cuts that the number 0 says, without its own byte
def Tail(k: Mg.Name) -> Mg.Name:
  match k:
    case Nil{}:
      k
    case Con{_, rest}:
      rest

type Cutter<-k0: Mg.Name, -k1: Mg.Name, -M: Mg.Names, -o: Kept> is Data:
  Cutter.same{e: {Tail(k1) == Tail(k0) : Mg.Name}, eo: {o == Kept.all{} : Kept}}
  Cutter.out{ks: Mg.Names, e: {Tail(k1) == Mask(M, ks) : Mg.Name}, eo: {o == Kept.in{ks} : Kept}}

type Carry<-A: Mg.Names, -B: Mg.Names, -o: Kept> is Data:
  Carry{k0: Mg.Name, k1: Mg.Name, M: Mg.Names, -more: Mg.Names, a: {A == Con{k0, M} : Mg.Names}, b: {B == Con{k1, List.append(&2, Mg.Name, M, more)} : Mg.Names}, c: Cutter<k0, k1, M, o>}

# The numbers
# -----------

# a number that is not 0 has one before it
type Pred<-x: U32> is Data:
  Pred{i: Nat, e: {U32.to_nat(x) == 1n+i : Nat}}

def has_len(-M: Mg.Names, +x: U32, h: K.Yes(Mg.Names.has(M, x))) -> K.Yes(Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, M))):
  K.and.r(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, M)), h)

def app_nil(M: Mg.Names) -> {List.append(&2, Mg.Name, M, Nil{}) == M : Mg.Names}:
  match M:
    case Nil{}:
      {==}
    case Con{+k, rest}:
      %app_nil(rest) : {Con{k, List.append(&2, Mg.Name, rest, Nil{})} == Con{k, _} : Mg.Names}
      {==}

def go_more(M: Mg.Names, i: Nat, -more: Mg.Names, h: K.Yes(Nat.is_lt(i, List.length(&2, Mg.Name, M)))) -> {Mg.Names.go(List.append(&2, Mg.Name, M, more), i) == Mg.Names.go(M, i) : Mg.Name}:
  match M i:
    case Nil{} i:
      K.lt.zero({Mg.Names.go(List.append(&2, Mg.Name, Nil{}, more), i) == Mg.Names.go(Nil{}, i) : Mg.Name}, i, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n++j:
      go_more(rest, j, more, h)

def lt_more(M: Mg.Names, i: Nat, -more: Mg.Names, h: K.Yes(Nat.is_lt(i, List.length(&2, Mg.Name, M)))) -> K.Yes(Nat.is_lt(i, List.length(&2, Mg.Name, List.append(&2, Mg.Name, M, more)))):
  match M i:
    case Nil{} i:
      K.lt.zero(K.Yes(Nat.is_lt(i, List.length(&2, Mg.Name, List.append(&2, Mg.Name, Nil{}, more)))), i, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n++j:
      lt_more(rest, j, more, h)

def mask_at(M: Mg.Names, +ks: Mg.Names, i: Nat, h: K.Yes(Nat.is_lt(i, List.length(&2, Mg.Name, M)))) -> {Mg.Cut.at(Mask(M, ks), i) == Bool.not(Th.Names.has(ks, Mg.Names.go(M, i))) : Bool}:
  match M i:
    case Nil{} i:
      K.lt.zero({Mg.Cut.at(Mask(M, ks), i) == Bool.not(Th.Names.has(ks, Mg.Names.go(M, i))) : Bool}, i, h)
    case Con{+k, _} 0n:
      By.bool(Th.Names.has(ks, k), b => {Bool.not(Nat.is_eq(Word.to_nat(8n, byte(b)), 0n)) == Bool.not(b) : Bool}, {==}, {==})
    case Con{_, rest} 1n++j:
      mask_at(rest, ks, j, h)

def cut_next(k: Mg.Name, -i: Nat) -> {Mg.Cut.at(k, 1n+i) == Mg.Cut.at(Tail(k), i) : Bool}:
  match k:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# a number of Con{k0, M} past 0
type At<-M: Mg.Names, -x: U32> is Data:
  At{i: Nat, e: {U32.to_nat(x) == 1n+i : Nat}, h: K.Yes(Nat.is_lt(i, List.length(&2, Mg.Name, M)))}

def at_go(-A: Mg.Names, -k0: Mg.Name, -M: Mg.Names, a: {A == Con{k0, M} : Mg.Names}, +x: U32, h: K.Yes(Mg.Names.has(A, x)), q: Pred<x>) -> At<M, x>:
  match q:
    case Pred{+i, +e}:
      At{i, e, (%e : K.Yes(Nat.is_lt(_, List.length(&2, Mg.Name, Con{k0, M}))); (%a : K.Yes(Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, _))); has_len(A, x, h)))}

def at(-A: Mg.Names, -k0: Mg.Name, -M: Mg.Names, a: {A == Con{k0, M} : Mg.Names}, +x: U32, +h: K.Yes(Mg.Names.has(A, x))) -> At<M, x>:
  at_go(A, k0, M, a, x, h, By.nat.of(U32.to_nat(x), n => Pred<x>, e => K.ff(Pred<x>, (%{(%U3.back(x) : {_ == 0 : U32}; (%e : {U.U(U32.to_nat(x)) == U.U(_) : U32}; {==})) : {x == 0 : U32}} : K.Yes(Bool.not(U32.is_zero(_))); K.and.l(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, A)), h))), i => e => Pred{i, e}))

def get_go(-k0: Mg.Name, -k1: Mg.Name, M: Mg.Names, -more: Mg.Names, -x: U32, q: At<M, x>) -> {Mg.Names.get(Con{k1, List.append(&2, Mg.Name, M, more)}, x) == Mg.Names.get(Con{k0, M}, x) : Mg.Name}:
  match q:
    case At{i, e, h}:
      %Equal.sym(Nat, U32.to_nat(x), 1n+i, e) : {Mg.Names.go(Con{k1, List.append(&2, Mg.Name, M, more)}, _) == Mg.Names.go(Con{k0, M}, _) : Mg.Name}
      go_more(M, i, more, h)

def get(-A: Mg.Names, -B: Mg.Names, -o: Kept, p: Carry<A, B, o>, +x: U32, h: K.Yes(Mg.Names.has(A, x))) -> {Mg.Names.get(B, x) == Mg.Names.get(A, x) : Mg.Name}:
  match p:
    case Carry{k0, k1, M, more, +a, b, _}:
      %Equal.sym(Mg.Names, B, Con{k1, List.append(&2, Mg.Name, M, more)}, b) : {Mg.Names.get(_, x) == Mg.Names.get(A, x) : Mg.Name}
      %Equal.sym(Mg.Names, A, Con{k0, M}, a) : {Mg.Names.get(Con{k1, List.append(&2, Mg.Name, M, more)}, x) == Mg.Names.get(_, x) : Mg.Name}
      get_go(k0, k1, M, more, x, at(A, k0, M, a, x, h))

def lt_go(-k1: Mg.Name, M: Mg.Names, -more: Mg.Names, -x: U32, q: At<M, x>) -> K.Yes(Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, Con{k1, List.append(&2, Mg.Name, M, more)}))):
  match q:
    case At{i, e, h}:
      %Equal.sym(Nat, U32.to_nat(x), 1n+i, e) : K.Yes(Nat.is_lt(_, List.length(&2, Mg.Name, Con{k1, List.append(&2, Mg.Name, M, more)})))
      lt_more(M, i, more, h)

def has(-A: Mg.Names, -B: Mg.Names, -o: Kept, p: Carry<A, B, o>, +x: U32, +h: K.Yes(Mg.Names.has(A, x))) -> K.Yes(Mg.Names.has(B, x)):
  match p:
    case Carry{k0, k1, M, more, a, b, _}:
      %Equal.sym(Mg.Names, B, Con{k1, List.append(&2, Mg.Name, M, more)}, b) : K.Yes(Mg.Names.has(_, x))
      K.and.i(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, Con{k1, List.append(&2, Mg.Name, M, more)})),
        K.and.l(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, A)), h), lt_go(k1, M, more, x, at(A, k0, M, a, x, h)))

# what B cuts: what A cuts, or the numbers whose name is not in ks
def Cut(o: Kept, +A: Mg.Names, +x: U32) -> Bool:
  match o:
    case Kept.all{}:
      Mg.Names.cut(A, x)
    case Kept.in{ks}:
      Bool.not(Th.Names.has(ks, Mg.Names.get(A, x)))

def cut_go(+k0: Mg.Name, +k1: Mg.Name, M: Mg.Names, -more: Mg.Names, -o: Kept, -x: U32, q: At<M, x>, c: Cutter<k0, k1, M, o>) -> {Mg.Names.cut(Con{k1, List.append(&2, Mg.Name, M, more)}, x) == Cut(o, Con{k0, M}, x) : Bool}:
  match q c:
    case At{+i, e, h} Cutter.same{ec, eo}:
      %Equal.sym(Kept, o, Kept.all{}, eo) : {Mg.Cut.at(k1, U32.to_nat(x)) == Cut(_, Con{k0, M}, x) : Bool}
      %Equal.sym(Nat, U32.to_nat(x), 1n+i, e) : {Mg.Cut.at(k1, _) == Mg.Cut.at(k0, _) : Bool}
      %Equal.sym(Bool, Mg.Cut.at(k0, 1n+i), Mg.Cut.at(Tail(k0), i), cut_next(k0, i)) : {Mg.Cut.at(k1, 1n+i) == _ : Bool}
      %ec : {Mg.Cut.at(k1, 1n+i) == Mg.Cut.at(_, i) : Bool}
      cut_next(k1, i)
    case At{+i, e, h} Cutter.out{+ks, ec, eo}:
      -t1 = Bool.not(Th.Names.has(ks, Mg.Names.go(M, i)))
      %Equal.sym(Kept, o, Kept.in{ks}, eo) : {Mg.Cut.at(k1, U32.to_nat(x)) == Cut(_, Con{k0, M}, x) : Bool}
      %Equal.sym(Nat, U32.to_nat(x), 1n+i, e) : {Mg.Cut.at(k1, _) == Bool.not(Th.Names.has(ks, Mg.Names.go(Con{k0, M}, _))) : Bool}
      %Equal.sym(Bool, Mg.Cut.at(k1, 1n+i), Mg.Cut.at(Tail(k1), i), cut_next(k1, i)) : {_ == t1 : Bool}
      %Equal.sym(Mg.Name, Tail(k1), Mask(M, ks), ec) : {Mg.Cut.at(_, i) == t1 : Bool}
      mask_at(M, ks, i, h)

def cut(-A: Mg.Names, -B: Mg.Names, -o: Kept, p: Carry<A, B, o>, +x: U32, h: K.Yes(Mg.Names.has(A, x))) -> {Mg.Names.cut(B, x) == Cut(o, A, x) : Bool}:
  match p:
    case Carry{+k0, +k1, M, more, +a, b, c}:
      %Equal.sym(Mg.Names, B, Con{k1, List.append(&2, Mg.Name, M, more)}, b) : {Mg.Names.cut(_, x) == Cut(o, A, x) : Bool}
      %Equal.sym(Mg.Names, A, Con{k0, M}, a) : {Mg.Names.cut(Con{k1, List.append(&2, Mg.Name, M, more)}, x) == Cut(o, _, x) : Bool}
      cut_go(k0, k1, M, more, o, x, at(A, k0, M, a, x, h), c)

def has_4(-N: Mg.Names, no: St.NamesOk<N>) -> K.Yes(Mg.Names.has(N, 4)):
  match no:
    case St.NamesOk{k0, more, eq, _, _}:
      %Equal.sym(Mg.Names, N, Con{k0, Kt.append.of2(more)}, eq) : K.Yes(Mg.Names.has(_, 4))
      {==}

def has_5(-N: Mg.Names, no: St.NamesOk<N>) -> K.Yes(Mg.Names.has(N, 5)):
  match no:
    case St.NamesOk{k0, more, eq, _, _}:
      %Equal.sym(Mg.Names, N, Con{k0, Kt.append.of2(more)}, eq) : K.Yes(Mg.Names.has(_, 5))
      {==}

# The names of a term
# -------------------

# the names of T that count are in o
def In(o: Kept, +T: Bk.Term) -> Bool:
  match o:
    case Kept.all{}:
      True{}
    case Kept.in{ks}:
      Lw.Term.within(T, ks)

def Ok(+o: Kept, +T: Bk.Term) -> Data:
  K.Yes(In(o, T))

def not_cut(o: Kept, -A: Mg.Names, -x: U32, cu: K.No(Mg.Names.cut(A, x)), h: K.Yes(In(o, Bk.Term.Ref{Mg.Names.get(A, x)}))) -> K.No(Cut(o, A, x)):
  match o:
    case Kept.all{}:
      cu
    case Kept.in{ks}:
      %h : {Bool.not(Th.Names.has(ks, Mg.Names.get(A, x))) == Bool.not(_) : Bool}
      {==}

def sucs_in(n: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +ks: Mg.Names) -> {Lw.Term.within(Mg.Sucs(n, s, u, X), ks) == Lw.Term.within(X, ks) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      -t1 = Bool.and(Lw.Term.within(Mg.Sucs(p, s, u, X), ks), True{})
      %K.and.t(Lw.Term.within(X, ks)) : {t1 == _ : Bool}
      %sucs_in(p, s, u, X, ks) : {t1 == Bool.and(_, True{}) : Bool}
      {==}

def made1_in(k: Nat, -N: Mg.Names, -m: U32, +a: U32, +X: Bk.Term, +ks: Mg.Names) -> {Lw.Term.within(Mg.Made1(N, k, m, a, X), ks) == Lw.Term.within(X, ks) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      sucs_in(U32.to_nat(a), Mg.Names.get(N, 5), Mg.Names.get(N, 4), X, ks)
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n+j:
      {==}

def made2_in(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -ks: Mg.Names) -> {Lw.Term.within(Mg.Made2(N, k, m, a, X, Y), ks) == Te.and.within(X, ks, Y) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n+j:
      {==}

def made3_in(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -ks: Mg.Names) -> {Lw.Term.within(Mg.Made3(k, X, Y, Z), ks) == Bool.and(Te.and.within(X, ks, Y), Lw.Term.within(Z, ks)) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n+j:
      {==}

def part1(o: Kept, +k: Nat, -A: Mg.Names, -m: U32, +a: U32, +X: Bk.Term, h: K.Yes(In(o, Mg.Made1(A, k, m, a, X)))) -> Ok(o, X):
  match o:
    case Kept.all{}:
      {==}
    case Kept.in{+ks}:
      %made1_in(k, A, m, a, X, ks) : K.Yes(_)
      h
def part2(o: Kept, +k: Nat, -A: Mg.Names, -m: U32, -a: U32, +X: Bk.Term, +Y: Bk.Term, h: K.Yes(In(o, Mg.Made2(A, k, m, a, X, Y)))) -> Ar.Both<Ok(o, X), Ok(o, Y)>:
  match o:
    case Kept.all{}:
      Ar.Both{{==}, {==}}
    case Kept.in{+ks}:
      +h2 : K.Yes(Te.and.within(X, ks, Y)) = (%made2_in(k, A, m, a, X, Y, ks) : K.Yes(_); h)
      Ar.Both{K.and.l(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), h2), K.and.r(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), h2)}

def part3(o: Kept, +k: Nat, +X: Bk.Term, +Y: Bk.Term, +Z: Bk.Term, h: K.Yes(In(o, Mg.Made3(k, X, Y, Z)))) -> Ar.Both<Ar.Both<Ok(o, X), Ok(o, Y)>, Ok(o, Z)>:
  match o:
    case Kept.all{}:
      Ar.Both{Ar.Both{{==}, {==}}, {==}}
    case Kept.in{+ks}:
      +t1 = Te.and.within(X, ks, Y)
      +h3 : K.Yes(Bool.and(t1, Lw.Term.within(Z, ks))) = (%made3_in(k, X, Y, Z, ks) : K.Yes(_); h)
      +h2 = K.and.l(t1, Lw.Term.within(Z, ks), h3)
      Ar.Both{Ar.Both{K.and.l(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), h2), K.and.r(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), h2)}, K.and.r(t1, Lw.Term.within(Z, ks), h3)}

# Terms
# -----

def named(-A: Mg.Names, +t: U32, h: K.Yes(Bool.and(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(A, S.Ref.at(t)))))) -> K.Yes(Mg.Names.has(A, S.Ref.at(t))):
  K.and.r(S.Ref.is_closed(t), Mg.Names.has(A, S.Ref.at(t)), K.and.r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(A, S.Ref.at(t))), h))

def still(-A: Mg.Names, -B: Mg.Names, -t: U32, ha: K.Yes(Mg.Names.has(A, S.Ref.at(t))), hb: K.Yes(Mg.Names.has(B, S.Ref.at(t))), h: K.Yes(Bool.and(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(A, S.Ref.at(t)))))) -> K.Yes(Bool.and(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(B, S.Ref.at(t))))):
  %Equal.sym(Bool, Mg.Names.has(B, S.Ref.at(t)), True{}, hb) : K.Yes(Bool.and(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), _)))
  %ha : K.Yes(Bool.and(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), _)))
  h

def leaf(k: Nat, -A: Mg.Names, -B: Mg.Names, +o: Kept, +p: Carry<A, B, o>, +t: U32, +ok: K.Yes(Mg.Leaf.ok(A, k, t)), cu: K.No(Mg.Leaf.cut(A, k, t)), h: K.Yes(In(o, Mg.Leaf(A, k, S.Ref.at(t))))) -> Mg.View0<B, t, k, Mg.Leaf(A, k, S.Ref.at(t))>:
  match k:
    case 0n:
      Mg.View0{ok, {==}, {==}}
    case 1n:
      Mg.View0{ok, {==}, {==}}
    case 2n:
      Mg.View0{ok, {==}, {==}}
    case 3n:
      +hn = named(A, t, ok)
      Mg.View0{still(A, B, t, hn, has(A, B, o, p, S.Ref.at(t), hn), ok), Equal.sym(Bk.Term, Bk.Term.Ref{Mg.Names.get(B, S.Ref.at(t))}, Bk.Term.Ref{Mg.Names.get(A, S.Ref.at(t))}, (%get(A, B, o, p, S.Ref.at(t), hn) : {Bk.Term.Ref{Mg.Names.get(B, S.Ref.at(t))} == Bk.Term.Ref{_} : Bk.Term}; {==})), (%not_cut(o, A, S.Ref.at(t), cu, h) : {Mg.Names.cut(B, S.Ref.at(t)) == _ : Bool}; cut(A, B, o, p, S.Ref.at(t), hn))}
    case 4n:
      Mg.View0{ok, {==}, {==}}
    case 5n:
      Mg.View0{ok, {==}, {==}}
    case 6n:
      Mg.View0{ok, {==}, {==}}
    case 7n:
      Mg.View0{ok, {==}, {==}}
    case 8n:
      Mg.View0{ok, {==}, {==}}
    case 9n:
      Mg.View0{ok, {==}, {==}}
    case 10n:
      Mg.View0{ok, {==}, {==}}
    case 11n:
      Mg.View0{ok, {==}, {==}}
    case 12n:
      Mg.View0{ok, {==}, {==}}
    case 13n:
      Mg.View0{ok, {==}, {==}}
    case 14n:
      Mg.View0{ok, {==}, {==}}
    case 15n:
      +hn = named(A, t, ok)
      Mg.View0{still(A, B, t, hn, has(A, B, o, p, S.Ref.at(t), hn), ok), Equal.sym(Bk.Term, Bk.Term.Lab{Mg.Names.get(B, S.Ref.at(t))}, Bk.Term.Lab{Mg.Names.get(A, S.Ref.at(t))}, (%get(A, B, o, p, S.Ref.at(t), hn) : {Bk.Term.Lab{Mg.Names.get(B, S.Ref.at(t))} == Bk.Term.Lab{_} : Bk.Term}; {==})), {==}}
    case 16n:
      Mg.View0{ok, {==}, {==}}
    case 17n:
      Mg.View0{ok, {==}, {==}}
    case 18n:
      Mg.View0{ok, {==}, {==}}
    case 19n:
      Mg.View0{ok, {==}, {==}}
    case 20n:
      Mg.View0{ok, {==}, {==}}
    case 21n:
      Mg.View0{ok, {==}, {==}}
    case 22n:
      Mg.View0{ok, {==}, {==}}
    case 23n:
      Mg.View0{ok, {==}, {==}}
    case 24n+j:
      Mg.View0{ok, {==}, {==}}


def made1(k: Nat, -A: Mg.Names, -B: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, e5: {Mg.Names.get(B, 5) == Mg.Names.get(A, 5) : Mg.Name}, e4: {Mg.Names.get(B, 4) == Mg.Names.get(A, 4) : Mg.Name}) -> {Mg.Made1(A, k, m, a, X) == Mg.Made1(B, k, m, a, X) : Bk.Term}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      -t1 = Mg.Sucs(U32.to_nat(a), Mg.Names.get(B, 5), Mg.Names.get(B, 4), X)
      %e5 : {Mg.Sucs(U32.to_nat(a), _, Mg.Names.get(A, 4), X) == t1 : Bk.Term}
      %e4 : {Mg.Sucs(U32.to_nat(a), Mg.Names.get(B, 5), _, X) == t1 : Bk.Term}
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n+j:
      {==}

def made2(-A: Mg.Names, -B: Mg.Names, k: Nat, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, f: {Mg.Form(k) == 3n : Nat}) -> {Mg.Made2(A, k, m, a, X, Y) == Mg.Made2(B, k, m, a, X, Y) : Bk.Term}:
  Tb.of(~Mg.Form, 3n, k => {Mg.Made2(A, k, m, a, X, Y) == Mg.Made2(B, k, m, a, X, Y) : Bk.Term}, k, f, m => {==}, ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}))

def made2b(-A: Mg.Names, -B: Mg.Names, k: Nat, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, f: {Mg.Form(k) == 4n : Nat}, ea: {Mg.Names.get(B, a) == Mg.Names.get(A, a) : Mg.Name}) -> {Mg.Made2(A, k, m, a, X, Y) == Mg.Made2(B, k, m, a, X, Y) : Bk.Term}:
  Tb.of(~Mg.Form, 4n, k => {Mg.Made2(A, k, m, a, X, Y) == Mg.Made2(B, k, m, a, X, Y) : Bk.Term}, k, f, m => {==}, (Equal.sym(Bk.Term, Bk.Term.Mat{Mg.Names.get(B, a), X, Y}, Bk.Term.Mat{Mg.Names.get(A, a), X, Y}, (%ea : {Bk.Term.Mat{Mg.Names.get(B, a), X, Y} == Bk.Term.Mat{_, X, Y} : Bk.Term}; {==})), Unit{}))

def labs(-A: Mg.Names, -B: Mg.Names, -o: Kept, +p: Carry<A, B, o>, -w: Mg.Rows, -t: U32, -ls: List<&2, Mg.Name>, l: Mg.Labs<A, w, t, ls>) -> Mg.Labs<B, w, t, ls>:
  match l:
    case Mg.Labs.none{_, _}:
      l
    case Mg.Labs.more{m, +a, +b, c, +js, in, km, +na, ne, l, eq}:
      Mg.Labs.more{m, a, b, c, js, in, km, has(A, B, o, p, a, na), ne, labs(A, B, o, p, w, Mg.Idx(b), js, l),
        (%Equal.sym(Mg.Name, Mg.Names.get(B, a), Mg.Names.get(A, a), get(A, B, o, p, a, na)) : {ls == Con{_, js} : List<&2, Mg.Name>}; eq)}

def leaf_is(-B: Mg.Names, -w: Mg.Rows, -t: U32, -T: Bk.Term, -L: Bk.Term, f: {Mg.Form(Mg.Knd(t)) == 0n : Nat}, e: {T == L : Bk.Term}, v: Mg.View0<B, t, Mg.Knd(t), L>) -> Mg.Is<B, w, t, T>:
  match v:
    case Mg.View0{ok, eq, cu}:
      Mg.Is.leaf{f, ok, (%eq : {T == _ : Bk.Term}; e), cu}

def carry_go(-A: Mg.Names, -B: Mg.Names, +o: Kept, +p: Carry<A, B, o>, +no: St.NamesOk<A>, -w: Mg.Rows, -t: U32, -T: Bk.Term, i: Mg.Is<A, w, t, T>, +lt: Mg.Live<t>, h: K.Yes(In(o, T))) -> Mg.Is<B, w, t, T>:
  match i:
    case Mg.Is.leaf{f, ok, +eq, cu}:
      leaf_is(B, w, t, T, Mg.Leaf(A, Mg.Knd(t), S.Ref.at(t)), f, eq, Mg.live(t, lt, t => K.Yes(Mg.Leaf.ok(A, Mg.Knd(t), t)) -> K.No(Mg.Leaf.cut(A, Mg.Knd(t), t)) -> Ok(o, Mg.Leaf(A, Mg.Knd(t), S.Ref.at(t))) -> Mg.View0<B, t, Mg.Knd(t), Mg.Leaf(A, Mg.Knd(t), S.Ref.at(t))>, u => ok2 => leaf(Mg.Knd(u), A, B, o, p, u, ok2))(ok, cu, (%eq : K.Yes(In(o, _)); h)))
    case Mg.Is.a{+m, +a, +b, +c, +X, f, r, x, +eq}:
      Mg.Is.a{m, a, b, c, X, f, r, carry_go(A, B, o, p, no, w, a, X, x, Mg.Live{a, {==}}, Mg.live(t, lt, t => Ok(o, Mg.Made1(A, Mg.Knd(t), m, a, X)) -> Ok(o, X), u => part1(o, Mg.Knd(u), A, m, a, X))((%eq : K.Yes(In(o, _)); h))),
        (%Mg.live(t, lt, t => {Mg.Made1(A, Mg.Knd(t), m, a, X) == Mg.Made1(B, Mg.Knd(t), m, a, X) : Bk.Term}, u => made1(Mg.Knd(u), A, B, m, a, X, get(A, B, o, p, 5, has_5(A, no)), get(A, B, o, p, 4, has_4(A, no)))) : {T == _ : Bk.Term}; eq)}
    case Mg.Is.b{+m, +a, +b, +c, +X, f, r, x, ok, +eq}:
      Mg.Is.b{m, a, b, c, X, f, r, carry_go(A, B, o, p, no, w, b, X, x, Mg.Live{b, {==}}, Mg.live(t, lt, t => Ok(o, Mg.Made1(A, Mg.Knd(t), m, a, X)) -> Ok(o, X), u => part1(o, Mg.Knd(u), A, m, a, X))((%eq : K.Yes(In(o, _)); h))), ok,
        (%Mg.live(t, lt, t => {Mg.Made1(A, Mg.Knd(t), m, a, X) == Mg.Made1(B, Mg.Knd(t), m, a, X) : Bk.Term}, u => made1(Mg.Knd(u), A, B, m, a, X, get(A, B, o, p, 5, has_5(A, no)), get(A, B, o, p, 4, has_4(A, no)))) : {T == _ : Bk.Term}; eq)}
    case Mg.Is.ab{+m, +a, +b, +c, +X, +Y, +f, r, x, y, ok, +eq}:
      +hh = Mg.live(t, lt, t => Ok(o, Mg.Made2(A, Mg.Knd(t), m, a, X, Y)) -> Ar.Both<Ok(o, X), Ok(o, Y)>, u => part2(o, Mg.Knd(u), A, m, a, X, Y))((%eq : K.Yes(In(o, _)); h))
      Mg.Is.ab{m, a, b, c, X, Y, f, r, carry_go(A, B, o, p, no, w, a, X, x, Mg.Live{a, {==}}, Li.fst(Ok(o, X), Ok(o, Y), hh)), carry_go(A, B, o, p, no, w, b, Y, y, Mg.Live{b, {==}}, Li.snd(Ok(o, X), Ok(o, Y), hh)), ok,
        (%Mg.live(t, lt, t => {Mg.Form(Mg.Knd(t)) == 3n : Nat} -> {Mg.Made2(A, Mg.Knd(t), m, a, X, Y) == Mg.Made2(B, Mg.Knd(t), m, a, X, Y) : Bk.Term}, u => made2(A, B, Mg.Knd(u), m, a, X, Y))(f) : {T == _ : Bk.Term}; eq)}
    case Mg.Is.bc{+m, +a, +b, +c, +X, +Y, +f, r, x, y, +ok, +eq}:
      +hh = Mg.live(t, lt, t => Ok(o, Mg.Made2(A, Mg.Knd(t), m, a, X, Y)) -> Ar.Both<Ok(o, X), Ok(o, Y)>, u => part2(o, Mg.Knd(u), A, m, a, X, Y))((%eq : K.Yes(In(o, _)); h))
      Mg.Is.bc{m, a, b, c, X, Y, f, r, carry_go(A, B, o, p, no, w, b, X, x, Mg.Live{b, {==}}, Li.fst(Ok(o, X), Ok(o, Y), hh)), carry_go(A, B, o, p, no, w, c, Y, y, Mg.Live{c, {==}}, Li.snd(Ok(o, X), Ok(o, Y), hh)), has(A, B, o, p, a, ok),
        (%Mg.live(t, lt, t => {Mg.Form(Mg.Knd(t)) == 4n : Nat} -> {Mg.Made2(A, Mg.Knd(t), m, a, X, Y) == Mg.Made2(B, Mg.Knd(t), m, a, X, Y) : Bk.Term}, u => f => made2b(A, B, Mg.Knd(u), m, a, X, Y, f, get(A, B, o, p, a, ok)))(f) : {T == _ : Bk.Term}; eq)}
    case Mg.Is.abc{+m, +a, +b, +c, +X, +Y, +Z, f, r, x, y, z, +eq}:
      +hh = Mg.live(t, lt, t => Ok(o, Mg.Made3(Mg.Knd(t), X, Y, Z)) -> Ar.Both<Ar.Both<Ok(o, X), Ok(o, Y)>, Ok(o, Z)>, u => part3(o, Mg.Knd(u), X, Y, Z))((%eq : K.Yes(In(o, _)); h))
      Mg.Is.abc{m, a, b, c, X, Y, Z, f, r, carry_go(A, B, o, p, no, w, a, X, x, Mg.Live{a, {==}}, Li.fst(Ok(o, X), Ok(o, Y), Li.fst(Ar.Both<Ok(o, X), Ok(o, Y)>, Ok(o, Z), hh))), carry_go(A, B, o, p, no, w, b, Y, y, Mg.Live{b, {==}}, Li.snd(Ok(o, X), Ok(o, Y), Li.fst(Ar.Both<Ok(o, X), Ok(o, Y)>, Ok(o, Z), hh))), carry_go(A, B, o, p, no, w, c, Z, z, Mg.Live{c, {==}}, Li.snd(Ar.Both<Ok(o, X), Ok(o, Y)>, Ok(o, Z), hh)), eq}
    case Mg.Is.labs{+ls, f, ok, l, eq}:
      Mg.Is.labs{ls, f, ok, labs(A, B, o, p, w, Mg.Idx(t), ls, l), eq}

# what t stands for under A, it stands for under B
def carry(-A: Mg.Names, -B: Mg.Names, +o: Kept, +p: Carry<A, B, o>, +no: St.NamesOk<A>, -w: Mg.Rows, +t: U32, -T: Bk.Term, i: Mg.Is<A, w, t, T>, h: K.Yes(In(o, T))) -> Mg.Is<B, w, t, T>:
  carry_go(A, B, o, p, no, w, t, T, i, Mg.Live{t, {==}}, h)

# and where t means nothing under A, it means nothing under B, when B cuts what A cuts
def unmeant(-A: Mg.Names, -B: Mg.Names, +p: Carry<A, B, Kept.all{}>, -w: Mg.Rows, -t: U32, u: Mg.Unmeant<A, w, t>, +lt: Mg.Live<t>) -> Mg.Unmeant<B, w, t>:
  match u:
    case Mg.Unmeant.leaf{f, k3, +hk, cu}:
      Mg.Unmeant.leaf{f, k3, Mg.live(t, lt, t => K.Yes(Mg.Names.has(A, S.Ref.at(t))) -> K.Yes(Mg.Names.has(B, S.Ref.at(t))), v => h => has(A, B, Kept.all{}, p, S.Ref.at(v), h))(hk),
        Mg.live(t, lt, t => K.Yes(Mg.Names.has(A, S.Ref.at(t))) -> K.Yes(Mg.Names.cut(A, S.Ref.at(t))) -> K.Yes(Mg.Names.cut(B, S.Ref.at(t))), v => h => c => (%c : {Mg.Names.cut(B, S.Ref.at(v)) == _ : Bool}; cut(A, B, Kept.all{}, p, S.Ref.at(v), h)))(hk, cu)}
    case Mg.Unmeant.part{m, a, b, c, i, n, +x, e, u}:
      Mg.Unmeant.part{m, a, b, c, i, n, x, e, unmeant(A, B, p, w, x, u, Mg.Live{x, {==}})}

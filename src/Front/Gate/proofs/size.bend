import Base
import ../../../Shared/proofs/nat.bend as Na
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/lin.bend as Li
import ../../../Compiler/Runtime/proofs/gc_num.bend as Nm
import ../../../Compiler/proofs/reader_few.bend as Rf
import ../../../Shared/proofs/half.bend as Hf
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as S
import ../../../Solver/Core/write.bend as W
import ../size.bend as Z
import ../../../Shared/proofs/nums.bend as Nu

# Size: the count is right
# ========================
#
# M is where the count stops: a variable, so that nothing counts up to it.

def Len(p: List<&2, Word(8n)>) -> Nat:
  List.length(&2, Word(8n), p)

# M + 2 has 32 bits
def Room(M: U32) -> Data:
  {Hf.carry(M, 2) == False{} : Bool}

# n is the count of l bytes. b: whether it is less than M
def Counts.if(b: Bool, n: U32, M: U32, l: Nat) -> Data:
  match b:
    case True{}:
      {U32.to_nat(n) == l : Nat}
    case False{}:
      Li.Le(U32.to_nat(M), l)

def Counts(+n: U32, +M: U32, l: Nat) -> Data:
  Counts.if(U32.is_lt(n, M), n, M, l)

# Two bytes more
# --------------

def lt.nat(+a: U32, +b: U32, +r: Bool, e: {U32.is_lt(a, b) == r : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == r : Bool}:
  %Na.cmp.to(a, b) : {Cmp.is_lt(_) == r : Bool}
  e

def sum(+a: U32, +b: U32, h: {N.fits(Nu.n32(), Nat.add(U32.to_nat(a), U32.to_nat(b))) == True{} : Bool}) -> {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(U32.add(a, b)) : Nat}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  %Nm.from.to(Nat.add(x, y), h) : {_ == U32.to_nat(U32.add(a, b)) : Nat}
  %S.add(x, y) : {U32.to_nat(_) == U32.to_nat(U32.add(a, b)) : Nat}
  %Equal.sym(U32, U32.from_nat(x), a, Na.from.to(a)) : {U32.to_nat(U32.add(_, U32.from_nat(y))) == U32.to_nat(U32.add(a, b)) : Nat}
  %Equal.sym(U32, U32.from_nat(y), b, Na.from.to(b)) : {U32.to_nat(U32.add(a, _)) == U32.to_nat(U32.add(a, b)) : Nat}
  {==}

def two(+n: U32, +M: U32, +l: Nat, +u: Room(M), +e: {U32.is_lt(n, M) == True{} : Bool}, c: {U32.to_nat(n) == l : Nat}) -> {U32.to_nat(U32.add(n, 2)) == 2n+l : Nat}:
  +x = U32.to_nat(n)
  +m = U32.to_nat(M)
  +i = {Li.lin([x, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{2n}}, {==}, (Rf.lt.le(x, m, lt.nat(n, M, True{}, e)), {==})) : Li.Le(Nat.add(x, 2n), Nat.add(m, 2n))}
  +f = {(%Equal.sym(Nat, Nat.add(m, 2n), U32.to_nat(U32.add(M, 2)), Nm.lit.add(M, 2, u)) : {N.fits(Nu.n32(), _) == True{} : Bool}; Na.to.fits(U32.add(M, 2))) : {N.fits(Nu.n32(), Nat.add(m, 2n)) == True{} : Bool}}
  %sum(n, 2, N.fits.le(Nu.n32(), Nat.add(x, 2n), Nat.add(m, 2n), i, f)) : {_ == 2n+l : Nat}
  %c : {Nat.add(U32.to_nat(n), 2n) == 2n+_ : Nat}
  Li.lineq([x], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==})

def exact(b: Bool, +n: U32, +M: U32, +l: Nat, e: {U32.is_lt(n, M) == b : Bool}, +c: {U32.to_nat(n) == l : Nat}) -> Counts.if(b, n, M, l):
  match b:
    case True{}:
      c
    case False{}:
      %c : Li.Le(U32.to_nat(M), _)
      Rf.lt.not(U32.to_nat(n), U32.to_nat(M), lt.nat(n, M, False{}, e))

def token.if(b: Bool, +n: U32, +M: U32, +l: Nat, +u: Room(M), +e: {U32.is_lt(n, M) == b : Bool}, c: Counts.if(b, n, M, l)) -> Counts(Bool.pick(U32, b, U32.add(n, 2), n), M, 2n+l):
  match b:
    case True{}:
      exact(U32.is_lt(U32.add(n, 2), M), U32.add(n, 2), M, 2n+l, {==}, two(n, M, l, u, e, c))
    case False{}:
      %Equal.sym(Bool, U32.is_lt(n, M), False{}, e) : Counts.if(_, n, M, 2n+l)
      Li.lin([U32.to_nat(M), l], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, {==}, (c, {==}))

def token(+n: U32, +M: U32, +l: Nat, +u: Room(M), c: Counts(n, M, l)) -> Counts(Z.Size.token(n, M), M, 2n+l):
  token.if(U32.is_lt(n, M), n, M, l, u, {==}, c)

# Books
# -----

def quan(q: Bk.Quan, +n: U32, +M: U32, +rest: List<&2, Word(8n)>, +u: Room(M), c: Counts(n, M, Len(rest))) -> Counts(Z.Size.token(n, M), M, Len(W.Write.quan(q, rest))):
  match q:
    case Bk.Quan.Q0{}:
      token(n, M, Len(rest), u, c)
    case Bk.Quan.Q1{}:
      token(n, M, Len(rest), u, c)
    case Bk.Quan.Q2{}:
      token(n, M, Len(rest), u, c)

def flag(b: Bool, +n: U32, +M: U32, +rest: List<&2, Word(8n)>, +u: Room(M), c: Counts(n, M, Len(rest))) -> Counts(Z.Size.token(n, M), M, Len(W.Write.flag(b, rest))):
  match b:
    case False{}:
      token(n, M, Len(rest), u, c)
    case True{}:
      token(n, M, Len(rest), u, c)

def nat(i: Nat, +n: U32, +M: U32, +rest: List<&2, Word(8n)>, +u: Room(M), c: Counts(n, M, Len(rest))) -> Counts(Z.Size.nat(i, n, M), M, Len(W.Write.nat(i, rest))):
  match i:
    case 0n:
      token(n, M, Len(rest), u, c)
    case 1n+p:
      nat(p, Z.Size.token(n, M), M, W.Write.token(4, rest), u, token(n, M, Len(rest), u, c))

def name(k: List<&2, Word(8n)>, +n: U32, +M: U32, +rest: List<&2, Word(8n)>, +u: Room(M), c: Counts(n, M, Len(rest))) -> Counts(Z.Size.name(k, n, M), M, Len(W.Write.name(k, rest))):
  match k:
    case Nil{}:
      token(n, M, Len(rest), u, c)
    case Con{+b, more}:
      name(more, Z.Size.token(n, M), M, Con{Sd.Byte.from_u32(6), Con{b, rest}}, u, token(n, M, Len(rest), u, c))

def names(ks: List<&2, List<&2, Word(8n)>>, +n: U32, +M: U32, +rest: List<&2, Word(8n)>, +u: Room(M), c: Counts(n, M, Len(rest))) -> Counts(Z.Size.names(ks, n, M), M, Len(W.Write.names(ks, rest))):
  match ks:
    case Nil{}:
      token(n, M, Len(rest), u, c)
    case Con{+k, more}:
      names(more, Z.Size.name(k, Z.Size.token(n, M), M), M, W.Write.name(k, W.Write.token(8, rest)), u,
        name(k, Z.Size.token(n, M), M, W.Write.token(8, rest), u, token(n, M, Len(rest), u, c)))

def term(t: Bk.Term, +n: U32, +M: U32, +rest: List<&2, Word(8n)>, +u: Room(M), c: Counts(n, M, Len(rest))) -> Counts(Z.Size.term(t, n, M), M, Len(W.Write.term(t, rest))):
  match t:
    case Bk.Term.Var{+i}:
      nat(i, Z.Size.token(n, M), M, W.Write.token(14, rest), u, token(n, M, Len(rest), u, c))
    case Bk.Term.Ref{+k}:
      name(k, Z.Size.token(n, M), M, W.Write.token(15, rest), u, token(n, M, Len(rest), u, c))
    case Bk.Term.Ann{+x, +T}:
      term(x, Z.Size.term(T, Z.Size.token(n, M), M), M, W.Write.term(T, W.Write.token(16, rest)), u, term(T, Z.Size.token(n, M), M, W.Write.token(16, rest), u, token(n, M, Len(rest), u, c)))
    case Bk.Term.Let{+q, +v, +f}:
      quan(q, Z.Size.term(v, Z.Size.term(f, Z.Size.token(n, M), M), M), M, W.Write.term(v, W.Write.term(f, W.Write.token(17, rest))), u, term(v, Z.Size.term(f, Z.Size.token(n, M), M), M, W.Write.term(f, W.Write.token(17, rest)), u, term(f, Z.Size.token(n, M), M, W.Write.token(17, rest), u, token(n, M, Len(rest), u, c))))
    case Bk.Term.Typ{+q}:
      term(q, Z.Size.token(n, M), M, W.Write.token(18, rest), u, token(n, M, Len(rest), u, c))
    case Bk.Term.Min{+a, +b}:
      term(a, Z.Size.term(b, Z.Size.token(n, M), M), M, W.Write.term(b, W.Write.token(19, rest)), u, term(b, Z.Size.token(n, M), M, W.Write.token(19, rest), u, token(n, M, Len(rest), u, c)))
    case Bk.Term.All{+q, +A, +B}:
      quan(q, Z.Size.term(A, Z.Size.term(B, Z.Size.token(n, M), M), M), M, W.Write.term(A, W.Write.term(B, W.Write.token(20, rest))), u, term(A, Z.Size.term(B, Z.Size.token(n, M), M), M, W.Write.term(B, W.Write.token(20, rest)), u, term(B, Z.Size.token(n, M), M, W.Write.token(20, rest), u, token(n, M, Len(rest), u, c))))
    case Bk.Term.Lam{+q, +f}:
      quan(q, Z.Size.term(f, Z.Size.token(n, M), M), M, W.Write.term(f, W.Write.token(21, rest)), u, term(f, Z.Size.token(n, M), M, W.Write.token(21, rest), u, token(n, M, Len(rest), u, c)))
    case Bk.Term.App{+q, +f, +x}:
      quan(q, Z.Size.term(f, Z.Size.term(x, Z.Size.token(n, M), M), M), M, W.Write.term(f, W.Write.term(x, W.Write.token(22, rest))), u, term(f, Z.Size.term(x, Z.Size.token(n, M), M), M, W.Write.term(x, W.Write.token(22, rest)), u, term(x, Z.Size.token(n, M), M, W.Write.token(22, rest), u, token(n, M, Len(rest), u, c))))
    case Bk.Term.Sig{+q, +A, +B}:
      quan(q, Z.Size.term(A, Z.Size.term(B, Z.Size.token(n, M), M), M), M, W.Write.term(A, W.Write.term(B, W.Write.token(23, rest))), u, term(A, Z.Size.term(B, Z.Size.token(n, M), M), M, W.Write.term(B, W.Write.token(23, rest)), u, term(B, Z.Size.token(n, M), M, W.Write.token(23, rest), u, token(n, M, Len(rest), u, c))))
    case Bk.Term.Tup{+q, +a, +b}:
      quan(q, Z.Size.term(a, Z.Size.term(b, Z.Size.token(n, M), M), M), M, W.Write.term(a, W.Write.term(b, W.Write.token(24, rest))), u, term(a, Z.Size.term(b, Z.Size.token(n, M), M), M, W.Write.term(b, W.Write.token(24, rest)), u, term(b, Z.Size.token(n, M), M, W.Write.token(24, rest), u, token(n, M, Len(rest), u, c))))
    case Bk.Term.Prj{+h}:
      term(h, Z.Size.token(n, M), M, W.Write.token(25, rest), u, token(n, M, Len(rest), u, c))
    case Bk.Term.Enu{+ks}:
      names(ks, Z.Size.token(n, M), M, W.Write.token(26, rest), u, token(n, M, Len(rest), u, c))
    case Bk.Term.Lab{+k}:
      name(k, Z.Size.token(n, M), M, W.Write.token(27, rest), u, token(n, M, Len(rest), u, c))
    case Bk.Term.Mat{+k, +h, +m}:
      name(k, Z.Size.term(h, Z.Size.term(m, Z.Size.token(n, M), M), M), M, W.Write.term(h, W.Write.term(m, W.Write.token(28, rest))), u, term(h, Z.Size.term(m, Z.Size.token(n, M), M), M, W.Write.term(m, W.Write.token(28, rest)), u, term(m, Z.Size.token(n, M), M, W.Write.token(28, rest), u, token(n, M, Len(rest), u, c))))
    case Bk.Term.Efq{}:
      token(n, M, Len(rest), u, c)
    case Bk.Term.Eql{+a, +b, +T}:
      term(a, Z.Size.term(b, Z.Size.term(T, Z.Size.token(n, M), M), M), M, W.Write.term(b, W.Write.term(T, W.Write.token(30, rest))), u, term(b, Z.Size.term(T, Z.Size.token(n, M), M), M, W.Write.term(T, W.Write.token(30, rest)), u, term(T, Z.Size.token(n, M), M, W.Write.token(30, rest), u, token(n, M, Len(rest), u, c))))
    case Bk.Term.Rfl{}:
      token(n, M, Len(rest), u, c)
    case Bk.Term.Rwt{+e, +P, +f}:
      term(e, Z.Size.term(P, Z.Size.term(f, Z.Size.token(n, M), M), M), M, W.Write.term(P, W.Write.term(f, W.Write.token(32, rest))), u, term(P, Z.Size.term(f, Z.Size.token(n, M), M), M, W.Write.term(f, W.Write.token(32, rest)), u, term(f, Z.Size.token(n, M), M, W.Write.token(32, rest), u, token(n, M, Len(rest), u, c))))

def defn(d: Bk.Def, +n: U32, +M: U32, +rest: List<&2, Word(8n)>, +u: Room(M), c: Counts(n, M, Len(rest))) -> Counts(Z.Size.def(d, n, M), M, Len(W.Write.def(d, rest))):
  match d:
    case Bk.Def{+k, +T, +v, +o}:
      name(k, Z.Size.term(T, Z.Size.term(v, Z.Size.token(Z.Size.token(n, M), M), M), M), M, W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, rest)))), u, term(T, Z.Size.term(v, Z.Size.token(Z.Size.token(n, M), M), M), M, W.Write.term(v, W.Write.flag(o, W.Write.token(13, rest))), u, term(v, Z.Size.token(Z.Size.token(n, M), M), M, W.Write.flag(o, W.Write.token(13, rest)), u, flag(o, Z.Size.token(n, M), M, W.Write.token(13, rest), u, token(n, M, Len(rest), u, c)))))

def defs(ds: List<&2, Bk.Def>, +n: U32, +M: U32, +rest: List<&2, Word(8n)>, +u: Room(M), c: Counts(n, M, Len(rest))) -> Counts(Z.Size.defs(ds, n, M), M, Len(W.Write.defs(ds, rest))):
  match ds:
    case Nil{}:
      token(n, M, Len(rest), u, c)
    case Con{+d, more}:
      defs(more, Z.Size.def(d, Z.Size.token(n, M), M), M, W.Write.def(d, W.Write.token(12, rest)), u,
        defn(d, Z.Size.token(n, M), M, W.Write.token(12, rest), u, token(n, M, Len(rest), u, c)))

# The two counts agree
# --------------------

def no(+a: Nat, +b: Nat, -X: Type, +l: {Nat.is_lt(a, b) == True{} : Bool}, +g: Li.Le(b, a)) -> X:
  K.ff(X, Li.lin([a, b], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{0n}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (Rf.lt.le(a, b, l), (g, {==}))))

# n counts p. F: the most bytes that are few; M: one more
def few.if(b: Bool, a: Bool, +n: U32, +M: U32, +p: List<&2, Word(8n)>, +F: U32, +q: {F == 67108863 : U32}, +o: {U32.to_nat(M) == 1n+U32.to_nat(F) : Nat}, +i: {U32.is_lt(n, M) == b : Bool}, +e: {Bd.Bytes.are_few(p, 0) == a : Bool}, +c: Counts.if(b, n, M, Len(p))) -> {b == a : Bool}:
  match b a:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      no(Len(p), U32.to_nat(M), {True{} == False{} : Bool},
        (%c : {Nat.is_lt(_, U32.to_nat(M)) == True{} : Bool}; lt.nat(n, M, True{}, i)),
        Rf.few.no.of(p, F, M, q, o, e))
    case False{} True{}:
      no(Len(p), U32.to_nat(M), {False{} == True{} : Bool},
        Rf.few.yes.of(p, F, M, q, o, e), c)

def under.of(+ds: List<&2, Bk.Def>, +M: U32, +F: U32, +q: {F == 67108863 : U32}, +o: {U32.to_nat(M) == 1n+U32.to_nat(F) : Nat}, +u: Room(M), z: {U32.is_lt(0, M) == True{} : Bool}) -> {Z.Size.is_under(ds, M) == Bd.Bytes.are_few(W.Write.book(ds), 0) : Bool}:
  +n = Z.Size.defs(ds, 0, M)
  few.if(U32.is_lt(n, M), Bd.Bytes.are_few(W.Write.book(ds), 0), n, M, W.Write.book(ds), F, q, o, {==}, {==},
    defs(ds, 0, M, Nil{}, u, (%Equal.sym(Bool, U32.is_lt(0, M), True{}, z) : Counts.if(_, 0, M, 0n); {==})))

# the compiler finds a book small just when the gate does
def is_under_right(+ds: List<&2, Bk.Def>) -> {Z.Size.is_under(ds, 67108864) == Bd.Bytes.are_few(W.Write.book(ds), 0) : Bool}:
  under.of(ds, 67108864, 67108863, {==}, Rf.lit.next(67108863, 67108864, {==}, {==}), {==}, {==})

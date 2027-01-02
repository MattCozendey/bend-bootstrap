import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/lin.bend as L
import ../../../Compiler/Runtime/proofs/gc_num.bend as Nm
import ../../../Compiler/proofs/reader_few.bend as Rf
import ../../../Shared/proofs/half.bend as Hf
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as S
import ../../../Solver/Core/write.bend as W
import ../size.bend as Z
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/nat.bend as Znat
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/u32.bend as U3
import ../../../Solver/Core/proofs/terms.bend as Te

# Size: the count is right
# ========================
#
# M is where the count stops: a variable, so that nothing counts up to it.

# M + 2 has 32 bits
def Room(M: U32) -> Data:
  K.No(Hf.carry(M, 2))

# n is the count of l bytes. b: whether it is less than M
def Counts.if(b: Bool, n: U32, M: U32, l: Nat) -> Data:
  match b:
    case True{}:
      {U32.to_nat(n) == l : Nat}
    case False{}:
      L.Le(U32.to_nat(M), l)

def Counts(+n: U32, +M: U32, l: Nat) -> Data:
  Counts.if(U32.is_lt(n, M), n, M, l)

# Two bytes more
# --------------

def lt.nat(+a: U32, +b: U32, +r: Bool, e: {U32.is_lt(a, b) == r : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == r : Bool}:
  %Znat.cmp.to(a, b) : {Cmp.is_lt(_) == r : Bool}
  e

def two(+n: U32, +M: U32, +l: Nat, +u: Room(M), +e: K.Yes(U32.is_lt(n, M)), c: {U32.to_nat(n) == l : Nat}) -> {U32.to_nat(U32.add(n, 2)) == 2n+l : Nat}:
  -t1 = U32.to_nat(U32.add(n, 2))
  +x = U32.to_nat(n)
  +m = U32.to_nat(M)
  +i = {L.le([x, m], [L.f.P()], L.P{L.V{0n}, L.C{2n}}, L.P{L.V{1n}, L.C{2n}}, (Rf.lt.le(x, m, lt.nat(n, M, True{}, e)), {==})) : L.Le(Nat.add(x, 2n), Nat.add(m, 2n))}
  +f = {(%Equal.sym(Nat, Nat.add(m, 2n), U32.to_nat(U32.add(M, 2)), Nm.lit.add(M, 2, u)) : K.Yes(N.fits(32n, _)); Dou.fits.u32(U32.add(M, 2))) : K.Yes(N.fits(32n, Nat.add(m, 2n)))}
  %{(+x2 = U32.to_nat(n); +y = U32.to_nat(2); %U3.to.from(Nat.add(x2, y), N.fits.le(32n, Nat.add(x, 2n), Nat.add(m, 2n), i, f)) : {_ == t1 : Nat}; %S.add(x2, y) : {U32.to_nat(_) == t1 : Nat}; %Equal.sym(U32, U32.from_nat(x2), n, U3.back(n)) : {U32.to_nat(U32.add(_, U32.from_nat(y))) == t1 : Nat}; %Equal.sym(U32, U32.from_nat(y), 2, U3.back(2)) : {U32.to_nat(U32.add(n, _)) == t1 : Nat}; {==}) : {Nat.add(U32.to_nat(n), U32.to_nat(2)) == t1 : Nat}} : {_ == 2n+l : Nat}
  %c : {Nat.add(U32.to_nat(n), 2n) == 2n+_ : Nat}
  L.eq([x], [], L.P{L.V{0n}, L.C{2n}}, L.P{L.C{2n}, L.V{0n}}, {==})

def token(+n: U32, +M: U32, +l: Nat, +u: Room(M), c: Counts(n, M, l)) -> Counts(Z.Size.token(n, M), M, 2n+l):
  By.bool.of(U32.is_lt(n, M), b => @+c2: Counts.if(b, n, M, l) -> Counts(Bool.pick(U32, b, U32.add(n, 2), n), M, 2n+l), +e => +c2 => By.bool.of(U32.is_lt(U32.add(n, 2), M), b2 => Counts.if(b2, U32.add(n, 2), M, 2n+l), e2 => two(n, M, l, u, e, c2), e2 => (%two(n, M, l, u, e, c2) : L.Le(U32.to_nat(M), _); Rf.lt.not(U32.to_nat(U32.add(n, 2)), U32.to_nat(M), lt.nat(U32.add(n, 2), M, False{}, e2)))), e => c2 => (%Equal.sym(Bool, U32.is_lt(n, M), False{}, e) : Counts.if(_, n, M, 2n+l); L.le([U32.to_nat(M), l], [L.F{L.V{0n}, L.V{1n}}], L.V{0n}, L.P{L.C{2n}, L.V{1n}}, (c2, {==}))))(c)

# Books
# -----

def quan(q: Bk.Quan, +n: U32, +M: U32, +rest: List<&2, Word(8n)>, +u: Room(M), c: Counts(n, M, Sd.Name.len(rest))) -> Counts(Z.Size.token(n, M), M, Sd.Name.len(W.Write.quan(q, rest))):
  match q:
    case Bk.Quan.Q0{}:
      token(n, M, Sd.Name.len(rest), u, c)
    case Bk.Quan.Q1{}:
      token(n, M, Sd.Name.len(rest), u, c)
    case Bk.Quan.Q2{}:
      token(n, M, Sd.Name.len(rest), u, c)

def nat(i: Nat, +n: U32, +M: U32, +rest: List<&2, Word(8n)>, +u: Room(M), c: Counts(n, M, Sd.Name.len(rest))) -> Counts(Z.Size.nat(i, n, M), M, Sd.Name.len(W.Write.nat(i, rest))):
  match i:
    case 0n:
      token(n, M, Sd.Name.len(rest), u, c)
    case 1n+p:
      nat(p, Z.Size.token(n, M), M, W.Write.token(4, rest), u, token(n, M, Sd.Name.len(rest), u, c))

def name(k: List<&2, Word(8n)>, +n: U32, +M: U32, +rest: List<&2, Word(8n)>, +u: Room(M), c: Counts(n, M, Sd.Name.len(rest))) -> Counts(Z.Size.name(k, n, M), M, Sd.Name.len(W.Write.name(k, rest))):
  match k:
    case Nil{}:
      token(n, M, Sd.Name.len(rest), u, c)
    case Con{+b, more}:
      name(more, Z.Size.token(n, M), M, Con{Sd.Byte.from_u32(6), Con{b, rest}}, u, token(n, M, Sd.Name.len(rest), u, c))

def names(ks: List<&2, List<&2, Word(8n)>>, +n: U32, +M: U32, +rest: List<&2, Word(8n)>, +u: Room(M), c: Counts(n, M, Sd.Name.len(rest))) -> Counts(Z.Size.names(ks, n, M), M, Sd.Name.len(W.Write.names(ks, rest))):
  match ks:
    case Nil{}:
      token(n, M, Sd.Name.len(rest), u, c)
    case Con{+k, more}:
      names(more, Z.Size.name(k, Z.Size.token(n, M), M), M, W.Write.name(k, W.Write.token(8, rest)), u,
        name(k, Z.Size.token(n, M), M, W.Write.token(8, rest), u, token(n, M, Sd.Name.len(rest), u, c)))

def term(t: Bk.Term, +n: U32, +M: U32, +rest: List<&2, Word(8n)>, +u: Room(M), c: Counts(n, M, Sd.Name.len(rest))) -> Counts(Z.Size.term(t, n, M), M, Sd.Name.len(W.Write.term(t, rest))):
  match t:
    case Bk.Term.Var{+i}:
      nat(i, Z.Size.token(n, M), M, W.Write.token(14, rest), u, token(n, M, Sd.Name.len(rest), u, c))
    case Bk.Term.Ref{+k}:
      name(k, Z.Size.token(n, M), M, W.Write.token(15, rest), u, token(n, M, Sd.Name.len(rest), u, c))
    case Bk.Term.Ann{+x, +T}:
      term(x, Z.Size.term(T, Z.Size.token(n, M), M), M, W.Write.term(T, W.Write.token(16, rest)), u, term(T, Z.Size.token(n, M), M, W.Write.token(16, rest), u, token(n, M, Sd.Name.len(rest), u, c)))
    case Bk.Term.Let{+q, +v, +f}:
      quan(q, Z.Size.term(v, Z.Size.term(f, Z.Size.token(n, M), M), M), M, W.Write.term(v, Te.term.token(f, rest)), u, term(v, Z.Size.term(f, Z.Size.token(n, M), M), M, Te.term.token(f, rest), u, term(f, Z.Size.token(n, M), M, W.Write.token(17, rest), u, token(n, M, Sd.Name.len(rest), u, c))))
    case Bk.Term.Typ{+q}:
      term(q, Z.Size.token(n, M), M, W.Write.token(18, rest), u, token(n, M, Sd.Name.len(rest), u, c))
    case Bk.Term.Min{+a, +b}:
      term(a, Z.Size.term(b, Z.Size.token(n, M), M), M, W.Write.term(b, W.Write.token(19, rest)), u, term(b, Z.Size.token(n, M), M, W.Write.token(19, rest), u, token(n, M, Sd.Name.len(rest), u, c)))
    case Bk.Term.All{+q, +A, +B}:
      quan(q, Z.Size.term(A, Z.Size.term(B, Z.Size.token(n, M), M), M), M, W.Write.term(A, Te.term.token2(B, rest)), u, term(A, Z.Size.term(B, Z.Size.token(n, M), M), M, Te.term.token2(B, rest), u, term(B, Z.Size.token(n, M), M, W.Write.token(20, rest), u, token(n, M, Sd.Name.len(rest), u, c))))
    case Bk.Term.Lam{+q, +f}:
      quan(q, Z.Size.term(f, Z.Size.token(n, M), M), M, W.Write.term(f, W.Write.token(21, rest)), u, term(f, Z.Size.token(n, M), M, W.Write.token(21, rest), u, token(n, M, Sd.Name.len(rest), u, c)))
    case Bk.Term.App{+q, +f, +x}:
      quan(q, Z.Size.term(f, Z.Size.term(x, Z.Size.token(n, M), M), M), M, W.Write.term(f, Te.term.token3(x, rest)), u, term(f, Z.Size.term(x, Z.Size.token(n, M), M), M, Te.term.token3(x, rest), u, term(x, Z.Size.token(n, M), M, W.Write.token(22, rest), u, token(n, M, Sd.Name.len(rest), u, c))))
    case Bk.Term.Sig{+q, +A, +B}:
      quan(q, Z.Size.term(A, Z.Size.term(B, Z.Size.token(n, M), M), M), M, W.Write.term(A, Te.term.token4(B, rest)), u, term(A, Z.Size.term(B, Z.Size.token(n, M), M), M, Te.term.token4(B, rest), u, term(B, Z.Size.token(n, M), M, W.Write.token(23, rest), u, token(n, M, Sd.Name.len(rest), u, c))))
    case Bk.Term.Tup{+q, +a, +b}:
      quan(q, Z.Size.term(a, Z.Size.term(b, Z.Size.token(n, M), M), M), M, W.Write.term(a, Te.term.token5(b, rest)), u, term(a, Z.Size.term(b, Z.Size.token(n, M), M), M, Te.term.token5(b, rest), u, term(b, Z.Size.token(n, M), M, W.Write.token(24, rest), u, token(n, M, Sd.Name.len(rest), u, c))))
    case Bk.Term.Prj{+h}:
      term(h, Z.Size.token(n, M), M, W.Write.token(25, rest), u, token(n, M, Sd.Name.len(rest), u, c))
    case Bk.Term.Enu{+ks}:
      names(ks, Z.Size.token(n, M), M, W.Write.token(26, rest), u, token(n, M, Sd.Name.len(rest), u, c))
    case Bk.Term.Lab{+k}:
      name(k, Z.Size.token(n, M), M, W.Write.token(27, rest), u, token(n, M, Sd.Name.len(rest), u, c))
    case Bk.Term.Mat{+k, +h, +m}:
      name(k, Z.Size.term(h, Z.Size.term(m, Z.Size.token(n, M), M), M), M, W.Write.term(h, Te.term.token6(m, rest)), u, term(h, Z.Size.term(m, Z.Size.token(n, M), M), M, Te.term.token6(m, rest), u, term(m, Z.Size.token(n, M), M, W.Write.token(28, rest), u, token(n, M, Sd.Name.len(rest), u, c))))
    case Bk.Term.Efq{}:
      token(n, M, Sd.Name.len(rest), u, c)
    case Bk.Term.Eql{+a, +b, +T}:
      term(a, Z.Size.term(b, Z.Size.term(T, Z.Size.token(n, M), M), M), M, W.Write.term(b, Te.term.token7(T, rest)), u, term(b, Z.Size.term(T, Z.Size.token(n, M), M), M, Te.term.token7(T, rest), u, term(T, Z.Size.token(n, M), M, W.Write.token(30, rest), u, token(n, M, Sd.Name.len(rest), u, c))))
    case Bk.Term.Rfl{}:
      token(n, M, Sd.Name.len(rest), u, c)
    case Bk.Term.Rwt{+e, +P, +f}:
      term(e, Z.Size.term(P, Z.Size.term(f, Z.Size.token(n, M), M), M), M, W.Write.term(P, Te.term.token8(f, rest)), u, term(P, Z.Size.term(f, Z.Size.token(n, M), M), M, Te.term.token8(f, rest), u, term(f, Z.Size.token(n, M), M, W.Write.token(32, rest), u, token(n, M, Sd.Name.len(rest), u, c))))

def defn(d: Bk.Def, +n: U32, +M: U32, +rest: List<&2, Word(8n)>, +u: Room(M), +c: Counts(n, M, Sd.Name.len(rest))) -> Counts(Z.Size.def(d, n, M), M, Sd.Name.len(W.Write.def(d, rest))):
  match d:
    case Bk.Def{+k, +T, +v, +o}:
      +t2 = Z.Size.token(Z.Size.token(n, M), M)
      +t1 = token(Z.Size.token(n, M), M, Sd.Name.len(W.Write.token(13, rest)), u, token(n, M, Sd.Name.len(rest), u, c))
      name(k, Z.Size.term(T, Z.Size.term(v, t2, M), M), M, W.Write.term(T, W.Write.term(v, Te.flag.token(o, rest))), u, term(T, Z.Size.term(v, t2, M), M, W.Write.term(v, Te.flag.token(o, rest)), u, term(v, t2, M, Te.flag.token(o, rest), u, By.bool(o, b => Counts(t2, M, Sd.Name.len(Te.flag.token(b, rest))), t1, t1))))

def defs(ds: List<&2, Bk.Def>, +n: U32, +M: U32, +rest: List<&2, Word(8n)>, +u: Room(M), c: Counts(n, M, Sd.Name.len(rest))) -> Counts(Z.Size.defs(ds, n, M), M, Sd.Name.len(W.Write.defs(ds, rest))):
  match ds:
    case Nil{}:
      token(n, M, Sd.Name.len(rest), u, c)
    case Con{+d, more}:
      defs(more, Z.Size.def(d, Z.Size.token(n, M), M), M, W.Write.def(d, W.Write.token(12, rest)), u,
        defn(d, Z.Size.token(n, M), M, W.Write.token(12, rest), u, token(n, M, Sd.Name.len(rest), u, c)))

# The two counts agree
# --------------------

def no(+a: Nat, +b: Nat, -X: Type, +l: K.Yes(Nat.is_lt(a, b)), +g: L.Le(b, a)) -> X:
  K.ff(X, L.le([a, b], [L.f.P(), L.F{L.V{1n}, L.V{0n}}], L.C{1n}, L.C{0n}, (Rf.lt.le(a, b, l), (g, {==}))))

# the compiler finds a book small just when the gate does
def is_under_right(+ds: List<&2, Bk.Def>) -> {Z.Size.is_under(ds, 67108864) == Bd.Bytes.are_few(W.Write.book(ds), 0) : Bool}:
  +t3 = Rf.lit.next(67108863, 67108864, {==}, {==})
  +t1 = W.Write.book(ds)
  +t2 = Bd.Bytes.are_few(t1, 0)
  +n = Z.Size.defs(ds, 0, 67108864)
  By.bool.of(U32.is_lt(n, 67108864), b => @+c: Counts.if(b, n, 67108864, Sd.Name.len(t1)) -> {b == t2 : Bool}, +i => By.bool.of(t2, a => @+c: Counts.if(True{}, n, 67108864, Sd.Name.len(t1)) -> {True{} == a : Bool}, +e => +c => {==}, e => c => no(Sd.Name.len(t1), U32.to_nat(67108864), K.No(True{}), (%c : K.Yes(Nat.is_lt(_, U32.to_nat(67108864))); lt.nat(n, 67108864, True{}, i)), Rf.few.no.of(t1, 67108863, 67108864, {==}, t3, e))), i => By.bool.of(t2, a => @+c: Counts.if(False{}, n, 67108864, Sd.Name.len(t1)) -> {False{} == a : Bool}, +e => +c => no(Sd.Name.len(t1), U32.to_nat(67108864), K.Yes(False{}), Rf.few.yes.of(t1, 67108863, 67108864, {==}, t3, e), c), e => c => {==}))(defs(ds, 0, 67108864, Nil{}, {==}, (%Equal.sym(Bool, U32.is_lt(0, 67108864), True{}, {==}) : Counts.if(_, 0, 67108864, 0n); {==})))

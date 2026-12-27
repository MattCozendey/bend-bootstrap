import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../store.bend as S

# The meaning of a number
# =======================
#
# The rows of a store are a list w, the last one first. A number t stands for one term T of the kernel,
# whatever the state does later: rows are only added. A free variable is a Ref with a name that no def
# has, so shifts and substitutions leave it alone. A variable with a value stands for its value.
#
# N has the names of the numbers of names.

# Types
# -----

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name>

# n bytes 0
def Zeros(n: Nat) -> Name:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Word.zero(8n), Zeros(p)}

# the name of the free variable of the level x: no name of a book has a byte 0
def Free.name(x: U32) -> Name:
  Con{Word.zero(8n), Zeros(U32.to_nat(x))}

def Names.go(N: Names, i: Nat) -> Name:
  match N i:
    case Nil{} _:
      Nil{}
    case Con{k, _} 0n:
      k
    case Con{_, rest} 1n+j:
      Names.go(rest, j)

# the name of the number x
def Names.get(N: Names, x: U32) -> Name:
  Names.go(N, U32.to_nat(x))

# the place of the row of t, and bit 31 when a check made it: the rows of a check and those that stay are apart
def Idx(t: U32) -> U32:
  U32.and(t, 2164260863)

def bool_and_assoc(x: Bool, y: Bool, z: Bool) -> {Bool.and(Bool.and(x, y), z) == Bool.and(x, Bool.and(y, z)) : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def word_and_assoc(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.and(n, Word.and(n, a, b), c) == Word.and(n, a, Word.and(n, b, c)) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +at} WCon{+y, +bt} WCon{+z, +ct}:
      %Equal.sym(Bool, Bool.and(Bool.and(x, y), z), Bool.and(x, Bool.and(y, z)), bool_and_assoc(x, y, z)) : {WCon{_, Word.and(p, Word.and(p, at, bt), ct)} == WCon{Bool.and(x, Bool.and(y, z)), Word.and(p, at, Word.and(p, bt, ct))} : Word(1n+p)}
      %Equal.sym(Word(p), Word.and(p, Word.and(p, at, bt), ct), Word.and(p, at, Word.and(p, bt, ct)), word_and_assoc(p, at, bt, ct)) : {WCon{Bool.and(x, Bool.and(y, z)), _} == WCon{Bool.and(x, Bool.and(y, z)), Word.and(p, at, Word.and(p, bt, ct))} : Word(1n+p)}
      {==}

def u_and_assoc(a: U32, b: U32, c: U32) -> {U32.and(U32.and(a, b), c) == U32.and(a, U32.and(b, c)) : U32}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Word.and(32n, x, y), z), Word.and(32n, x, Word.and(32n, y, z)), word_and_assoc(32n, x, y, z))

# the place of a row is its place without bit 31
def at_idx(+t: U32) -> {S.Ref.at(Idx(t)) == S.Ref.at(t) : U32}:
  u_and_assoc(t, 2164260863, 16777215)

# the row at the place i, with bit 31 for a row of a check
type Ent is Data:
  Ent{i: U32, m: U32, a: U32, b: U32, c: U32}

def Rows() -> Data:
  List<&2, Ent>

# w has the row e
type In<-w: Rows, -e: Ent> is Data:
  In.here{t: Rows, eq: {w == Con{e, t} : Rows}}
  In.there{h: Ent, t: Rows, p: In<t, e>, eq: {w == Con{h, t} : Rows}}

# w2 has the rows of w, and more
type Ext<-w: Rows, -w2: Rows> is Data:
  Ext.same{eq: {w2 == w : Rows}}
  Ext.more{h: Ent, t: Rows, p: Ext<w, t>, eq: {w2 == Con{h, t} : Rows}}

# Terms
# -----

def Quan.up(n: Nat) -> Bk.Quan:
  match n:
    case 0n:
      Bk.Quan.Q0{}
    case 1n:
      Bk.Quan.Q1{}
    case _:
      Bk.Quan.Q2{}

# the quantity of a row
def Quan.of(m: U32) -> Bk.Quan:
  Quan.up(U32.to_nat(S.Quan.of(m)))

# (.Succ, (T, ()))
def Suc(s: Name, u: Name, T: Bk.Term) -> Bk.Term:
  Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{s}, Bk.Term.Tup{Bk.Quan.Q1{}, T, Bk.Term.Lab{u}}}

def Sucs(n: Nat, +s: Name, +u: Name, T: Bk.Term) -> Bk.Term:
  match n:
    case 0n:
      T
    case 1n+p:
      Suc(s, u, Sucs(p, s, u, T))

# which parts of its row a kind has: 0 it has no row, 1 a, 2 b, 3 a and b, 4 b and c, 5 all of them,
# 6 its row has a list of labels, 7 no term has it
def Form(k: Nat) -> Nat:
  match k:
    case 0n:
      7n
    case 1n:
      3n
    case 2n:
      3n
    case 3n:
      0n
    case 4n:
      2n
    case 5n:
      3n
    case 6n:
      3n
    case 7n:
      5n
    case 8n:
      3n
    case 9n:
      1n
    case 10n:
      1n
    case 11n:
      4n
    case 12n:
      0n
    case 13n:
      3n
    case 14n:
      2n
    case 15n:
      0n
    case 16n:
      0n
    case 17n:
      3n
    case 18n:
      3n
    case 19n:
      1n
    case 20n:
      6n
    case 21n:
      5n
    case 22n:
      0n
    case 23n:
      0n
    case _:
      7n

# the term of a kind with no row. x: what its number holds
def Leaf(N: Names, k: Nat, x: U32) -> Bk.Term:
  match k:
    case 3n:
      Bk.Term.Ref{Names.get(N, x)}
    case 12n:
      Bk.Term.Efq{}
    case 15n:
      Bk.Term.Lab{Names.get(N, x)}
    case 16n:
      Bk.Term.Ref{Free.name(x)}
    case 22n:
      Bk.Term.Rfl{}
    case _:
      Bk.Term.Var{U32.to_nat(x)}

# the term of a kind with one part
def Made1(+N: Names, k: Nat, m: U32, a: U32, A: Bk.Term) -> Bk.Term:
  match k:
    case 4n:
      A
    case 9n:
      Bk.Term.Lam{Quan.of(m), A}
    case 10n:
      Bk.Term.Prj{A}
    case 14n:
      Sucs(U32.to_nat(a), Names.get(N, 5), Names.get(N, 4), A)
    case _:
      Bk.Term.Typ{A}

# with two parts
def Made2(N: Names, k: Nat, m: U32, a: U32, A: Bk.Term, B: Bk.Term) -> Bk.Term:
  match k:
    case 1n:
      Bk.Term.App{Quan.of(m), A, B}
    case 2n:
      Bk.Term.App{Quan.of(m), A, B}
    case 5n:
      Bk.Term.Ann{A, B}
    case 6n:
      Bk.Term.Let{Quan.of(m), A, B}
    case 8n:
      Bk.Term.Min{A, B}
    case 11n:
      Bk.Term.Mat{Names.get(N, a), A, B}
    case 13n:
      Bk.Term.Tup{Quan.of(m), A, B}
    case 17n:
      Bk.Term.All{Quan.of(m), A, B}
    case _:
      Bk.Term.Sig{Quan.of(m), A, B}

# with three
def Made3(k: Nat, A: Bk.Term, B: Bk.Term, C: Bk.Term) -> Bk.Term:
  match k:
    case 7n:
      Bk.Term.Rwt{A, B, C}
    case _:
      Bk.Term.Eql{A, B, C}

# What a term has not
# -------------------

# a name that is no free variable, or one of a level below l
def Name.below(k: Name, +l: Nat) -> Bool:
  match k:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Bool.or(Bool.not(Nat.is_eq(Word.to_nat(8n, b), 0n)), Nat.is_lt(List.length(&2, Word(8n), rest), l))

# each free variable of T has a level below l
def Term.below(T: Bk.Term, +l: Nat) -> Bool:
  match T:
    case Bk.Term.Var{_}:
      True{}
    case Bk.Term.Ref{k}:
      Name.below(k, l)
    case Bk.Term.Ann{x, A}:
      Bool.and(Term.below(x, l), Term.below(A, l))
    case Bk.Term.Let{_, v, f}:
      Bool.and(Term.below(v, l), Term.below(f, l))
    case Bk.Term.Typ{q}:
      Term.below(q, l)
    case Bk.Term.Min{a, b}:
      Bool.and(Term.below(a, l), Term.below(b, l))
    case Bk.Term.All{_, A, B}:
      Bool.and(Term.below(A, l), Term.below(B, l))
    case Bk.Term.Lam{_, f}:
      Term.below(f, l)
    case Bk.Term.App{_, f, x}:
      Bool.and(Term.below(f, l), Term.below(x, l))
    case Bk.Term.Sig{_, A, B}:
      Bool.and(Term.below(A, l), Term.below(B, l))
    case Bk.Term.Tup{_, a, b}:
      Bool.and(Term.below(a, l), Term.below(b, l))
    case Bk.Term.Prj{h}:
      Term.below(h, l)
    case Bk.Term.Enu{_}:
      True{}
    case Bk.Term.Lab{_}:
      True{}
    case Bk.Term.Mat{_, h, m}:
      Bool.and(Term.below(h, l), Term.below(m, l))
    case Bk.Term.Efq{}:
      True{}
    case Bk.Term.Eql{a, b, A}:
      Bool.and(Term.below(a, l), Bool.and(Term.below(b, l), Term.below(A, l)))
    case Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Rwt{e, P, f}:
      Bool.and(Term.below(e, l), Bool.and(Term.below(P, l), Term.below(f, l)))

def Most(a: Nat, b: Nat) -> Nat:
  match a b:
    case 0n b:
      b
    case 1n+a 0n:
      1n+a
    case 1n+a 1n+b:
      1n+Most(a, b)

# how many of the indexes around it T needs
def Term.loose(T: Bk.Term) -> Nat:
  match T:
    case Bk.Term.Var{i}:
      1n+i
    case Bk.Term.Ref{_}:
      0n
    case Bk.Term.Ann{x, A}:
      Most(Term.loose(x), Term.loose(A))
    case Bk.Term.Let{_, v, f}:
      Most(Term.loose(v), Nat.sub(Term.loose(f), 1n))
    case Bk.Term.Typ{q}:
      Term.loose(q)
    case Bk.Term.Min{a, b}:
      Most(Term.loose(a), Term.loose(b))
    case Bk.Term.All{_, A, B}:
      Most(Term.loose(A), Nat.sub(Term.loose(B), 1n))
    case Bk.Term.Lam{_, f}:
      Nat.sub(Term.loose(f), 1n)
    case Bk.Term.App{_, f, x}:
      Most(Term.loose(f), Term.loose(x))
    case Bk.Term.Sig{_, A, B}:
      Most(Term.loose(A), Nat.sub(Term.loose(B), 1n))
    case Bk.Term.Tup{_, a, b}:
      Most(Term.loose(a), Term.loose(b))
    case Bk.Term.Prj{h}:
      Term.loose(h)
    case Bk.Term.Enu{_}:
      0n
    case Bk.Term.Lab{_}:
      0n
    case Bk.Term.Mat{_, h, m}:
      Most(Term.loose(h), Term.loose(m))
    case Bk.Term.Efq{}:
      0n
    case Bk.Term.Eql{a, b, A}:
      Most(Most(Term.loose(a), Term.loose(b)), Term.loose(A))
    case Bk.Term.Rfl{}:
      0n
    case Bk.Term.Rwt{e, P, f}:
      Most(Most(Term.loose(e), Nat.sub(Term.loose(P), 2n)), Term.loose(f))

# the index i is not in T
def Term.lacks(T: Bk.Term, +i: Nat) -> Bool:
  match T:
    case Bk.Term.Var{j}:
      Bool.not(Nat.is_eq(j, i))
    case Bk.Term.Ref{_}:
      True{}
    case Bk.Term.Ann{x, A}:
      Bool.and(Term.lacks(x, i), Term.lacks(A, i))
    case Bk.Term.Let{_, v, f}:
      Bool.and(Term.lacks(v, i), Term.lacks(f, 1n+i))
    case Bk.Term.Typ{q}:
      Term.lacks(q, i)
    case Bk.Term.Min{a, b}:
      Bool.and(Term.lacks(a, i), Term.lacks(b, i))
    case Bk.Term.All{_, A, B}:
      Bool.and(Term.lacks(A, i), Term.lacks(B, 1n+i))
    case Bk.Term.Lam{_, f}:
      Term.lacks(f, 1n+i)
    case Bk.Term.App{_, f, x}:
      Bool.and(Term.lacks(f, i), Term.lacks(x, i))
    case Bk.Term.Sig{_, A, B}:
      Bool.and(Term.lacks(A, i), Term.lacks(B, 1n+i))
    case Bk.Term.Tup{_, a, b}:
      Bool.and(Term.lacks(a, i), Term.lacks(b, i))
    case Bk.Term.Prj{h}:
      Term.lacks(h, i)
    case Bk.Term.Enu{_}:
      True{}
    case Bk.Term.Lab{_}:
      True{}
    case Bk.Term.Mat{_, h, m}:
      Bool.and(Term.lacks(h, i), Term.lacks(m, i))
    case Bk.Term.Efq{}:
      True{}
    case Bk.Term.Eql{a, b, A}:
      Bool.and(Term.lacks(a, i), Bool.and(Term.lacks(b, i), Term.lacks(A, i)))
    case Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Rwt{e, P, f}:
      Bool.and(Term.lacks(e, i), Bool.and(Term.lacks(P, 2n+i), Term.lacks(f, i)))

# how many binders a kind has around its second part, or around its one part
def Dep(k: Nat) -> Nat:
  match k:
    case 6n:
      1n
    case 7n:
      2n
    case 9n:
      1n
    case 17n:
      1n
    case 18n:
      1n
    case _:
      0n

# What a number and its row must say beside the term
# --------------------------------------------------

# x is the number of a name. 0 is none
def Names.has(N: Names, +x: U32) -> Bool:
  Bool.and(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), List.length(&2, Name, N)))

# the number 0 is the number of no name, so its entry in N is free. It says which numbers are cut: those with
# a byte there that is not 0. A term of a proof with a cut (part_cut.bend) has no Ref of a cut name
def Cut.at(k: Name, i: Nat) -> Bool:
  match k i:
    case Nil{} _:
      False{}
    case Con{b, _} 0n:
      Bool.not(Nat.is_eq(Word.to_nat(8n, b), 0n))
    case Con{_, rest} 1n+j:
      Cut.at(rest, j)

def Names.cut(N: Names, x: U32) -> Bool:
  Cut.at(Names.go(N, 0n), U32.to_nat(x))

def Ref.is_new(t: U32) -> Bool:
  Bool.not(U32.is_zero(U32.and(t, 2147483648)))

# a leaf has the bits that its kind asks for: how many indexes it needs, bit 31 for a free variable alone,
# and the number of a name is one
def Leaf.ok(N: Names, k: Nat, +t: U32) -> Bool:
  match k:
    case 3n:
      Bool.and(Bool.not(Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Names.has(N, S.Ref.at(t))))
    case 15n:
      Bool.and(Bool.not(Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Names.has(N, S.Ref.at(t))))
    case 16n:
      Bool.and(S.Ref.is_closed(t), Ref.is_new(t))
    case 23n:
      Bool.and(Bool.not(Ref.is_new(t)), Bool.and(U32.is_eq(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3)), U32.is_lt(S.Ref.at(t), S.LEVELS())))
    case _:
      Bool.and(Bool.not(Ref.is_new(t)), S.Ref.is_closed(t))

# a leaf is a Ref of a cut name
def Leaf.cut(N: Names, k: Nat, t: U32) -> Bool:
  match k:
    case 3n:
      Names.cut(N, S.Ref.at(t))
    case _:
      False{}

# a run has one successor at least, and less than 2^31; the value of a variable needs no index, and has free
# variables of lower levels only
def Row.b.ok(k: Nat, +a: U32, +X: Bk.Term) -> Bool:
  match k:
    case 4n:
      Bool.and(Nat.is_eq(Term.loose(X), 0n), Term.below(X, U32.to_nat(a)))
    case _:
      Bool.and(Bool.not(U32.is_zero(a)), U32.is_lt(a, 2147483648))

# a call says by its kind whether its head is a λ or a λ-match, as far as numbers tell. A binder whose
# variable is not named: its second part lacks it
def Row.ab.ok(k: Nat, m: U32, +a: U32, Y: Bk.Term) -> Bool:
  match k:
    case 1n:
      Bool.not(Bool.or(S.Ref.takes(a), S.Ref.is(a, S.K.APL())))
    case 2n:
      Bool.or(S.Ref.takes(a), S.Ref.is(a, S.K.APL()))
    case 17n:
      Bool.or(S.Mask.named(m), Term.lacks(Y, 0n))
    case 18n:
      Bool.or(S.Mask.named(m), Term.lacks(Y, 0n))
    case _:
      True{}

# Meanings
# --------

# the list at the place of x has the labels ks
type Labs<-N: Names, -w: Rows, -x: U32, -ks: List<&2, Name>> is Data:
  Labs.none{ex: {S.Ref.at(x) == 0 : U32}, eq: {ks == Nil{} : List<&2, Name>}}
  Labs.more{
    m: U32, a: U32, b: U32, c: U32, js: List<&2, Name>, in: In<w, Ent{x, m, a, b, c}>, km: {U32.shrn(m, 27n) == 24 : U32}, na: {Names.has(N, a) == True{} : Bool},
    ne: {U32.is_zero(S.Ref.at(x)) == False{} : Bool}, p: Labs<N, w, Idx(b), js>, eq: {ks == Con{Names.get(N, a), js} : List<&2, Name>}}

# w has the row m, a, b, c of t, whose mask says how many indexes T needs. With no bit 31, no free
# variable is in T
type Rowed<-w: Rows, -t: U32, -m: U32, -a: U32, -b: U32, -c: U32, -T: Bk.Term> is Data:
  Rowed{
    in: In<w, Ent{Idx(t), m, a, b, c}>,
    km: {U32.shrn(m, 27n) == S.Ref.kind(t) : U32},
    lm: {S.Ref.loose(t) == U32.min(S.Mask.loose(m), 3) : U32},
    cl: {U32.to_nat(S.Mask.loose(m)) == Term.loose(T) : Nat},
    nf: {Bool.or(Ref.is_new(t), Term.below(T, 0n)) == True{} : Bool}
  }

def Knd(t: U32) -> Nat:
  U32.to_nat(S.Ref.kind(t))

# t stands for T
type Is<-N: Names, -w: Rows, -t: U32, -T: Bk.Term> is Data:
  Is.leaf{f: {Form(Knd(t)) == 0n : Nat}, ok: {Leaf.ok(N, Knd(t), t) == True{} : Bool}, eq: {T == Leaf(N, Knd(t), S.Ref.at(t)) : Bk.Term}, cu: {Leaf.cut(N, Knd(t), t) == False{} : Bool}}
  Is.a{
    m: U32, a: U32, b: U32, c: U32, X: Bk.Term,
    f: {Form(Knd(t)) == 1n : Nat}, r: Rowed<w, t, m, a, b, c, T>, px: Is<N, w, a, X>, eq: {T == Made1(N, Knd(t), m, a, X) : Bk.Term}}
  Is.b{
    m: U32, a: U32, b: U32, c: U32, X: Bk.Term,
    f: {Form(Knd(t)) == 2n : Nat}, r: Rowed<w, t, m, a, b, c, T>, px: Is<N, w, b, X>, ok: {Row.b.ok(Knd(t), a, X) == True{} : Bool}, eq: {T == Made1(N, Knd(t), m, a, X) : Bk.Term}}
  Is.ab{
    m: U32, a: U32, b: U32, c: U32, X: Bk.Term, Y: Bk.Term,
    f: {Form(Knd(t)) == 3n : Nat}, r: Rowed<w, t, m, a, b, c, T>, px: Is<N, w, a, X>, py: Is<N, w, b, Y>, ok: {Row.ab.ok(Knd(t), m, a, Y) == True{} : Bool}, eq: {T == Made2(N, Knd(t), m, a, X, Y) : Bk.Term}}
  Is.bc{
    m: U32, a: U32, b: U32, c: U32, X: Bk.Term, Y: Bk.Term,
    f: {Form(Knd(t)) == 4n : Nat}, r: Rowed<w, t, m, a, b, c, T>, px: Is<N, w, b, X>, py: Is<N, w, c, Y>, ok: {Names.has(N, a) == True{} : Bool}, eq: {T == Made2(N, Knd(t), m, a, X, Y) : Bk.Term}}
  Is.abc{
    m: U32, a: U32, b: U32, c: U32, X: Bk.Term, Y: Bk.Term, Z: Bk.Term,
    f: {Form(Knd(t)) == 5n : Nat}, r: Rowed<w, t, m, a, b, c, T>, px: Is<N, w, a, X>, py: Is<N, w, b, Y>, pz: Is<N, w, c, Z>, eq: {T == Made3(Knd(t), X, Y, Z) : Bk.Term}}
  Is.labs{ks: List<&2, Name>, f: {Form(Knd(t)) == 6n : Nat}, ok: {S.Ref.is_closed(t) == True{} : Bool}, p: Labs<N, w, Idx(t), ks>, eq: {T == Bk.Term.Enu{ks} : Bk.Term}}

# More rows
# ---------

def In.up(-w: Rows, -w2: Rows, x: Ext<w, w2>, -e: Ent, i: In<w, e>) -> In<w2, e>:
  match x:
    case Ext.same{eq}:
      %Equal.sym(Rows, w2, w, eq) : In<_, e>
      i
    case Ext.more{h, t, p, eq}:
      In.there{h, t, In.up(w, t, p, e, i), eq}

def Labs.up(-N: Names, -w: Rows, -w2: Rows, +x: Ext<w, w2>, -i: U32, -ks: List<&2, Name>, p: Labs<N, w, i, ks>) -> Labs<N, w2, i, ks>:
  match p:
    case Labs.none{ex, eq}:
      Labs.none{ex, eq}
    case Labs.more{+m, +a, +b, +c, +js, in, km, na, ne, p, eq}:
      Labs.more{m, a, b, c, js, In.up(w, w2, x, Ent{i, m, a, b, c}, in), km, na, ne, Labs.up(N, w, w2, x, Idx(b), js, p), eq}

def Rowed.up(-w: Rows, -w2: Rows, x: Ext<w, w2>, -t: U32, -m: U32, -a: U32, -b: U32, -c: U32, -T: Bk.Term, r: Rowed<w, t, m, a, b, c, T>) -> Rowed<w2, t, m, a, b, c, T>:
  match r:
    case Rowed{in, km, lm, cl, nf}:
      Rowed{In.up(w, w2, x, Ent{Idx(t), m, a, b, c}, in), km, lm, cl, nf}

def Is.up(-N: Names, -w: Rows, -w2: Rows, +x: Ext<w, w2>, -t: U32, -T: Bk.Term, p: Is<N, w, t, T>) -> Is<N, w2, t, T>:
  match p:
    case Is.leaf{f, ok, eq, cu}:
      Is.leaf{f, ok, eq, cu}
    case Is.a{+m, +a, +b, +c, +X, f, r, px, eq}:
      Is.a{m, a, b, c, X, f, Rowed.up(w, w2, x, t, m, a, b, c, T, r), Is.up(N, w, w2, x, a, X, px), eq}
    case Is.b{+m, +a, +b, +c, +X, f, r, px, ok, eq}:
      Is.b{m, a, b, c, X, f, Rowed.up(w, w2, x, t, m, a, b, c, T, r), Is.up(N, w, w2, x, b, X, px), ok, eq}
    case Is.ab{+m, +a, +b, +c, +X, +Y, f, r, px, py, ok, eq}:
      Is.ab{m, a, b, c, X, Y, f, Rowed.up(w, w2, x, t, m, a, b, c, T, r), Is.up(N, w, w2, x, a, X, px), Is.up(N, w, w2, x, b, Y, py), ok, eq}
    case Is.bc{+m, +a, +b, +c, +X, +Y, f, r, px, py, ok, eq}:
      Is.bc{m, a, b, c, X, Y, f, Rowed.up(w, w2, x, t, m, a, b, c, T, r), Is.up(N, w, w2, x, b, X, px), Is.up(N, w, w2, x, c, Y, py), ok, eq}
    case Is.abc{+m, +a, +b, +c, +X, +Y, +Z, f, r, px, py, pz, eq}:
      Is.abc{m, a, b, c, X, Y, Z, f, Rowed.up(w, w2, x, t, m, a, b, c, T, r), Is.up(N, w, w2, x, a, X, px), Is.up(N, w, w2, x, b, Y, py), Is.up(N, w, w2, x, c, Z, pz), eq}
    case Is.labs{+ks, f, ok, p, eq}:
      Is.labs{ks, f, ok, Labs.up(N, w, w2, x, Idx(t), ks, p), eq}

# What a kind says
# ----------------

type View0<-N: Names, -t: U32, -k: Nat, -T: Bk.Term> is Data:
  View0{ok: {Leaf.ok(N, k, t) == True{} : Bool}, eq: {T == Leaf(N, k, S.Ref.at(t)) : Bk.Term}, cu: {Leaf.cut(N, k, t) == False{} : Bool}}

type View1<-N: Names, -w: Rows, -t: U32, -k: Nat, -T: Bk.Term> is Data:
  View1{m: U32, a: U32, b: U32, c: U32, X: Bk.Term, r: Rowed<w, t, m, a, b, c, T>, px: Is<N, w, a, X>, eq: {T == Made1(N, k, m, a, X) : Bk.Term}}

type View1b<-N: Names, -w: Rows, -t: U32, -k: Nat, -T: Bk.Term> is Data:
  View1b{m: U32, a: U32, b: U32, c: U32, X: Bk.Term, r: Rowed<w, t, m, a, b, c, T>, px: Is<N, w, b, X>, ok: {Row.b.ok(k, a, X) == True{} : Bool}, eq: {T == Made1(N, k, m, a, X) : Bk.Term}}

type View2<-N: Names, -w: Rows, -t: U32, -k: Nat, -T: Bk.Term> is Data:
  View2{m: U32, a: U32, b: U32, c: U32, X: Bk.Term, Y: Bk.Term, r: Rowed<w, t, m, a, b, c, T>, px: Is<N, w, a, X>, py: Is<N, w, b, Y>, ok: {Row.ab.ok(k, m, a, Y) == True{} : Bool}, eq: {T == Made2(N, k, m, a, X, Y) : Bk.Term}}

type View2b<-N: Names, -w: Rows, -t: U32, -k: Nat, -T: Bk.Term> is Data:
  View2b{m: U32, a: U32, b: U32, c: U32, X: Bk.Term, Y: Bk.Term, r: Rowed<w, t, m, a, b, c, T>, px: Is<N, w, b, X>, py: Is<N, w, c, Y>, ok: {Names.has(N, a) == True{} : Bool}, eq: {T == Made2(N, k, m, a, X, Y) : Bk.Term}}

type View3<-N: Names, -w: Rows, -t: U32, -k: Nat, -T: Bk.Term> is Data:
  View3{m: U32, a: U32, b: U32, c: U32, X: Bk.Term, Y: Bk.Term, Z: Bk.Term, r: Rowed<w, t, m, a, b, c, T>, px: Is<N, w, a, X>, py: Is<N, w, b, Y>, pz: Is<N, w, c, Z>, eq: {T == Made3(k, X, Y, Z) : Bk.Term}}

type ViewL<-N: Names, -w: Rows, -t: U32, -T: Bk.Term> is Data:
  ViewL{ks: List<&2, Name>, ok: {S.Ref.is_closed(t) == True{} : Bool}, p: Labs<N, w, Idx(t), ks>, eq: {T == Bk.Term.Enu{ks} : Bk.Term}}

# what a term of the form f and the kind k is
def Viewed(-N: Names, -w: Rows, -t: U32, f: Nat, -k: Nat, -T: Bk.Term) -> Data:
  match f:
    case 0n:
      View0<N, t, k, T>
    case 1n:
      View1<N, w, t, k, T>
    case 2n:
      View1b<N, w, t, k, T>
    case 3n:
      View2<N, w, t, k, T>
    case 4n:
      View2b<N, w, t, k, T>
    case 5n:
      View3<N, w, t, k, T>
    case 6n:
      ViewL<N, w, t, T>
    case _:
      Empty

def Is.view.at(-N: Names, -w: Rows, -t: U32, -T: Bk.Term, p: Is<N, w, t, T>) -> Viewed(N, w, t, Form(Knd(t)), Knd(t), T):
  match p:
    case Is.leaf{f, ok, eq, cu}:
      %Equal.sym(Nat, Form(Knd(t)), 0n, f) : Viewed(N, w, t, _, Knd(t), T)
      View0{ok, eq, cu}
    case Is.a{m, a, b, c, X, f, r, px, eq}:
      %Equal.sym(Nat, Form(Knd(t)), 1n, f) : Viewed(N, w, t, _, Knd(t), T)
      View1{m, a, b, c, X, r, px, eq}
    case Is.b{m, a, b, c, X, f, r, px, ok, eq}:
      %Equal.sym(Nat, Form(Knd(t)), 2n, f) : Viewed(N, w, t, _, Knd(t), T)
      View1b{m, a, b, c, X, r, px, ok, eq}
    case Is.ab{m, a, b, c, X, Y, f, r, px, py, ok, eq}:
      %Equal.sym(Nat, Form(Knd(t)), 3n, f) : Viewed(N, w, t, _, Knd(t), T)
      View2{m, a, b, c, X, Y, r, px, py, ok, eq}
    case Is.bc{m, a, b, c, X, Y, f, r, px, py, ok, eq}:
      %Equal.sym(Nat, Form(Knd(t)), 4n, f) : Viewed(N, w, t, _, Knd(t), T)
      View2b{m, a, b, c, X, Y, r, px, py, ok, eq}
    case Is.abc{m, a, b, c, X, Y, Z, f, r, px, py, pz, eq}:
      %Equal.sym(Nat, Form(Knd(t)), 5n, f) : Viewed(N, w, t, _, Knd(t), T)
      View3{m, a, b, c, X, Y, Z, r, px, py, pz, eq}
    case Is.labs{ks, f, ok, p, eq}:
      %Equal.sym(Nat, Form(Knd(t)), 6n, f) : Viewed(N, w, t, _, Knd(t), T)
      ViewL{ks, ok, p, eq}

# t is of the kind k
def Is.view(-N: Names, -w: Rows, -t: U32, -T: Bk.Term, p: Is<N, w, t, T>, -k: Nat, ek: {Knd(t) == k : Nat}) -> Viewed(N, w, t, Form(k), k, T):
  %ek : Viewed(N, w, t, Form(_), _, T)
  Is.view.at(N, w, t, T, p)

# No meaning
# ----------

# t has no meaning in N: under it is a leaf of a cut name (part_cut.bend)
type Unmeant<-N: Names, -w: Rows, -t: U32> is Data:
  Unmeant.leaf{f: {Form(Knd(t)) == 0n : Nat}, k3: {Knd(t) == 3n : Nat}, hk: {Names.has(N, S.Ref.at(t)) == True{} : Bool}, cu: {Names.cut(N, S.Ref.at(t)) == True{} : Bool}}
  Unmeant.a{m: U32, a: U32, b: U32, c: U32, f: {Form(Knd(t)) == 1n : Nat}, i: In<w, Ent{Idx(t), m, a, b, c}>, u: Unmeant<N, w, a>}
  Unmeant.b{m: U32, a: U32, b: U32, c: U32, f: {Form(Knd(t)) == 2n : Nat}, i: In<w, Ent{Idx(t), m, a, b, c}>, u: Unmeant<N, w, b>}
  Unmeant.ab_a{m: U32, a: U32, b: U32, c: U32, f: {Form(Knd(t)) == 3n : Nat}, i: In<w, Ent{Idx(t), m, a, b, c}>, u: Unmeant<N, w, a>}
  Unmeant.ab_b{m: U32, a: U32, b: U32, c: U32, f: {Form(Knd(t)) == 3n : Nat}, i: In<w, Ent{Idx(t), m, a, b, c}>, u: Unmeant<N, w, b>}
  Unmeant.bc_b{m: U32, a: U32, b: U32, c: U32, f: {Form(Knd(t)) == 4n : Nat}, i: In<w, Ent{Idx(t), m, a, b, c}>, u: Unmeant<N, w, b>}
  Unmeant.bc_c{m: U32, a: U32, b: U32, c: U32, f: {Form(Knd(t)) == 4n : Nat}, i: In<w, Ent{Idx(t), m, a, b, c}>, u: Unmeant<N, w, c>}
  Unmeant.abc_a{m: U32, a: U32, b: U32, c: U32, f: {Form(Knd(t)) == 5n : Nat}, i: In<w, Ent{Idx(t), m, a, b, c}>, u: Unmeant<N, w, a>}
  Unmeant.abc_b{m: U32, a: U32, b: U32, c: U32, f: {Form(Knd(t)) == 5n : Nat}, i: In<w, Ent{Idx(t), m, a, b, c}>, u: Unmeant<N, w, b>}
  Unmeant.abc_c{m: U32, a: U32, b: U32, c: U32, f: {Form(Knd(t)) == 5n : Nat}, i: In<w, Ent{Idx(t), m, a, b, c}>, u: Unmeant<N, w, c>}

def Rowed.in(-w: Rows, -t: U32, -m: U32, -a: U32, -b: U32, -c: U32, -T: Bk.Term, r: Rowed<w, t, m, a, b, c, T>) -> In<w, Ent{Idx(t), m, a, b, c}>:
  match r:
    case Rowed{i, _, _, _, _}:
      i

def Unmeant.up(-N: Names, -w: Rows, -w2: Rows, +x: Ext<w, w2>, -t: U32, u: Unmeant<N, w, t>) -> Unmeant<N, w2, t>:
  match u:
    case Unmeant.leaf{f, k3, hk, cu}:
      Unmeant.leaf{f, k3, hk, cu}
    case Unmeant.a{m, a, b, c, f, i, u}:
      Unmeant.a{m, a, b, c, f, In.up(w, w2, x, Ent{Idx(t), m, a, b, c}, i), Unmeant.up(N, w, w2, x, a, u)}
    case Unmeant.b{m, a, b, c, f, i, u}:
      Unmeant.b{m, a, b, c, f, In.up(w, w2, x, Ent{Idx(t), m, a, b, c}, i), Unmeant.up(N, w, w2, x, b, u)}
    case Unmeant.ab_a{m, a, b, c, f, i, u}:
      Unmeant.ab_a{m, a, b, c, f, In.up(w, w2, x, Ent{Idx(t), m, a, b, c}, i), Unmeant.up(N, w, w2, x, a, u)}
    case Unmeant.ab_b{m, a, b, c, f, i, u}:
      Unmeant.ab_b{m, a, b, c, f, In.up(w, w2, x, Ent{Idx(t), m, a, b, c}, i), Unmeant.up(N, w, w2, x, b, u)}
    case Unmeant.bc_b{m, a, b, c, f, i, u}:
      Unmeant.bc_b{m, a, b, c, f, In.up(w, w2, x, Ent{Idx(t), m, a, b, c}, i), Unmeant.up(N, w, w2, x, b, u)}
    case Unmeant.bc_c{m, a, b, c, f, i, u}:
      Unmeant.bc_c{m, a, b, c, f, In.up(w, w2, x, Ent{Idx(t), m, a, b, c}, i), Unmeant.up(N, w, w2, x, c, u)}
    case Unmeant.abc_a{m, a, b, c, f, i, u}:
      Unmeant.abc_a{m, a, b, c, f, In.up(w, w2, x, Ent{Idx(t), m, a, b, c}, i), Unmeant.up(N, w, w2, x, a, u)}
    case Unmeant.abc_b{m, a, b, c, f, i, u}:
      Unmeant.abc_b{m, a, b, c, f, In.up(w, w2, x, Ent{Idx(t), m, a, b, c}, i), Unmeant.up(N, w, w2, x, b, u)}
    case Unmeant.abc_c{m, a, b, c, f, i, u}:
      Unmeant.abc_c{m, a, b, c, f, In.up(w, w2, x, Ent{Idx(t), m, a, b, c}, i), Unmeant.up(N, w, w2, x, c, u)}

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ./store.bend as S
import ./read.bend as R

# Search: terms out of the store
# ==============================
#
# A term of the store as data, for the core that judges it. A name is a number there: the letter where it begins is
# kept beside the names.

# inv: the letter where the name of each number begins. left: how many nodes a body may still have
type Out is Type:
  Out{s: S.St, ns: R.Names, inv: Array<U32>, left: U32}

type Dense is Type:
  Dense{r: Array<U32> & U32, inv: Array<U32>}

def Dense.next(r: Array<U32> & U32, inv: Array<U32>, i: U32, j: U32) -> Dense:
  (dense, x) = r
  Dense{Array.get(U32, dense, j), Array.set(U32, inv, x, i)}

# the letters up to n
def Inv.of(n: Nat, x: Dense) -> Dense:
  match n x:
    case 0n x:
      x
    case 1n++p Dense{r, inv}:
      Inv.of(p, Dense.next(r, inv, U32.from_nat(1n+p), U32.from_nat(p)))

# the largest body that comes out has so many nodes
def NODES() -> U32:
  20000

# the names, and where each one begins
type Names is Type:
  Names{ns: R.Names, inv: Array<U32>}

def Names.set(r: Array<U32> & U32, inv: Array<U32>, rows: Array<R.Letter>, heads: Array<U32>, mask: U32, count: U32, room: U32, used: U32, most: U32) -> Names:
  (dense, _) = r
  Names{R.Names{rows, heads, mask, count, room, dense, used, most}, inv}

def Dense.end(x: Dense, rows: Array<R.Letter>, heads: Array<U32>, mask: U32, count: U32, room: U32, used: U32, most: U32) -> Names:
  match x:
    case Dense{r, inv}:
      Names.set(r, inv, rows, heads, mask, count, room, used, most)

# there are at most 2^names of them
def Names.of(ns: R.Names, names: Nat) -> Names:
  match ns:
    case R.Names{rows, heads, mask, +count, room, dense, used, most}:
      +last = U32.sub(count, 1)
      Dense.end(Inv.of(U32.to_nat(last), Dense{Array.get(U32, dense, last), Array.new(U32, names, 0)}), rows, heads, mask, count, room, used, most)

def Inv.set(r: R.Named, inv: Array<U32>, i: U32) -> Names & U32:
  match r:
    case R.Named{ns, +k}:
      (Names{ns, Array.set(U32, inv, k, i)}, k)

def Names.at(r: R.Named, inv: Array<U32>) -> Names & U32:
  match r:
    case R.Named{ns, +i}:
      Inv.set(R.Name.dense(ns, i), inv, i)

def Name.next(r: R.Named, b: U32) -> R.Named:
  match r:
    case R.Named{ns, k}:
      R.Name.byte(ns, b, k)

def Name.of(k: List<&2, Word(8n)>, ns: R.Names) -> R.Named:
  match k:
    case Nil{}:
      R.Named{ns, 0}
    case Con{b, rest}:
      Name.next(Name.of(rest, ns), Sd.Byte.to_u32(b))

# the number of the name k, a new one when it has none
def Names.number(x: Names, k: List<&2, Word(8n)>) -> Names & U32:
  match x:
    case Names{ns, inv}:
      Names.at(Name.of(k, ns), inv)

# a name, and the letters that are still to come
type Spell is Type:
  Spell{rows: Array<R.Letter>, i: U32, acc: List<&2, Word(8n)>}

def Spell.next(r: Array<R.Letter> & R.Letter, acc: List<&2, Word(8n)>) -> Spell:
  (rows, x) = r
  R.Letter{b, prev, _} = x
  Spell{rows, prev, Con{Sd.Byte.from_u32(b), acc}}

def Spell.on(-R: Type, x: Spell, k: Array<R.Letter> -> U32 -> List<&2, Word(8n)> -> R) -> R:
  match x:
    case Spell{rows, i, acc}:
      k(rows, i, acc)

def Spell.go(n: Nat, end: Bool, x: Spell) -> Spell:
  match n end x:
    case 0n _ x:
      x
    case 1n+_ True{} x:
      x
    case 1n+p False{} Spell{rows, i, acc}:
      Spell.on(Spell, Spell.next(Array.get(R.Letter, rows, i), acc), rows => +i => acc => Spell.go(p, U32.is_zero(i), Spell{rows, i, acc}))

def Spell.end(x: Spell) -> Array<R.Letter> & List<&2, Word(8n)>:
  match x:
    case Spell{rows, _, acc}:
      (rows, List.reverse(&2, Word(8n), acc))

def Out.spelt(
  r: Array<R.Letter> & List<&2, Word(8n)>, s: S.St, heads: Array<U32>, mask: U32, count: U32, room: U32, dense: Array<U32>, used: U32, most: U32, inv: Array<U32>, left: U32
) -> Out & List<&2, Word(8n)>:
  (rows, k) = r
  (Out{s, R.Names{rows, heads, mask, count, room, dense, used, most}, inv, left}, k)

def Out.name.at(r: Array<U32> & U32, s: S.St, ns: R.Names, left: U32) -> Out & List<&2, Word(8n)>:
  match r ns:
    case (inv, +i) R.Names{rows, heads, mask, count, room, dense, used, most}:
      Out.spelt(Spell.end(Spell.go(1024n, U32.is_zero(i), Spell{rows, i, Nil{}})), s, heads, mask, count, room, dense, used, most, inv, left)

# the name of the number k
def Out.name(o: Out, k: U32) -> Out & List<&2, Word(8n)>:
  match o:
    case Out{s, ns, inv, left}:
      Out.name.at(Array.get(U32, inv, k), s, ns, left)

def Out.on(-R: Type, -T: Data, r: Out & T, k: Out -> T -> R) -> R:
  (o, x) = r
  k(o, x)

def Out.viewed(-R: Type, v: S.View, ns: R.Names, inv: Array<U32>, left: U32, k: Out -> U32 -> U32 -> U32 -> U32 -> R) -> R:
  match v:
    case S.View{s, m, a, b, c}:
      k(Out{s, ns, inv, left}, m, a, b, c)

# the parts of a term, for one node of those that are left
def Out.view(-R: Type, o: Out, t: U32, k: Out -> U32 -> U32 -> U32 -> U32 -> R) -> R:
  match o:
    case Out{s, ns, inv, +left}:
      Out.viewed(R, S.Row.view(s, t), ns, inv, Bool.pick(U32, U32.is_zero(left), 0, U32.sub(left, 1)), k)

# with the nodes that are left
def Out.left(-R: Type, o: Out, k: Out -> U32 -> R) -> R:
  match o:
    case Out{s, ns, inv, +left}:
      k(Out{s, ns, inv, left}, left)

# the labels of the list ks, which come out from the last to the first
def Out.labels(n: Nat, end: Bool, o: Out, ks: U32, acc: List<&2, List<&2, Word(8n)>>) -> Out & List<&2, List<&2, Word(8n)>>:
  match n end:
    case 0n _:
      (o, acc)
    case 1n+_ True{}:
      (o, List.reverse(&2, List<&2, Word(8n)>, acc))
    case 1n+p False{}:
      Out.view(Out & List<&2, List<&2, Word(8n)>>, o, ks, o => _ => a => +b => _ =>
        Out.on(Out & List<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>, Out.name(o, a), o => k =>
          Out.labels(p, U32.is_zero(S.Ref.at(b)), o, b, Con{k, acc})))

def Quan.of(n: Nat) -> Bk.Quan:
  match n:
    case 0n:
      Bk.Quan.Q0{}
    case 1n:
      Bk.Quan.Q1{}
    case _:
      Bk.Quan.Q2{}

def Lab.of(cs: List<&2, U32>, k: List<&2, Word(8n)>) -> Bk.Term:
  match cs:
    case Nil{}:
      Bk.Term.Lab{List.reverse(&2, Word(8n), k)}
    case Con{c, rest}:
      Lab.of(rest, Con{Sd.Byte.from_u32(c), k})

# n successors of t
def Suc.of(n: Nat, t: Bk.Term) -> Bk.Term:
  match n:
    case 0n:
      t
    case 1n+p:
      Suc.of(p, Bk.Term.Tup{Bk.Quan.Q1{}, Lab.of([83, 117, 99, 99], Nil{}), Bk.Term.Tup{Bk.Quan.Q1{}, t, Lab.of([40, 41], Nil{})}})

# which parts of a term of this kind are terms: 1 a, 2 b, 4 c
def Parts.of(kind: Nat) -> U32:
  match kind:
    # app, apl, ann, let, rwt, min
    case 1n:
      3
    case 2n:
      3
    case 5n:
      3
    case 6n:
      3
    case 7n:
      7
    case 8n:
      3
    # lam, prj, mat, tup, suc
    case 9n:
      1
    case 10n:
      1
    case 11n:
      6
    case 13n:
      3
    case 14n:
      2
    # all, sig, typ, eql
    case 17n:
      3
    case 18n:
      3
    case 19n:
      1
    case 21n:
      7
    case _:
      0

# the term of this kind. t: its number, m: its quantity, k: its name, n: the successors
def Term.make(kind: Nat, t: U32, m: Bk.Quan, k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>, n: U32, x: Bk.Term, y: Bk.Term, z: Bk.Term) -> Bk.Term:
  match kind:
    case 1n:
      Bk.Term.App{m, x, y}
    case 2n:
      Bk.Term.App{m, x, y}
    case 3n:
      Bk.Term.Ref{k}
    case 5n:
      Bk.Term.Ann{x, y}
    case 6n:
      Bk.Term.Let{m, x, y}
    case 7n:
      Bk.Term.Rwt{x, y, z}
    case 8n:
      Bk.Term.Min{x, y}
    case 9n:
      Bk.Term.Lam{m, x}
    case 10n:
      Bk.Term.Prj{x}
    case 11n:
      Bk.Term.Mat{k, y, z}
    case 12n:
      Bk.Term.Efq{}
    case 13n:
      Bk.Term.Tup{m, x, y}
    case 14n:
      Suc.of(U32.to_nat(U32.min(n, NODES())), y)
    case 15n:
      Bk.Term.Lab{k}
    case 17n:
      Bk.Term.All{m, x, y}
    case 18n:
      Bk.Term.Sig{m, x, y}
    case 19n:
      Bk.Term.Typ{x}
    case 20n:
      Bk.Term.Enu{ks}
    case 21n:
      Bk.Term.Eql{x, y, z}
    case 23n:
      Bk.Term.Var{U32.to_nat(S.Ref.at(t))}
    case _:
      Bk.Term.Rfl{}

# the part of this bit is no term, or no node is left
def Part.end(has: U32, bit: U32, left: U32) -> Bool:
  Bool.or(U32.is_zero(U32.and(has, bit)), U32.is_zero(left))

# the term t, or {==} at an end
# o with n nodes less: none are left when there are not n. A body that runs out of them is too large, and does not come
# out: a term cut short, deeper than n or with more successors than NODES, would not be the one that the search checked
def Out.spend(o: Out, +n: U32) -> Out:
  match o:
    case Out{s, ns, inv, +left}:
      Out{s, ns, inv, Bool.pick(U32, U32.is_lt(left, n), 0, U32.sub(left, n))}

def Out.term(n: Nat, end: Bool, o: Out, +t: U32) -> Out & Bk.Term:
  match n end:
    case 0n _:
      (Out.spend(o, 4294967295), Bk.Term.Rfl{})
    case 1n+_ True{}:
      (o, Bk.Term.Rfl{})
    case 1n++p False{}:
      +kind = S.Ref.kind(t)
      +has = Parts.of(U32.to_nat(kind))
      +flat = U32.is_zero(has)
      Out.view(Out & Bk.Term, o, Bool.pick(U32, flat, 0, t), o => m => +a => +b => +c =>
        Out.on(Out & Bk.Term, List<&2, Word(8n)>, Out.name(o, Bool.pick(U32, U32.is_eq(kind, 11), a, Bool.pick(U32, Bool.or(U32.is_eq(kind, 3), U32.is_eq(kind, 15)), S.Ref.at(t), 0))), o => k =>
          Out.on(Out & Bk.Term, List<&2, List<&2, Word(8n)>>, Out.labels(4096n, Bool.or(Bool.not(U32.is_eq(kind, 20)), U32.is_zero(S.Ref.at(t))), o, t, Nil{}), o => ks =>
            Out.left(Out & Bk.Term, o, o => +l => Out.on(Out & Bk.Term, Bk.Term, Out.term(p, Part.end(has, 1, l), o, a), o => x =>
              Out.left(Out & Bk.Term, o, o => +l => Out.on(Out & Bk.Term, Bk.Term, Out.term(p, Part.end(has, 2, l), o, b), o => y =>
                Out.left(Out & Bk.Term, o, o => +l => Out.on(Out & Bk.Term, Bk.Term, Out.term(p, Part.end(has, 4, l), o, c), o => z =>
                  (Out.spend(o, Bool.pick(U32, Bool.and(U32.is_eq(kind, 14), U32.is_lt(NODES(), a)), 4294967295, 0)), Term.make(U32.to_nat(kind), t, Quan.of(U32.to_nat(S.Quan.of(m))), k, ks, a, x, y, z)))))))))))

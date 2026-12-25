import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ./store.bend as S
import ./read.bend as R
import ./live.bend as L
import ./impl.bend as C
import ./search_kit.bend as K
import ./search_law.bend as Lw
import ./search.bend as Sr

# Propose
# =======
#
# The search as plain data: a book with holes, the name of a hole and a turn go in, and bodies for the hole come
# out. A hole is a def whose body is its own name. Nothing here is trusted: the solver gives each body to the core.

# How large the store must be
# ---------------------------

type Size is Data:
  Size{nodes: U32, letters: U32, names: U32}

def Size.node(z: Size) -> Size:
  match z:
    case Size{nodes, letters, names}:
      Size{U32.inc(nodes), letters, names}

def Size.name(k: List<&2, Word(8n)>, z: Size) -> Size:
  match z:
    case Size{nodes, letters, names}:
      Size{nodes, U32.add(letters, U32.from_nat(List.length(&2, Word(8n), k))), U32.inc(names)}

def Size.names(ks: List<&2, List<&2, Word(8n)>>, z: Size) -> Size:
  match ks:
    case Nil{}:
      z
    case Con{k, rest}:
      Size.names(rest, Size.node(Size.name(k, z)))

# the names of the refs are those of defs
def Size.term(t: Bk.Term, z: Size) -> Size:
  match t:
    case Bk.Term.Ann{x, T}:
      Size.term(T, Size.term(x, Size.node(z)))
    case Bk.Term.Let{_, v, f}:
      Size.term(f, Size.term(v, Size.node(z)))
    case Bk.Term.Typ{q}:
      Size.term(q, Size.node(z))
    case Bk.Term.Min{a, b}:
      Size.term(b, Size.term(a, Size.node(z)))
    case Bk.Term.All{_, A, B}:
      Size.term(B, Size.term(A, Size.node(z)))
    case Bk.Term.Lam{_, f}:
      Size.term(f, Size.node(z))
    case Bk.Term.App{_, f, x}:
      Size.term(x, Size.term(f, Size.node(z)))
    case Bk.Term.Sig{_, A, B}:
      Size.term(B, Size.term(A, Size.node(z)))
    case Bk.Term.Tup{_, a, b}:
      Size.term(b, Size.term(a, Size.node(z)))
    case Bk.Term.Prj{h}:
      Size.term(h, Size.node(z))
    case Bk.Term.Enu{ks}:
      Size.names(ks, z)
    case Bk.Term.Mat{_, h, m}:
      Size.term(m, Size.term(h, Size.node(z)))
    case Bk.Term.Eql{a, b, T}:
      Size.term(T, Size.term(b, Size.term(a, Size.node(z))))
    case Bk.Term.Rwt{e, P, f}:
      Size.term(f, Size.term(P, Size.term(e, Size.node(z))))
    case _:
      z

def Size.defs(ds: List<&2, Bk.Def>, z: Size) -> Size:
  match ds:
    case Nil{}:
      z
    case Con{Bk.Def{k, T, v, _}, rest}:
      Size.defs(rest, Size.term(v, Size.term(T, Size.name(k, z))))

# how many bits n has, and b more
def Bits(k: Nat, +n: U32, +b: Nat) -> Nat:
  match k:
    case 0n:
      b
    case 1n+p:
      Bits(p, U32.shrn(n, 1n), Bool.pick(Nat, U32.is_zero(n), b, 1n+b))

# the terms of the book and those of the steps; and the names that the rules know
def Core.sized(z: Size, steps: U32) -> C.Core:
  match z:
    case Size{+nodes, letters, names}:
      C.Core.new(
        Nat.min(24n, Bits(32n, U32.add(U32.add(nodes, U32.mul(steps, 2)), 4096), 0n)), Nat.max(13n, Bits(32n, nodes, 0n)),
        Bits(32n, U32.add(names, 64), 0n), Bits(32n, U32.add(letters, 256), 0n))

# The book into the store
# -----------------------
#
# The tokens of read.bend, each one when its term is reached, and not from bytes.

def Rd.tok(n: Nat, b: U32, r: R.Reader) -> R.Reader:
  match r:
    case R.Reader{s, ns, _, order, count, True{}}:
      R.Reader{s, ns, Nil{}, order, count, True{}}
    case R.Reader{s, ns, st, order, count, False{}}:
      R.Token.of(n, b, s, ns, order, count, st)

def Rd.name(k: List<&2, Word(8n)>, r: R.Reader) -> R.Reader:
  match k:
    case Nil{}:
      Rd.tok(5n, 0, r)
    case Con{b, rest}:
      Rd.tok(6n, Sd.Byte.to_u32(b), Rd.name(rest, r))

def Rd.names(ks: List<&2, List<&2, Word(8n)>>, r: R.Reader) -> R.Reader:
  match ks:
    case Nil{}:
      Rd.tok(7n, 0, r)
    case Con{k, rest}:
      Rd.tok(8n, 0, Rd.name(k, Rd.names(rest, r)))

def Rd.quan(q: Bk.Quan, r: R.Reader) -> R.Reader:
  match q:
    case Bk.Quan.Q0{}:
      Rd.tok(0n, 0, r)
    case Bk.Quan.Q1{}:
      Rd.tok(1n, 0, r)
    case Bk.Quan.Q2{}:
      Rd.tok(2n, 0, r)

def Rd.flag(o: Bool, r: R.Reader) -> R.Reader:
  match o:
    case False{}:
      Rd.tok(9n, 0, r)
    case True{}:
      Rd.tok(10n, 0, r)

# the stack has a natural as a number
def Rd.nat(i: Nat, r: R.Reader) -> R.Reader:
  match r:
    case R.Reader{s, ns, st, order, count, bad}:
      R.Reader{s, ns, Con{U32.from_nat(i), st}, order, count, bad}

def Rd.term(t: Bk.Term, r: R.Reader) -> R.Reader:
  match t:
    case Bk.Term.Var{i}:
      Rd.tok(14n, 0, Rd.nat(i, r))
    case Bk.Term.Ref{k}:
      Rd.tok(15n, 0, Rd.name(k, r))
    case Bk.Term.Ann{x, T}:
      Rd.tok(16n, 0, Rd.term(T, Rd.term(x, r)))
    case Bk.Term.Let{q, v, f}:
      Rd.tok(17n, 0, Rd.term(f, Rd.term(v, Rd.quan(q, r))))
    case Bk.Term.Typ{q}:
      Rd.tok(18n, 0, Rd.term(q, r))
    case Bk.Term.Min{a, b}:
      Rd.tok(19n, 0, Rd.term(b, Rd.term(a, r)))
    case Bk.Term.All{q, A, B}:
      Rd.tok(20n, 0, Rd.term(B, Rd.term(A, Rd.quan(q, r))))
    case Bk.Term.Lam{q, f}:
      Rd.tok(21n, 0, Rd.term(f, Rd.quan(q, r)))
    case Bk.Term.App{q, f, x}:
      Rd.tok(22n, 0, Rd.term(x, Rd.term(f, Rd.quan(q, r))))
    case Bk.Term.Sig{q, A, B}:
      Rd.tok(23n, 0, Rd.term(B, Rd.term(A, Rd.quan(q, r))))
    case Bk.Term.Tup{q, a, b}:
      Rd.tok(24n, 0, Rd.term(b, Rd.term(a, Rd.quan(q, r))))
    case Bk.Term.Prj{h}:
      Rd.tok(25n, 0, Rd.term(h, r))
    case Bk.Term.Enu{ks}:
      Rd.tok(26n, 0, Rd.names(ks, r))
    case Bk.Term.Lab{k}:
      Rd.tok(27n, 0, Rd.name(k, r))
    case Bk.Term.Mat{k, h, m}:
      Rd.tok(28n, 0, Rd.term(m, Rd.term(h, Rd.name(k, r))))
    case Bk.Term.Efq{}:
      Rd.tok(29n, 0, r)
    case Bk.Term.Eql{a, b, T}:
      Rd.tok(30n, 0, Rd.term(T, Rd.term(b, Rd.term(a, r))))
    case Bk.Term.Rfl{}:
      Rd.tok(31n, 0, r)
    case Bk.Term.Rwt{e, P, f}:
      Rd.tok(32n, 0, Rd.term(f, Rd.term(P, Rd.term(e, r))))

# ds: the last def first
def Rd.defs(ds: List<&2, Bk.Def>, r: R.Reader) -> R.Reader:
  match ds:
    case Nil{}:
      r
    case Con{Bk.Def{k, T, v, o}, rest}:
      Rd.defs(rest, Rd.tok(12n, 0, Rd.tok(13n, 0, Rd.flag(o, Rd.term(v, Rd.term(T, Rd.name(k, r)))))))

def Core.fill(c: C.Core, ds: List<&2, Bk.Def>) -> C.Core:
  match c:
    case C.Core{r, uses, +room, known, whole, a, b, d}:
      C.Core{Rd.defs(ds, Rd.tok(11n, 0, C.Reader.refill(r, room))), uses, room, known, whole, a, b, d}

# A search that is checked
# ------------------------

# says: 0 the steps ended, 1 v was accepted, 2 there is nothing more to try, 3 the steps ended in the check of v.
# bad: how many proposals were refused, and why the first one was: 1 its type, 2 the live check
type Got is Type:
  Got{q: K.Q, uses: Array<U32>, says: U32, v: U32, bad: U32, why: U32, d: U32, left: U32}

type Round is Type:
  Round.more{x: Sr.Told, uses: Array<U32>, bad: U32, why: U32}
  Round.end{x: Got}

# a proposal v with what the search needs to go on
type Tried is Type:
  Tried{q: K.Q, uses: Array<U32>, no: U32}

def Tried.live(r: L.Lived, m: Array<U32>) -> Tried:
  match r:
    case L.Lived{s, uses, ok}:
      Tried{K.Q{s, m}, uses, Bool.pick(U32, ok, 0, 2)}

def Tried.typed(q: K.Q, ok: Bool, uses: Array<U32>, self: U32, v: U32) -> Tried:
  match q ok:
    case q False{}:
      Tried{q, uses, 1}
    case K.Q{s, m} True{}:
      Tried.live(L.Live.of(s, uses, self, v), m)

def Tried.of(r: K.Q & U32, uses: Array<U32>, self: U32, v: U32) -> Tried:
  (q, ok) = r
  Tried.typed(q, U32.is_eq(ok, 1), uses, self, v)

def Got.first(+a: U32, b: U32) -> U32:
  Bool.pick(U32, U32.is_zero(a), b, a)

# way: 0 v is accepted, 1 the steps ended, 2 v is refused
def Round.next(way: Nat, q: K.Q, uses: Array<U32>, no: U32, go: Sr.Go, fs: List<&2, Sr.Frame>, d: U32, t: U32, v: U32, bad: U32, why: U32, left: U32) -> Round:
  match way:
    case 0n:
      Round.end{Got{q, uses, 1, v, bad, why, d, left}}
    case 1n:
      Round.end{Got{q, uses, 3, v, bad, why, d, 0}}
    case _:
      Round.more{Sr.Search.run(Sr.Search{q, go, fs, d, t}), uses, U32.inc(bad), Got.first(why, no)}

def Round.left(r: K.Q & U32, uses: Array<U32>, +no: U32, go: Sr.Go, fs: List<&2, Sr.Frame>, d: U32, t: U32, v: U32, bad: U32, why: U32) -> Round:
  (q, +left) = r
  Round.next(
    Bool.pick(Nat, U32.is_zero(no), 0n, Bool.pick(Nat, U32.is_zero(left), 1n, 2n)), q, uses, no, go, fs, d, t, v, bad, why, left)

def Round.tried(x: Tried, go: Sr.Go, fs: List<&2, Sr.Frame>, d: U32, t: U32, v: U32, bad: U32, why: U32) -> Round:
  match x:
    case Tried{q, uses, no}:
      Round.left(K.Q.left(q), uses, no, go, fs, d, t, v, bad, why)

def Round.told(r: K.Q & U32, says: U32, d: U32, uses: Array<U32>, bad: U32, why: U32) -> Round:
  (q, left) = r
  Round.end{Got{q, uses, says, 0, bad, why, d, left}}

# the search goes on after a refusal, at most n times. The check has the steps that are left
def Round.go(n: Nat, x: Round, +self: U32) -> Got:
  match n x:
    case _ Round.end{x}:
      x
    case 0n Round.more{Sr.Told{Sr.Search{q, _, _, d, _}, _, _}, uses, bad, why}:
      Got{q, uses, 0, 0, bad, why, d, 0}
    case 1n+p Round.more{Sr.Told{Sr.Search{q, go, fs, d, +t}, 1, +v}, uses, bad, why}:
      Round.go(p, Round.tried(Tried.of(K.Q.check(K.Q.forget(q), v, t), uses, self, v), go, fs, d, t, v, bad, why), self)
    case 1n+p Round.more{Sr.Told{Sr.Search{q, _, _, d, _}, says, _}, uses, bad, why}:
      Round.go(p, Round.told(K.Q.left(q), says, d, uses, bad, why), self)

# a body for the def k = Def{i, ty, _, f}, with so many steps
def Search.def(s: S.St, m: Array<U32>, uses: Array<U32>, +k: U32, +i: U32, +ty: U32, +f: U32, steps: U32) -> Got:
  Round.go(
    64n,
    Round.more{
      Sr.Search.run(Sr.Search.new(K.Q{C.St.begin(R.Def.store(s, k, S.Def{i, ty, 0, f}), U32.is_eq(U32.and(f, 1), 1), steps), m}, k, i, ty)),
      uses, 0, 0},
    i)

# The laws of the book
# --------------------

type Order is Type:
  Order{q: K.Q, order: Array<U32>}

def Order.def(r: Array<U32> & U32, q: K.Q, j: U32) -> Order:
  (order, k) = r
  Order{Lw.Index.def(q, k, U32.sub(R.DEFS(), j)), order}

# for the n defs that were read last
def Order.index(n: Nat, x: Order) -> Order:
  match n x:
    case 0n x:
      x
    case 1n++p Order{q, order}:
      +j = U32.from_nat(p)
      Order.index(p, Order.def(Array.get(U32, order, j), q, j))

def Order.new(s: S.St, order: Array<U32>, count: U32) -> Order:
  Order.index(U32.to_nat(count), Order{K.Q.fuel(K.Limits(K.Q{C.St.begin(s, False{}, 1000000), Array.new(U32, 20n, 0)}), 1000000), order})

# Bodies out of the store
# -----------------------

# inv: the letter where the name of each number begins. left: how many nodes a body may still have
type Out is Type:
  Out{s: S.St, rows: Array<R.Letter>, inv: Array<U32>, left: U32}

type Dense is Type:
  Dense{r: Array<U32> & U32, inv: Array<U32>}

def Dense.next(r: Array<U32> & U32, inv: Array<U32>, i: U32, j: U32) -> Dense:
  (dense, x) = r
  Dense{Array.get(U32, dense, j), Array.set(U32, inv, x, i)}

# the letters up to n
def Inv.of(n: Nat, x: Dense) -> Array<U32>:
  match n x:
    case 0n Dense{_, inv}:
      inv
    case 1n++p Dense{r, inv}:
      Inv.of(p, Dense.next(r, inv, U32.from_nat(1n+p), U32.from_nat(p)))

# the largest body that comes out has so many nodes
def NODES() -> U32:
  20000

def Out.new(s: S.St, ns: R.Names, names: Nat) -> Out:
  match ns:
    case R.Names{rows, _, _, count, _, dense, _, _}:
      +last = U32.sub(count, 1)
      Out{s, rows, Inv.of(U32.to_nat(last), Dense{Array.get(U32, dense, last), Array.new(U32, names, 0)}), NODES()}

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

def Out.spelt(r: Array<R.Letter> & List<&2, Word(8n)>, s: S.St, inv: Array<U32>, left: U32) -> Out & List<&2, Word(8n)>:
  (rows, k) = r
  (Out{s, rows, inv, left}, k)

def Out.name.at(r: Array<U32> & U32, s: S.St, rows: Array<R.Letter>, left: U32) -> Out & List<&2, Word(8n)>:
  (inv, +i) = r
  Out.spelt(Spell.end(Spell.go(1024n, U32.is_zero(i), Spell{rows, i, Nil{}})), s, inv, left)

# the name of the number k
def Out.name(o: Out, k: U32) -> Out & List<&2, Word(8n)>:
  match o:
    case Out{s, rows, inv, left}:
      Out.name.at(Array.get(U32, inv, k), s, rows, left)

def Out.on(-R: Type, -T: Data, r: Out & T, k: Out -> T -> R) -> R:
  (o, x) = r
  k(o, x)

def Out.viewed(-R: Type, v: S.View, rows: Array<R.Letter>, inv: Array<U32>, left: U32, k: Out -> U32 -> U32 -> U32 -> U32 -> R) -> R:
  match v:
    case S.View{s, m, a, b, c}:
      k(Out{s, rows, inv, left}, m, a, b, c)

# the parts of a term, for one node of those that are left
def Out.view(-R: Type, o: Out, t: U32, k: Out -> U32 -> U32 -> U32 -> U32 -> R) -> R:
  match o:
    case Out{s, rows, inv, +left}:
      Out.viewed(R, S.Row.view(s, t), rows, inv, Bool.pick(U32, U32.is_zero(left), 0, U32.sub(left, 1)), k)

def Out.left(-R: Type, o: Out, k: Out -> U32 -> R) -> R:
  match o:
    case Out{s, rows, inv, +left}:
      k(Out{s, rows, inv, left}, left)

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
def Out.term(n: Nat, end: Bool, o: Out, +t: U32) -> Out & Bk.Term:
  match n end:
    case 0n _:
      (o, Bk.Term.Rfl{})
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
                  (o, Term.make(U32.to_nat(kind), t, Quan.of(U32.to_nat(S.Quan.of(m))), k, ks, a, x, y, z)))))))))))

# The proposal
# ------------

# one body, when no part of it is missing
def Bodies.one(o: Out, v: Bk.Term) -> List<&2, Bk.Term>:
  Out.left(List<&2, Bk.Term>, o, _ => left => Bool.pick(List<&2, Bk.Term>, U32.is_zero(left), Nil{}, [v]))

# says is odd when there is a body v
def Bodies.of(some: Bool, s: S.St, v: U32, ns: R.Names, names: Nat) -> List<&2, Bk.Term>:
  match some:
    case False{}:
      Nil{}
    case True{}:
      Out.on(List<&2, Bk.Term>, Bk.Term, Out.term(4096n, False{}, Out.new(s, ns, names), v), o => v => Bodies.one(o, v))

def Bodies.got(x: Got, ns: R.Names, names: Nat) -> List<&2, Bk.Term>:
  match x:
    case Got{K.Q{s, _}, _, says, v, _, _, _, _}:
      Bodies.of(U32.is_eq(U32.and(says, 1), 1), s, v, ns, names)

# whether the type t ends in an equation or in a type with no value: any body for it is as good as another one. A
# body for a program may fit its type and break the laws about it
def Is.law(n: Nat, q: K.Q, +t: U32, +l: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n+p:
      K.On(K.Q & U32, K.Q.weak(q, t), q => +w =>
      K.If(K.Q & U32, S.Ref.is(w, S.K.ALL()), q,
        q => K.Row(K.Q & U32, q, w, q => _ => _ => +b => _ =>
        K.On(K.Q & U32, K.Q.inst(q, b, Con{S.Ref.free(l), Nil{}}), q => +r =>
        Is.law(p, q, r, U32.inc(l)))),
        q => (q, Bool.pick(U32, Bool.or(S.Ref.is(w, S.K.EQL()), U32.is_eq(w, S.EMPTY())), 1, 0))))

# the steps to see that a hole is a law
def LOOK() -> U32:
  256

# the hole is opaque only as a head: its body may not unfold the opaque defs
def Bodies.law(r: K.Q & U32, uses: Array<U32>, k: U32, i: U32, ty: U32, ns: R.Names, names: Nat, steps: U32) -> List<&2, Bk.Term>:
  match r:
    case (_, 0):
      Nil{}
    case (K.Q{s, m}, _):
      Bodies.got(Search.def(s, m, uses, k, i, ty, 0, U32.sub(steps, LOOK())), ns, names)

def Bodies.def(x: C.Found, m: Array<U32>, uses: Array<U32>, k: U32, ns: R.Names, names: Nat, steps: U32) -> List<&2, Bk.Term>:
  match x:
    case C.Found{s, S.Def{i, +ty, _, _}}:
      Bodies.law(Is.law(64n, K.Q{C.St.begin(s, False{}, LOOK()), m}, ty, 0), uses, k, i, ty, ns, names, steps)

def Bodies.at(r: Array<U32> & U32, q: K.Q, uses: Array<U32>, ns: R.Names, names: Nat, steps: U32) -> List<&2, Bk.Term>:
  match r q:
    case (_, +k) K.Q{s, m}:
      Bodies.def(C.Def.of(s, k), m, uses, k, ns, names, steps)

def Bodies.order(x: Order, at: U32, uses: Array<U32>, ns: R.Names, names: Nat, steps: U32) -> List<&2, Bk.Term>:
  match x:
    case Order{q, order}:
      Bodies.at(Array.get(U32, order, at), q, uses, ns, names, steps)

# for the def with so many defs after it, in a book that is whole
def Bodies.core(c: C.Core, at: U32, names: Nat, steps: U32) -> List<&2, Bk.Term>:
  match c:
    case C.Core{R.Reader{s, ns, _, order, count, _}, uses, _, _, True{}, _, _, _}:
      Bodies.order(Order.new(s, order, count), at, uses, ns, names, steps)
    case _:
      Nil{}

def Bodies.sized(+z: Size, ds: List<&2, Bk.Def>, at: U32, +steps: U32) -> List<&2, Bk.Term>:
  match z:
    case Size{nodes, letters, +names}:
      Bodies.core(C.Core.freeze(Core.fill(Core.sized(Size{nodes, letters, names}, steps), ds)), at, Bits(32n, U32.add(names, 64), 0n), steps)

def Name.is(a: List<&2, Word(8n)>, b: List<&2, Word(8n)>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, a} Con{y, b}:
      Bool.and(Sd.Byte.is_eq(x, y), Name.is(a, b))
    case _ _:
      False{}

# how many defs are before the one of the name k, the last one first, and whether there is one
def Defs.at(ds: List<&2, Bk.Def>, found: Bool, +k: List<&2, Word(8n)>, i: U32) -> Maybe<U32>:
  match ds found:
    case _ True{}:
      Some{U32.sub(i, 1)}
    case Nil{} False{}:
      None{}
    case Con{Bk.Def{k2, _, _, _}, rest} False{}:
      Defs.at(rest, Name.is(k2, k), k, U32.inc(i))

def Bodies.found(at: Maybe<U32>, +ds: List<&2, Bk.Def>, steps: U32) -> List<&2, Bk.Term>:
  match at:
    case None{}:
      Nil{}
    case Some{at}:
      Bodies.sized(Size.defs(ds, Size{0, 0, 0}), ds, at, steps)

# ds: the last def first
def Bodies.book(+ds: List<&2, Bk.Def>, k: List<&2, Word(8n)>, steps: U32) -> List<&2, Bk.Term>:
  Bodies.found(Defs.at(ds, False{}, k, 0), ds, steps)

# the steps of a turn
def Propose.steps(turn: U32) -> U32:
  U32.shln(1024, U32.to_nat(U32.min(turn, 10)))

# bodies for the hole k of the book ds, the best one first. The laws that they use stand before k
def Propose(ds: List<&2, Bk.Def>, k: List<&2, Word(8n)>, turn: U32) -> List<&2, Bk.Term>:
  Bodies.book(List.reverse(&2, Bk.Def, ds), k, Propose.steps(turn))

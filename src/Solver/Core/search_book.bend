import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ./store.bend as S
import ./read.bend as R
import ./impl.bend as C
import ./known.bend as Kn
import ./solver_laws.bend as Sl
import ./search_kit.bend as K
import ./search_law.bend as Lw
import ./search_run.bend as Sr
import ./search_out.bend as O

# Search: the book that is kept
# =============================
#
# The book in a store of the search, with the index of its laws. It is made once. A change of one def costs what this
# def has, and not what the book has.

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

def Size.def(d: Bk.Def, z: Size) -> Size:
  match d:
    case Bk.Def{k, T, v, _}:
      Size.term(v, Size.term(T, Size.name(k, z)))

def Size.defs(ds: List<&2, Bk.Def>, z: Size) -> Size:
  match ds:
    case Nil{}:
      z
    case Con{d, rest}:
      Size.defs(rest, Size.def(d, z))

# how many bits n has, and b more
def Bits(k: Nat, +n: U32, +b: Nat) -> Nat:
  match k:
    case 0n:
      b
    case 1n+p:
      Bits(p, U32.shrn(n, 1n), Bool.pick(Nat, U32.is_zero(n), b, 1n+b))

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

# The kept book
# -------------

# where the search for a body of the def k stopped
type At is Data:
  At.none{}
  At.on{k: U32, x: Sr.Rest}

# room: how many terms fit. top: the highest place of a def. names: there are at most 2^names. fits: the whole book is
# there, or else nothing is searched
type Kept is Type:
  Kept{q: K.Q, uses: Array<U32>, x: O.Names, room: U32, top: U32, fits: Bool, at: At}

type Order is Type:
  Order{q: K.Q, order: Array<U32>}

def Order.def(r: Array<U32> & U32, q: K.Q, j: U32) -> Order:
  (order, k) = r
  Order{Lw.Index.def(q, k, U32.sub(R.DEFS(), j)), order}

# the laws of the n defs that were read last
def Order.index(n: Nat, x: Order) -> Order:
  match n x:
    case 0n x:
      x
    case 1n++p Order{q, order}:
      +j = U32.from_nat(p)
      Order.index(p, Order.def(Array.get(U32, order, j), q, j))

def Kept.order(x: Order, uses: Array<U32>, ns: R.Names, names: Nat, room: U32, fits: Bool) -> Kept:
  match x:
    case Order{q, _}:
      Kept{q, uses, O.Names.of(ns, names), room, R.DEFS(), fits, At.none{}}

# steps for the index of one law, or of all of them
def INDEX() -> U32:
  1000000

def Kept.core(c: C.Core, +names: Nat) -> Kept:
  match c:
    case C.Core{R.Reader{s, ns, _, order, count, _}, uses, room, _, whole, _, _, _}:
      Kept.order(
        Order.index(U32.to_nat(count), Order{K.Q.set(K.Limits(K.Q{C.St.begin(s, False{}, INDEX()), Array.new(U32, 21n, 0)}), K.Reg.free(), U32.sub(U32.shln(1, names), 512)), order}), uses, ns, names, room, whole)

# the terms of the book, of a search, and of some changes; and the names that the rules know
def Kept.sized(z: Size, ds: List<&2, Bk.Def>) -> Kept:
  match z:
    case Size{+nodes, letters, names}:
      +ns = Bits(32n, U32.add(names, 1024), 0n)
      Kept.core(
        C.Core.freeze(
          Core.fill(
            C.Core.new(Nat.min(24n, Bits(32n, U32.add(nodes, 2097152), 0n)), Nat.max(13n, Bits(32n, nodes, 0n)), ns, Bits(32n, U32.add(letters, 65536), 0n)), ds)),
        ns)

def Kept.of(+ds: List<&2, Bk.Def>) -> Kept:
  Kept.sized(Size.defs(ds, Size{0, 0, 0}), List.reverse(&2, Bk.Def, ds))

# Changes
# -------

# the store while it reads more of the book, and the stamp of its last check
type Thawed is Type:
  Thawed{s: S.St, g: U32}

# the finder of the book is the one that is filled, and what the last check made is gone
def St.thaw(s: S.St, room: U32) -> Thawed:
  match s:
    case S.St{rows, _, S.Stay{near, _, weak, _, g, _, S.World{book, +bm, defs, same, seen, log, logged, turn, +mark, _, wera, open}}}:
      Thawed{S.St{rows, U32.sub(room, mark), S.Stay{book, bm, weak, mark, 1, 0, S.World{near, bm, defs, same, seen, log, logged, turn, mark, mark, wera, open}}}, g}

def St.freeze(s: S.St, g: U32) -> S.St:
  match s:
    case S.St{rows, _, S.Stay{book, _, weak, +n, _, _, S.World{near, bm, defs, same, seen, log, logged, turn, _, _, wera, open}}}:
      S.St{rows, 0, S.Stay{near, S.Mask.small(), weak, n, g, 2147483648, S.World{book, bm, defs, same, seen, log, logged, turn, n, n, wera, open}}}

def Names.one(r: O.Names & U32) -> O.Names:
  (x, _) = r
  x

# the names of a term, each with where it begins
def Names.all(ks: List<&2, List<&2, Word(8n)>>, x: O.Names) -> O.Names:
  match ks:
    case Nil{}:
      x
    case Con{k, rest}:
      Names.all(rest, Names.one(O.Names.number(x, k)))

def Names.term(t: Bk.Term, x: O.Names) -> O.Names:
  match t:
    case Bk.Term.Ref{k}:
      Names.one(O.Names.number(x, k))
    case Bk.Term.Lab{k}:
      Names.one(O.Names.number(x, k))
    case Bk.Term.Enu{ks}:
      Names.all(ks, x)
    case Bk.Term.Ann{a, b}:
      Names.term(b, Names.term(a, x))
    case Bk.Term.Let{_, a, b}:
      Names.term(b, Names.term(a, x))
    case Bk.Term.Typ{a}:
      Names.term(a, x)
    case Bk.Term.Min{a, b}:
      Names.term(b, Names.term(a, x))
    case Bk.Term.All{_, a, b}:
      Names.term(b, Names.term(a, x))
    case Bk.Term.Lam{_, a}:
      Names.term(a, x)
    case Bk.Term.App{_, a, b}:
      Names.term(b, Names.term(a, x))
    case Bk.Term.Sig{_, a, b}:
      Names.term(b, Names.term(a, x))
    case Bk.Term.Tup{_, a, b}:
      Names.term(b, Names.term(a, x))
    case Bk.Term.Prj{a}:
      Names.term(a, x)
    case Bk.Term.Mat{k, a, b}:
      Names.term(b, Names.term(a, Names.one(O.Names.number(x, k))))
    case Bk.Term.Eql{a, b, c}:
      Names.term(c, Names.term(b, Names.term(a, x)))
    case Bk.Term.Rwt{a, b, c}:
      Names.term(c, Names.term(b, Names.term(a, x)))
    case _:
      x

# whether the number k is of a name whose rule the core has: then the book is made again
def Rule.is(k: U32) -> Bool:
  U32.is_lt(U32.sub(k, 7), 5)

# A change that is under way. place: that of the def. old, ty: its old and its new type. ok: it fits
type Put is Type:
  Put{s: S.St, x: O.Names, place: U32, top: U32, old: U32, ty: U32, ok: Bool}

# the def k gets the type and the body that were read
def Put.stored(r: C.Found, x: O.Names, +k: U32, +ty: U32, v: U32, f: U32, +top: U32, ok: Bool) -> Put:
  match r:
    case C.Found{s, S.Def{+i, old, _, _}}:
      +place = Bool.pick(U32, U32.is_zero(i), U32.inc(top), i)
      Put{R.Def.store(s, k, S.Def{place, ty, v, f}), x, place, U32.max(top, place), Bool.pick(U32, U32.is_zero(i), 0, old), ty, ok}

def Put.names(r: R.Names & Bool, s: S.St, inv: Array<U32>, +k: U32, ty: U32, v: U32, f: U32, top: U32, ok: Bool) -> Put:
  (ns, fits) = r
  Put.stored(C.Def.of(s, k), O.Names{ns, inv}, k, ty, v, f, top, Bool.and(fits, ok))

def Put.left(r: S.St & U32, ns: R.Names, g: U32, inv: Array<U32>, k: U32, +ty: U32, +v: U32, f: U32, top: U32) -> Put:
  (s, left) = r
  Put.names(C.Names.fit(ns), St.freeze(s, g), inv, k, ty, v, f, top, Bool.and(Bool.not(U32.is_zero(left)), Bool.and(S.Ref.is_closed(ty), S.Ref.is_closed(v))))

def Put.read(r: R.Reader, g: U32, inv: Array<U32>, k: U32, open: Bool, f: U32, top: U32) -> Put:
  match r:
    case R.Reader{s, ns, Con{v, Con{ty, _}}, _, _, _}:
      Put.left(S.St.left(s), ns, g, inv, k, ty, Bool.pick(U32, open, 0, v), f, top)
    case R.Reader{s, ns, _, _, _, _}:
      Put{St.freeze(s, g), O.Names{ns, inv}, 0, top, 0, 0, False{}}

def Put.thawed(w: Thawed, x: O.Names, k: U32, T: Bk.Term, v: Bk.Term, open: Bool, f: U32, top: U32) -> Put:
  match w x:
    case Thawed{s, g} O.Names{ns, inv}:
      Put.read(Rd.term(v, Rd.term(T, R.Reader{s, ns, Nil{}, Array.new(U32, 0n, 0), 0, False{}})), g, inv, k, open, f, top)

# the type ty is in the store
def Put.alone(r: R.Reader, g: U32, inv: Array<U32>, k: U32, ty: U32, f: U32, top: U32) -> Put:
  match r:
    case R.Reader{s, ns, Con{v, _}, _, _, _}:
      Put.left(S.St.left(s), ns, g, inv, k, ty, v, f, top)
    case R.Reader{s, ns, _, _, _, _}:
      Put{St.freeze(s, g), O.Names{ns, inv}, 0, top, 0, 0, False{}}

def Put.typed(w: Thawed, ns: R.Names, inv: Array<U32>, k: U32, ty: U32, v: Bk.Term, f: U32, top: U32) -> Put:
  match w:
    case Thawed{s, g}:
      Put.alone(Rd.term(v, R.Reader{s, ns, Nil{}, Array.new(U32, 0n, 0), 0, False{}}), g, inv, k, ty, f, top)

def Q.begun(q: K.Q) -> K.Q:
  K.On(K.Q, K.Q.get(q, K.Reg.ask()), q => +ask =>
  K.Q.set(q, K.Reg.ask(), U32.inc(ask)))

# the store without the terms of the last check, and with new steps. The normal forms that are kept may be such terms
def Q.begin(q: K.Q, steps: U32) -> K.Q:
  match q:
    case K.Q{s, m}:
      Q.begun(K.Q{C.St.begin(s, False{}, steps), m})

# the laws of the def k are no more in reach: no hole has so high a place
def Index.drop(n: Nat, q: K.Q, +k: U32) -> K.Q:
  match n:
    case 0n:
      q
    case 1n++p:
      +j = U32.from_nat(1n+p)
      K.On(K.Q, K.Q.get(q, Lw.Entry(j, 0)), q => +k2 =>
      Index.drop(p, K.If(K.Q, U32.is_eq(k2, k), q, q => K.Q.set(q, Lw.Entry(j, 4), 4294967295), q => q), k))

# the index after the def k of this place got the type ty instead of old
def Index.put(q: K.Q, +k: U32, +place: U32, +old: U32, +ty: U32) -> K.Q:
  K.If(K.Q, U32.is_eq(old, ty), q,
    q => q,
    q => K.On(K.Q, K.Q.get(q, K.Reg.laws()), q => +n =>
    q = Index.drop(Bool.pick(Nat, U32.is_zero(old), 0n, U32.to_nat(n)), q, k)
    K.If(K.Q, U32.is_zero(ty), q,
      q => q,
      q => Lw.Index.def(Q.begin(q, INDEX()), k, place))))

# there is room for a search
def Room.at(r: S.St & U32, m: Array<U32>, uses: Array<U32>, x: O.Names, +room: U32, top: U32, fits: Bool) -> Kept:
  (s, mark) = r
  Kept{K.Q{s, m}, uses, x, room, top, Bool.and(fits, U32.is_lt(1048576, U32.sub(room, mark))), At.none{}}

def Room.of(q: K.Q, uses: Array<U32>, x: O.Names, room: U32, top: U32, fits: Bool) -> Kept:
  match q:
    case K.Q{s, m}:
      Room.at(C.St.mark(s), m, uses, x, room, top, fits)

def Kept.put.end(p: Put, m: Array<U32>, uses: Array<U32>, room: U32, +k: U32) -> Kept:
  match p:
    case Put{s, x, place, top, old, ty, ok}:
      Room.of(Index.put(K.Q{s, m}, k, place, old, ty), uses, x, room, top, Bool.and(ok, Bool.not(Rule.is(k))))

# in the store, the number k of the name is known
def Kept.put.at(r: O.Names & U32, q: K.Q, uses: Array<U32>, +room: U32, top: U32, T: Bk.Term, v: Bk.Term, open: Bool, o: Bool) -> Kept:
  match r q:
    case (x, +k) K.Q{s, m}:
      Kept.put.end(
        Put.thawed(St.thaw(s, room), x, k, T, v, open, Bool.pick(U32, o, 1, 0), top), m, uses, room, k)

def Kept.put(kept: Kept, d: Bk.Def, open: Bool) -> Kept:
  match kept d:
    case Kept{q, uses, x, room, top, _, _} Bk.Def{+k, +T, +v, o}:
      Kept.put.at(O.Names.number(Names.term(v, Names.term(T, x)), k), q, uses, room, top, T, v, open, o)

# the body v of the def k, which has its type already
def Put.body(p: Put, m: Array<U32>, uses: Array<U32>, room: U32) -> Kept:
  match p:
    case Put{s, x, _, top, _, _, ok}:
      Room.of(K.Q{s, m}, uses, x, room, top, ok)

def Kept.body.at(r: C.Found, m: Array<U32>, uses: Array<U32>, x: O.Names, +room: U32, top: U32, k: U32, v: Bk.Term) -> Kept:
  match r x:
    case C.Found{s, S.Def{_, ty, _, f}} O.Names{ns, inv}:
      Put.body(Put.typed(St.thaw(s, room), ns, inv, k, ty, v, f, top), m, uses, room)

def Kept.body.of(r: O.Names & U32, q: K.Q, uses: Array<U32>, room: U32, top: U32, v: Bk.Term) -> Kept:
  match r q:
    case (x, +k) K.Q{s, m}:
      Kept.body.at(C.Def.of(s, k), m, uses, x, room, top, k, v)

def Kept.body(kept: Kept, k: List<&2, Word(8n)>, +v: Bk.Term) -> Kept:
  match kept:
    case Kept{q, uses, x, room, top, _, _}:
      Kept.body.of(O.Names.number(Names.term(v, x), k), q, uses, room, top, v)

# the def k is a hole again
def Kept.open.at(r: C.Found, m: Array<U32>, uses: Array<U32>, x: O.Names, room: U32, top: U32, k: U32) -> Kept:
  match r:
    case C.Found{s, S.Def{i, ty, _, f}}:
      Room.of(K.Q{R.Def.store(s, k, S.Def{i, ty, 0, f}), m}, uses, x, room, top, True{})

def Kept.open.of(r: O.Names & U32, q: K.Q, uses: Array<U32>, room: U32, top: U32) -> Kept:
  match r q:
    case (x, +k) K.Q{s, m}:
      Kept.open.at(C.Def.of(s, k), m, uses, x, room, top, k)

def Kept.open(kept: Kept, k: List<&2, Word(8n)>) -> Kept:
  match kept:
    case Kept{q, uses, x, room, top, _, _}:
      Kept.open.of(O.Names.number(x, k), q, uses, room, top)

def Kept.drop.at(r: O.Names & U32, q: K.Q, uses: Array<U32>, room: U32, top: U32) -> Kept:
  match r q:
    case (x, +k) K.Q{s, m}:
      Room.of(Index.put(K.Q{R.Def.store(s, k, S.Def{0, 0, 0, 0}), m}, k, 0, 1, 0), uses, x, room, top, Bool.not(Rule.is(k)))

def Kept.drop(kept: Kept, k: List<&2, Word(8n)>) -> Kept:
  match kept:
    case Kept{q, uses, x, room, top, _, _}:
      Kept.drop.at(O.Names.number(x, k), q, uses, room, top)

def Def.moved(r: C.Found, +k: U32, +from: U32) -> S.St:
  match r:
    case C.Found{s, S.Def{+i, ty, v, f}}:
      R.Def.store(s, k, S.Def{U32.add(i, Bool.pick(U32, U32.is_le(from, i), 1, 0)), ty, v, f})

# all defs from this place on go one place up. n: how many names there are
def Defs.move(n: Nat, s: S.St, +from: U32) -> S.St:
  match n:
    case 0n:
      s
    case 1n++p:
      +k = U32.from_nat(1n+p)
      Defs.move(p, Def.moved(C.Def.of(s, k), k, from), from)

# the places in the index of laws go up too. The highest number is that of a law that is gone
def Index.move(n: Nat, q: K.Q, +from: U32) -> K.Q:
  match n:
    case 0n:
      q
    case 1n++p:
      +e = Lw.Entry(U32.from_nat(1n+p), 4)
      K.On(K.Q, K.Q.get(q, e), q => +i =>
      q = K.Q.set(q, e, Bool.pick(U32, Bool.and(U32.is_le(from, i), U32.is_lt(i, 4294967295)), U32.inc(i), i))
      Index.move(p, q, from))

# the new def k with this place, before a def that had it
def Gap.moved(q: K.Q, uses: Array<U32>, x: O.Names, room: U32, top: U32, fits: Bool, k: U32, +place: U32) -> Kept:
  match q x:
    case K.Q{s, m} O.Names{R.Names{rows, heads, mask, count, left, dense, +used, most}, inv}:
      Kept{
        K.Q{R.Def.store(Defs.move(U32.to_nat(used), s, place), k, S.Def{place, 0, 0, 0}), m}, uses,
        O.Names{R.Names{rows, heads, mask, count, left, dense, used, most}, inv}, room, U32.inc(top), fits, At.none{}}

def Gap.made(q: K.Q, uses: Array<U32>, x: O.Names, room: U32, top: U32, fits: Bool, k: U32, +place: U32) -> Kept:
  K.On(Kept, K.Q.get(q, K.Reg.laws()), q => +n =>
  Gap.moved(Index.move(U32.to_nat(n), q, place), uses, x, room, top, fits, k, place))

# at: the place of the def k, 0 when it is new. A new def goes to the end when no def is there to be before
def Gap.if(new: Bool, q: K.Q, uses: Array<U32>, x: O.Names, room: U32, top: U32, fits: Bool, k: U32, place: U32) -> Kept:
  match new:
    case True{}:
      Gap.made(q, uses, x, room, top, fits, k, place)
    case False{}:
      Kept{q, uses, x, room, top, fits, At.none{}}

def Gap.before(r: C.Found, m: Array<U32>, i: U32, uses: Array<U32>, x: O.Names, room: U32, top: U32, fits: Bool, k: U32) -> Kept:
  match r:
    case C.Found{s, S.Def{+place, _, _, _}}:
      Gap.if(Bool.and(U32.is_zero(i), U32.is_lt(0, place)), K.Q{s, m}, uses, x, room, top, fits, k, place)

def Gap.at(r: C.Found, m: Array<U32>, uses: Array<U32>, x: O.Names, room: U32, top: U32, fits: Bool, k: U32, b: U32) -> Kept:
  match r:
    case C.Found{s, S.Def{i, _, _, _}}:
      Gap.before(C.Def.of(s, b), m, i, uses, x, room, top, fits, k)

def Gap.named(r: O.Names & U32, q: K.Q, uses: Array<U32>, room: U32, top: U32, fits: Bool, b: U32) -> Kept:
  match r q:
    case (x, +k) K.Q{s, m}:
      Gap.at(C.Def.of(s, k), m, uses, x, room, top, fits, k, b)

def Gap.of(r: O.Names & U32, k: List<&2, Word(8n)>, q: K.Q, uses: Array<U32>, room: U32, top: U32, fits: Bool) -> Kept:
  (x, b) = r
  Gap.named(O.Names.number(x, k), q, uses, room, top, fits, b)

# a place for the new def k, right before the def b
def Kept.gap(kept: Kept, k: List<&2, Word(8n)>, b: List<&2, Word(8n)>) -> Kept:
  match kept:
    case Kept{q, uses, x, room, top, fits, _}:
      Gap.of(O.Names.number(x, b), k, q, uses, room, top, fits)

def Kept.before(kept: Kept, d: Bk.Def, b: List<&2, Word(8n)>, open: Bool) -> Kept:
  match d:
    case Bk.Def{+k, T, v, o}:
      Kept.put(Kept.gap(kept, k, b), Bk.Def{k, T, v, o}, open)
# when the change did not fit, the book is made again
def Kept.fit(kept: Kept, ds: List<&2, Bk.Def>) -> Kept:
  match kept:
    case Kept{q, uses, x, room, top, True{}, at}:
      Kept{q, uses, x, room, top, True{}, at}
    case Kept{_, _, _, _, _, False{}, _}:
      Kept.of(ds)

# after one change. ds: the book after it
def Kept.change(kept: Kept, c: Sl.Change, ds: List<&2, Bk.Def>) -> Kept:
  match c:
    case Sl.Change.put{d, open}:
      Kept.fit(Kept.put(kept, d, open), ds)
    case Sl.Change.before{d, k, open}:
      Kept.fit(Kept.before(kept, d, k, open), ds)
    case Sl.Change.drop{k}:
      Kept.fit(Kept.drop(kept, k), ds)

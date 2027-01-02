import Base
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as Su
import ../../../Shared/proofs/u32.bend as U
import ../../Term/impl.bend as T
import ./tab.bend as Tb
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/path.bend as Pat

# A table that holds a list
# =========================
#
# Each table of the reach (the items, the files, the texts of a file, the edges that an edit drops) comes from a walk of a
# list that sets its values at the numbers i, i + 1, ... So each is Fill of a list, and what the table gives for a number, and
# which of two fills counts, are laws of Fill. Only these need that the numbers do not go past the last one (Room).

# Numbers in a row
# ----------------

# the number m after i
def Up(m: Nat, i: U32) -> U32:
  match m:
    case 0n:
      i
    case 1n+p:
      Up(p, U32.add(i, 1))

# whether k is one of the m numbers from i on
def At(m: Nat, +i: U32, +k: U32) -> Bool:
  match m:
    case 0n:
      False{}
    case 1n+p:
      Bool.or(U32.is_eq(i, k), At(p, U32.add(i, 1), k))

# whether the m numbers from i on, and the one after them, are numbers of 32 bits
def Room(m: Nat, +i: U32) -> Bool:
  match m:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(U32.is_lt(i, 4294967295), Room(p, U32.add(i, 1)))

def up.from(m: Nat, +n: Nat) -> {U32.from_nat(Nat.add(n, m)) == Up(m, U32.from_nat(n)) : U32}:
  match m:
    case 0n:
      Equal.cong(Nat, U32, k => U32.from_nat(k), Nat.add(n, 0n), n, K.add.zero(n))
    case 1n++p:
      -t1 = U32.from_nat(Nat.add(n, 1n+p))
      %Equal.sym(U32, U32.add(U32.from_nat(n), 1), U32.from_nat(Nat.add(n, 1n)), Su.add(n, 1n)) : {t1 == Up(p, _) : U32}
      %up.from(p, Nat.add(n, 1n)) : {t1 == _ : U32}
      %Equal.sym(Nat, Nat.add(Nat.add(n, 1n), p), Nat.add(n, 1n+p), K.add.assoc(n, 1n, p)) : {t1 == U32.from_nat(_) : U32}
      {==}

def up.up(a: Nat, +b: Nat, +i: U32) -> {Up(b, Up(a, i)) == Up(Nat.add(a, b), i) : U32}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      up.up(p, b, U32.add(i, 1))

def next(+i: U32, h: K.Yes(U32.is_lt(i, 4294967295))) -> K.Yes(U32.is_lt(i, U32.add(i, 1))):
  %U.back(i) : K.Yes(U32.is_lt(_, U32.add(_, 1)))
  -t1 = U32.from_nat(U32.to_nat(i))
  %Equal.sym(U32, U32.add(t1, 1), U32.from_nat(1n+U32.to_nat(i)), (%K.add.comm(U32.to_nat(i), 1n) : {U32.add(t1, 1) == U32.from_nat(_) : U32}; Su.add(U32.to_nat(i), 1n))) : K.Yes(U32.is_lt(t1, _))
  %Equal.sym(Bool, U32.is_lt(t1, U32.from_nat(1n+U32.to_nat(i))), Nat.is_lt(U32.to_nat(i), 1n+U32.to_nat(i)), U.lt.nat(U32.to_nat(i), 1n+U32.to_nat(i), Dou.fits.u32(i), (%Q.below.top(U32.to_nat(i), Dou.fits.u32(i)) : K.Yes(_); (%Equal.sym(U32, U32.from_nat(U32.to_nat(i)), i, U.back(i)) : K.Yes(U32.is_lt(_, 4294967295)); h)))) : K.Yes(_)
  K.lt.refl(U32.to_nat(i))

def room.app(a: Nat, +b: Nat, +i: U32) -> {Room(Nat.add(a, b), i) == Bool.and(Room(a, i), Room(b, Up(a, i))) : Bool}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      -t2 = Room(p, U32.add(i, 1))
      -t1 = Room(b, Up(p, U32.add(i, 1)))
      %Equal.sym(Bool, Room(Nat.add(p, b), U32.add(i, 1)), Bool.and(t2, t1), room.app(p, b, U32.add(i, 1))) :
        {Bool.and(U32.is_lt(i, 4294967295), _) == Bool.and(Bool.and(U32.is_lt(i, 4294967295), t2), t1) : Bool}
      By.bool(U32.is_lt(i, 4294967295), c => {Bool.and(c, Bool.and(t2, t1)) == Bool.and(Bool.and(c, t2), t1) : Bool}, {==}, {==})

# a number before the row, and two rows of which one begins where the other ends
def at.before(m: Nat, +i: U32, +k: U32, +h: K.Yes(Room(m, i)), +l: K.Yes(U32.is_lt(k, i))) -> K.No(At(m, i, k)):
  match m:
    case 0n:
      {==}
    case 1n++p:
      +t = K.and.l(U32.is_lt(i, 4294967295), Room(p, U32.add(i, 1)), h)
      %Equal.sym(Bool, U32.is_eq(i, k), False{}, Q.eq.sym(k, i, False{}, Q.lt.ne(k, i, l))) : K.No(Bool.or(_, At(p, U32.add(i, 1), k)))
      at.before(p, U32.add(i, 1), k, K.and.r(U32.is_lt(i, 4294967295), Room(p, U32.add(i, 1)), h), Q.lt.trans(k, i, U32.add(i, 1), l, next(i, t)))

def at.up(a: Nat, +b: Nat, +i: U32, +k: U32, h: K.No(At(Nat.add(a, b), i, k))) -> K.No(At(b, Up(a, i), k)):
  match a:
    case 0n:
      h
    case 1n++p:
      at.up(p, b, U32.add(i, 1), k, K.or.r(U32.is_eq(i, k), At(Nat.add(p, b), U32.add(i, 1), k), h))

def at.low(a: Nat, -b: Nat, +i: U32, +k: U32, +h: K.No(At(Nat.add(a, b), i, k))) -> K.No(At(a, i, k)):
  match a:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Bool, U32.is_eq(i, k), False{}, K.or.l(U32.is_eq(i, k), At(Nat.add(p, b), U32.add(i, 1), k), h)) : K.No(Bool.or(_, At(p, U32.add(i, 1), k)))
      at.low(p, b, U32.add(i, 1), k, K.or.r(U32.is_eq(i, k), At(Nat.add(p, b), U32.add(i, 1), k), h))

def at.apart(a: Nat, +b: Nat, +i: U32, +k: U32, +h: K.Yes(Room(Nat.add(a, b), i)), e: K.Yes(At(a, i, k))) -> K.No(At(b, Up(a, i), k)):
  match a:
    case 0n:
      K.ff(K.No(At(b, i, k)), e)
    case 1n++p:
      +r = K.and.r(U32.is_lt(i, 4294967295), Room(Nat.add(p, b), U32.add(i, 1)), h)
      +l = next(i, K.and.l(U32.is_lt(i, 4294967295), Room(Nat.add(p, b), U32.add(i, 1)), h))
      By.bool.of(U32.is_eq(i, k), c => @g: K.Yes(Bool.or(c, At(p, U32.add(i, 1), k))) -> K.No(At(b, Up(p, U32.add(i, 1)), k)),
        q => _ => (%Q.eq.of(i, k, q) : K.No(At(b, Up(p, U32.add(i, 1)), _)); at.up(p, b, U32.add(i, 1), i, at.before(Nat.add(p, b), U32.add(i, 1), i, r, l))),
        _ => g => at.apart(p, b, U32.add(i, 1), k, r, g))(e)

# Fills
# -----

def Len(-V: Data, vs: List<&2, Tb.M(V)>) -> Nat:
  List.length(&2, Tb.M(V), vs)

def Fill(-V: Data, vs: List<&2, Tb.M(V)>, +i: U32, t: T.Tab<V>) -> T.Tab<V>:
  match vs:
    case Nil{}:
      t
    case Con{v, r}:
      Fill(V, r, U32.add(i, 1), Tb.Put(V, t, i, v))

# what is at k after a fill, when d was there
def See(-V: Data, vs: List<&2, Tb.M(V)>, +i: U32, +k: U32, d: Tb.M(V)) -> Tb.M(V):
  match vs:
    case Nil{}:
      d
    case Con{v, r}:
      See(V, r, U32.add(i, 1), k, Bool.pick(Tb.M(V), U32.is_eq(i, k), v, d))

def get.fill(-V: Data, vs: List<&2, Tb.M(V)>, +i: U32, +t: T.Tab<V>, +k: U32) -> {T.Tab.get(V, Fill(V, vs, i, t), k) == See(V, vs, i, k, T.Tab.get(V, t, k)) : Tb.M(V)}:
  match vs:
    case Nil{}:
      {==}
    case Con{+v, +r}:
      %Tb.get.set(V, t, i, k, v) : {T.Tab.get(V, Fill(V, r, U32.add(i, 1), Tb.Put(V, t, i, v)), k) == See(V, r, U32.add(i, 1), k, _) : Tb.M(V)}
      get.fill(V, r, U32.add(i, 1), Tb.Put(V, t, i, v), k)

# a number that is not one of the row keeps its value, and one of the row does not ask what was there
def see.out(-V: Data, vs: List<&2, Tb.M(V)>, +i: U32, +k: U32, +d: Tb.M(V), +h: K.No(At(Len(V, vs), i, k))) -> {See(V, vs, i, k, d) == d : Tb.M(V)}:
  match vs:
    case Nil{}:
      {==}
    case Con{+v, +r}:
      %Equal.sym(Bool, U32.is_eq(i, k), False{}, K.or.l(U32.is_eq(i, k), At(Len(V, r), U32.add(i, 1), k), h)) : {See(V, r, U32.add(i, 1), k, Bool.pick(Tb.M(V), _, v, d)) == d : Tb.M(V)}
      see.out(V, r, U32.add(i, 1), k, d, K.or.r(U32.is_eq(i, k), At(Len(V, r), U32.add(i, 1), k), h))

def see.in(-V: Data, vs: List<&2, Tb.M(V)>, +i: U32, +k: U32, +d: Tb.M(V), +e: Tb.M(V), h: K.Yes(At(Len(V, vs), i, k))) -> {See(V, vs, i, k, d) == See(V, vs, i, k, e) : Tb.M(V)}:
  match vs:
    case Nil{}:
      K.ff({d == e : Tb.M(V)}, h)
    case Con{+v, +r}:
      By.bool(U32.is_eq(i, k), c => @g: K.Yes(Bool.or(c, At(Len(V, r), U32.add(i, 1), k))) -> {See(V, r, U32.add(i, 1), k, Bool.pick(Tb.M(V), c, v, d)) == See(V, r, U32.add(i, 1), k, Bool.pick(Tb.M(V), c, v, e)) : Tb.M(V)},
        _ => {==}, g => see.in(V, r, U32.add(i, 1), k, d, e, g))(h)

def get.out(-V: Data, +vs: List<&2, Tb.M(V)>, +i: U32, +t: T.Tab<V>, +k: U32, h: K.No(At(Len(V, vs), i, k))) -> {T.Tab.get(V, Fill(V, vs, i, t), k) == T.Tab.get(V, t, k) : Tb.M(V)}:
  %see.out(V, vs, i, k, T.Tab.get(V, t, k), h) : {T.Tab.get(V, Fill(V, vs, i, t), k) == _ : Tb.M(V)}
  get.fill(V, vs, i, t, k)

def fill.app(-V: Data, vs: List<&2, Tb.M(V)>, +ws: List<&2, Tb.M(V)>, +i: U32, +t: T.Tab<V>)
  -> {Fill(V, K.app(Tb.M(V), vs, ws), i, t) == Fill(V, ws, Up(Len(V, vs), i), Fill(V, vs, i, t)) : T.Tab<V>}:
  match vs:
    case Nil{}:
      {==}
    case Con{+v, +r}:
      fill.app(V, r, ws, U32.add(i, 1), Tb.Put(V, t, i, v))

# a set that is not in the row may come after the fill
def put.fill(-V: Data, vs: List<&2, Tb.M(V)>, +i: U32, +t: T.Tab<V>, +j: U32, +x: Tb.M(V), +h: K.No(At(Len(V, vs), i, j)))
  -> {Fill(V, vs, i, Tb.Put(V, t, j, x)) == Tb.Put(V, Fill(V, vs, i, t), j, x) : T.Tab<V>}:
  match vs:
    case Nil{}:
      {==}
    case Con{+v, +r}:
      -t2 = Tb.tree(V, Tb.Put(V, Tb.Put(V, t, j, x), i, v))
      -t1 = Pat.set(V, Tb.Key(j), Pat.set(V, Tb.Key(i), Tb.tree(V, t), v), x)
      %Tb.tree.inj(V, Tb.Put(V, Tb.Put(V, t, i, v), j, x), Tb.Put(V, Tb.Put(V, t, j, x), i, v), Equal.trans(Pat.Tree<V>, Tb.tree(V, Tb.Put(V, Tb.Put(V, t, i, v), j, x)), t1, t2, Tb.set.two(V, t, i, j, v, x), (%Equal.sym(Pat.Tree<V>, t2, Pat.set(V, Tb.Key(i), Pat.set(V, Tb.Key(j), Tb.tree(V, t), x), v), Tb.set.two(V, t, j, i, x, v)) : {t1 == _ : Pat.Tree<V>}; Pat.set.comm(V, Tb.Key(i), Tb.Key(j), Tb.tree(V, t), v, x, (%Equal.sym(Bool, Pat.same(Tb.Key(i), Tb.Key(j)), U32.is_eq(i, j), Tb.key.same(i, j)) : K.No(_); K.or.l(U32.is_eq(i, j), At(Len(V, r), U32.add(i, 1), j), h)))))) : {Fill(V, r, U32.add(i, 1), _) == Tb.Put(V, Fill(V, r, U32.add(i, 1), Tb.Put(V, t, i, v)), j, x) : T.Tab<V>}
      put.fill(V, r, U32.add(i, 1), Tb.Put(V, t, i, v), j, x, K.or.r(U32.is_eq(i, j), At(Len(V, r), U32.add(i, 1), j), h))

def fill.comm(-V: Data, ws: List<&2, Tb.M(V)>, +vs: List<&2, Tb.M(V)>, +i: U32, +t: T.Tab<V>, +h: K.Yes(Room(Nat.add(Len(V, ws), Len(V, vs)), i)))
  -> {Fill(V, ws, i, Fill(V, vs, Up(Len(V, ws), i), t)) == Fill(V, vs, Up(Len(V, ws), i), Fill(V, ws, i, t)) : T.Tab<V>}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      %put.fill(V, vs, Up(Len(V, r), U32.add(i, 1)), t, i, w, at.apart(1n+Len(V, r), Len(V, vs), i, i, h, (%Equal.sym(Bool, U32.is_eq(i, i), True{}, Q.eq.same(i)) : K.Yes(Bool.or(_, At(Len(V, r), U32.add(i, 1), i))); {==}))) :
        {Fill(V, r, U32.add(i, 1), _) == Fill(V, vs, Up(Len(V, r), U32.add(i, 1)), Fill(V, r, U32.add(i, 1), Tb.Put(V, t, i, w))) : T.Tab<V>}
      fill.comm(V, r, vs, U32.add(i, 1), Tb.Put(V, t, i, w), K.and.r(U32.is_lt(i, 4294967295), Room(Nat.add(Len(V, r), Len(V, vs)), U32.add(i, 1)), h))

# the second of two fills of one row counts
def fill.over(-V: Data, ws: List<&2, Tb.M(V)>, vs: List<&2, Tb.M(V)>, +i: U32, +t: T.Tab<V>, +e: {Len(V, ws) == Len(V, vs) : Nat}, +h: K.Yes(Room(Len(V, ws), i)))
  -> {Fill(V, ws, i, Fill(V, vs, i, t)) == Fill(V, ws, i, t) : T.Tab<V>}:
  match ws vs:
    case _ Nil{}:
      {==}
    case Nil{} Con{+v, +q}:
      K.zero.succ({Fill(V, q, U32.add(i, 1), Tb.Put(V, t, i, v)) == t : T.Tab<V>}, Len(V, q), e)
    case Con{+w, +r} Con{+v, +q}:
      -t1 = Fill(V, r, U32.add(i, 1), Tb.Put(V, t, i, w))
      +g = K.and.r(U32.is_lt(i, 4294967295), Room(Len(V, r), U32.add(i, 1)), h)
      +f = K.succ.inj(Len(V, r), Len(V, q), e)
      %put.fill(V, q, U32.add(i, 1), Tb.Put(V, t, i, v), i, w, (%f : K.No(At(_, U32.add(i, 1), i)); at.before(Len(V, r), U32.add(i, 1), i, g, next(i, K.and.l(U32.is_lt(i, 4294967295), Room(Len(V, r), U32.add(i, 1)), h))))) :
        {Fill(V, r, U32.add(i, 1), _) == t1 : T.Tab<V>}
      %Equal.sym(T.Tab<V>, Tb.Put(V, Tb.Put(V, t, i, v), i, w), Tb.Put(V, t, i, w), Tb.set.set(V, t, i, v, w)) : {Fill(V, r, U32.add(i, 1), Fill(V, q, U32.add(i, 1), _)) == t1 : T.Tab<V>}
      fill.over(V, r, q, U32.add(i, 1), Tb.Put(V, t, i, w), f, g)

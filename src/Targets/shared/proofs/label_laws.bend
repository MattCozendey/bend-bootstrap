import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../label.bend as Lb
import ./label_names.bend as O
import ./label_cells.bend as La
import ./label_nums.bend as Ln

# The laws on the numbers of labels
# =================================
#
# A label in use is the first one with its bits, and has the number 2^22 + these bits; or it is one of the others, and has
# the number 2^23 + its place there.

def Pos(n: Nat) -> Data:
  {Nat.is_eq(n, 0n) == False{} : Bool}

def pos.l(a: Nat, -b: Nat, h: Pos(a)) -> Pos(Nat.add(a, b)):
  match a:
    case 0n:
      K.ft(Pos(b), h)
    case 1n+_:
      {==}

def pos.r(a: Nat, -b: Nat, h: Pos(b)) -> Pos(Nat.add(a, b)):
  match a:
    case 0n:
      h
    case 1n+_:
      {==}

def cmp.same(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: {Sd.Name.is_eq(j, k) == True{} : Bool}) -> {Lb.Name.cmp(k, j) == EQ{} : Cmp}:
  %Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, h)) : {Lb.Name.cmp(k, _) == EQ{} : Cmp}
  O.name.refl(k)

# the two ways to compare names say the same
def same.if(a: Bool, b: Bool, f: {a == True{} : Bool} -> {b == True{} : Bool}, g: {b == True{} : Bool} -> {a == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      Equal.sym(Bool, False{}, True{}, f({==}))
    case False{} True{}:
      g({==})
    case False{} False{}:
      {==}

def same.names(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> {Sd.Name.is_eq(j, k) == Cmp.is_eq(Lb.Name.cmp(k, j)) : Bool}:
  same.if(Sd.Name.is_eq(j, k), Cmp.is_eq(Lb.Name.cmp(k, j)),
    h => Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Lb.Name.cmp(k, j), EQ{}, cmp.same(j, k, h)),
    h => (%O.name.eq(k, j, La.is.eq(Lb.Name.cmp(k, j), h)) : {Sd.Name.is_eq(_, k) == True{} : Bool}; Np.name.refl(k)))

def Skip(here: Bool, n: Nat) -> Nat:
  match here:
    case True{}:
      0n
    case False{}:
      1n+n

# the place of k in ks
def At(ks: La.Names(), +k: List<&2, Word(8n)>) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{j, rest}:
      Skip(Sd.Name.is_eq(j, k), At(rest, k))

def Len(ks: La.Names()) -> Nat:
  List.length(&2, List<&2, Word(8n)>, ks)

def index.if(b: Bool, +n: Nat, +m: Nat, -r: U32, ih: {b == False{} : Bool} -> {r == U32.or(8388608, U32.from_nat(1n+Nat.add(n, m))) : U32}) -> {Lb.Label.index.if(b, U32.or(8388608, U32.from_nat(n)), u => r) == U32.or(8388608, U32.from_nat(Nat.add(n, Skip(b, m)))) : U32}:
  match b:
    case True{}:
      Equal.cong(Nat, U32, x => U32.or(8388608, U32.from_nat(x)), n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)))
    case False{}:
      %Equal.sym(Nat, Nat.add(n, 1n+m), 1n+Nat.add(n, m), K.add.succ(n, m)) : {r == U32.or(8388608, U32.from_nat(_)) : U32}
      ih({==})

def mem.next(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, -b: Bool, h: {Bool.or(Cmp.is_eq(Lb.Name.cmp(k, j)), b) == True{} : Bool}, e: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {b == True{} : Bool}:
  (%Equal.trans(Bool, Cmp.is_eq(Lb.Name.cmp(k, j)), Sd.Name.is_eq(j, k), False{}, Equal.sym(Bool, Sd.Name.is_eq(j, k), Cmp.is_eq(Lb.Name.cmp(k, j)), same.names(j, k)), e) : {Bool.or(_, b) == True{} : Bool}; h)

# FACT: a name of ks is counted by its place
def index.is(ks: La.Names(), +k: List<&2, Word(8n)>, +n: Nat, h: {La.Mem(ks, k) == True{} : Bool}) -> {Lb.Label.index(ks, k, U32.from_nat(n)) == U32.or(8388608, U32.from_nat(Nat.add(n, At(ks, k)))) : U32}:
  match ks:
    case Nil{}:
      K.ff({0 == U32.or(8388608, U32.from_nat(Nat.add(n, 0n))) : U32}, h)
    case Con{+j, +rest}:
      index.if(Sd.Name.is_eq(j, k), n, At(rest, k), Lb.Label.index(rest, k, U32.from_nat(1n+n)), e => index.is(rest, k, 1n+n, mem.next(j, k, La.Mem(rest, k), h, e)))

def or.none(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case True{}:
      K.ft(K.P2({True{} == False{} : Bool}, {b == False{} : Bool}), h)
    case False{}:
      ({==}, h)

def index.no(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, -i: U32, -r: U32, -b: Bool, h: K.P2({Cmp.is_eq(Lb.Name.cmp(k, j)) == False{} : Bool}, {b == False{} : Bool}), ih: {b == False{} : Bool} -> {r == 0 : U32}) -> {Lb.Label.index.if(Sd.Name.is_eq(j, k), i, u => r) == 0 : U32}:
  (a, c) = h
  %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, Equal.trans(Bool, Sd.Name.is_eq(j, k), Cmp.is_eq(Lb.Name.cmp(k, j)), False{}, same.names(j, k), a)) : {Lb.Label.index.if(_, i, u => r) == 0 : U32}
  ih(c)

# another name has the number 0
def index.none(ks: La.Names(), +k: List<&2, Word(8n)>, +i: U32, h: {La.Mem(ks, k) == False{} : Bool}) -> {Lb.Label.index(ks, k, i) == 0 : U32}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      index.no(j, k, U32.or(8388608, i), Lb.Label.index(rest, k, U32.inc(i)), La.Mem(rest, k), or.none(Cmp.is_eq(Lb.Name.cmp(k, j)), La.Mem(rest, k), h), q => index.none(rest, k, U32.inc(i), q))

def low.if(b: Bool, +m: Nat, +n: Nat, ih: {b == False{} : Bool} -> {Nat.is_lt(m, n) == True{} : Bool}) -> {Nat.is_lt(Skip(b, m), 1n+n) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      ih({==})

def at.low(ks: La.Names(), +k: List<&2, Word(8n)>, h: {La.Mem(ks, k) == True{} : Bool}) -> {Nat.is_lt(At(ks, k), Len(ks)) == True{} : Bool}:
  match ks:
    case Nil{}:
      K.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case Con{+j, +rest}:
      low.if(Sd.Name.is_eq(j, k), At(rest, k), Len(rest), e => at.low(rest, k, mem.next(j, k, La.Mem(rest, k), h, e)))

def get.if(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +m: Nat, +rest: La.Names(), eb: {Sd.Name.is_eq(j, k) == b : Bool}, ih: {b == False{} : Bool} -> {List.get(&2, List<&2, Word(8n)>, rest, m) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {List.get(&2, List<&2, Word(8n)>, Con{j, rest}, Skip(b, m)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match b:
    case True{}:
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, i => Some{i}, j, k, Np.name.eq(j, k, eb))
    case False{}:
      ih({==})

# FACT: the place says the name
def at.get(ks: La.Names(), +k: List<&2, Word(8n)>, h: {La.Mem(ks, k) == True{} : Bool}) -> {List.get(&2, List<&2, Word(8n)>, ks, At(ks, k)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match ks:
    case Nil{}:
      K.ff({None{} == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Con{+j, +rest}:
      get.if(Sd.Name.is_eq(j, k), j, k, At(rest, k), rest, {==}, e => at.get(rest, k, mem.next(j, k, La.Mem(rest, k), h, e)))

def look.mem.if(c: Cmp, +j: Lb.Use, -m: Maybe<&2, Lb.Use>, -x: Lb.Use, -b: Bool, e: {Lb.Sorted.find.if(Lb.Use, c, j, u => m) == Some{x} : Maybe<&2, Lb.Use>}, ih: {m == Some{x} : Maybe<&2, Lb.Use>} -> {b == True{} : Bool}) -> {Bool.or(Cmp.is_eq(c), b) == True{} : Bool}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      K.ff({b == True{} : Bool}, Equal.cong(Maybe<&2, Lb.Use>, Bool, o => Maybe.is_some(&2, Lb.Use, o), None{}, Some{x}, e))
    case GT{}:
      ih(e)

def look.mem(us: La.Uses(), +k: List<&2, Word(8n)>, +x: Lb.Use, e: {La.Look(us, k) == Some{x} : Maybe<&2, Lb.Use>}) -> {La.Mem(Lb.Uses.names(us), k) == True{} : Bool}:
  match us:
    case Nil{}:
      K.none.some(Lb.Use, {False{} == True{} : Bool}, x, e)
    case Con{Lb.Use{+j, +n}, +rest}:
      look.mem.if(Lb.Name.cmp(k, j), Lb.Use{j, n}, La.Look(rest, k), x, La.Mem(Lb.Uses.names(rest), k), e, q => look.mem(rest, k, x, q))

# a name that one finds, but not in the first place, is in the rest
def look.rest(us: La.Uses(), +k: List<&2, Word(8n)>, +x: Lb.Use, e: {La.Look(us, k) == Some{x} : Maybe<&2, Lb.Use>}, h: {Lb.Uses.is_first(us, k) == False{} : Bool}) -> {La.Mem(Lb.Uses.rest(us), k) == True{} : Bool}:
  match us:
    case Nil{}:
      K.none.some(Lb.Use, {False{} == True{} : Bool}, x, e)
    case Con{Lb.Use{+j, +n}, +rest}:
      mem.next(j, k, La.Mem(Lb.Uses.names(rest), k), look.mem(Con{Lb.Use{j, n}, rest}, k, x, e), h)

def find.mem.if(c: Cmp, +j: List<&2, Word(8n)>, -m: Maybe<&2, List<&2, Word(8n)>>, -x: List<&2, Word(8n)>, -b: Bool, e: {Lb.Sorted.find.if(List<&2, Word(8n)>, c, j, u => m) == Some{x} : Maybe<&2, List<&2, Word(8n)>>},
  ih: {m == Some{x} : Maybe<&2, List<&2, Word(8n)>>} -> {b == True{} : Bool}) -> {Bool.or(Cmp.is_eq(c), b) == True{} : Bool}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      K.ff({b == True{} : Bool}, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, o => Maybe.is_some(&2, List<&2, Word(8n)>, o), None{}, Some{x}, e))
    case GT{}:
      ih(e)

def find.mem(ks: La.Names(), +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, e: {La.Find(ks, k) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}) -> {La.Mem(ks, k) == True{} : Bool}:
  match ks:
    case Nil{}:
      K.none.some(List<&2, Word(8n)>, {False{} == True{} : Bool}, x, e)
    case Con{+j, +rest}:
      find.mem.if(Lb.Name.cmp(k, j), j, La.Find(rest, k), x, La.Mem(rest, k), e, q => find.mem(rest, k, x, q))

# whether k is the first one with its bits
def Is(+ls: Lb.Labels, +k: List<&2, Word(8n)>) -> Bool:
  Lb.Uses.is_first(Lb.Labels.at(ls, La.Cell(k)), k)

def late.is.if(n: Nat, +os: La.Ops(), +k: List<&2, Word(8n)>, e: {La.Count(os, k) == n : Nat}, p: Pos(n), h: {Is(La.Run(os), k) == False{} : Bool}) -> {La.Late(La.Run(os), k) == True{} : Bool}:
  match n:
    case 0n:
      K.ft({La.Late(La.Run(os), k) == True{} : Bool}, p)
    case 1n++m:
      look.rest(Lb.Labels.at(La.Run(os), La.Cell(k)), k, Lb.Use{k, 1n+m}, Equal.trans(Maybe<&2, Lb.Use>, La.Look(Lb.Labels.at(La.Run(os), La.Cell(k)), k), La.Seen(k, La.Count(os, k)), Some{Lb.Use{k, 1n+m}}, La.at.find(os, k),
        Equal.cong(Nat, Maybe<&2, Lb.Use>, i => La.Seen(k, i), La.Count(os, k), 1n+m, e)), h)

# FACT: a name in use that is not the first one with its bits is one of the others
def late.is(+os: La.Ops(), +k: List<&2, Word(8n)>, p: Pos(La.Count(os, k)), h: {Is(La.Run(os), k) == False{} : Bool}) -> {La.Mem(Lb.Labels.others(La.Run(os)), k) == True{} : Bool}:
  find.mem(Lb.Labels.others(La.Run(os)), k, k, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, La.Find(Lb.Labels.others(La.Run(os)), k), La.Also(La.Late(La.Run(os), k), k, None{}), Some{k}, La.others.find(os, k),
    Equal.cong(Bool, Maybe<&2, List<&2, Word(8n)>>, b => La.Also(b, k, None{}), La.Late(La.Run(os), k), True{}, late.is.if(La.Count(os, k), os, k, {==}, p, h))))

def Few(+ls: Lb.Labels) -> Data:
  {N.fits(23n, Len(Lb.Labels.others(ls))) == True{} : Bool}

def at.fits(+ks: La.Names(), +k: List<&2, Word(8n)>, h: {La.Mem(ks, k) == True{} : Bool}, f: {N.fits(23n, Len(ks)) == True{} : Bool}) -> {N.fits(23n, At(ks, k)) == True{} : Bool}:
  N.fits.le(23n, At(ks, k), Len(ks), K.lt.weak(At(ks, k), Len(ks), at.low(ks, k, h)), f)

# the number of k when b says whether it is the first one
def Number(b: Bool, +ls: Lb.Labels, +k: List<&2, Word(8n)>) -> U32:
  Lb.Label.index.if(b, Ln.First(Nm.Name.hash(k)), u => Lb.Label.index(Lb.Labels.others(ls), k, 0))

def second.is(+ls: Lb.Labels, +k: List<&2, Word(8n)>, h: {La.Mem(Lb.Labels.others(ls), k) == True{} : Bool}) -> {Lb.Label.index(Lb.Labels.others(ls), k, 0) == Ln.Second(At(Lb.Labels.others(ls), k)) : U32}:
  index.is(Lb.Labels.others(ls), k, 0n, h)

def small.other(b: Bool, +ls: Lb.Labels, +k: List<&2, Word(8n)>, +f: Few(ls), +e: {La.Mem(Lb.Labels.others(ls), k) == b : Bool}) -> {U32.is_lt(Lb.Label.index(Lb.Labels.others(ls), k, 0), 33554431) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(U32, Lb.Label.index(Lb.Labels.others(ls), k, 0), Ln.Second(At(Lb.Labels.others(ls), k)), second.is(ls, k, e)) : {U32.is_lt(_, 33554431) == True{} : Bool}
      Ln.second.small(At(Lb.Labels.others(ls), k), at.fits(Lb.Labels.others(ls), k, e, f))
    case False{}:
      %Equal.sym(U32, Lb.Label.index(Lb.Labels.others(ls), k, 0), 0, index.none(Lb.Labels.others(ls), k, 0, e)) : {U32.is_lt(_, 33554431) == True{} : Bool}
      {==}

def small.if(b: Bool, +ls: Lb.Labels, +k: List<&2, Word(8n)>, +f: Few(ls)) -> {U32.is_lt(Number(b, ls, k), 33554431) == True{} : Bool}:
  match b:
    case True{}:
      Ln.first.small(Nm.Name.hash(k))
    case False{}:
      small.other(La.Mem(Lb.Labels.others(ls), k), ls, k, f, {==})

def flat.other(b: Bool, +ls: Lb.Labels, +k: List<&2, Word(8n)>, +f: Few(ls), +e: {La.Mem(Lb.Labels.others(ls), k) == b : Bool}) -> {U32.is_lt(Lb.Label.index(Lb.Labels.others(ls), k, 0), 16777216) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(U32, Lb.Label.index(Lb.Labels.others(ls), k, 0), Ln.Second(At(Lb.Labels.others(ls), k)), second.is(ls, k, e)) : {U32.is_lt(_, 16777216) == True{} : Bool}
      Ln.second.flat(At(Lb.Labels.others(ls), k), at.fits(Lb.Labels.others(ls), k, e, f))
    case False{}:
      %Equal.sym(U32, Lb.Label.index(Lb.Labels.others(ls), k, 0), 0, index.none(Lb.Labels.others(ls), k, 0, e)) : {U32.is_lt(_, 16777216) == True{} : Bool}
      {==}

def flat.if(b: Bool, +ls: Lb.Labels, +k: List<&2, Word(8n)>, +f: Few(ls)) -> {U32.is_lt(Number(b, ls, k), 16777216) == True{} : Bool}:
  match b:
    case True{}:
      Ln.first.flat(Nm.Name.hash(k))
    case False{}:
      flat.other(La.Mem(Lb.Labels.others(ls), k), ls, k, f, {==})

def big.other(+os: La.Ops(), +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), +h: {La.Mem(Lb.Labels.others(La.Run(os)), k) == True{} : Bool}) -> {U32.is_le(66, Lb.Label.index(Lb.Labels.others(La.Run(os)), k, 0)) == True{} : Bool}:
  %Equal.sym(U32, Lb.Label.index(Lb.Labels.others(La.Run(os)), k, 0), Ln.Second(At(Lb.Labels.others(La.Run(os)), k)), second.is(La.Run(os), k, h)) : {U32.is_le(66, _) == True{} : Bool}
  Ln.second.big(At(Lb.Labels.others(La.Run(os)), k), at.fits(Lb.Labels.others(La.Run(os)), k, h, f))

def big.if(b: Bool, +os: La.Ops(), +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), p: Pos(La.Count(os, k)), e: {Is(La.Run(os), k) == b : Bool}) -> {U32.is_le(66, Number(b, La.Run(os), k)) == True{} : Bool}:
  match b:
    case True{}:
      Ln.first.big(Nm.Name.hash(k))
    case False{}:
      big.other(os, k, f, late.is(os, k, p, e))

def first.same(us: La.Uses(), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: {Lb.Uses.is_first(us, j) == True{} : Bool}, g: {Lb.Uses.is_first(us, k) == True{} : Bool}) -> {j == k : List<&2, Word(8n)>}:
  match us:
    case Nil{}:
      K.ff({j == k : List<&2, Word(8n)>}, h)
    case Con{Lb.Use{+i, _}, _}:
      Equal.trans(List<&2, Word(8n)>, j, i, k, Equal.sym(List<&2, Word(8n)>, i, j, Np.name.eq(i, j, h)), Np.name.eq(i, k, g))

def second.same(+ks: La.Names(), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +f: {N.fits(23n, Len(ks)) == True{} : Bool}, +hj: {La.Mem(ks, j) == True{} : Bool}, +hk: {La.Mem(ks, k) == True{} : Bool}, e: {Ln.Second(At(ks, j)) == Ln.Second(At(ks, k)) : U32}) -> {j == k : List<&2, Word(8n)>}:
  K.some.inj(List<&2, Word(8n)>, j, k, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Some{j}, List.get(&2, List<&2, Word(8n)>, ks, At(ks, j)), Some{k}, Equal.sym(Maybe<&2, List<&2, Word(8n)>>, List.get(&2, List<&2, Word(8n)>, ks, At(ks, j)), Some{j}, at.get(ks, j, hj)),
    (%Equal.sym(Nat, At(ks, j), At(ks, k), Ln.second.inj(At(ks, j), At(ks, k), at.fits(ks, j, hj, f), at.fits(ks, k, hk, f), e)) : {List.get(&2, List<&2, Word(8n)>, ks, _) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}; at.get(ks, k, hk))))

# the number of one of the others is not that of a first one
def mixed(-G: Type, +os: La.Ops(), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), +hj: {La.Mem(Lb.Labels.others(La.Run(os)), j) == True{} : Bool}, e: {Lb.Label.index(Lb.Labels.others(La.Run(os)), j, 0) == Ln.First(Nm.Name.hash(k)) : U32}) -> G:
  Ln.second.first(G, At(Lb.Labels.others(La.Run(os)), j), Nm.Name.hash(k), at.fits(Lb.Labels.others(La.Run(os)), j, hj, f),
    Equal.trans(U32, Ln.Second(At(Lb.Labels.others(La.Run(os)), j)), Lb.Label.index(Lb.Labels.others(La.Run(os)), j, 0), Ln.First(Nm.Name.hash(k)),
      Equal.sym(U32, Lb.Label.index(Lb.Labels.others(La.Run(os)), j, 0), Ln.Second(At(Lb.Labels.others(La.Run(os)), j)), second.is(La.Run(os), j, hj)), e))

def two.others(+os: La.Ops(), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), +hj: {La.Mem(Lb.Labels.others(La.Run(os)), j) == True{} : Bool}, +hk: {La.Mem(Lb.Labels.others(La.Run(os)), k) == True{} : Bool},
  e: {Lb.Label.index(Lb.Labels.others(La.Run(os)), j, 0) == Lb.Label.index(Lb.Labels.others(La.Run(os)), k, 0) : U32}) -> {j == k : List<&2, Word(8n)>}:
  +ks = Lb.Labels.others(La.Run(os))
  second.same(ks, j, k, f, hj, hk, Equal.trans(U32, Ln.Second(At(ks, j)), Lb.Label.index(ks, j, 0), Ln.Second(At(ks, k)), Equal.sym(U32, Lb.Label.index(ks, j, 0), Ln.Second(At(ks, j)), second.is(La.Run(os), j, hj)),
    Equal.trans(U32, Lb.Label.index(ks, j, 0), Lb.Label.index(ks, k, 0), Ln.Second(At(ks, k)), e, second.is(La.Run(os), k, hk))))

def two.if(b: Bool, c: Bool, +os: La.Ops(), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), pj: Pos(La.Count(os, j)), pk: Pos(La.Count(os, k)), ej: {Is(La.Run(os), j) == b : Bool}, ek: {Is(La.Run(os), k) == c : Bool},
  e: {Number(b, La.Run(os), j) == Number(c, La.Run(os), k) : U32}) -> {j == k : List<&2, Word(8n)>}:
  match b c:
    case True{} True{}:
      first.same(Lb.Labels.at(La.Run(os), La.Cell(k)), j, k, (%Ln.first.inj(Nm.Name.hash(j), Nm.Name.hash(k), e) : {Lb.Uses.is_first(Lb.Labels.at(La.Run(os), _), j) == True{} : Bool}; ej), ek)
    case True{} False{}:
      mixed({j == k : List<&2, Word(8n)>}, os, k, j, f, late.is(os, k, pk, ek), Equal.sym(U32, Ln.First(Nm.Name.hash(j)), Lb.Label.index(Lb.Labels.others(La.Run(os)), k, 0), e))
    case False{} True{}:
      mixed({j == k : List<&2, Word(8n)>}, os, j, k, f, late.is(os, j, pj, ej), e)
    case False{} False{}:
      two.others(os, j, k, f, late.is(os, j, pj, ej), late.is(os, k, pk, ek), e)

# Labels in use
# -------------
#
# os: the uses that came and went. Few: fewer than 2^23 labels are not the first ones with their bits

def Num(+os: La.Ops(), +k: List<&2, Word(8n)>) -> U32:
  Lb.Label.number(Nm.Name.hash(k), k, La.Run(os))

# LAW: the number of a label depends on which labels are in use, and not on the order in which they came
def number.same(+a: La.Ops(), +b: La.Ops(), +k: List<&2, Word(8n)>, +g: La.Agree(a, b)) -> {Num(a, k) == Num(b, k) : U32}:
  %Equal.sym(List<&2, Lb.Use>, Lb.Labels.at(La.Run(a), La.Cell(k)), Lb.Labels.at(La.Run(b), La.Cell(k)), La.at.same(a, b, La.Cell(k), g)) :
    {Lb.Label.index.if(Lb.Uses.is_first(_, k), Ln.First(Nm.Name.hash(k)), u => Lb.Label.index(Lb.Labels.others(La.Run(a)), k, 0)) == Num(b, k) : U32}
  %Equal.sym(La.Names(), Lb.Labels.others(La.Run(a)), Lb.Labels.others(La.Run(b)), La.others.same(a, b, g)) :
    {Lb.Label.index.if(Lb.Uses.is_first(Lb.Labels.at(La.Run(b), La.Cell(k)), k), Ln.First(Nm.Name.hash(k)), u => Lb.Label.index(_, k, 0)) == Num(b, k) : U32}
  {==}

# LAW: it is less than 2^24
def number.flat(+os: La.Ops(), +k: List<&2, Word(8n)>, +f: Few(La.Run(os))) -> {U32.is_lt(Num(os, k), 16777216) == True{} : Bool}:
  flat.if(Is(La.Run(os), k), La.Run(os), k, f)

# LAW: and is not one of the first 66, when the label is in use
def number.big(+os: La.Ops(), +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), p: Pos(La.Count(os, k))) -> {U32.is_le(66, Num(os, k)) == True{} : Bool}:
  big.if(Is(La.Run(os), k), os, k, f, p, {==})

# LAW: two labels in use have two numbers
def number.two(+os: La.Ops(), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), pj: Pos(La.Count(os, j)), pk: Pos(La.Count(os, k)), e: {Num(os, j) == Num(os, k) : U32}) -> {j == k : List<&2, Word(8n)>}:
  two.if(Is(La.Run(os), j), Is(La.Run(os), k), os, j, k, f, pj, pk, {==}, {==}, e)

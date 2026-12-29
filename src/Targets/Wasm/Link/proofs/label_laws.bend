# Link: the laws on the numbers of labels
# =======================================
#
# A label in use is the first one with its bits, and has the number 2^22 + these bits; or
# it is one of the others, and has the number 2^23 + its place there.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../../../shared/proofs/label_names.bend as O
import ./num_edit.bend as E
import ./num_labels.bend as La
import ./num_first.bend as Fi
import ../../../shared/proofs/label_nums.bend as Ln
import ../../../../Shared/proofs/order.bend as Ord1

# Names in use
# ------------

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

def cmp.same(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: {Sd.Name.is_eq(j, k) == True{} : Bool}) -> {Lk.Name.cmp(k, j) == EQ{} : Cmp}:
  %Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, h)) : {Lk.Name.cmp(k, _) == EQ{} : Cmp}
  O.name.refl(k)

def nodes.if(has: Bool, zero: Bool, +i: U32, +h: U32, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, -v: Maybe<&2, Ob.Place>, +a: Maybe<&2, Ob.Place>, +b: Maybe<&2, Ob.Place>, +lo: Nm.Trie<Ob.Place>, +hi: Nm.Trie<Ob.Place>,
  eh: {Nm.Node.has(i, j, h, k) == has : Bool}, e: {Maybe.is_some(&2, Ob.Place, Nm.Find.if(Ob.Place, has, zero, v, u => a, u => b)) == True{} : Bool},
  fa: {Maybe.is_some(&2, Ob.Place, a) == True{} : Bool} -> Pos(La.Nodes(lo, k)), fb: {Maybe.is_some(&2, Ob.Place, b) == True{} : Bool} -> Pos(La.Nodes(hi, k))) ->
  Pos(Nat.add(La.Nodes(hi, k), Nat.add(La.Nodes(lo, k), La.Pick(Lk.Name.cmp(k, j), 1n, 0n)))):
  match has zero:
    case True{} _:
      pos.r(La.Nodes(hi, k), Nat.add(La.Nodes(lo, k), La.Pick(Lk.Name.cmp(k, j), 1n, 0n)), pos.r(La.Nodes(lo, k), La.Pick(Lk.Name.cmp(k, j), 1n, 0n),
        (%Equal.sym(Cmp, Lk.Name.cmp(k, j), EQ{}, cmp.same(j, k, Np.same.t(U32.is_eq(i, h), j, k, eh))) : Pos(La.Pick(_, 1n, 0n)); {==})))
    case False{} True{}:
      pos.r(La.Nodes(hi, k), Nat.add(La.Nodes(lo, k), La.Pick(Lk.Name.cmp(k, j), 1n, 0n)), pos.l(La.Nodes(lo, k), La.Pick(Lk.Name.cmp(k, j), 1n, 0n), fa(e)))
    case False{} False{}:
      pos.l(La.Nodes(hi, k), Nat.add(La.Nodes(lo, k), La.Pick(Lk.Name.cmp(k, j), 1n, 0n)), fb(e))

# a name that one finds in a table has a node there
def nodes.find(t: Nm.Trie<Ob.Place>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, e: {Maybe.is_some(&2, Ob.Place, Nm.Trie.find(Ob.Place, t, b, h, k)) == True{} : Bool}) -> Pos(La.Nodes(t, k)):
  match t:
    case Nm.Trie.empty{}:
      K.ff(Pos(0n), e)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      nodes.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, h, k, j, v, Nm.Trie.find(Ob.Place, lo, U32.shr(b), h, k), Nm.Trie.find(Ob.Place, hi, U32.shr(b), h, k), lo, hi, {==}, e,
        q => nodes.find(lo, U32.shr(b), h, k, q), q => nodes.find(hi, U32.shr(b), h, k, q))

def more.pos(+t: Nm.Trie<Ob.Place>, +r: La.Ops(), +k: List<&2, Word(8n)>, h: Pos(Nat.add(La.Nodes(t, k), La.Count(r, k)))) -> Pos(La.Count(La.More(t, r), k)):
  %Equal.sym(Nat, La.Count(La.More(t, r), k), Nat.add(La.Nodes(t, k), La.Count(r, k)), La.count.more(t, r, k)) : Pos(_)
  h

# more parts keep a name in use
def parts.keep(ps: List<&2, Nb.Part>, +r: La.Ops(), +k: List<&2, Word(8n)>, h: Pos(La.Count(r, k))) -> Pos(La.Count(Fi.Parts.ops(ps, r), k)):
  match ps:
    case Nil{}:
      h
    case Con{Nb.Part{_, +o}, +rest}:
      parts.keep(rest, La.More(Lk.Obj.labels(o), r), k, more.pos(Lk.Obj.labels(o), r, k, pos.r(La.Nodes(Lk.Obj.labels(o), k), La.Count(r, k), h)))

def Uses(+o: Ob.Obj, +k: List<&2, Word(8n)>) -> Data:
  {Nb.Obj.uses(o, k) == True{} : Bool}

def uses.pos(+o: Ob.Obj, +k: List<&2, Word(8n)>, h: Uses(o, k)) -> Pos(La.Nodes(Lk.Obj.labels(o), k)):
  nodes.find(Lk.Obj.labels(o), Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(Ob.Place, m => {Maybe.is_some(&2, Ob.Place, m) == True{} : Bool}, k, Lk.Obj.labels(o), h))

def used.if(it: Bool, +q: Ob.Obj, +o: Ob.Obj, +m: Maybe<&2, Ob.Obj>, +k: List<&2, Word(8n)>, +r: La.Ops(), +rest: List<&2, Nb.Part>, e: {Nb.Parts.find.if(it, q, u => m) == Some{o} : Maybe<&2, Ob.Obj>}, h: Uses(o, k),
  ih: {m == Some{o} : Maybe<&2, Ob.Obj>} -> Uses(o, k) -> Pos(La.Count(Fi.Parts.ops(rest, La.More(Lk.Obj.labels(q), r)), k))) -> Pos(La.Count(Fi.Parts.ops(rest, La.More(Lk.Obj.labels(q), r)), k)):
  match it:
    case True{}:
      parts.keep(rest, La.More(Lk.Obj.labels(q), r), k, more.pos(Lk.Obj.labels(q), r, k, pos.l(La.Nodes(Lk.Obj.labels(q), k), La.Count(r, k), uses.pos(q, k,
        (%Equal.sym(Ob.Obj, q, o, K.some.inj(Ob.Obj, q, o, e)) : Uses(_, k); h)))))
    case False{}:
      ih(e, h)

# a label of one of the parts is in use
def used.parts(ps: List<&2, Nb.Part>, +r: La.Ops(), +i: Nt.Home, +o: Ob.Obj, +k: List<&2, Word(8n)>, e: {Nb.Parts.find(ps, i) == Some{o} : Maybe<&2, Ob.Obj>}, h: Uses(o, k)) -> Pos(La.Count(Fi.Parts.ops(ps, r), k)):
  match ps:
    case Nil{}:
      K.none.some(Ob.Obj, Pos(La.Count(r, k)), o, e)
    case Con{Nb.Part{+j, +q}, +rest}:
      used.if(Nb.Home.is_eq(i, j), q, o, Nb.Parts.find(rest, i), k, r, rest, e, h, a => b => used.parts(rest, La.More(Lk.Obj.labels(q), r), i, o, k, a, b))

def used.first(it: Bool, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +i: Nt.Home, +o: Ob.Obj, +k: List<&2, Word(8n)>, e: {Nb.Parts.find.if(it, rt, u => Nb.Parts.find(ps, i)) == Some{o} : Maybe<&2, Ob.Obj>}, h: Uses(o, k)) -> Pos(La.Count(Fi.Program.ops(rt, ps), k)):
  match it:
    case True{}:
      more.pos(Lk.Obj.labels(rt), Fi.Parts.ops(ps, Nil{}), k, pos.l(La.Nodes(Lk.Obj.labels(rt), k), La.Count(Fi.Parts.ops(ps, Nil{}), k), uses.pos(rt, k, (%Equal.sym(Ob.Obj, rt, o, K.some.inj(Ob.Obj, rt, o, e)) : Uses(_, k); h))))
    case False{}:
      more.pos(Lk.Obj.labels(rt), Fi.Parts.ops(ps, Nil{}), k, pos.r(La.Nodes(Lk.Obj.labels(rt), k), La.Count(Fi.Parts.ops(ps, Nil{}), k), used.parts(ps, Nil{}, i, o, k, e, h)))

# FACT: a label that an object of the program uses is in use
def used(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +i: Nt.Home, +o: Ob.Obj, +k: List<&2, Word(8n)>, e: {Nb.Parts.find(Con{Nb.Part{Nt.Home.rt{}, rt}, ps}, i) == Some{o} : Maybe<&2, Ob.Obj>}, h: Uses(o, k)) -> Pos(La.Count(Fi.Program.ops(rt, ps), k)):
  used.first(Nb.Home.is_eq(i, Nt.Home.rt{}), rt, ps, i, o, k, e, h)

# Where a name is
# ---------------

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

def same.names(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> {Sd.Name.is_eq(j, k) == Cmp.is_eq(Lk.Name.cmp(k, j)) : Bool}:
  same.if(Sd.Name.is_eq(j, k), Cmp.is_eq(Lk.Name.cmp(k, j)),
    h => Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Lk.Name.cmp(k, j), EQ{}, cmp.same(j, k, h)),
    h => (%O.name.eq(k, j, E.is.eq(Lk.Name.cmp(k, j), h)) : {Sd.Name.is_eq(_, k) == True{} : Bool}; Np.name.refl(k)))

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

def index.if(b: Bool, +n: Nat, +m: Nat, -r: U32, ih: {b == False{} : Bool} -> {r == U32.or(8388608, U32.from_nat(1n+Nat.add(n, m))) : U32}) -> {Lk.Label.index.if(b, U32.or(8388608, U32.from_nat(n)), u => r) == U32.or(8388608, U32.from_nat(Nat.add(n, Skip(b, m)))) : U32}:
  match b:
    case True{}:
      Equal.cong(Nat, U32, x => U32.or(8388608, U32.from_nat(x)), n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)))
    case False{}:
      %Equal.sym(Nat, Nat.add(n, 1n+m), 1n+Nat.add(n, m), K.add.succ(n, m)) : {r == U32.or(8388608, U32.from_nat(_)) : U32}
      ih({==})

def mem.next(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, -b: Bool, h: {Bool.or(Cmp.is_eq(Lk.Name.cmp(k, j)), b) == True{} : Bool}, e: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {b == True{} : Bool}:
  (%Equal.trans(Bool, Cmp.is_eq(Lk.Name.cmp(k, j)), Sd.Name.is_eq(j, k), False{}, Equal.sym(Bool, Sd.Name.is_eq(j, k), Cmp.is_eq(Lk.Name.cmp(k, j)), same.names(j, k)), e) : {Bool.or(_, b) == True{} : Bool}; h)

# FACT: a name of ks is counted by its place
def index.is(ks: La.Names(), +k: List<&2, Word(8n)>, +n: Nat, h: {La.Mem(ks, k) == True{} : Bool}) -> {Lk.Label.index(ks, k, U32.from_nat(n)) == U32.or(8388608, U32.from_nat(Nat.add(n, At(ks, k)))) : U32}:
  match ks:
    case Nil{}:
      K.ff({0 == U32.or(8388608, U32.from_nat(Nat.add(n, 0n))) : U32}, h)
    case Con{+j, +rest}:
      index.if(Sd.Name.is_eq(j, k), n, At(rest, k), Lk.Label.index(rest, k, U32.from_nat(1n+n)), e => index.is(rest, k, 1n+n, mem.next(j, k, La.Mem(rest, k), h, e)))

def or.none(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case True{}:
      K.ft(K.P2({True{} == False{} : Bool}, {b == False{} : Bool}), h)
    case False{}:
      ({==}, h)

def index.no(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, -i: U32, -r: U32, -b: Bool, h: K.P2({Cmp.is_eq(Lk.Name.cmp(k, j)) == False{} : Bool}, {b == False{} : Bool}), ih: {b == False{} : Bool} -> {r == 0 : U32}) -> {Lk.Label.index.if(Sd.Name.is_eq(j, k), i, u => r) == 0 : U32}:
  (a, c) = h
  %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, Equal.trans(Bool, Sd.Name.is_eq(j, k), Cmp.is_eq(Lk.Name.cmp(k, j)), False{}, same.names(j, k), a)) : {Lk.Label.index.if(_, i, u => r) == 0 : U32}
  ih(c)

# another name has the number 0
def index.none(ks: La.Names(), +k: List<&2, Word(8n)>, +i: U32, h: {La.Mem(ks, k) == False{} : Bool}) -> {Lk.Label.index(ks, k, i) == 0 : U32}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      index.no(j, k, U32.or(8388608, i), Lk.Label.index(rest, k, U32.inc(i)), La.Mem(rest, k), or.none(Cmp.is_eq(Lk.Name.cmp(k, j)), La.Mem(rest, k), h), q => index.none(rest, k, U32.inc(i), q))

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

# The first one, or one of the others
# -----------------------------------

def look.mem.if(c: Cmp, +j: Lk.Use, -m: Maybe<&2, Lk.Use>, -x: Lk.Use, -b: Bool, e: {Lk.Sorted.find.if(Lk.Use, c, j, u => m) == Some{x} : Maybe<&2, Lk.Use>}, ih: {m == Some{x} : Maybe<&2, Lk.Use>} -> {b == True{} : Bool}) -> {Bool.or(Cmp.is_eq(c), b) == True{} : Bool}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      K.ff({b == True{} : Bool}, Equal.cong(Maybe<&2, Lk.Use>, Bool, o => Maybe.is_some(&2, Lk.Use, o), None{}, Some{x}, e))
    case GT{}:
      ih(e)

def look.mem(us: La.Uses(), +k: List<&2, Word(8n)>, +x: Lk.Use, e: {La.Look(us, k) == Some{x} : Maybe<&2, Lk.Use>}) -> {La.Mem(Lk.Uses.names(us), k) == True{} : Bool}:
  match us:
    case Nil{}:
      K.none.some(Lk.Use, {False{} == True{} : Bool}, x, e)
    case Con{Lk.Use{+j, +n}, +rest}:
      look.mem.if(Lk.Name.cmp(k, j), Lk.Use{j, n}, La.Look(rest, k), x, La.Mem(Lk.Uses.names(rest), k), e, q => look.mem(rest, k, x, q))

# a name that one finds, but not in the first place, is in the rest
def look.rest(us: La.Uses(), +k: List<&2, Word(8n)>, +x: Lk.Use, e: {La.Look(us, k) == Some{x} : Maybe<&2, Lk.Use>}, h: {Lk.Uses.is_first(us, k) == False{} : Bool}) -> {La.Mem(Lk.Uses.rest(us), k) == True{} : Bool}:
  match us:
    case Nil{}:
      K.none.some(Lk.Use, {False{} == True{} : Bool}, x, e)
    case Con{Lk.Use{+j, +n}, +rest}:
      mem.next(j, k, La.Mem(Lk.Uses.names(rest), k), look.mem(Con{Lk.Use{j, n}, rest}, k, x, e), h)

def find.mem.if(c: Cmp, +j: List<&2, Word(8n)>, -m: Maybe<&2, List<&2, Word(8n)>>, -x: List<&2, Word(8n)>, -b: Bool, e: {Lk.Sorted.find.if(List<&2, Word(8n)>, c, j, u => m) == Some{x} : Maybe<&2, List<&2, Word(8n)>>},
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
      find.mem.if(Lk.Name.cmp(k, j), j, La.Find(rest, k), x, La.Mem(rest, k), e, q => find.mem(rest, k, x, q))

# whether k is the first one with its bits
def Is(+ls: Lk.Labels, +k: List<&2, Word(8n)>) -> Bool:
  Lk.Uses.is_first(Lk.Labels.at(ls, La.Cell(k)), k)

def late.is.if(n: Nat, +os: La.Ops(), +k: List<&2, Word(8n)>, e: {La.Count(os, k) == n : Nat}, p: Pos(n), h: {Is(La.Run(os), k) == False{} : Bool}) -> {La.Late(La.Run(os), k) == True{} : Bool}:
  match n:
    case 0n:
      K.ft({La.Late(La.Run(os), k) == True{} : Bool}, p)
    case 1n++m:
      look.rest(Lk.Labels.at(La.Run(os), La.Cell(k)), k, Lk.Use{k, 1n+m}, Equal.trans(Maybe<&2, Lk.Use>, La.Look(Lk.Labels.at(La.Run(os), La.Cell(k)), k), La.Seen(k, La.Count(os, k)), Some{Lk.Use{k, 1n+m}}, La.at.find(os, k),
        Equal.cong(Nat, Maybe<&2, Lk.Use>, i => La.Seen(k, i), La.Count(os, k), 1n+m, e)), h)

# FACT: a name in use that is not the first one with its bits is one of the others
def late.is(+os: La.Ops(), +k: List<&2, Word(8n)>, p: Pos(La.Count(os, k)), h: {Is(La.Run(os), k) == False{} : Bool}) -> {La.Mem(Lk.Labels.others(La.Run(os)), k) == True{} : Bool}:
  find.mem(Lk.Labels.others(La.Run(os)), k, k, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, La.Find(Lk.Labels.others(La.Run(os)), k), La.Also(La.Late(La.Run(os), k), k, None{}), Some{k}, La.others.find(os, k),
    Equal.cong(Bool, Maybe<&2, List<&2, Word(8n)>>, b => La.Also(b, k, None{}), La.Late(La.Run(os), k), True{}, late.is.if(La.Count(os, k), os, k, {==}, p, h))))

def Few(+ls: Lk.Labels) -> Data:
  {N.fits(23n, Len(Lk.Labels.others(ls))) == True{} : Bool}

def at.fits(+ks: La.Names(), +k: List<&2, Word(8n)>, h: {La.Mem(ks, k) == True{} : Bool}, f: {N.fits(23n, Len(ks)) == True{} : Bool}) -> {N.fits(23n, At(ks, k)) == True{} : Bool}:
  N.fits.le(23n, At(ks, k), Len(ks), K.lt.weak(At(ks, k), Len(ks), at.low(ks, k, h)), f)

# the number of k when b says whether it is the first one
def Number(b: Bool, +ls: Lk.Labels, +k: List<&2, Word(8n)>) -> U32:
  Lk.Label.index.if(b, Ln.First(Nm.Name.hash(k)), u => Lk.Label.index(Lk.Labels.others(ls), k, 0))

def second.is(+ls: Lk.Labels, +k: List<&2, Word(8n)>, h: {La.Mem(Lk.Labels.others(ls), k) == True{} : Bool}) -> {Lk.Label.index(Lk.Labels.others(ls), k, 0) == Ln.Second(At(Lk.Labels.others(ls), k)) : U32}:
  index.is(Lk.Labels.others(ls), k, 0n, h)

# Small
# -----

def small.other(b: Bool, +ls: Lk.Labels, +k: List<&2, Word(8n)>, +f: Few(ls), +e: {La.Mem(Lk.Labels.others(ls), k) == b : Bool}) -> {U32.is_lt(Lk.Label.index(Lk.Labels.others(ls), k, 0), 33554431) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(U32, Lk.Label.index(Lk.Labels.others(ls), k, 0), Ln.Second(At(Lk.Labels.others(ls), k)), second.is(ls, k, e)) : {U32.is_lt(_, 33554431) == True{} : Bool}
      Ln.second.small(At(Lk.Labels.others(ls), k), at.fits(Lk.Labels.others(ls), k, e, f))
    case False{}:
      %Equal.sym(U32, Lk.Label.index(Lk.Labels.others(ls), k, 0), 0, index.none(Lk.Labels.others(ls), k, 0, e)) : {U32.is_lt(_, 33554431) == True{} : Bool}
      {==}

def small.if(b: Bool, +ls: Lk.Labels, +k: List<&2, Word(8n)>, +f: Few(ls)) -> {U32.is_lt(Number(b, ls, k), 33554431) == True{} : Bool}:
  match b:
    case True{}:
      Ln.first.small(Nm.Name.hash(k))
    case False{}:
      small.other(La.Mem(Lk.Labels.others(ls), k), ls, k, f, {==})

# Not one of a flat array
# -----------------------

def flat.other(b: Bool, +ls: Lk.Labels, +k: List<&2, Word(8n)>, +f: Few(ls), +e: {La.Mem(Lk.Labels.others(ls), k) == b : Bool}) -> {U32.is_lt(Lk.Label.index(Lk.Labels.others(ls), k, 0), 16777216) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(U32, Lk.Label.index(Lk.Labels.others(ls), k, 0), Ln.Second(At(Lk.Labels.others(ls), k)), second.is(ls, k, e)) : {U32.is_lt(_, 16777216) == True{} : Bool}
      Ln.second.flat(At(Lk.Labels.others(ls), k), at.fits(Lk.Labels.others(ls), k, e, f))
    case False{}:
      %Equal.sym(U32, Lk.Label.index(Lk.Labels.others(ls), k, 0), 0, index.none(Lk.Labels.others(ls), k, 0, e)) : {U32.is_lt(_, 16777216) == True{} : Bool}
      {==}

def flat.if(b: Bool, +ls: Lk.Labels, +k: List<&2, Word(8n)>, +f: Few(ls)) -> {U32.is_lt(Number(b, ls, k), 16777216) == True{} : Bool}:
  match b:
    case True{}:
      Ln.first.flat(Nm.Name.hash(k))
    case False{}:
      flat.other(La.Mem(Lk.Labels.others(ls), k), ls, k, f, {==})

# Not one of the runtime's
# ------------------------

def big.other(+os: La.Ops(), +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), +h: {La.Mem(Lk.Labels.others(La.Run(os)), k) == True{} : Bool}) -> {U32.is_le(64, Lk.Label.index(Lk.Labels.others(La.Run(os)), k, 0)) == True{} : Bool}:
  %Equal.sym(U32, Lk.Label.index(Lk.Labels.others(La.Run(os)), k, 0), Ln.Second(At(Lk.Labels.others(La.Run(os)), k)), second.is(La.Run(os), k, h)) : {U32.is_le(64, _) == True{} : Bool}
  Ord1.le.trans(64, 66, Ln.Second(At(Lk.Labels.others(La.Run(os)), k)), {==}, Ln.second.big(At(Lk.Labels.others(La.Run(os)), k), at.fits(Lk.Labels.others(La.Run(os)), k, h, f)))

def big.if(b: Bool, +os: La.Ops(), +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), p: Pos(La.Count(os, k)), e: {Is(La.Run(os), k) == b : Bool}) -> {U32.is_le(64, Number(b, La.Run(os), k)) == True{} : Bool}:
  match b:
    case True{}:
      Ord1.le.trans(64, 66, Ln.First(Nm.Name.hash(k)), {==}, Ln.first.big(Nm.Name.hash(k)))
    case False{}:
      big.other(os, k, f, late.is(os, k, p, e))

# No number twice
# ---------------

def first.same(us: La.Uses(), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: {Lk.Uses.is_first(us, j) == True{} : Bool}, g: {Lk.Uses.is_first(us, k) == True{} : Bool}) -> {j == k : List<&2, Word(8n)>}:
  match us:
    case Nil{}:
      K.ff({j == k : List<&2, Word(8n)>}, h)
    case Con{Lk.Use{+i, _}, _}:
      Equal.trans(List<&2, Word(8n)>, j, i, k, Equal.sym(List<&2, Word(8n)>, i, j, Np.name.eq(i, j, h)), Np.name.eq(i, k, g))

def second.same(+ks: La.Names(), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +f: {N.fits(23n, Len(ks)) == True{} : Bool}, +hj: {La.Mem(ks, j) == True{} : Bool}, +hk: {La.Mem(ks, k) == True{} : Bool}, e: {Ln.Second(At(ks, j)) == Ln.Second(At(ks, k)) : U32}) -> {j == k : List<&2, Word(8n)>}:
  K.some.inj(List<&2, Word(8n)>, j, k, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Some{j}, List.get(&2, List<&2, Word(8n)>, ks, At(ks, j)), Some{k}, Equal.sym(Maybe<&2, List<&2, Word(8n)>>, List.get(&2, List<&2, Word(8n)>, ks, At(ks, j)), Some{j}, at.get(ks, j, hj)),
    (%Equal.sym(Nat, At(ks, j), At(ks, k), Ln.second.inj(At(ks, j), At(ks, k), at.fits(ks, j, hj, f), at.fits(ks, k, hk, f), e)) : {List.get(&2, List<&2, Word(8n)>, ks, _) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}; at.get(ks, k, hk))))

# the number of one of the others is not that of a first one
def mixed(-G: Type, +os: La.Ops(), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), +hj: {La.Mem(Lk.Labels.others(La.Run(os)), j) == True{} : Bool}, e: {Lk.Label.index(Lk.Labels.others(La.Run(os)), j, 0) == Ln.First(Nm.Name.hash(k)) : U32}) -> G:
  Ln.second.first(G, At(Lk.Labels.others(La.Run(os)), j), Nm.Name.hash(k), at.fits(Lk.Labels.others(La.Run(os)), j, hj, f),
    Equal.trans(U32, Ln.Second(At(Lk.Labels.others(La.Run(os)), j)), Lk.Label.index(Lk.Labels.others(La.Run(os)), j, 0), Ln.First(Nm.Name.hash(k)),
      Equal.sym(U32, Lk.Label.index(Lk.Labels.others(La.Run(os)), j, 0), Ln.Second(At(Lk.Labels.others(La.Run(os)), j)), second.is(La.Run(os), j, hj)), e))

def two.others(+os: La.Ops(), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), +hj: {La.Mem(Lk.Labels.others(La.Run(os)), j) == True{} : Bool}, +hk: {La.Mem(Lk.Labels.others(La.Run(os)), k) == True{} : Bool},
  e: {Lk.Label.index(Lk.Labels.others(La.Run(os)), j, 0) == Lk.Label.index(Lk.Labels.others(La.Run(os)), k, 0) : U32}) -> {j == k : List<&2, Word(8n)>}:
  +ks = Lk.Labels.others(La.Run(os))
  second.same(ks, j, k, f, hj, hk, Equal.trans(U32, Ln.Second(At(ks, j)), Lk.Label.index(ks, j, 0), Ln.Second(At(ks, k)), Equal.sym(U32, Lk.Label.index(ks, j, 0), Ln.Second(At(ks, j)), second.is(La.Run(os), j, hj)),
    Equal.trans(U32, Lk.Label.index(ks, j, 0), Lk.Label.index(ks, k, 0), Ln.Second(At(ks, k)), e, second.is(La.Run(os), k, hk))))

def two.if(b: Bool, c: Bool, +os: La.Ops(), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), pj: Pos(La.Count(os, j)), pk: Pos(La.Count(os, k)), ej: {Is(La.Run(os), j) == b : Bool}, ek: {Is(La.Run(os), k) == c : Bool},
  e: {Number(b, La.Run(os), j) == Number(c, La.Run(os), k) : U32}) -> {j == k : List<&2, Word(8n)>}:
  match b c:
    case True{} True{}:
      first.same(Lk.Labels.at(La.Run(os), La.Cell(k)), j, k, (%Ln.first.inj(Nm.Name.hash(j), Nm.Name.hash(k), e) : {Lk.Uses.is_first(Lk.Labels.at(La.Run(os), _), j) == True{} : Bool}; ej), ek)
    case True{} False{}:
      mixed({j == k : List<&2, Word(8n)>}, os, k, j, f, late.is(os, k, pk, ek), Equal.sym(U32, Ln.First(Nm.Name.hash(j)), Lk.Label.index(Lk.Labels.others(La.Run(os)), k, 0), e))
    case False{} True{}:
      mixed({j == k : List<&2, Word(8n)>}, os, j, k, f, late.is(os, j, pj, ej), e)
    case False{} False{}:
      two.others(os, j, k, f, late.is(os, j, pj, ej), late.is(os, k, pk, ek), e)

# The laws
# --------

def Kinds(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> Lk.Labels:
  Lk.Linked.labels(Nb.Parts.linked(rt, ps))

def few(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}) -> Few(Kinds(rt, ps)):
  Fi.fits.others(Nb.Parts.linked(rt, ps), fits)

def few.run(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}) -> Few(La.Run(Fi.Program.ops(rt, ps))):
  %Fi.first.labels(rt, ps) : Few(_)
  few(rt, ps, fits)

def Nb.a_label_has_a_small_number(rt, ps, new, fits, k):
  small.if(Is(Kinds(rt, ps), k), Kinds(rt, ps), k, few(rt, ps, fits))

def below(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}, +k: List<&2, Word(8n)>) -> {U32.is_lt(Nb.Num.label(Nb.Parts.linked(rt, ps), k), 16777216) == True{} : Bool}:
  flat.if(Is(Kinds(rt, ps), k), Kinds(rt, ps), k, few(rt, ps, fits))

def Nb.a_used_label_has_its_number(rt, ps, new, fits, h, o, k, there, uses):
  %Equal.sym(Lk.Labels, Kinds(rt, ps), La.Run(Fi.Program.ops(rt, ps)), Fi.first.labels(rt, ps)) : {U32.is_le(64, Lk.Label.number(Nm.Name.hash(k), k, _)) == True{} : Bool}
  big.if(Is(La.Run(Fi.Program.ops(rt, ps)), k), Fi.Program.ops(rt, ps), k, few.run(rt, ps, fits), used(rt, ps, h, o, k, there, uses), {==})

def Nb.two_labels_have_two_numbers(rt, ps, new, fits, h, i, o, p, j, k, has_h, has_i, uses_j, uses_k, same):
  two.if(Is(La.Run(Fi.Program.ops(rt, ps)), j), Is(La.Run(Fi.Program.ops(rt, ps)), k), Fi.Program.ops(rt, ps), j, k, few.run(rt, ps, fits), used(rt, ps, h, o, j, has_h, uses_j), used(rt, ps, i, p, k, has_i, uses_k), {==}, {==},
    (%Fi.first.labels(rt, ps) : {Lk.Label.number(Nm.Name.hash(j), j, _) == Lk.Label.number(Nm.Name.hash(k), k, _) : U32}; same))

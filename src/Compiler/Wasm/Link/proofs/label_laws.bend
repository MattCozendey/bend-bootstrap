# Link: the laws on the numbers of labels
# =======================================
#
# A label in use is the first one with its bits, and has the number 2^22 + these bits; or
# it is one of the others, and has the number 2^23 + its place there.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Np
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_order.bend as O
import ./num_edit.bend as E
import ./num_labels.bend as La
import ./num_first.bend as Fi
import ./lab_nums.bend as Ln
import ../../../../Shared/proofs/split.bend as By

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

# a name that one finds in a table has a node there
def nodes.find(t: Nm.Trie<Ob.Place>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, e: {Maybe.is_some(&2, Ob.Place, Nm.Trie.find(Ob.Place, t, b, h, k)) == True{} : Bool}) -> Pos(La.Nodes(t, k)):
  match t:
    case Nm.Trie.empty{}:
      K.ff(Pos(0n), e)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      {\{True: _ => eh2 => e2 => pos.r(La.Nodes(hi, k), Nat.add(La.Nodes(lo, k), La.Pick(Lk.Name.cmp(k, j), 1n, 0n)), pos.r(La.Nodes(lo, k), La.Pick(Lk.Name.cmp(k, j), 1n, 0n), (%Equal.sym(Cmp, Lk.Name.cmp(k, j), EQ{}, cmp.same(j, k, Np.same.t(U32.is_eq(i, h), j, k, eh2))) : Pos(La.Pick(_, 1n, 0n)); {==}))); \{False: \{True: eh2 => e2 => pos.r(La.Nodes(hi, k), Nat.add(La.Nodes(lo, k), La.Pick(Lk.Name.cmp(k, j), 1n, 0n)), pos.l(La.Nodes(lo, k), La.Pick(Lk.Name.cmp(k, j), 1n, 0n), nodes.find(lo, U32.shr(b), h, k, e2))); \{False: eh2 => e2 => pos.l(La.Nodes(hi, k), Nat.add(La.Nodes(lo, k), La.Pick(Lk.Name.cmp(k, j), 1n, 0n)), nodes.find(hi, U32.shr(b), h, k, e2)); \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> @eh2: {Nm.Node.has(i, j, h, k) == has2 : Bool} -> @e2: {Maybe.is_some(&2, Ob.Place, Nm.Find.if(Ob.Place, has2, zero2, v, u => Nm.Trie.find(Ob.Place, lo, U32.shr(b), h, k), u => Nm.Trie.find(Ob.Place, hi, U32.shr(b), h, k))) == True{} : Bool} -> Pos(Nat.add(La.Nodes(hi, k), Nat.add(La.Nodes(lo, k), La.Pick(Lk.Name.cmp(k, j), 1n, 0n))))}(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), {==}, e)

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

# a label of one of the parts is in use
def used.parts(ps: List<&2, Nb.Part>, +r: La.Ops(), +i: Nt.Home, +o: Ob.Obj, +k: List<&2, Word(8n)>, e: {Nb.Parts.find(ps, i) == Some{o} : Maybe<&2, Ob.Obj>}, +h: Uses(o, k)) -> Pos(La.Count(Fi.Parts.ops(ps, r), k)):
  match ps:
    case Nil{}:
      K.none.some(Ob.Obj, Pos(La.Count(r, k)), o, e)
    case Con{Nb.Part{+j, +q}, +rest}:
      By.bool(Nb.Home.is_eq(i, j), it => @e2: {Nb.Parts.find.if(it, q, u => Nb.Parts.find(rest, i)) == Some{o} : Maybe<&2, Ob.Obj>} -> Pos(La.Count(Fi.Parts.ops(rest, La.More(Lk.Obj.labels(q), r)), k)), e2 => parts.keep(rest, La.More(Lk.Obj.labels(q), r), k, more.pos(Lk.Obj.labels(q), r, k, pos.l(La.Nodes(Lk.Obj.labels(q), k), La.Count(r, k), uses.pos(q, k, (%Equal.sym(Ob.Obj, q, o, K.some.inj(Ob.Obj, q, o, e2)) : Uses(_, k); h))))), e2 => used.parts(rest, La.More(Lk.Obj.labels(q), r), i, o, k, e2, h))(e)

# FACT: a label that an object of the program uses is in use
def used(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +i: Nt.Home, +o: Ob.Obj, +k: List<&2, Word(8n)>, e: {Nb.Parts.find(Con{Nb.Part{Nt.Home.rt{}, rt}, ps}, i) == Some{o} : Maybe<&2, Ob.Obj>}, +h: Uses(o, k)) -> Pos(La.Count(Fi.Program.ops(rt, ps), k)):
  By.bool(Nb.Home.is_eq(i, Nt.Home.rt{}), it => @e2: {Nb.Parts.find.if(it, rt, u => Nb.Parts.find(ps, i)) == Some{o} : Maybe<&2, Ob.Obj>} -> Pos(La.Count(Fi.Program.ops(rt, ps), k)), e2 => more.pos(Lk.Obj.labels(rt), Fi.Parts.ops(ps, Nil{}), k, pos.l(La.Nodes(Lk.Obj.labels(rt), k), La.Count(Fi.Parts.ops(ps, Nil{}), k), uses.pos(rt, k, (%Equal.sym(Ob.Obj, rt, o, K.some.inj(Ob.Obj, rt, o, e2)) : Uses(_, k); h)))), e2 => more.pos(Lk.Obj.labels(rt), Fi.Parts.ops(ps, Nil{}), k, pos.r(La.Nodes(Lk.Obj.labels(rt), k), La.Count(Fi.Parts.ops(ps, Nil{}), k), used.parts(ps, Nil{}, i, o, k, e2, h))))(e)

def same.names(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> {Sd.Name.is_eq(j, k) == Cmp.is_eq(Lk.Name.cmp(k, j)) : Bool}:
  {\{True: \{True: f2 => g2 => {==}; \{False: f2 => g2 => Equal.sym(Bool, False{}, True{}, f2({==})); \{}}}; \{False: \{True: f2 => g2 => g2({==}); \{False: f2 => g2 => {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @f2: ({a2 == True{} : Bool} -> {b2 == True{} : Bool}) -> @g2: ({b2 == True{} : Bool} -> {a2 == True{} : Bool}) -> {a2 == b2 : Bool}}(Sd.Name.is_eq(j, k), Cmp.is_eq(Lk.Name.cmp(k, j)), h => Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Lk.Name.cmp(k, j), EQ{}, cmp.same(j, k, h)), h => (%O.name.eq(k, j, E.is.eq(Lk.Name.cmp(k, j), h)) : {Sd.Name.is_eq(_, k) == True{} : Bool}; Np.name.refl(k)))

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

# another name has the number 0
def index.none(ks: La.Names(), +k: List<&2, Word(8n)>, +i: U32, h: {La.Mem(ks, k) == False{} : Bool}) -> {Lk.Label.index(ks, k, i) == 0 : U32}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      {\{Tuple: a2 => c => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, Equal.trans(Bool, Sd.Name.is_eq(j, k), Cmp.is_eq(Lk.Name.cmp(k, j)), False{}, same.names(j, k), a2)) : {Lk.Label.index.if(_, U32.or(8388608, i), u => Lk.Label.index(rest, k, U32.inc(i))) == 0 : U32}; index.none(rest, k, U32.inc(i), c)); \{}} : @h3: K.P2({Cmp.is_eq(Lk.Name.cmp(k, j)) == False{} : Bool}, {La.Mem(rest, k) == False{} : Bool}) -> {Lk.Label.index.if(Sd.Name.is_eq(j, k), U32.or(8388608, i), u2 => Lk.Label.index(rest, k, U32.inc(i))) == 0 : U32}}(By.bool(Cmp.is_eq(Lk.Name.cmp(k, j)), a => @h2: {Bool.or(a, La.Mem(rest, k)) == False{} : Bool} -> K.P2({a == False{} : Bool}, {La.Mem(rest, k) == False{} : Bool}), h2 => K.ft(K.P2({True{} == False{} : Bool}, {La.Mem(rest, k) == False{} : Bool}), h2), h2 => ({==}, h2))(h))

def at.low(ks: La.Names(), +k: List<&2, Word(8n)>, h: {La.Mem(ks, k) == True{} : Bool}) -> {Nat.is_lt(At(ks, k), Len(ks)) == True{} : Bool}:
  match ks:
    case Nil{}:
      K.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case Con{+j, +rest}:
      By.bool(Sd.Name.is_eq(j, k), b => @ih: ({b == False{} : Bool} -> {Nat.is_lt(At(rest, k), Len(rest)) == True{} : Bool}) -> {Nat.is_lt(Skip(b, At(rest, k)), 1n+Len(rest)) == True{} : Bool}, ih => {==}, ih => ih({==}))(e => at.low(rest, k, mem.next(j, k, La.Mem(rest, k), h, e)))

# FACT: the place says the name
def at.get(ks: La.Names(), +k: List<&2, Word(8n)>, h: {La.Mem(ks, k) == True{} : Bool}) -> {List.get(&2, List<&2, Word(8n)>, ks, At(ks, k)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match ks:
    case Nil{}:
      K.ff({None{} == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @ih: ({b == False{} : Bool} -> {List.get(&2, List<&2, Word(8n)>, rest, At(rest, k)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) -> {List.get(&2, List<&2, Word(8n)>, Con{j, rest}, Skip(b, At(rest, k))) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, eb => ih => Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, i => Some{i}, j, k, Np.name.eq(j, k, eb)), eb => ih => ih({==}))(e => at.get(rest, k, mem.next(j, k, La.Mem(rest, k), h, e)))

def look.mem(us: La.Uses(), +k: List<&2, Word(8n)>, +x: Lk.Use, e: {La.Look(us, k) == Some{x} : Maybe<&2, Lk.Use>}) -> {La.Mem(Lk.Uses.names(us), k) == True{} : Bool}:
  match us:
    case Nil{}:
      K.none.some(Lk.Use, {False{} == True{} : Bool}, x, e)
    case Con{Lk.Use{+j, +n}, +rest}:
      By.cmp(Lk.Name.cmp(k, j), c => @e2: {Lk.Sorted.find.if(Lk.Use, c, Lk.Use{j, n}, u => La.Look(rest, k)) == Some{x} : Maybe<&2, Lk.Use>} -> {Bool.or(Cmp.is_eq(c), La.Mem(Lk.Uses.names(rest), k)) == True{} : Bool}, e2 => K.ff({La.Mem(Lk.Uses.names(rest), k) == True{} : Bool}, Equal.cong(Maybe<&2, Lk.Use>, Bool, o => Maybe.is_some(&2, Lk.Use, o), None{}, Some{x}, e2)), e2 => {==}, e2 => look.mem(rest, k, x, e2))(e)

# a name that one finds, but not in the first place, is in the rest
def look.rest(us: La.Uses(), +k: List<&2, Word(8n)>, +x: Lk.Use, e: {La.Look(us, k) == Some{x} : Maybe<&2, Lk.Use>}, h: {Lk.Uses.is_first(us, k) == False{} : Bool}) -> {La.Mem(Lk.Uses.rest(us), k) == True{} : Bool}:
  match us:
    case Nil{}:
      K.none.some(Lk.Use, {False{} == True{} : Bool}, x, e)
    case Con{Lk.Use{+j, +n}, +rest}:
      mem.next(j, k, La.Mem(Lk.Uses.names(rest), k), look.mem(us, k, x, e), h)

def find.mem(ks: La.Names(), +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, e: {La.Find(ks, k) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}) -> {La.Mem(ks, k) == True{} : Bool}:
  match ks:
    case Nil{}:
      K.none.some(List<&2, Word(8n)>, {False{} == True{} : Bool}, x, e)
    case Con{+j, +rest}:
      By.cmp(Lk.Name.cmp(k, j), c => @e2: {Lk.Sorted.find.if(List<&2, Word(8n)>, c, j, u => La.Find(rest, k)) == Some{x} : Maybe<&2, List<&2, Word(8n)>>} -> {Bool.or(Cmp.is_eq(c), La.Mem(rest, k)) == True{} : Bool}, e2 => K.ff({La.Mem(rest, k) == True{} : Bool}, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, o => Maybe.is_some(&2, List<&2, Word(8n)>, o), None{}, Some{x}, e2)), e2 => {==}, e2 => find.mem(rest, k, x, e2))(e)

# whether k is the first one with its bits
def Is(+ls: Lk.Labels, +k: List<&2, Word(8n)>) -> Bool:
  Lk.Uses.is_first(Lk.Labels.at(ls, La.Cell(k)), k)

# FACT: a name in use that is not the first one with its bits is one of the others
def late.is(+os: La.Ops(), +k: List<&2, Word(8n)>, p: Pos(La.Count(os, k)), h: {Is(La.Run(os), k) == False{} : Bool}) -> {La.Mem(Lk.Labels.others(La.Run(os)), k) == True{} : Bool}:
  find.mem(Lk.Labels.others(La.Run(os)), k, k, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, La.Find(Lk.Labels.others(La.Run(os)), k), La.Also(La.Late(La.Run(os), k), k, None{}), Some{k}, La.others.find(os, k),
    Equal.cong(Bool, Maybe<&2, List<&2, Word(8n)>>, b => La.Also(b, k, None{}), La.Late(La.Run(os), k), True{}, By.nat.of(La.Count(os, k), n => @p2: Pos(n) -> {La.Late(La.Run(os), k) == True{} : Bool}, e => p2 => K.ft({La.Late(La.Run(os), k) == True{} : Bool}, p2), +m => e => p2 => look.rest(Lk.Labels.at(La.Run(os), La.Cell(k)), k, Lk.Use{k, 1n+m}, Equal.trans(Maybe<&2, Lk.Use>, La.Look(Lk.Labels.at(La.Run(os), La.Cell(k)), k), La.Seen(k, La.Count(os, k)), Some{Lk.Use{k, 1n+m}}, La.at.find(os, k), Equal.cong(Nat, Maybe<&2, Lk.Use>, i => La.Seen(k, i), La.Count(os, k), 1n+m, e)), h))(p))))

def Few(+ls: Lk.Labels) -> Data:
  {N.fits(23n, Len(Lk.Labels.others(ls))) == True{} : Bool}

def at.fits(+ks: La.Names(), +k: List<&2, Word(8n)>, h: {La.Mem(ks, k) == True{} : Bool}, f: {N.fits(23n, Len(ks)) == True{} : Bool}) -> {N.fits(23n, At(ks, k)) == True{} : Bool}:
  N.fits.le(23n, At(ks, k), Len(ks), K.lt.weak(At(ks, k), Len(ks), at.low(ks, k, h)), f)

# the number of k when b says whether it is the first one
def Number(b: Bool, +ls: Lk.Labels, +k: List<&2, Word(8n)>) -> U32:
  Lk.Label.index.if(b, Ln.First(Nm.Name.hash(k)), u => Lk.Label.index(Lk.Labels.others(ls), k, 0))

def second.is(+ls: Lk.Labels, +k: List<&2, Word(8n)>, h: {La.Mem(Lk.Labels.others(ls), k) == True{} : Bool}) -> {Lk.Label.index(Lk.Labels.others(ls), k, 0) == Ln.Second(At(Lk.Labels.others(ls), k)) : U32}:
  index.is(Lk.Labels.others(ls), k, 0n, h)

def small.if(b: Bool, +ls: Lk.Labels, +k: List<&2, Word(8n)>, +f: Few(ls)) -> {U32.is_lt(Number(b, ls, k), 33554431) == True{} : Bool}:
  match b:
    case True{}:
      Ln.first.small(Nm.Name.hash(k))
    case False{}:
      By.bool.of(La.Mem(Lk.Labels.others(ls), k), b2 => {U32.is_lt(Lk.Label.index(Lk.Labels.others(ls), k, 0), 33554431) == True{} : Bool}, +e => (%Equal.sym(U32, Lk.Label.index(Lk.Labels.others(ls), k, 0), Ln.Second(At(Lk.Labels.others(ls), k)), second.is(ls, k, e)) : {U32.is_lt(_, 33554431) == True{} : Bool}; Ln.second.small(At(Lk.Labels.others(ls), k), at.fits(Lk.Labels.others(ls), k, e, f))), +e => (%Equal.sym(U32, Lk.Label.index(Lk.Labels.others(ls), k, 0), 0, index.none(Lk.Labels.others(ls), k, 0, e)) : {U32.is_lt(_, 33554431) == True{} : Bool}; {==}))

def big.if(b: Bool, +os: La.Ops(), +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), +p: Pos(La.Count(os, k)), +e: {Is(La.Run(os), k) == b : Bool}) -> {U32.is_le(64, Number(b, La.Run(os), k)) == True{} : Bool}:
  match b:
    case True{}:
      Ln.first.big(Nm.Name.hash(k))
    case False{}:
      %Equal.sym(U32, Lk.Label.index(Lk.Labels.others(La.Run(os)), k, 0), Ln.Second(At(Lk.Labels.others(La.Run(os)), k)), second.is(La.Run(os), k, late.is(os, k, p, e))) : {U32.is_le(64, _) == True{} : Bool}
      Ln.second.big(At(Lk.Labels.others(La.Run(os)), k), at.fits(Lk.Labels.others(La.Run(os)), k, late.is(os, k, p, e), f))

# the number of one of the others is not that of a first one
def mixed(-G: Type, +os: La.Ops(), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), +hj: {La.Mem(Lk.Labels.others(La.Run(os)), j) == True{} : Bool}, e: {Lk.Label.index(Lk.Labels.others(La.Run(os)), j, 0) == Ln.First(Nm.Name.hash(k)) : U32}) -> G:
  Ln.second.first(G, At(Lk.Labels.others(La.Run(os)), j), Nm.Name.hash(k), at.fits(Lk.Labels.others(La.Run(os)), j, hj, f),
    Equal.trans(U32, Ln.Second(At(Lk.Labels.others(La.Run(os)), j)), Lk.Label.index(Lk.Labels.others(La.Run(os)), j, 0), Ln.First(Nm.Name.hash(k)),
      Equal.sym(U32, Lk.Label.index(Lk.Labels.others(La.Run(os)), j, 0), Ln.Second(At(Lk.Labels.others(La.Run(os)), j)), second.is(La.Run(os), j, hj)), e))

def two.if(b: Bool, c: Bool, +os: La.Ops(), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), +pj: Pos(La.Count(os, j)), +pk: Pos(La.Count(os, k)), +ej: {Is(La.Run(os), j) == b : Bool}, +ek: {Is(La.Run(os), k) == c : Bool},
  e: {Number(b, La.Run(os), j) == Number(c, La.Run(os), k) : U32}) -> {j == k : List<&2, Word(8n)>}:
  match b c:
    case True{} True{}:
      {\{Nil: h2 => g2 => K.ff({j == k : List<&2, Word(8n)>}, h2); \{Con: \{Lk.Use: +i => _ => _ => h2 => g2 => Equal.trans(List<&2, Word(8n)>, j, i, k, Equal.sym(List<&2, Word(8n)>, i, j, Np.name.eq(i, j, h2)), Np.name.eq(i, k, g2)); \{}}; \{}}} : @us2: La.Uses() -> @h2: {Lk.Uses.is_first(us2, j) == True{} : Bool} -> @g2: {Lk.Uses.is_first(us2, k) == True{} : Bool} -> {j == k : List<&2, Word(8n)>}}(Lk.Labels.at(La.Run(os), La.Cell(k)), (%Ln.first.inj(Nm.Name.hash(j), Nm.Name.hash(k), e) : {Lk.Uses.is_first(Lk.Labels.at(La.Run(os), _), j) == b : Bool}; ej), ek)
    case True{} False{}:
      mixed({j == k : List<&2, Word(8n)>}, os, k, j, f, late.is(os, k, pk, ek), Equal.sym(U32, Ln.First(Nm.Name.hash(j)), Lk.Label.index(Lk.Labels.others(La.Run(os)), k, 0), e))
    case False{} True{}:
      mixed({j == k : List<&2, Word(8n)>}, os, j, k, f, late.is(os, j, pj, ej), e)
    case False{} False{}:
      +ks = Lk.Labels.others(La.Run(os))
      K.some.inj(List<&2, Word(8n)>, j, k, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Some{j}, List.get(&2, List<&2, Word(8n)>, ks, At(ks, j)), Some{k}, Equal.sym(Maybe<&2, List<&2, Word(8n)>>, List.get(&2, List<&2, Word(8n)>, ks, At(ks, j)), Some{j}, at.get(ks, j, late.is(os, j, pj, ej))), (%Equal.sym(Nat, At(ks, j), At(ks, k), Ln.second.inj(At(ks, j), At(ks, k), at.fits(ks, j, late.is(os, j, pj, ej), f), at.fits(ks, k, late.is(os, k, pk, ek), f), Equal.trans(U32, Ln.Second(At(ks, j)), Lk.Label.index(ks, j, 0), Ln.Second(At(ks, k)), Equal.sym(U32, Lk.Label.index(ks, j, 0), Ln.Second(At(ks, j)), second.is(La.Run(os), j, late.is(os, j, pj, ej))), Equal.trans(U32, Lk.Label.index(ks, j, 0), Lk.Label.index(ks, k, 0), Ln.Second(At(ks, k)), e, second.is(La.Run(os), k, late.is(os, k, pk, ek)))))) : {List.get(&2, List<&2, Word(8n)>, ks, _) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}; at.get(ks, k, late.is(os, k, pk, ek)))))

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
  By.bool(Is(Kinds(rt, ps), k), b => {U32.is_lt(Number(b, Kinds(rt, ps), k), 16777216) == True{} : Bool}, Ln.first.flat(Nm.Name.hash(k)), By.bool.of(La.Mem(Lk.Labels.others(Kinds(rt, ps)), k), b2 => {U32.is_lt(Lk.Label.index(Lk.Labels.others(Kinds(rt, ps)), k, 0), 16777216) == True{} : Bool}, +e => (%Equal.sym(U32, Lk.Label.index(Lk.Labels.others(Kinds(rt, ps)), k, 0), Ln.Second(At(Lk.Labels.others(Kinds(rt, ps)), k)), second.is(Kinds(rt, ps), k, e)) : {U32.is_lt(_, 16777216) == True{} : Bool}; Ln.second.flat(At(Lk.Labels.others(Kinds(rt, ps)), k), at.fits(Lk.Labels.others(Kinds(rt, ps)), k, e, few(rt, ps, fits)))), +e => (%Equal.sym(U32, Lk.Label.index(Lk.Labels.others(Kinds(rt, ps)), k, 0), 0, index.none(Lk.Labels.others(Kinds(rt, ps)), k, 0, e)) : {U32.is_lt(_, 16777216) == True{} : Bool}; {==})))

def Nb.a_used_label_has_its_number(rt, ps, new, fits, h, o, k, there, uses):
  %Equal.sym(Lk.Labels, Kinds(rt, ps), La.Run(Fi.Program.ops(rt, ps)), Fi.first.labels(rt, ps)) : {U32.is_le(64, Lk.Label.number(Nm.Name.hash(k), k, _)) == True{} : Bool}
  big.if(Is(La.Run(Fi.Program.ops(rt, ps)), k), Fi.Program.ops(rt, ps), k, few.run(rt, ps, fits), used(rt, ps, h, o, k, there, uses), {==})

def Nb.two_labels_have_two_numbers(rt, ps, new, fits, h, i, o, p, j, k, has_h, has_i, uses_j, uses_k, same):
  two.if(Is(La.Run(Fi.Program.ops(rt, ps)), j), Is(La.Run(Fi.Program.ops(rt, ps)), k), Fi.Program.ops(rt, ps), j, k, few.run(rt, ps, fits), used(rt, ps, h, o, j, has_h, uses_j), used(rt, ps, i, p, k, has_i, uses_k), {==}, {==},
    (%Fi.first.labels(rt, ps) : {Lk.Label.number(Nm.Name.hash(j), j, _) == Lk.Label.number(Nm.Name.hash(k), k, _) : U32}; same))

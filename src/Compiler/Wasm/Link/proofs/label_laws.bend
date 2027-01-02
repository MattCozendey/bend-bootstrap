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
import ./num_labels.bend as La
import ./num_first.bend as Fi
import ./lab_nums.bend as Ln
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/word.bend as W
import ../../Build/proofs/walk_same.bend as Swalk_s
import ../../../../Shared/proofs/numop.bend as Num
import ./terms.bend as Te

# Names in use
# ------------

def Pos(n: Nat) -> Data:
  K.No(Nat.is_eq(n, 0n))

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

def cmp.same(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: K.Yes(Sd.Name.is_eq(j, k))) -> {Lk.Name.cmp(k, j) == EQ{} : Cmp}:
  %Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, h)) : {Lk.Name.cmp(k, _) == EQ{} : Cmp}
  O.name.refl(k)

# a name that one finds in a table has a node there
def nodes.find(t: Nm.Trie<Ob.Place>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, e: K.Yes(Maybe.is_some(&2, Ob.Place, Nm.Trie.find(Ob.Place, t, b, h, k)))) -> Pos(La.Nodes(t, k)):
  match t:
    case Nm.Trie.empty{}:
      K.ff(Pos(0n), e)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      -t2 = Lk.Name.cmp(k, j)
      -t1 = Nat.add(La.Nodes(lo, k), La.Pick(t2, 1n, 0n))
      {\{True: _ => eh2 => e2 => pos.r(La.Nodes(hi, k), t1, pos.r(La.Nodes(lo, k), La.Pick(t2, 1n, 0n), (%Equal.sym(Cmp, t2, EQ{}, cmp.same(j, k, Np.same.t(U32.is_eq(i, h), j, k, eh2))) : Pos(La.Pick(_, 1n, 0n)); {==}))); \{False: \{True: eh2 => e2 => pos.r(La.Nodes(hi, k), t1, pos.l(La.Nodes(lo, k), La.Pick(t2, 1n, 0n), nodes.find(lo, U32.shr(b), h, k, e2))); \{False: eh2 => e2 => pos.l(La.Nodes(hi, k), t1, nodes.find(hi, U32.shr(b), h, k, e2)); \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> @eh2: {Nm.Node.has(i, j, h, k) == has2 : Bool} -> @e2: {Maybe.is_some(&2, Ob.Place, Nm.Find.if(Ob.Place, has2, zero2, v, u => Nm.Trie.find(Ob.Place, lo, U32.shr(b), h, k), u => Nm.Trie.find(Ob.Place, hi, U32.shr(b), h, k))) == True{} : Bool} -> Pos(Nat.add(La.Nodes(hi, k), t1))}(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), {==}, e)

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
  K.Yes(Nb.Obj.uses(o, k))

def uses.pos(+o: Ob.Obj, +k: List<&2, Word(8n)>, h: Uses(o, k)) -> Pos(La.Nodes(Lk.Obj.labels(o), k)):
  nodes.find(Lk.Obj.labels(o), Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(Ob.Place, m => K.Yes(Maybe.is_some(&2, Ob.Place, m)), k, Lk.Obj.labels(o), h))

# a label of one of the parts is in use
def used.parts(ps: List<&2, Nb.Part>, +r: La.Ops(), +i: Nt.Home, +o: Ob.Obj, +k: List<&2, Word(8n)>, e: {Nb.Parts.find(ps, i) == Some{o} : Maybe<&2, Ob.Obj>}, +h: Uses(o, k)) -> Pos(La.Count(Fi.Parts.ops(ps, r), k)):
  match ps:
    case Nil{}:
      K.none.some(Ob.Obj, Pos(La.Count(r, k)), o, e)
    case Con{Nb.Part{+j, +q}, +rest}:
      +t1 = Lk.Obj.labels(q)
      By.bool(Nb.Home.is_eq(i, j), it => @e2: {Nb.Parts.find.if(it, q, u => Nb.Parts.find(rest, i)) == Some{o} : Maybe<&2, Ob.Obj>} -> Pos(La.Count(Fi.Parts.ops(rest, La.More(t1, r)), k)), e2 => parts.keep(rest, La.More(t1, r), k, more.pos(t1, r, k, pos.l(La.Nodes(t1, k), La.Count(r, k), uses.pos(q, k, (%Equal.sym(Ob.Obj, q, o, K.some.inj(Ob.Obj, q, o, e2)) : Uses(_, k); h))))), e2 => used.parts(rest, La.More(t1, r), i, o, k, e2, h))(e)

# FACT: a label that an object of the program uses is in use
def used(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +i: Nt.Home, +o: Ob.Obj, +k: List<&2, Word(8n)>, e: {Nb.Parts.find(Con{Nb.Part{Nt.Home.rt{}, rt}, ps}, i) == Some{o} : Maybe<&2, Ob.Obj>}, +h: Uses(o, k)) -> Pos(La.Count(Fi.Program.ops(rt, ps), k)):
  +t2 = Lk.Obj.labels(rt)
  +t1 = Fi.Parts.ops(ps, Nil{})
  By.bool(Nb.Home.is_eq(i, Nt.Home.rt{}), it => @e2: {Nb.Parts.find.if(it, rt, u => Nb.Parts.find(ps, i)) == Some{o} : Maybe<&2, Ob.Obj>} -> Pos(La.Count(Fi.Program.ops(rt, ps), k)), e2 => more.pos(t2, t1, k, pos.l(La.Nodes(t2, k), La.Count(t1, k), uses.pos(rt, k, (%Equal.sym(Ob.Obj, rt, o, K.some.inj(Ob.Obj, rt, o, e2)) : Uses(_, k); h)))), e2 => more.pos(t2, t1, k, pos.r(La.Nodes(t2, k), La.Count(t1, k), used.parts(ps, Nil{}, i, o, k, e2, h))))(e)

def same.names(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> {Sd.Name.is_eq(j, k) == Cmp.is_eq(Lk.Name.cmp(k, j)) : Bool}:
  {\{True: \{True: f2 => g2 => {==}; \{False: f2 => g2 => Equal.sym(Bool, False{}, True{}, f2({==})); \{}}}; \{False: \{True: f2 => g2 => g2({==}); \{False: f2 => g2 => {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @f2: (K.Yes(a2) -> K.Yes(b2)) -> @g2: (K.Yes(b2) -> K.Yes(a2)) -> {a2 == b2 : Bool}}(Sd.Name.is_eq(j, k), Cmp.is_eq(Lk.Name.cmp(k, j)), h => (%cmp.same(j, k, h) : {Cmp.is_eq(Lk.Name.cmp(k, j)) == Cmp.is_eq(_) : Bool}; {==}), h => (%Swalk_s.name.eq(k, j, W.is_eq.cmp(Lk.Name.cmp(k, j), h)) : K.Yes(Sd.Name.is_eq(_, k)); Np.name.refl(k)))

# the place of k in ks
def At(ks: La.Names(), +k: List<&2, Word(8n)>) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{j, rest}:
      N.bump(Sd.Name.is_eq(j, k), At(rest, k))

def index.if(b: Bool, +n: Nat, +m: Nat, -r: U32, ih: K.No(b) -> {r == U32.or(8388608, U32.from_nat(1n+Nat.add(n, m))) : U32}) -> {Sd.U32.or_else(b, U32.or(8388608, U32.from_nat(n)), u => r) == U32.or(8388608, U32.from_nat(Nat.add(n, N.bump(b, m)))) : U32}:
  match b:
    case True{}:
      Equal.cong(Nat, U32, x => U32.or(8388608, U32.from_nat(x)), n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)))
    case False{}:
      %Equal.sym(Nat, Nat.add(n, 1n+m), 1n+Nat.add(n, m), K.add.succ(n, m)) : {r == U32.or(8388608, U32.from_nat(_)) : U32}
      ih({==})

def mem.next(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, -b: Bool, h: K.Yes(Bool.or(Cmp.is_eq(Lk.Name.cmp(k, j)), b)), e: K.No(Sd.Name.is_eq(j, k))) -> K.Yes(b):
  (%e : K.Yes(Bool.or(_, b)); %Equal.sym(Bool, Sd.Name.is_eq(j, k), Cmp.is_eq(Lk.Name.cmp(k, j)), same.names(j, k)) : K.Yes(Bool.or(_, b)); h)

# FACT: a name of ks is counted by its place
def index.is(ks: La.Names(), +k: List<&2, Word(8n)>, +n: Nat, h: K.Yes(La.Mem(ks, k))) -> {Lk.Label.index(ks, k, U32.from_nat(n)) == U32.or(8388608, U32.from_nat(Nat.add(n, At(ks, k)))) : U32}:
  match ks:
    case Nil{}:
      K.ff({0 == U32.or(8388608, U32.from_nat(Nat.add(n, 0n))) : U32}, h)
    case Con{+j, +rest}:
      index.if(Sd.Name.is_eq(j, k), n, At(rest, k), Lk.Label.index(rest, k, U32.from_nat(1n+n)), e => index.is(rest, k, 1n+n, mem.next(j, k, La.Mem(rest, k), h, e)))

# another name has the number 0
def index.none(ks: La.Names(), +k: List<&2, Word(8n)>, +i: U32, h: K.No(La.Mem(ks, k))) -> {Lk.Label.index(ks, k, i) == 0 : U32}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      {\{Tuple: a2 => c => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, (%a2 : {Sd.Name.is_eq(j, k) == _ : Bool}; same.names(j, k))) : {Sd.U32.or_else(_, U32.or(8388608, i), u => Lk.Label.index(rest, k, U32.inc(i))) == 0 : U32}; index.none(rest, k, U32.inc(i), c)); \{}} : @h3: K.P2(K.No(Cmp.is_eq(Lk.Name.cmp(k, j))), K.No(La.Mem(rest, k))) -> {Sd.U32.or_else(Sd.Name.is_eq(j, k), U32.or(8388608, i), u2 => Lk.Label.index(rest, k, U32.inc(i))) == 0 : U32}}(By.bool(Cmp.is_eq(Lk.Name.cmp(k, j)), a => @h2: K.No(Bool.or(a, La.Mem(rest, k))) -> K.P2(K.No(a), K.No(La.Mem(rest, k))), h2 => K.ft(K.P2(K.No(True{}), K.No(La.Mem(rest, k))), h2), h2 => ({==}, h2))(h))

def at.low(ks: La.Names(), +k: List<&2, Word(8n)>, h: K.Yes(La.Mem(ks, k))) -> K.Yes(Nat.is_lt(At(ks, k), Sd.Names.len(ks))):
  match ks:
    case Nil{}:
      K.ff(K.Yes(Nat.is_lt(0n, 0n)), h)
    case Con{+j, +rest}:
      By.bool(Sd.Name.is_eq(j, k), b => @ih: (K.No(b) -> K.Yes(Nat.is_lt(At(rest, k), Sd.Names.len(rest)))) -> K.Yes(Nat.is_lt(N.bump(b, At(rest, k)), 1n+Sd.Names.len(rest))), ih => {==}, ih => ih({==}))(e => at.low(rest, k, mem.next(j, k, La.Mem(rest, k), h, e)))

# FACT: the place says the name
def at.get(ks: La.Names(), +k: List<&2, Word(8n)>, h: K.Yes(La.Mem(ks, k))) -> {List.get(&2, List<&2, Word(8n)>, ks, At(ks, k)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match ks:
    case Nil{}:
      K.ff({None{} == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @ih: (K.No(b) -> {List.get(&2, List<&2, Word(8n)>, rest, At(rest, k)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) -> {List.get(&2, List<&2, Word(8n)>, Con{j, rest}, N.bump(b, At(rest, k))) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, eb => ih => (%Np.name.eq(j, k, eb) : {Some{j} == Some{_} : Maybe<&2, List<&2, Word(8n)>>}; {==}), eb => ih => ih({==}))(e => at.get(rest, k, mem.next(j, k, La.Mem(rest, k), h, e)))

def look.mem(us: La.Uses(), +k: List<&2, Word(8n)>, +x: Lk.Use, e: {La.Look(us, k) == Some{x} : Maybe<&2, Lk.Use>}) -> K.Yes(La.Mem(Lk.Uses.names(us), k)):
  match us:
    case Nil{}:
      K.none.some(Lk.Use, K.Yes(False{}), x, e)
    case Con{Lk.Use{+j, +n}, +rest}:
      By.cmp(Lk.Name.cmp(k, j), c => @e2: {Lk.Sorted.find.if(Lk.Use, c, Lk.Use{j, n}, u => La.Look(rest, k)) == Some{x} : Maybe<&2, Lk.Use>} -> K.Yes(Bool.or(Cmp.is_eq(c), La.Mem(Lk.Uses.names(rest), k))), e2 => K.ff(K.Yes(La.Mem(Lk.Uses.names(rest), k)), (%e2 : {Maybe.is_some(&2, Lk.Use, None{}) == Maybe.is_some(&2, Lk.Use, _) : Bool}; {==})), e2 => {==}, e2 => look.mem(rest, k, x, e2))(e)

# a name that one finds, but not in the first place, is in the rest
def look.rest(us: La.Uses(), +k: List<&2, Word(8n)>, +x: Lk.Use, e: {La.Look(us, k) == Some{x} : Maybe<&2, Lk.Use>}, h: K.No(Lk.Uses.is_first(us, k))) -> K.Yes(La.Mem(Lk.Uses.rest(us), k)):
  match us:
    case Nil{}:
      K.none.some(Lk.Use, K.Yes(False{}), x, e)
    case Con{Lk.Use{+j, +n}, +rest}:
      mem.next(j, k, La.Mem(Lk.Uses.names(rest), k), look.mem(us, k, x, e), h)

def find.mem(ks: La.Names(), +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, e: {La.Find(ks, k) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}) -> K.Yes(La.Mem(ks, k)):
  match ks:
    case Nil{}:
      K.none.some(List<&2, Word(8n)>, K.Yes(False{}), x, e)
    case Con{+j, +rest}:
      By.cmp(Lk.Name.cmp(k, j), c => @e2: {Lk.Sorted.find.if(List<&2, Word(8n)>, c, j, u => La.Find(rest, k)) == Some{x} : Maybe<&2, List<&2, Word(8n)>>} -> K.Yes(Bool.or(Cmp.is_eq(c), La.Mem(rest, k))), e2 => K.ff(K.Yes(La.Mem(rest, k)), (%e2 : {Maybe.is_some(&2, List<&2, Word(8n)>, None{}) == Maybe.is_some(&2, List<&2, Word(8n)>, _) : Bool}; {==})), e2 => {==}, e2 => find.mem(rest, k, x, e2))(e)

# whether k is the first one with its bits
def Is(+ls: Lk.Labels, +k: List<&2, Word(8n)>) -> Bool:
  Lk.Uses.is_first(Lk.Labels.at(ls, La.Cell(k)), k)

# FACT: a name in use that is not the first one with its bits is one of the others
def late.is(+os: La.Ops(), +k: List<&2, Word(8n)>, p: Pos(La.Count(os, k)), h: K.No(Is(La.Run(os), k))) -> K.Yes(La.Mem(Lk.Labels.others(La.Run(os)), k)):
  find.mem(Lk.Labels.others(La.Run(os)), k, k, (%By.nat.of(La.Count(os, k), n => @p2: Pos(n) -> K.Yes(La.Late(La.Run(os), k)), e => p2 => K.ft(K.Yes(La.Late(La.Run(os), k)), p2), m => e => p2 => look.rest(La.at.Run(os, k), k, Lk.Use{k, 1n+m}, (%e : {La.Look(La.at.Run(os, k), k) == La.Seen(k, _) : Maybe<&2, Lk.Use>}; La.at.find(os, k)), h))(p) : {La.Find(Lk.Labels.others(La.Run(os)), k) == La.Also(_, k, None{}) : Maybe<&2, List<&2, Word(8n)>>}; La.others.find(os, k)))

def Few(+ls: Lk.Labels) -> Data:
  K.Yes(N.fits(23n, Sd.Names.len(Lk.Labels.others(ls))))

def at.fits(+ks: La.Names(), +k: List<&2, Word(8n)>, h: K.Yes(La.Mem(ks, k)), f: K.Yes(N.fits(23n, Sd.Names.len(ks)))) -> K.Yes(N.fits(23n, At(ks, k))):
  N.fits.le(23n, At(ks, k), Sd.Names.len(ks), K.lt.weak(At(ks, k), Sd.Names.len(ks), at.low(ks, k, h)), f)

# the number of k when b says whether it is the first one
def Number(b: Bool, +ls: Lk.Labels, +k: List<&2, Word(8n)>) -> U32:
  Sd.U32.or_else(b, Ln.First(Nm.Name.hash(k)), u => Lk.Label.index(Lk.Labels.others(ls), k, 0))

def second.is(+ls: Lk.Labels, +k: List<&2, Word(8n)>, h: K.Yes(La.Mem(Lk.Labels.others(ls), k))) -> {Lk.Label.index(Lk.Labels.others(ls), k, 0) == Ln.Second(At(Lk.Labels.others(ls), k)) : U32}:
  index.is(Lk.Labels.others(ls), k, 0n, h)

def small.if(b: Bool, +ls: Lk.Labels, +k: List<&2, Word(8n)>, +f: Few(ls)) -> K.Yes(U32.is_lt(Number(b, ls, k), 33554431)):
  match b:
    case True{}:
      Ln.first.small(Nm.Name.hash(k))
    case False{}:
      +t1 = Lk.Labels.others(ls)
      -t2 = Lk.Label.index(t1, k, 0)
      By.bool.of(La.Mem(t1, k), b2 => K.Yes(U32.is_lt(t2, 33554431)), +e => (%Equal.sym(U32, t2, Ln.Second(At(t1, k)), second.is(ls, k, e)) : K.Yes(U32.is_lt(_, 33554431)); Num.lt.trans(Ln.Second(At(t1, k)), 16777216, 33554431, Ln.second.flat(At(t1, k), at.fits(t1, k, e, f)), {==})), e => (%Equal.sym(U32, t2, 0, index.none(t1, k, 0, e)) : K.Yes(U32.is_lt(_, 33554431)); {==}))

def big.if(b: Bool, +os: La.Ops(), +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), +p: Pos(La.Count(os, k)), +e: {Is(La.Run(os), k) == b : Bool}) -> K.Yes(U32.is_le(64, Number(b, La.Run(os), k))):
  match b:
    case True{}:
      Ln.first.big(Nm.Name.hash(k))
    case False{}:
      +t1 = Lk.Labels.others(La.Run(os))
      %Equal.sym(U32, Lk.Label.index(t1, k, 0), Ln.Second(At(t1, k)), second.is(La.Run(os), k, late.is(os, k, p, e))) : K.Yes(U32.is_le(64, _))
      +t12 = Sd.Word.low(23n, 9n, W.cat(23n, 9n, N.from(23n, 64n), Word.zero(9n)))
      +a = N.from(23n, At(t1, k))
      %Equal.sym(U32, Ln.Second(At(t1, k)), Ln.Four(a, Ln.High()), Ln.second.is(At(t1, k), at.fits(t1, k, late.is(os, k, p, e), f))) : K.Yes(U32.is_le(64, _))
      %Equal.sym(Cmp, Word.cmp(32n, W.cat(23n, 9n, t12, Word.zero(9n)), W.cat(23n, 9n, a, Ln.High())), W.seq(Word.cmp(9n, Word.zero(9n), Ln.High()), Word.cmp(23n, t12, a)), W.cmp.cat(23n, 9n, t12, a, Word.zero(9n), Ln.High())) : K.Yes(Cmp.is_le(_))
      {==}

# the number of one of the others is not that of a first one
def mixed(-G: Type, +os: La.Ops(), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), +hj: K.Yes(La.Mem(Lk.Labels.others(La.Run(os)), j)), e: {Lk.Label.index(Lk.Labels.others(La.Run(os)), j, 0) == Ln.First(Nm.Name.hash(k)) : U32}) -> G:
  Ln.second.first(G, At(Lk.Labels.others(La.Run(os)), j), Nm.Name.hash(k), at.fits(Lk.Labels.others(La.Run(os)), j, hj, f),
    (%second.is(La.Run(os), j, hj) : {_ == Ln.First(Nm.Name.hash(k)) : U32}; e))

def two.if(b: Bool, c: Bool, +os: La.Ops(), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +f: Few(La.Run(os)), +pj: Pos(La.Count(os, j)), +pk: Pos(La.Count(os, k)), +ej: {Is(La.Run(os), j) == b : Bool}, +ek: {Is(La.Run(os), k) == c : Bool},
  e: {Number(b, La.Run(os), j) == Number(c, La.Run(os), k) : U32}) -> {j == k : List<&2, Word(8n)>}:
  match b c:
    case True{} True{}:
      {\{Nil: h2 => g2 => K.ff({j == k : List<&2, Word(8n)>}, h2); \{Con: \{Lk.Use: +i => _ => _ => h2 => g2 => (%Np.name.eq(i, j, h2) : {_ == k : List<&2, Word(8n)>}; Np.name.eq(i, k, g2)); \{}}; \{}}} : @us2: La.Uses() -> @h2: K.Yes(Lk.Uses.is_first(us2, j)) -> @g2: K.Yes(Lk.Uses.is_first(us2, k)) -> {j == k : List<&2, Word(8n)>}}(La.at.Run(os, k), (%Ln.first.inj(Nm.Name.hash(j), Nm.Name.hash(k), e) : {Lk.Uses.is_first(Lk.Labels.at(La.Run(os), _), j) == b : Bool}; ej), ek)
    case True{} False{}:
      mixed({j == k : List<&2, Word(8n)>}, os, k, j, f, late.is(os, k, pk, ek), Equal.sym(U32, Ln.First(Nm.Name.hash(j)), Lk.Label.index(Lk.Labels.others(La.Run(os)), k, 0), e))
    case False{} True{}:
      mixed({j == k : List<&2, Word(8n)>}, os, j, k, f, late.is(os, j, pj, ej), e)
    case False{} False{}:
      +ks = Lk.Labels.others(La.Run(os))
      K.some.inj(List<&2, Word(8n)>, j, k, (%at.get(ks, j, late.is(os, j, pj, ej)) : {_ == Some{k} : Maybe<&2, List<&2, Word(8n)>>}; (%Equal.sym(Nat, At(ks, j), At(ks, k), Ln.second.inj(At(ks, j), At(ks, k), at.fits(ks, j, late.is(os, j, pj, ej), f), at.fits(ks, k, late.is(os, k, pk, ek), f), (%second.is(La.Run(os), j, late.is(os, j, pj, ej)) : {_ == Ln.Second(At(ks, k)) : U32}; %second.is(La.Run(os), k, late.is(os, k, pk, ek)) : {Lk.Label.index(ks, j, 0) == _ : U32}; e))) : {List.get(&2, List<&2, Word(8n)>, ks, _) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}; at.get(ks, k, late.is(os, k, pk, ek)))))

# The laws
# --------

def Kinds(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> Lk.Labels:
  Lk.Linked.labels(Nb.Parts.linked(rt, ps))

def few(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, fits: K.Yes(Te.fits.linked(rt, ps))) -> Few(Kinds(rt, ps)):
  +t1 = Nb.Parts.linked(rt, ps)
  Fi.small(9n, 23n, Fi.Others(t1), {==}, K.and.l(Nt.Nat.fits(Lk.Nat.twice(9n, Fi.Others(t1))), Lk.Total.fits(Lk.Linked.total(t1)), Fi.fits.rest(t1, fits)))

def few.run(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, fits: K.Yes(Te.fits.linked(rt, ps))) -> Few(La.Run(Fi.Program.ops(rt, ps))):
  %Fi.first.labels(rt, ps) : Few(_)
  few(rt, ps, fits)

def Nb.a_label_has_a_small_number(rt, ps, new, fits, k):
  small.if(Is(Kinds(rt, ps), k), Kinds(rt, ps), k, few(rt, ps, fits))

def Nb.a_used_label_has_its_number(rt, ps, new, fits, h, o, k, there, uses):
  %Equal.sym(Lk.Labels, Kinds(rt, ps), La.Run(Fi.Program.ops(rt, ps)), Fi.first.labels(rt, ps)) : K.Yes(U32.is_le(64, Lk.Label.number(Nm.Name.hash(k), k, _)))
  big.if(Is(La.Run(Fi.Program.ops(rt, ps)), k), Fi.Program.ops(rt, ps), k, few.run(rt, ps, fits), used(rt, ps, h, o, k, there, uses), {==})

def Nb.two_labels_have_two_numbers(rt, ps, new, fits, h, i, o, p, j, k, has_h, has_i, uses_j, uses_k, same):
  two.if(Is(La.Run(Fi.Program.ops(rt, ps)), j), Is(La.Run(Fi.Program.ops(rt, ps)), k), Fi.Program.ops(rt, ps), j, k, few.run(rt, ps, fits), used(rt, ps, h, o, j, has_h, uses_j), used(rt, ps, i, p, k, has_i, uses_k), {==}, {==},
    (%Fi.first.labels(rt, ps) : {Lk.Label.number(Nm.Name.hash(j), j, _) == Lk.Label.number(Nm.Name.hash(k), k, _) : U32}; same))

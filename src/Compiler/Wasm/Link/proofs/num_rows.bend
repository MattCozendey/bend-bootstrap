# Link: the numbers for the names in a home
# =========================================
#
# The linker makes the numbers for the names in the tables of each home once (Homes.rows), and
# finds them by the name of the home. They are the numbers for the object of this home.

import Base
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Np
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_func.bend as F
import ./num_known.bend as Kn
import ./num_slots.bend as L
import ./num_members.bend as Mb
import ./num_mem.bend as Num
import ./num_reg.bend as Num2
import ./num_hash.bend as Num3
import ./num_new.bend as Num4
import ./num_made.bend as Num5
import ./num_step.bend as Num6
import ./num_state.bend as Num7
import ../../../../Incremental/Engine/proofs/terms.bend as Te

# the numbers for an object that is there
def Found(m: Maybe<&2, Ob.Obj>, +l: Lk.Linked) -> Maybe<&2, Ob.Rows>:
  match m:
    case Some{o}:
      Some{Lk.Linked.rows(o, l)}
    case None{}:
      m

# Tries
# -----

def pick(has: Bool, zero: Bool, +l: Lk.Linked, +v: Maybe<&2, Lk.Member>, -lo: Maybe<&2, Ob.Rows>, -hi: Maybe<&2, Ob.Rows>, -lm: Maybe<&2, Lk.Member>, -hm: Maybe<&2, Lk.Member>,
  a: {lo == Found(Lk.Member.obj(lm), l) : Maybe<&2, Ob.Rows>}, b: {hi == Found(Lk.Member.obj(hm), l) : Maybe<&2, Ob.Rows>}) ->
  {Nm.Find.if(Ob.Rows, has, zero, Found(Lk.Member.obj(v), l), u => lo, u => hi) == Found(Lk.Member.obj(Nm.Find.if(Lk.Member, has, zero, v, u => lm, u => hm)), l) : Maybe<&2, Ob.Rows>}:
  match has zero:
    case True{} _:
      {==}
    case False{} True{}:
      a
    case False{} False{}:
      b

# FACT: one finds the numbers where the object is
def trie(t: Nm.Trie<Lk.Member>, +l: Lk.Linked, +b: U32, +h: U32, +k: List<&2, Word(8n)>) -> {Nm.Trie.find(Ob.Rows, Lk.Trie.rows(t, l), b, h, k) == Found(Lk.Member.obj(Nm.Trie.find(Lk.Member, t, b, h, k)), l) : Maybe<&2, Ob.Rows>}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, Some{Lk.Member{+o, +ns}}, +lo, +hi}:
      +c = U32.shr(b)
      pick(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), l, Some{Lk.Member{o, ns}}, Nm.Trie.find(Ob.Rows, Lk.Trie.rows(lo, l), c, h, k), Nm.Trie.find(Ob.Rows, Lk.Trie.rows(hi, l), c, h, k),
        Nm.Trie.find(Lk.Member, lo, c, h, k), Nm.Trie.find(Lk.Member, hi, c, h, k), trie(lo, l, c, h, k), trie(hi, l, c, h, k))
    case Nm.Trie.node{+i, +j, None{}, +lo, +hi}:
      +c = U32.shr(b)
      pick(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), l, None{}, Nm.Trie.find(Ob.Rows, Lk.Trie.rows(lo, l), c, h, k), Nm.Trie.find(Ob.Rows, Lk.Trie.rows(hi, l), c, h, k),
        Nm.Trie.find(Lk.Member, lo, c, h, k), Nm.Trie.find(Lk.Member, hi, c, h, k), trie(lo, l, c, h, k), trie(hi, l, c, h, k))

# Homes
# -----

def side(s: Nt.Side, ms: Lk.Homes<Lk.Member>, -l: Lk.Linked) -> {Lk.Homes.side(Ob.Rows, s, Lk.Homes.rows(ms, l)) == Lk.Trie.rows(Lk.Homes.side(Lk.Member, s, ms), l) : Nm.Trie<Ob.Rows>}:
  match s ms:
    case Nt.Side.call{} Lk.Homes{_, _, _}:
      {==}
    case Nt.Side.value{} Lk.Homes{_, _, _}:
      {==}
    case Nt.Side.tree{} Lk.Homes{_, _, _}:
      {==}

def found.or(m: Maybe<&2, Ob.Obj>, -l: Lk.Linked, -o: Ob.Obj) -> {Maybe.default(&2, Ob.Rows, Found(m, l), Lk.Linked.rows(o, l)) == Lk.Linked.rows(Maybe.default(&2, Ob.Obj, m, o), l) : Ob.Rows}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

# what the program l has of each home is its object in ps
def Members(-ps: List<&2, Nb.Part>, -l: Lk.Linked) -> Type:
  @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> {Lk.Member.obj(Lk.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(l))) == Nb.Parts.find(ps, Nt.Home.def{s, k}) : Maybe<&2, Ob.Obj>}

# LEMMA: a function of the program l gets the numbers for its home
def rows.of(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +f: Lk.Func, own: F.Own(f), run: {Lk.Linked.runtime(l) == rt : Ob.Obj}, members: Members(ps, l)) ->
  L.Rows(rt, ps, l, Te.rows.members(l), Te.rows.runtime(l), f):
  -t1 = Lk.Linked.rows(rt, l)
  %Equal.sym(Lk.Func, f, F.Fn(F.H(f), F.U(f), F.B(f)), F.own.eq(f, own)) : L.Rows(rt, ps, l, Te.rows.members(l), Te.rows.runtime(l), _)
  {\{Nt.Home.rt: Equal.cong(Ob.Obj, Ob.Rows, o => Lk.Linked.rows(o, l), Lk.Linked.runtime(l), rt, run); \{Nt.Home.def: +s => +k => (+ms = Lk.Linked.members(l); -t3 = Lk.Homes.rows(ms, l); +h0 = {Nt.Home.def{s, k} : Nt.Home}; +t5 = Nb.Parts.find(ps, h0); -t4 = Lk.Member.obj(Lk.Homes.get(Lk.Member, h0, ms)); -t2 = Lk.Linked.rows(Maybe.default(&2, Ob.Obj, t5, rt), l); %Equal.sym(Ob.Obj, Lk.Linked.runtime(l), rt, run) : {Lk.Homes.row(h0, Lk.Home.hash(h0), t3, Lk.Linked.rows(_, l)) == t2 : Ob.Rows}; Equal.trans(Ob.Rows, Lk.Homes.row(h0, Lk.Home.hash(h0), t3, t1), Maybe.default(&2, Ob.Rows, Found(t4, l), t1), t2, (+a = Nm.Name.hash(k); +t = Lk.Homes.side(Lk.Member, s, ms); %Equal.sym(Maybe<&2, Lk.Member>, Nm.Trie.get(Lk.Member, k, t), Nm.Trie.find(Lk.Member, t, a, a, k), Np.get.find(Lk.Member, k, t)) : {Lk.Homes.row(Nt.Home.def{s, k}, a, t3, t1) == Maybe.default(&2, Ob.Rows, Found(Lk.Member.obj(_), l), t1) : Ob.Rows}; %Equal.sym(Nm.Trie<Ob.Rows>, Lk.Homes.side(Ob.Rows, s, t3), Lk.Trie.rows(t, l), side(s, ms, l)) : {Maybe.default(&2, Ob.Rows, Nm.Trie.find(Ob.Rows, _, a, a, k), t1) == Maybe.default(&2, Ob.Rows, Found(Lk.Member.obj(Nm.Trie.find(Lk.Member, t, a, a, k)), l), t1) : Ob.Rows}; (%trie(t, l, a, a, k) : {Maybe.default(&2, Ob.Rows, Nm.Trie.find(Ob.Rows, Lk.Trie.rows(t, l), a, a, k), t1) == Maybe.default(&2, Ob.Rows, _, t1) : Ob.Rows}; {==})), (%Equal.sym(Maybe<&2, Ob.Obj>, t4, t5, members(s)(k)) : {Maybe.default(&2, Ob.Rows, Found(_, l), t1) == t2 : Ob.Rows}; found.or(t5, l, rt)))); \{}}} : @h2: Nt.Home -> {Lk.Homes.row(h2, Lk.Home.hash(h2), Te.rows.members(l), Te.rows.runtime(l)) == Lk.Linked.rows(Maybe.default(&2, Ob.Obj, Nb.Parts.find(Con{Nb.Part{Nt.Home.rt{}, rt}, ps}, h2), rt), l) : Ob.Rows}}(F.H(f))

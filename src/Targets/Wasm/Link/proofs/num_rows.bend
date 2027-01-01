# Link: the numbers for the names in a home
# =========================================
#
# The linker makes the numbers for the names in the tables of each home once (Homes.rows), and
# finds them by the name of the home. They are the numbers for the object of this home.

import Base
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../impl.bend as Lk
import ../../../shared/homes.bend as Hm
import ../numbers.bend as Nb
import ./num_func.bend as F
import ./num_known.bend as Kn
import ./num_slots.bend as L
import ./num_members.bend as Mb
import ../../../shared/parts.bend as Pt

# the numbers for an object that is there
def Found(m: Maybe<&2, Ob.Obj>, +l: Lk.Linked) -> Maybe<&2, Ob.Rows>:
  match m:
    case Some{o}:
      Some{Lk.Linked.rows(o, l)}
    case None{}:
      None{}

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

def side(s: Nt.Side, ms: Hm.Homes<Lk.Member>, -l: Lk.Linked) -> {Hm.Homes.side(Ob.Rows, s, Lk.Homes.rows(ms, l)) == Lk.Trie.rows(Hm.Homes.side(Lk.Member, s, ms), l) : Nm.Trie<Ob.Rows>}:
  match s ms:
    case Nt.Side.call{} Hm.Homes{_, _, _}:
      {==}
    case Nt.Side.value{} Hm.Homes{_, _, _}:
      {==}
    case Nt.Side.tree{} Hm.Homes{_, _, _}:
      {==}

# FACT: the numbers that the linker takes for a home, or t0
def row(+s: Nt.Side, +k: List<&2, Word(8n)>, +ms: Hm.Homes<Lk.Member>, +l: Lk.Linked, +t0: Ob.Rows) ->
  {Lk.Homes.row(Nt.Home.def{s, k}, Lk.Home.hash(Nt.Home.def{s, k}), Lk.Homes.rows(ms, l), t0) == Maybe.default(&2, Ob.Rows, Found(Lk.Member.obj(Hm.Homes.get(Lk.Member, Nt.Home.def{s, k}, ms)), l), t0) : Ob.Rows}:
  +a = Nm.Name.hash(k)
  +t = Hm.Homes.side(Lk.Member, s, ms)
  %Equal.sym(Maybe<&2, Lk.Member>, Nm.Trie.get(Lk.Member, k, t), Nm.Trie.find(Lk.Member, t, a, a, k), Np.get.find(Lk.Member, k, t)) :
    {Lk.Homes.row(Nt.Home.def{s, k}, a, Lk.Homes.rows(ms, l), t0) == Maybe.default(&2, Ob.Rows, Found(Lk.Member.obj(_), l), t0) : Ob.Rows}
  %Equal.sym(Nm.Trie<Ob.Rows>, Hm.Homes.side(Ob.Rows, s, Lk.Homes.rows(ms, l)), Lk.Trie.rows(t, l), side(s, ms, l)) :
    {Maybe.default(&2, Ob.Rows, Nm.Trie.find(Ob.Rows, _, a, a, k), t0) == Maybe.default(&2, Ob.Rows, Found(Lk.Member.obj(Nm.Trie.find(Lk.Member, t, a, a, k)), l), t0) : Ob.Rows}
  Equal.cong(Maybe<&2, Ob.Rows>, Ob.Rows, m => Maybe.default(&2, Ob.Rows, m, t0), Nm.Trie.find(Ob.Rows, Lk.Trie.rows(t, l), a, a, k), Found(Lk.Member.obj(Nm.Trie.find(Lk.Member, t, a, a, k)), l), trie(t, l, a, a, k))

def found.or(m: Maybe<&2, Ob.Obj>, -l: Lk.Linked, -o: Ob.Obj) -> {Maybe.default(&2, Ob.Rows, Found(m, l), Lk.Linked.rows(o, l)) == Lk.Linked.rows(Maybe.default(&2, Ob.Obj, m, o), l) : Ob.Rows}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

# what the program l has of each home is its object in ps
def Members(-ps: List<&2, Nb.Part>, -l: Lk.Linked) -> Type:
  @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> {Lk.Member.obj(Hm.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(l))) == Nb.Parts.find(ps, Nt.Home.def{s, k}) : Maybe<&2, Ob.Obj>}

def home(h: Nt.Home, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, run: {Lk.Linked.runtime(l) == rt : Ob.Obj}, members: Members(ps, l)) ->
  {Lk.Homes.row(h, Lk.Home.hash(h), Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l)) == Lk.Linked.rows(Maybe.default(&2, Ob.Obj, Nb.Parts.find(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, h), rt), l) : Ob.Rows}:
  match h:
    case Nt.Home.rt{}:
      Equal.cong(Ob.Obj, Ob.Rows, o => Lk.Linked.rows(o, l), Lk.Linked.runtime(l), rt, run)
    case Nt.Home.def{+s, +k}:
      +ms = Lk.Linked.members(l)
      +h0 = {Nt.Home.def{s, k} : Nt.Home}
      %Equal.sym(Ob.Obj, Lk.Linked.runtime(l), rt, run) : {Lk.Homes.row(h0, Lk.Home.hash(h0), Lk.Homes.rows(ms, l), Lk.Linked.rows(_, l)) == Lk.Linked.rows(Maybe.default(&2, Ob.Obj, Nb.Parts.find(ps, h0), rt), l) : Ob.Rows}
      Equal.trans(Ob.Rows, Lk.Homes.row(h0, Lk.Home.hash(h0), Lk.Homes.rows(ms, l), Lk.Linked.rows(rt, l)), Maybe.default(&2, Ob.Rows, Found(Lk.Member.obj(Hm.Homes.get(Lk.Member, h0, ms)), l), Lk.Linked.rows(rt, l)),
        Lk.Linked.rows(Maybe.default(&2, Ob.Obj, Nb.Parts.find(ps, h0), rt), l), row(s, k, ms, l, Lk.Linked.rows(rt, l)),
        (%Equal.sym(Maybe<&2, Ob.Obj>, Lk.Member.obj(Hm.Homes.get(Lk.Member, h0, ms)), Nb.Parts.find(ps, h0), members(s)(k)) :
          {Maybe.default(&2, Ob.Rows, Found(_, l), Lk.Linked.rows(rt, l)) == Lk.Linked.rows(Maybe.default(&2, Ob.Obj, Nb.Parts.find(ps, h0), rt), l) : Ob.Rows};
         found.or(Nb.Parts.find(ps, h0), l, rt)))

# LEMMA: a function of the program l gets the numbers for its home
def rows.of(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +f: Lk.Func, own: F.Own(f), run: {Lk.Linked.runtime(l) == rt : Ob.Obj}, members: Members(ps, l)) ->
  L.Rows(rt, ps, l, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l), f):
  %Equal.sym(Lk.Func, f, F.Fn(F.H(f), F.U(f), F.B(f)), F.own.eq(f, own)) : L.Rows(rt, ps, l, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l), _)
  home(F.H(f), rt, ps, l, run, members)

# LEMMA: the same for the program that the homes ps make
def rows(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +f: Lk.Func, +new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}, own: F.Own(f)) ->
  L.Rows(rt, ps, Nb.Parts.linked(rt, ps), Lk.Homes.rows(Lk.Linked.members(Nb.Parts.linked(rt, ps)), Nb.Parts.linked(rt, ps)), Lk.Linked.rows(Lk.Linked.runtime(Nb.Parts.linked(rt, ps)), Nb.Parts.linked(rt, ps)), f):
  rows.of(rt, ps, Nb.Parts.linked(rt, ps), f, own, Kn.runtime.is(rt, ps), +s => +k => Mb.member.obj(rt, ps, Nt.Home.def{s, k}, new, fits, {==}))

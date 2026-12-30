# Link: the laws on the numbers of labels
# =======================================
#
# Uses the shared label proofs (Targets/shared/proofs/label_laws.bend) for WASM programs.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../../../shared/label.bend as Lb
import ../../../shared/proofs/label_cells.bend as La
import ../../../shared/proofs/label_laws.bend as Sll
import ./num_first.bend as Fi
import ../../../../Shared/proofs/order.bend as Ord1
import ../../../shared/parts.bend as Pt

# Names in use
# ------------

def nodes.if(has: Bool, zero: Bool, +i: U32, +h: U32, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, -v: Maybe<&2, Ob.Place>, +a: Maybe<&2, Ob.Place>, +b: Maybe<&2, Ob.Place>, +lo: Nm.Trie<Ob.Place>, +hi: Nm.Trie<Ob.Place>,
  eh: {Nm.Node.has(i, j, h, k) == has : Bool}, e: {Maybe.is_some(&2, Ob.Place, Nm.Find.if(Ob.Place, has, zero, v, u => a, u => b)) == True{} : Bool},
  fa: {Maybe.is_some(&2, Ob.Place, a) == True{} : Bool} -> Sll.Pos(La.Nodes(Ob.Place, lo, k)), fb: {Maybe.is_some(&2, Ob.Place, b) == True{} : Bool} -> Sll.Pos(La.Nodes(Ob.Place, hi, k))) ->
  Sll.Pos(Nat.add(La.Nodes(Ob.Place, hi, k), Nat.add(La.Nodes(Ob.Place, lo, k), La.Pick(Lb.Name.cmp(k, j), 1n, 0n)))):
  match has zero:
    case True{} _:
      Sll.pos.r(La.Nodes(Ob.Place, hi, k), Nat.add(La.Nodes(Ob.Place, lo, k), La.Pick(Lb.Name.cmp(k, j), 1n, 0n)), Sll.pos.r(La.Nodes(Ob.Place, lo, k), La.Pick(Lb.Name.cmp(k, j), 1n, 0n),
        (%Equal.sym(Cmp, Lb.Name.cmp(k, j), EQ{}, Sll.cmp.same(j, k, Np.same.t(U32.is_eq(i, h), j, k, eh))) : Sll.Pos(La.Pick(_, 1n, 0n)); {==})))
    case False{} True{}:
      Sll.pos.r(La.Nodes(Ob.Place, hi, k), Nat.add(La.Nodes(Ob.Place, lo, k), La.Pick(Lb.Name.cmp(k, j), 1n, 0n)), Sll.pos.l(La.Nodes(Ob.Place, lo, k), La.Pick(Lb.Name.cmp(k, j), 1n, 0n), fa(e)))
    case False{} False{}:
      Sll.pos.l(La.Nodes(Ob.Place, hi, k), Nat.add(La.Nodes(Ob.Place, lo, k), La.Pick(Lb.Name.cmp(k, j), 1n, 0n)), fb(e))

# a name that one finds in a table has a node there
def nodes.find(t: Nm.Trie<Ob.Place>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, e: {Maybe.is_some(&2, Ob.Place, Nm.Trie.find(Ob.Place, t, b, h, k)) == True{} : Bool}) -> Sll.Pos(La.Nodes(Ob.Place, t, k)):
  match t:
    case Nm.Trie.empty{}:
      K.ff(Sll.Pos(0n), e)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      nodes.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, h, k, j, v, Nm.Trie.find(Ob.Place, lo, U32.shr(b), h, k), Nm.Trie.find(Ob.Place, hi, U32.shr(b), h, k), lo, hi, {==}, e,
        q => nodes.find(lo, U32.shr(b), h, k, q), q => nodes.find(hi, U32.shr(b), h, k, q))

def more.pos(+t: Nm.Trie<Ob.Place>, +r: La.Ops(), +k: List<&2, Word(8n)>, h: Sll.Pos(Nat.add(La.Nodes(Ob.Place, t, k), La.Count(r, k)))) -> Sll.Pos(La.Count(La.More(Ob.Place, t, r), k)):
  %Equal.sym(Nat, La.Count(La.More(Ob.Place, t, r), k), Nat.add(La.Nodes(Ob.Place, t, k), La.Count(r, k)), La.count.more(Ob.Place, t, r, k)) : Sll.Pos(_)
  h

# more parts keep a name in use
def parts.keep(ps: List<&2, Nb.Part>, +r: La.Ops(), +k: List<&2, Word(8n)>, h: Sll.Pos(La.Count(r, k))) -> Sll.Pos(La.Count(Fi.Parts.ops(ps, r), k)):
  match ps:
    case Nil{}:
      h
    case Con{Pt.Part{_, +o}, +rest}:
      parts.keep(rest, La.More(Ob.Place, Lk.Obj.labels(o), r), k, more.pos(Lk.Obj.labels(o), r, k, Sll.pos.r(La.Nodes(Ob.Place, Lk.Obj.labels(o), k), La.Count(r, k), h)))

def Uses(+o: Ob.Obj, +k: List<&2, Word(8n)>) -> Data:
  {Nb.Obj.uses(o, k) == True{} : Bool}

def uses.pos(+o: Ob.Obj, +k: List<&2, Word(8n)>, h: Uses(o, k)) -> Sll.Pos(La.Nodes(Ob.Place, Lk.Obj.labels(o), k)):
  nodes.find(Lk.Obj.labels(o), Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(Ob.Place, m => {Maybe.is_some(&2, Ob.Place, m) == True{} : Bool}, k, Lk.Obj.labels(o), h))

def used.if(it: Bool, +q: Ob.Obj, +o: Ob.Obj, +m: Maybe<&2, Ob.Obj>, +k: List<&2, Word(8n)>, +r: La.Ops(), +rest: List<&2, Nb.Part>, e: {Nb.Parts.find.if(it, q, u => m) == Some{o} : Maybe<&2, Ob.Obj>}, h: Uses(o, k),
  ih: {m == Some{o} : Maybe<&2, Ob.Obj>} -> Uses(o, k) -> Sll.Pos(La.Count(Fi.Parts.ops(rest, La.More(Ob.Place, Lk.Obj.labels(q), r)), k))) -> Sll.Pos(La.Count(Fi.Parts.ops(rest, La.More(Ob.Place, Lk.Obj.labels(q), r)), k)):
  match it:
    case True{}:
      parts.keep(rest, La.More(Ob.Place, Lk.Obj.labels(q), r), k, more.pos(Lk.Obj.labels(q), r, k, Sll.pos.l(La.Nodes(Ob.Place, Lk.Obj.labels(q), k), La.Count(r, k), uses.pos(q, k,
        (%Equal.sym(Ob.Obj, q, o, K.some.inj(Ob.Obj, q, o, e)) : Uses(_, k); h)))))
    case False{}:
      ih(e, h)

# a label of one of the parts is in use
def used.parts(ps: List<&2, Nb.Part>, +r: La.Ops(), +i: Nt.Home, +o: Ob.Obj, +k: List<&2, Word(8n)>, e: {Nb.Parts.find(ps, i) == Some{o} : Maybe<&2, Ob.Obj>}, h: Uses(o, k)) -> Sll.Pos(La.Count(Fi.Parts.ops(ps, r), k)):
  match ps:
    case Nil{}:
      K.none.some(Ob.Obj, Sll.Pos(La.Count(r, k)), o, e)
    case Con{Pt.Part{+j, +q}, +rest}:
      used.if(Nb.Home.is_eq(i, j), q, o, Nb.Parts.find(rest, i), k, r, rest, e, h, a => b => used.parts(rest, La.More(Ob.Place, Lk.Obj.labels(q), r), i, o, k, a, b))

def used.first(it: Bool, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +i: Nt.Home, +o: Ob.Obj, +k: List<&2, Word(8n)>, e: {Nb.Parts.find.if(it, rt, u => Nb.Parts.find(ps, i)) == Some{o} : Maybe<&2, Ob.Obj>}, h: Uses(o, k)) -> Sll.Pos(La.Count(Fi.Program.ops(rt, ps), k)):
  match it:
    case True{}:
      more.pos(Lk.Obj.labels(rt), Fi.Parts.ops(ps, Nil{}), k, Sll.pos.l(La.Nodes(Ob.Place, Lk.Obj.labels(rt), k), La.Count(Fi.Parts.ops(ps, Nil{}), k), uses.pos(rt, k, (%Equal.sym(Ob.Obj, rt, o, K.some.inj(Ob.Obj, rt, o, e)) : Uses(_, k); h))))
    case False{}:
      more.pos(Lk.Obj.labels(rt), Fi.Parts.ops(ps, Nil{}), k, Sll.pos.r(La.Nodes(Ob.Place, Lk.Obj.labels(rt), k), La.Count(Fi.Parts.ops(ps, Nil{}), k), used.parts(ps, Nil{}, i, o, k, e, h)))

# FACT: a label that an object of the program uses is in use
def used(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +i: Nt.Home, +o: Ob.Obj, +k: List<&2, Word(8n)>, e: {Nb.Parts.find(Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, i) == Some{o} : Maybe<&2, Ob.Obj>}, h: Uses(o, k)) -> Sll.Pos(La.Count(Fi.Program.ops(rt, ps), k)):
  used.first(Nb.Home.is_eq(i, Nt.Home.rt{}), rt, ps, i, o, k, e, h)

# The laws
# --------

def Kinds(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> Lb.Labels:
  Lk.Linked.labels(Nb.Parts.linked(rt, ps))

def few(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}) -> Sll.Few(Kinds(rt, ps)):
  Fi.fits.others(Nb.Parts.linked(rt, ps), fits)

def few.run(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}) -> Sll.Few(La.Run(Fi.Program.ops(rt, ps))):
  %Fi.first.labels(rt, ps) : Sll.Few(_)
  few(rt, ps, fits)

def Nb.a_label_has_a_small_number(rt, ps, new, fits, k):
  Sll.small.if(Sll.Is(Kinds(rt, ps), k), Kinds(rt, ps), k, few(rt, ps, fits))

def below(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}, +k: List<&2, Word(8n)>) -> {U32.is_lt(Nb.Num.label(Nb.Parts.linked(rt, ps), k), 16777216) == True{} : Bool}:
  Sll.flat.if(Sll.Is(Kinds(rt, ps), k), Kinds(rt, ps), k, few(rt, ps, fits))

def Nb.a_used_label_has_its_number(rt, ps, new, fits, h, o, k, there, uses):
  %Equal.sym(Lb.Labels, Kinds(rt, ps), La.Run(Fi.Program.ops(rt, ps)), Fi.first.labels(rt, ps)) : {U32.is_le(64, Lb.Label.number(Nm.Name.hash(k), k, _)) == True{} : Bool}
  Ord1.le.trans(64, 66, Lb.Label.number(Nm.Name.hash(k), k, La.Run(Fi.Program.ops(rt, ps))), {==},
    Sll.big.if(Sll.Is(La.Run(Fi.Program.ops(rt, ps)), k), Fi.Program.ops(rt, ps), k, few.run(rt, ps, fits), used(rt, ps, h, o, k, there, uses), {==}))

def Nb.two_labels_have_two_numbers(rt, ps, new, fits, h, i, o, p, j, k, has_h, has_i, uses_j, uses_k, same):
  Sll.two.if(Sll.Is(La.Run(Fi.Program.ops(rt, ps)), j), Sll.Is(La.Run(Fi.Program.ops(rt, ps)), k), Fi.Program.ops(rt, ps), j, k, few.run(rt, ps, fits), used(rt, ps, h, o, j, has_h, uses_j), used(rt, ps, i, p, k, has_i, uses_k), {==}, {==},
    (%Fi.first.labels(rt, ps) : {Lb.Label.number(Nm.Name.hash(j), j, _) == Lb.Label.number(Nm.Name.hash(k), k, _) : U32}; same))

# The engine: a def is the same as itself
# =======================================
#
# So a move that leaves a def as it is does not find it to differ (of.free).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ../../../Book/Same/impl.bend as Sm
import ./sets.bend as St
import ./diff.bend as Df
import ./picks.bend as Pk

def and.yes(a: Bool, -b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      g
    case False{}:
      h

def then.yes(a: Bool, -b: Unit -> Bool, h: {a == True{} : Bool}, g: {b(Unit{}) == True{} : Bool}) -> {Sm.Bool.then(a, b) == True{} : Bool}:
  match a:
    case True{}:
      g
    case False{}:
      h

def nat.refl(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      nat.refl(p)

def quan.refl(q: Bk.Quan) -> {Sm.Quan.same(q, q) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def names.refl(ks: List<&2, List<&2, Word(8n)>>) -> {Sm.Names.same(ks, ks) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      then.yes(Sd.Name.is_eq(k, k), _ => Sm.Names.same(rest, rest), Np.name.refl(k), names.refl(rest))

def term.refl(t: Bk.Term) -> {Sm.Term.same(t, t) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+n}:
      nat.refl(n)
    case Bk.Term.Ref{+k}:
      Np.name.refl(k)
    case Bk.Term.Ann{+a, +b}:
      then.yes(Sm.Term.same(a, a), _ => Sm.Term.same(b, b), term.refl(a), term.refl(b))
    case Bk.Term.Let{+q, +a, +b}:
      then.yes(Sm.Quan.same(q, q), _ => Sm.Bool.then(Sm.Term.same(a, a), _ => Sm.Term.same(b, b)), quan.refl(q), then.yes(Sm.Term.same(a, a), _ => Sm.Term.same(b, b), term.refl(a), term.refl(b)))
    case Bk.Term.Typ{+a}:
      term.refl(a)
    case Bk.Term.Min{+a, +b}:
      then.yes(Sm.Term.same(a, a), _ => Sm.Term.same(b, b), term.refl(a), term.refl(b))
    case Bk.Term.All{+q, +a, +b}:
      then.yes(Sm.Quan.same(q, q), _ => Sm.Bool.then(Sm.Term.same(a, a), _ => Sm.Term.same(b, b)), quan.refl(q), then.yes(Sm.Term.same(a, a), _ => Sm.Term.same(b, b), term.refl(a), term.refl(b)))
    case Bk.Term.Lam{+q, +a}:
      then.yes(Sm.Quan.same(q, q), _ => Sm.Term.same(a, a), quan.refl(q), term.refl(a))
    case Bk.Term.App{+q, +a, +b}:
      then.yes(Sm.Quan.same(q, q), _ => Sm.Bool.then(Sm.Term.same(a, a), _ => Sm.Term.same(b, b)), quan.refl(q), then.yes(Sm.Term.same(a, a), _ => Sm.Term.same(b, b), term.refl(a), term.refl(b)))
    case Bk.Term.Sig{+q, +a, +b}:
      then.yes(Sm.Quan.same(q, q), _ => Sm.Bool.then(Sm.Term.same(a, a), _ => Sm.Term.same(b, b)), quan.refl(q), then.yes(Sm.Term.same(a, a), _ => Sm.Term.same(b, b), term.refl(a), term.refl(b)))
    case Bk.Term.Tup{+q, +a, +b}:
      then.yes(Sm.Quan.same(q, q), _ => Sm.Bool.then(Sm.Term.same(a, a), _ => Sm.Term.same(b, b)), quan.refl(q), then.yes(Sm.Term.same(a, a), _ => Sm.Term.same(b, b), term.refl(a), term.refl(b)))
    case Bk.Term.Prj{+a}:
      term.refl(a)
    case Bk.Term.Enu{+n}:
      names.refl(n)
    case Bk.Term.Lab{+k}:
      Np.name.refl(k)
    case Bk.Term.Mat{+k, +a, +b}:
      then.yes(Sd.Name.is_eq(k, k), _ => Sm.Bool.then(Sm.Term.same(a, a), _ => Sm.Term.same(b, b)), Np.name.refl(k), then.yes(Sm.Term.same(a, a), _ => Sm.Term.same(b, b), term.refl(a), term.refl(b)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +c}:
      then.yes(Sm.Term.same(a, a), _ => Sm.Bool.then(Sm.Term.same(b, b), _ => Sm.Term.same(c, c)), term.refl(a), then.yes(Sm.Term.same(b, b), _ => Sm.Term.same(c, c), term.refl(b), term.refl(c)))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, +b, +c}:
      then.yes(Sm.Term.same(a, a), _ => Sm.Bool.then(Sm.Term.same(b, b), _ => Sm.Term.same(c, c)), term.refl(a), then.yes(Sm.Term.same(b, b), _ => Sm.Term.same(c, c), term.refl(b), term.refl(c)))

def bool.refl(b: Bool) -> {Eg.Bool.same(b, b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def def.refl(d: Maybe<&2, Bk.Def>) -> {Eg.Def.same(d, d) == True{} : Bool}:
  match d:
    case Some{Bk.Def{+k, +t, +v, +o}}:
      and.yes(Bool.and(Bool.and(Sd.Name.is_eq(k, k), Sm.Term.same(v, v)), Sm.Term.same(t, t)), Eg.Bool.same(o, o), and.yes(Bool.and(Sd.Name.is_eq(k, k), Sm.Term.same(v, v)), Sm.Term.same(t, t), and.yes(Sd.Name.is_eq(k, k), Sm.Term.same(v, v), Np.name.refl(k), term.refl(v)), term.refl(t)), bool.refl(o))
    case None{}:
      {==}

# What a move finds
# -----------------

# k is in neither of the sets
def Free(r: Eg.Diff, +k: List<&2, Word(8n)>) -> Data:
  K.P2(St.Out(Df.Ds(r), k), St.Out(Df.Ss(r), k))

def sig.other(b: Bool, +j: List<&2, Word(8n)>, r: Eg.Diff, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, k) == False{} : Bool}, f: Free(r, k)) -> Free(Eg.Diff.sig(b, j, r), k):
  match b r:
    case True{} Eg.Diff{_, _}:
      f
    case False{} Eg.Diff{_, +ss}:
      (x, y) = f
      Tuple{x, Pk.add.other(j, ss, k, n, y)}

def def.other(b: Bool, +j: List<&2, Word(8n)>, +f: Maybe<&2, Nv.Sig>, +g: Maybe<&2, Nv.Sig>, r: Eg.Diff, +k: List<&2, Word(8n)>, +n: {Sd.Name.is_eq(j, k) == False{} : Bool}, h: Free(r, k)) -> Free(Eg.Diff.def(b, j, f, g, r), k):
  match b r:
    case True{} Eg.Diff{_, _}:
      h
    case False{} Eg.Diff{+ks, +ss}:
      (x, y) = h
      sig.other(Eg.Sig.same(f, g), j, Eg.Diff{Eg.Picked.add(j, ks), ss}, k, n, Tuple{Pk.add.other(j, ks, k, n, x), y})

def of.step(b: Bool, +j: List<&2, Word(8n)>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, +u: {Nm.Trie.get(Bk.Def, k, ds) == Nm.Trie.get(Bk.Def, k, es) : Maybe<&2, Bk.Def>}, h: Free(r, k)) ->
  Free(Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, j, es), Nm.Trie.get(Bk.Def, j, ds)), j, Nm.Trie.get(Nv.Sig, j, fg), Nm.Trie.get(Nv.Sig, j, sg), r), k):
  match b:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : Free(Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, _, es), Nm.Trie.get(Bk.Def, _, ds)), _, Nm.Trie.get(Nv.Sig, _, fg), Nm.Trie.get(Nv.Sig, _, sg), r), k)
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, ds), Nm.Trie.get(Bk.Def, k, es), u) : Free(Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), _), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r), k)
      %Equal.sym(Bool, Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, es)), True{}, def.refl(Nm.Trie.get(Bk.Def, k, es))) : Free(Eg.Diff.def(_, k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r), k)
      h
    case False{}:
      def.other(Eg.Def.same(Nm.Trie.get(Bk.Def, j, es), Nm.Trie.get(Bk.Def, j, ds)), j, Nm.Trie.get(Nv.Sig, j, fg), Nm.Trie.get(Nv.Sig, j, sg), r, k, e, h)

# FACT: a def that is the same in both maps is not found to differ, nor is its signature
def of.free(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +k: List<&2, Word(8n)>, +u: {Nm.Trie.get(Bk.Def, k, ds) == Nm.Trie.get(Bk.Def, k, es) : Maybe<&2, Bk.Def>}, h: Free(r, k)) -> Free(Eg.Diff.of(js, es, fg, ds, sg, r), k):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      of.free(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, j, es), Nm.Trie.get(Bk.Def, j, ds)), j, Nm.Trie.get(Nv.Sig, j, fg), Nm.Trie.get(Nv.Sig, j, sg), r), k, u, of.step(Sd.Name.is_eq(j, k), j, es, fg, ds, sg, r, k, {==}, u, h))

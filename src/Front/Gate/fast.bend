import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/Facts/impl.bend as Fx
import ../../Compiler/Names/impl.bend as Nm
import ../../Solver/Core/rest.bend as Y

# Fast single-pass gate check for mode M
# ======================================
#
# Checks a book with the same solver question (Fx.Links.question) that Compiler/Build asks, together with
# a linear check that the book has distinct non-% names in live-call order and is covered by the walk from
# main. When this succeeds, mode M gets both the gate's laws and Build's found flag in one solver run.

# whether every live Ref in t is either self or already in seen
def Term.before(t: Bk.Term, +self: List<&2, Word(8n)>, +seen: Nm.Trie<Bool>) -> Bool:
  match t:
    case Bk.Term.Ref{+j}:
      Sd.Bool.or_else(Sd.Name.is_eq(j, self), u => Y.Marks.has(j, seen))
    case Bk.Term.Ann{x, _}:
      Term.before(x, self, seen)
    case Bk.Term.Let{q, v, f}:
      Sd.Bool.then(Sd.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Term.before(v, self, seen)), u => Term.before(f, self, seen))
    case Bk.Term.Min{a, b}:
      Sd.Bool.then(Term.before(a, self, seen), u => Term.before(b, self, seen))
    case Bk.Term.Lam{_, f}:
      Term.before(f, self, seen)
    case Bk.Term.App{q, f, x}:
      Sd.Bool.then(Term.before(f, self, seen), u => Sd.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Term.before(x, self, seen)))
    case Bk.Term.Tup{q, a, b}:
      Sd.Bool.then(Sd.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Term.before(a, self, seen)), u => Term.before(b, self, seen))
    case Bk.Term.Prj{h}:
      Term.before(h, self, seen)
    case Bk.Term.Mat{_, h, m}:
      Sd.Bool.then(Term.before(h, self, seen), u => Term.before(m, self, seen))
    case Bk.Term.Rwt{e, _, f}:
      Sd.Bool.then(Term.before(e, self, seen), u => Term.before(f, self, seen))
    case _:
      True{}

# whether ds has distinct non-% names, with every live call naming self or an earlier def of ds
def Defs.order(ds: List<&2, Bk.Def>, +seen: Nm.Trie<Bool>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{+k, _, v, _}, rest}:
      Sd.Bool.then(Bool.not(Y.Marks.has(k, seen)), u =>
        Sd.Bool.then(Bool.not(Fx.Name.is_own(k)), u =>
          Sd.Bool.then(Term.before(v, k, seen), u =>
            Defs.order(rest, Y.Marks.put(k, seen)))))

# the names of ds marked in s
def Defs.marks(ds: List<&2, Bk.Def>, s: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match ds:
    case Nil{}:
      s
    case Con{Bk.Def{k, _, _, _}, rest}:
      Defs.marks(rest, Y.Marks.put(k, s))

# whether every def of ds is marked in s
def Defs.in_marks(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{k, _, _, _}, rest}:
      Sd.Bool.then(Y.Marks.has(k, s), u => Defs.in_marks(rest, s))

# whether q is a whole found question covering all defs of ds
def Question.fast(k: U32, ds: List<&2, Bk.Def>, q: Maybe<&2, Fx.Question>) -> Bool:
  match q:
    case Some{Fx.Question{+used, ls}}:
      Sd.Bool.then(Defs.in_marks(ds, Defs.marks(used, Nm.Trie.empty{})), u =>
        Sd.Bool.then(Fx.Book.whole(used), u =>
          Fx.Defs.are_found(k, used, ls)))
    case None{}:
      False{}

# single-pass check: order + coverage + whole + solver found
def Book.fast(k: Nat, +ds: List<&2, Bk.Def>) -> Bool:
  match k:
    case 0n:
      False{}
    case 1n+p:
      Sd.Bool.then(Defs.order(ds, Nm.Trie.empty{}), u =>
        Question.fast(U32.from_nat(1n+p), ds, Fx.Links.question(Fx.Trie.links(Fx.Defs.of(ds)))))

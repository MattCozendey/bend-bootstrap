# Facts: what the answer True says
# ================================
#
# The answer True for the defs of t: main has a def, the walk from it came to its end, and the
# book that the solver got is typed and live, with each name once. A program runs in that book as
# in the source's book.

import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Program/impl.bend as Pg
import ../Names/impl.bend as Nm
import ../../Shared/proofs/kit.bend as K
import ./impl.bend as F
import ./proofs/ask.bend as As
import ./proofs/links.bend as Li
import ./proofs/used_walk.bend as Wk
import ./proofs/groups.bend as Gro

# n: the room of the walk
type Used<-t: Nm.Trie<Bk.Def>, -n: Nat> is Type:
  Used{
    k: List<&2, Word(8n)>,
    T: Bk.Term,
    v: Bk.Term,
    o: Bool,
    seen: Nm.Trie<Unit>,
    out: List<&2, Bk.Def>,
    more: List<&2, List<&2, Word(8n)>>,
    main: {Nm.Trie.get(Bk.Def, Pg.Program.name.main(), t) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
    walk: {F.Used.walk(n, t) == F.Walk{seen, out, more, True{}} : F.Walk},
    good: As.Good(F.Used.book(T, out))}

def Book.asked(m: Maybe<&2, F.Question>) -> List<&2, Bk.Def>:
  match m:
    case Some{F.Question{ds, _}}:
      ds
    case None{}:
      Nil{}

def question.good(m: Maybe<&2, F.Question>, +k: U32, h: K.Yes(F.Question.is_found(k, m))) -> As.Good(Book.asked(m)):
  match m:
    case Some{F.Question{+ds, +ls}}:
      As.found.good(ds, k, ls, h)
    case None{}:
      K.ff(As.Good(Nil{}), h)

def walk.good(w: F.Walk, +k: U32, +n: Nat, +t: Nm.Trie<Bk.Def>, +j: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  em: {Nm.Trie.get(Bk.Def, Pg.Program.name.main(), t) == Some{Bk.Def{j, T, v, o}} : Maybe<&2, Bk.Def>}, ew: {F.Used.walk(n, t) == w : F.Walk}, +ls: F.Links, h: K.Yes(F.Question.is_found(k, F.Walk.question(T, w, ls)))) -> Used<t, n>:
  match w:
    case F.Walk{+seen, +out, +more, True{}}:
      Used{j, T, v, o, seen, out, more, em, ew, question.good(F.Walk.question(T, w, ls), k, h)}
    case F.Walk{_, _, _, False{}}:
      K.ff(Used<t, n>, h)

def main.good(m: Maybe<&2, Bk.Def>, +k: U32, +n: Nat, +t: Nm.Trie<Bk.Def>, em: {Nm.Trie.get(Bk.Def, Pg.Program.name.main(), t) == m : Maybe<&2, Bk.Def>}, en: {F.Walk.room() == n : Nat}, +on: F.Links,
  h: K.Yes(F.Question.is_found(k, F.Main.question(F.Link.may(m), F.Trie.links(t), on)))) -> Used<t, n>:
  match m:
    case None{}:
      K.ff(Used<t, n>, h)
    case Some{Bk.Def{+j, +T, +v, +o}}:
      +ls = F.Trie.links(t)
      walk.good(F.Used.walk(n, t), k, n, t, j, T, v, o, em, {==}, on,
        (%Li.walk(n, t) : K.Yes(F.Question.is_found(k, F.Walk.question(T, _, on)));
          (%en : K.Yes(F.Question.is_found(k, F.Walk.question(T, F.Links.walk(_, ls), on))); h : K.Yes(F.Question.is_found(k, F.Walk.question(T, F.Links.walk(n, ls), on))))))

def if.good(k: Nat, +t: Nm.Trie<Bk.Def>, +n: Nat, en: {F.Walk.room() == n : Nat}, h: K.Yes(F.Found.if(k, u => t))) -> Used<t, n>:
  match k:
    case 0n:
      K.ff(Used<t, n>, h)
    case 1n++p:
      +t1 = Nm.Trie.get(Bk.Def, Pg.Program.name.main(), t)
      main.good(t1, U32.from_nat(1n+p), n, t, {==}, en, F.Links.on(F.Link.starts(F.Link.may(t1)), F.Trie.links(t)),
        (%Li.get.links(t, Pg.Program.name.main()) : K.Yes(F.Question.is_found(U32.from_nat(1n+p), F.Main.question(_, F.Trie.links(t), F.Links.on(F.Link.starts(_), F.Trie.links(t))))); h))

# es is typed and live, and a program runs in it as in ds: the same term after any number m of steps
def Checked(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>) -> Type:
  Sigma<As.Good(es), _ => @+m: Nat -> @+i: List<&2, Word(8n)> -> {Ev.Eval.steps(m, ds, Pg.Program.start(i)) == Ev.Eval.steps(m, es, Pg.Program.start(i)) : Maybe<Bk.Term>}>

def used.checked(+ds: List<&2, Bk.Def>, +n: Nat, u: Used<F.Defs.of(ds), n>) -> Sigma<List<&2, Bk.Def>, es => Checked(ds, es)>:
  match u:
    case Used{_, +T, _, _, seen, +out, more, _, +walk, good}:
      Tuple{F.Used.book(T, out), Tuple{good, m => i => Wk.runs(n, ds, seen, out, more, walk, T, m, i)}}

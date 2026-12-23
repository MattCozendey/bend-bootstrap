import Base
import ../../../Book/impl.bend as Bk
import ../impl.bend as T
import ../machine.bend as M
import ../conv.bend as C
import ./reads.bend as Rd

# Reads of the comparisons
# ========================
#
# The comparisons read only what they log (./reads.bend has the predicate and the machine).
# same_same and fits_same: C.Val.same and C.Val.fits give the same answer, with the same log,
# under each table of bodies that agrees with their own on the log that they GAVE. same_grows
# and fits_grows: that log is the start log with reads of bodies put in front. The entries that
# compare two values as they stand (C.Val.peel, C.Val.alike, C.Val.suits, C.Val.tops) take no
# table, so their result is the same in every book: there is nothing to prove of them.

def Got.log(g: C.Got) -> List<&2, Nat>:
  match g:
    case C.Got{_, log}:
      log

# Answers in turn
# ---------------

def and_grows(-from: List<&2, Nat>, g: C.Got, -next: List<&2, Nat> -> C.Got, a: Rd.Log.Runs(from, Got.log(g)), b: Rd.Log.Runs(Got.log(g), Got.log(next(Got.log(g))))) -> Rd.Log.Runs(from, Got.log(C.Got.and(g, next))):
  match g:
    case C.Got{C.Ans.yes{}, log}:
      Rd.runs_trans(from, log, Got.log(next(log)), a, b)
    case C.Got{C.Ans.no{}, log}:
      a
    case C.Got{C.Ans.stop{}, log}:
      a

def and_ext(g: C.Got, -next: List<&2, Nat> -> C.Got, b: Rd.Log.Runs(Got.log(g), Got.log(next(Got.log(g))))) -> Rd.Log.Runs(Got.log(g), Got.log(C.Got.and(g, next))):
  match g:
    case C.Got{C.Ans.yes{}, log}:
      b
    case C.Got{C.Ans.no{}, log}:
      Rd.runs_refl(log)
    case C.Got{C.Ans.stop{}, log}:
      Rd.runs_refl(log)

def and_same(-tb: M.Table<T.Tm>, -ub: M.Table<T.Tm>, g: C.Got, -n1: List<&2, Nat> -> C.Got, -n2: List<&2, Nat> -> C.Got, h: Rd.Log.Agrees(True{}, tb, ub, Got.log(C.Got.and(g, n1))), rec: Rd.Log.Agrees(True{}, tb, ub, Got.log(n1(Got.log(g)))) -> {n1(Got.log(g)) == n2(Got.log(g)) : C.Got}) -> {C.Got.and(g, n1) == C.Got.and(g, n2) : C.Got}:
  match g:
    case C.Got{C.Ans.yes{}, log}:
      rec(h)
    case C.Got{C.Ans.no{}, log}:
      {==}
    case C.Got{C.Ans.stop{}, log}:
      {==}

def or_grows(-from: List<&2, Nat>, g: C.Got, -next: List<&2, Nat> -> C.Got, a: Rd.Log.Runs(from, Got.log(g)), b: Rd.Log.Runs(Got.log(g), Got.log(next(Got.log(g))))) -> Rd.Log.Runs(from, Got.log(C.Got.or(g, next))):
  match g:
    case C.Got{C.Ans.yes{}, log}:
      a
    case C.Got{C.Ans.no{}, log}:
      Rd.runs_trans(from, log, Got.log(next(log)), a, b)
    case C.Got{C.Ans.stop{}, log}:
      Rd.runs_trans(from, log, Got.log(next(log)), a, b)

def or_ext(g: C.Got, -next: List<&2, Nat> -> C.Got, b: Rd.Log.Runs(Got.log(g), Got.log(next(Got.log(g))))) -> Rd.Log.Runs(Got.log(g), Got.log(C.Got.or(g, next))):
  match g:
    case C.Got{C.Ans.yes{}, log}:
      Rd.runs_refl(log)
    case C.Got{C.Ans.no{}, log}:
      b
    case C.Got{C.Ans.stop{}, log}:
      b

def or_same(-tb: M.Table<T.Tm>, -ub: M.Table<T.Tm>, g: C.Got, -n1: List<&2, Nat> -> C.Got, -n2: List<&2, Nat> -> C.Got, h: Rd.Log.Agrees(True{}, tb, ub, Got.log(C.Got.or(g, n1))), rec: Rd.Log.Agrees(True{}, tb, ub, Got.log(n1(Got.log(g)))) -> {n1(Got.log(g)) == n2(Got.log(g)) : C.Got}) -> {C.Got.or(g, n1) == C.Got.or(g, n2) : C.Got}:
  match g:
    case C.Got{C.Ans.yes{}, log}:
      {==}
    case C.Got{C.Ans.no{}, log}:
      rec(h)
    case C.Got{C.Ans.stop{}, log}:
      rec(h)

# Conversion
# ----------

# the log of a conversion is its start log with reads of bodies put in front
def conv_grows(n: Nat, +m: Nat, +tb: M.Table<T.Tm>, todo: List<&2, C.Todo>, +log: List<&2, Nat>) -> Rd.Log.Runs(log, Got.log(C.Conv.all(n, m, tb, todo, log))):
  match n todo:
    case 0n Nil{}:
      Rd.runs_refl(log)
    case 0n Con{C.Todo.fail{}, rest}:
      Rd.runs_refl(log)
    case 0n Con{C.Todo.stop{}, rest}:
      Rd.runs_refl(log)
    case 0n Con{C.Todo.pair{l, a, b}, rest}:
      Rd.runs_refl(log)
    case 1n+p Nil{}:
      Rd.runs_refl(log)
    case 1n+p Con{C.Todo.fail{}, rest}:
      Rd.runs_refl(log)
    case 1n+p Con{C.Todo.stop{}, rest}:
      Rd.runs_refl(log)
    case 1n+p Con{C.Todo.pair{+l, +a, +b}, +rest}:
      Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Conv.all(p, m, tb, C.Conv.next(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))))), Rd.force_grows(m, tb, a, log), Rd.runs_trans(M.Ran.log(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Conv.all(p, m, tb, C.Conv.next(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))))), Rd.force_grows(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log))), conv_grows(p, m, tb, C.Conv.next(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))))))

# a conversion reads only what it logs: under a table ub that agrees with tb on the log that
# the conversion with tb gave, it gives the same answer and the same log
def conv_same(n: Nat, +m: Nat, +tb: M.Table<T.Tm>, +ub: M.Table<T.Tm>, todo: List<&2, C.Todo>, +log: List<&2, Nat>, +h: Rd.Log.Agrees(True{}, tb, ub, Got.log(C.Conv.all(n, m, tb, todo, log)))) -> {C.Conv.all(n, m, tb, todo, log) == C.Conv.all(n, m, ub, todo, log) : C.Got}:
  match n todo:
    case 0n Nil{}:
      {==}
    case 0n Con{C.Todo.fail{}, rest}:
      {==}
    case 0n Con{C.Todo.stop{}, rest}:
      {==}
    case 0n Con{C.Todo.pair{l, a, b}, rest}:
      {==}
    case 1n+p Nil{}:
      {==}
    case 1n+p Con{C.Todo.fail{}, rest}:
      {==}
    case 1n+p Con{C.Todo.stop{}, rest}:
      {==}
    case 1n++p Con{C.Todo.pair{+l, +a, +b}, +rest}:
      +hy = Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Conv.all(p, m, tb, C.Conv.next(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))))), conv_grows(p, m, tb, C.Conv.next(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log))), hy)) : {C.Conv.all(p, m, tb, C.Conv.next(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log))))) == C.Conv.all(p, m, ub, C.Conv.next(l, M.Ran.val(_), M.Ran.val(M.Val.force(m, ub, b, M.Ran.log(_))), rest), M.Ran.log(M.Val.force(m, ub, b, M.Ran.log(_)))) : C.Got}
      %Rd.force_same(m, tb, ub, b, M.Ran.log(M.Val.force(m, tb, a, log)), hy) : {C.Conv.all(p, m, tb, C.Conv.next(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log))))) == C.Conv.all(p, m, ub, C.Conv.next(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(_), rest), M.Ran.log(_)) : C.Got}
      conv_same(p, m, tb, ub, C.Conv.next(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), h)

# the log of C.Val.same is its start log with reads of bodies put in front
def same_grows(+m: Nat, +tb: M.Table<T.Tm>, l: Nat, a: M.Val, b: M.Val, +log: List<&2, Nat>) -> Rd.Log.Runs(log, Got.log(C.Val.same(m, tb, l, a, b, log))):
  conv_grows(4000000000n, m, tb, Con{C.Todo.pair{l, a, b}, Nil{}}, log)

# C.Val.same reads only what it logs: under a table ub that agrees with tb on the log that it
# gave with tb, it gives the same answer and the same log
def same_same(+m: Nat, +tb: M.Table<T.Tm>, +ub: M.Table<T.Tm>, l: Nat, a: M.Val, b: M.Val, +log: List<&2, Nat>, +h: Rd.Log.Agrees(True{}, tb, ub, Got.log(C.Val.same(m, tb, l, a, b, log)))) -> {C.Val.same(m, tb, l, a, b, log) == C.Val.same(m, ub, l, a, b, log) : C.Got}:
  conv_same(4000000000n, m, tb, ub, Con{C.Todo.pair{l, a, b}, Nil{}}, log, h)

# The order of quantities
# -----------------------

def leaf_grows(top: Bool, +m: Nat, +tb: M.Table<T.Tm>, +l: Nat, +j: M.Val, +k: M.Val, +log: List<&2, Nat>) -> Rd.Log.Runs(log, Got.log(C.Val.qge.leaf(top, log, lg => C.Conv.all(4000000000n, m, tb, Con{C.Todo.pair{l, j, k}, Nil{}}, lg)))):
  match top:
    case True{}:
      Rd.runs_refl(log)
    case False{}:
      conv_grows(4000000000n, m, tb, Con{C.Todo.pair{l, j, k}, Nil{}}, log)

def leaf_same(top: Bool, +m: Nat, +tb: M.Table<T.Tm>, +ub: M.Table<T.Tm>, +l: Nat, +j: M.Val, +k: M.Val, +log: List<&2, Nat>, +h: Rd.Log.Agrees(True{}, tb, ub, Got.log(C.Val.qge.leaf(top, log, lg => C.Conv.all(4000000000n, m, tb, Con{C.Todo.pair{l, j, k}, Nil{}}, lg))))) -> {C.Val.qge.leaf(top, log, lg => C.Conv.all(4000000000n, m, tb, Con{C.Todo.pair{l, j, k}, Nil{}}, lg)) == C.Val.qge.leaf(top, log, lg => C.Conv.all(4000000000n, m, ub, Con{C.Todo.pair{l, j, k}, Nil{}}, lg)) : C.Got}:
  match top:
    case True{}:
      {==}
    case False{}:
      conv_same(4000000000n, m, tb, ub, Con{C.Todo.pair{l, j, k}, Nil{}}, log, h)

# the log of the order of two quantities is its start log with reads of bodies put in front
def qge_grows(n: Nat, +m: Nat, +tb: M.Table<T.Tm>, +l: Nat, g: M.Val, h: M.Val, +log: List<&2, Nat>) -> Rd.Log.Runs(log, Got.log(C.Val.qge(n, m, tb, l, g, h, log))):
  match n g h:
    case 0n _ _:
      Rd.runs_refl(log)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Rigid{+hh, +hsp}:
      leaf_grows(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rigid{gh, gsp}, M.Val.Rigid{hh, hsp}, log)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Lam{+hq, +hf, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rigid{gh, gsp}, M.Val.Lam{hq, hf, henv}, log)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Prj{+hh, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rigid{gh, gsp}, M.Val.Prj{hh, henv}, log)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rigid{gh, gsp}, M.Val.Mat{hj, hh, hm, henv}, log)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Efq{}:
      leaf_grows(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rigid{gh, gsp}, M.Val.Efq{}, log)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Typ{+hq}:
      leaf_grows(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rigid{gh, gsp}, M.Val.Typ{hq}, log)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Min{+a, +b}:
      or_grows(log, C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rigid{gh, gsp}, M.Val.All{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rigid{gh, gsp}, M.Val.Sig{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Tup{+hq, +ha, +hb}:
      leaf_grows(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rigid{gh, gsp}, M.Val.Tup{hq, ha, hb}, log)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Enu{+hks}:
      leaf_grows(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rigid{gh, gsp}, M.Val.Enu{hks}, log)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Lab{+hj}:
      leaf_grows(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rigid{gh, gsp}, M.Val.Lab{hj}, log)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Eql{+ha, +hb, +hA}:
      leaf_grows(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rigid{gh, gsp}, M.Val.Eql{ha, hb, hA}, log)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Rfl{}:
      leaf_grows(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rigid{gh, gsp}, M.Val.Rfl{}, log)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Lazy{+ht, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rigid{gh, gsp}, M.Val.Lazy{ht, henv}, log)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Stop{}:
      leaf_grows(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rigid{gh, gsp}, M.Val.Stop{}, log)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Rigid{+hh, +hsp}:
      leaf_grows(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lam{gq, gf, genv}, M.Val.Rigid{hh, hsp}, log)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Lam{+hq, +hf, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lam{gq, gf, genv}, M.Val.Lam{hq, hf, henv}, log)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Prj{+hh, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lam{gq, gf, genv}, M.Val.Prj{hh, henv}, log)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lam{gq, gf, genv}, M.Val.Mat{hj, hh, hm, henv}, log)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Efq{}:
      leaf_grows(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lam{gq, gf, genv}, M.Val.Efq{}, log)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Typ{+hq}:
      leaf_grows(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lam{gq, gf, genv}, M.Val.Typ{hq}, log)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Min{+a, +b}:
      or_grows(log, C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lam{gq, gf, genv}, M.Val.All{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lam{gq, gf, genv}, M.Val.Sig{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Tup{+hq, +ha, +hb}:
      leaf_grows(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lam{gq, gf, genv}, M.Val.Tup{hq, ha, hb}, log)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Enu{+hks}:
      leaf_grows(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lam{gq, gf, genv}, M.Val.Enu{hks}, log)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Lab{+hj}:
      leaf_grows(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lam{gq, gf, genv}, M.Val.Lab{hj}, log)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Eql{+ha, +hb, +hA}:
      leaf_grows(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lam{gq, gf, genv}, M.Val.Eql{ha, hb, hA}, log)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Rfl{}:
      leaf_grows(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lam{gq, gf, genv}, M.Val.Rfl{}, log)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Lazy{+ht, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lam{gq, gf, genv}, M.Val.Lazy{ht, henv}, log)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Stop{}:
      leaf_grows(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lam{gq, gf, genv}, M.Val.Stop{}, log)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Rigid{+hh, +hsp}:
      leaf_grows(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, l, M.Val.Prj{gh, genv}, M.Val.Rigid{hh, hsp}, log)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Lam{+hq, +hf, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Prj{gh, genv}, M.Val.Lam{hq, hf, henv}, log)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Prj{+hh, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Prj{gh, genv}, M.Val.Prj{hh, henv}, log)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Prj{gh, genv}, M.Val.Mat{hj, hh, hm, henv}, log)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Efq{}:
      leaf_grows(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Prj{gh, genv}, M.Val.Efq{}, log)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Typ{+hq}:
      leaf_grows(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, l, M.Val.Prj{gh, genv}, M.Val.Typ{hq}, log)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Min{+a, +b}:
      or_grows(log, C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Prj{gh, genv}, M.Val.All{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Prj{gh, genv}, M.Val.Sig{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Tup{+hq, +ha, +hb}:
      leaf_grows(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, l, M.Val.Prj{gh, genv}, M.Val.Tup{hq, ha, hb}, log)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Enu{+hks}:
      leaf_grows(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, l, M.Val.Prj{gh, genv}, M.Val.Enu{hks}, log)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Lab{+hj}:
      leaf_grows(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, l, M.Val.Prj{gh, genv}, M.Val.Lab{hj}, log)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Eql{+ha, +hb, +hA}:
      leaf_grows(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, l, M.Val.Prj{gh, genv}, M.Val.Eql{ha, hb, hA}, log)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Rfl{}:
      leaf_grows(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Prj{gh, genv}, M.Val.Rfl{}, log)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Lazy{+ht, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Prj{gh, genv}, M.Val.Lazy{ht, henv}, log)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Stop{}:
      leaf_grows(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Prj{gh, genv}, M.Val.Stop{}, log)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Rigid{+hh, +hsp}:
      leaf_grows(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Rigid{hh, hsp}, log)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Lam{+hq, +hf, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Lam{hq, hf, henv}, log)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Prj{+hh, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Prj{hh, henv}, log)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Mat{hj, hh, hm, henv}, log)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Efq{}:
      leaf_grows(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Efq{}, log)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Typ{+hq}:
      leaf_grows(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Typ{hq}, log)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Min{+a, +b}:
      or_grows(log, C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.All{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Sig{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Tup{+hq, +ha, +hb}:
      leaf_grows(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Tup{hq, ha, hb}, log)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Enu{+hks}:
      leaf_grows(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Enu{hks}, log)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Lab{+hj}:
      leaf_grows(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Lab{hj}, log)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Eql{+ha, +hb, +hA}:
      leaf_grows(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Eql{ha, hb, hA}, log)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Rfl{}:
      leaf_grows(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Rfl{}, log)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Lazy{+ht, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Lazy{ht, henv}, log)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Stop{}:
      leaf_grows(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Stop{}, log)

    case 1n++p M.Val.Efq{} M.Val.Rigid{+hh, +hsp}:
      leaf_grows(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, l, M.Val.Efq{}, M.Val.Rigid{hh, hsp}, log)

    case 1n++p M.Val.Efq{} M.Val.Lam{+hq, +hf, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Efq{}, M.Val.Lam{hq, hf, henv}, log)

    case 1n++p M.Val.Efq{} M.Val.Prj{+hh, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Efq{}, M.Val.Prj{hh, henv}, log)

    case 1n++p M.Val.Efq{} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Efq{}, M.Val.Mat{hj, hh, hm, henv}, log)

    case 1n++p M.Val.Efq{} M.Val.Efq{}:
      leaf_grows(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Efq{}, M.Val.Efq{}, log)

    case 1n++p M.Val.Efq{} M.Val.Typ{+hq}:
      leaf_grows(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, l, M.Val.Efq{}, M.Val.Typ{hq}, log)

    case 1n++p M.Val.Efq{} M.Val.Min{+a, +b}:
      or_grows(log, C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Efq{} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Efq{}, M.Val.All{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Efq{} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Efq{}, M.Val.Sig{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Efq{} M.Val.Tup{+hq, +ha, +hb}:
      leaf_grows(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, l, M.Val.Efq{}, M.Val.Tup{hq, ha, hb}, log)

    case 1n++p M.Val.Efq{} M.Val.Enu{+hks}:
      leaf_grows(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, l, M.Val.Efq{}, M.Val.Enu{hks}, log)

    case 1n++p M.Val.Efq{} M.Val.Lab{+hj}:
      leaf_grows(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, l, M.Val.Efq{}, M.Val.Lab{hj}, log)

    case 1n++p M.Val.Efq{} M.Val.Eql{+ha, +hb, +hA}:
      leaf_grows(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, l, M.Val.Efq{}, M.Val.Eql{ha, hb, hA}, log)

    case 1n++p M.Val.Efq{} M.Val.Rfl{}:
      leaf_grows(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Efq{}, M.Val.Rfl{}, log)

    case 1n++p M.Val.Efq{} M.Val.Lazy{+ht, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Efq{}, M.Val.Lazy{ht, henv}, log)

    case 1n++p M.Val.Efq{} M.Val.Stop{}:
      leaf_grows(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Efq{}, M.Val.Stop{}, log)

    case 1n++p M.Val.Typ{+gq} M.Val.Rigid{+hh, +hsp}:
      leaf_grows(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, l, M.Val.Typ{gq}, M.Val.Rigid{hh, hsp}, log)

    case 1n++p M.Val.Typ{+gq} M.Val.Lam{+hq, +hf, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Typ{gq}, M.Val.Lam{hq, hf, henv}, log)

    case 1n++p M.Val.Typ{+gq} M.Val.Prj{+hh, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Typ{gq}, M.Val.Prj{hh, henv}, log)

    case 1n++p M.Val.Typ{+gq} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Typ{gq}, M.Val.Mat{hj, hh, hm, henv}, log)

    case 1n++p M.Val.Typ{+gq} M.Val.Efq{}:
      leaf_grows(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Typ{gq}, M.Val.Efq{}, log)

    case 1n++p M.Val.Typ{+gq} M.Val.Typ{+hq}:
      leaf_grows(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, l, M.Val.Typ{gq}, M.Val.Typ{hq}, log)

    case 1n++p M.Val.Typ{+gq} M.Val.Min{+a, +b}:
      or_grows(log, C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Typ{+gq} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Typ{gq}, M.Val.All{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Typ{+gq} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Typ{gq}, M.Val.Sig{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Typ{+gq} M.Val.Tup{+hq, +ha, +hb}:
      leaf_grows(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, l, M.Val.Typ{gq}, M.Val.Tup{hq, ha, hb}, log)

    case 1n++p M.Val.Typ{+gq} M.Val.Enu{+hks}:
      leaf_grows(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, l, M.Val.Typ{gq}, M.Val.Enu{hks}, log)

    case 1n++p M.Val.Typ{+gq} M.Val.Lab{+hj}:
      leaf_grows(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, l, M.Val.Typ{gq}, M.Val.Lab{hj}, log)

    case 1n++p M.Val.Typ{+gq} M.Val.Eql{+ha, +hb, +hA}:
      leaf_grows(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, l, M.Val.Typ{gq}, M.Val.Eql{ha, hb, hA}, log)

    case 1n++p M.Val.Typ{+gq} M.Val.Rfl{}:
      leaf_grows(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Typ{gq}, M.Val.Rfl{}, log)

    case 1n++p M.Val.Typ{+gq} M.Val.Lazy{+ht, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Typ{gq}, M.Val.Lazy{ht, henv}, log)

    case 1n++p M.Val.Typ{+gq} M.Val.Stop{}:
      leaf_grows(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Typ{gq}, M.Val.Stop{}, log)

    case 1n++p M.Val.Min{+a, +b} M.Val.Rigid{+hh, +hsp}:
      and_grows(log, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Min{+a, +b} M.Val.Lam{+hq, +hf, +henv}:
      and_grows(log, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Min{+a, +b} M.Val.Prj{+hh, +henv}:
      and_grows(log, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Min{+a, +b} M.Val.Mat{+hj, +hh, +hm, +henv}:
      and_grows(log, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Min{+a, +b} M.Val.Efq{}:
      and_grows(log, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Min{+a, +b} M.Val.Typ{+hq}:
      and_grows(log, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Min{+a, +b} M.Val.Min{+ha, +hb}:
      and_grows(log, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Min{+a, +b} M.Val.All{+hq, +hA, +hB, +henv}:
      and_grows(log, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Min{+a, +b} M.Val.Sig{+hq, +hA, +hB, +henv}:
      and_grows(log, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Min{+a, +b} M.Val.Tup{+hq, +ha, +hb}:
      and_grows(log, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Min{+a, +b} M.Val.Enu{+hks}:
      and_grows(log, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Min{+a, +b} M.Val.Lab{+hj}:
      and_grows(log, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Min{+a, +b} M.Val.Eql{+ha, +hb, +hA}:
      and_grows(log, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Min{+a, +b} M.Val.Rfl{}:
      and_grows(log, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Min{+a, +b} M.Val.Lazy{+ht, +henv}:
      and_grows(log, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Min{+a, +b} M.Val.Stop{}:
      and_grows(log, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Rigid{+hh, +hsp}:
      leaf_grows(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Val.Rigid{hh, hsp}, log)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Lam{+hq, +hf, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Val.Lam{hq, hf, henv}, log)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Prj{+hh, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Val.Prj{hh, henv}, log)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Val.Mat{hj, hh, hm, henv}, log)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Efq{}:
      leaf_grows(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Val.Efq{}, log)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Typ{+hq}:
      leaf_grows(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Val.Typ{hq}, log)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Min{+a, +b}:
      or_grows(log, C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Val.All{hq, hA, hB, henv}, log)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Val.Sig{hq, hA, hB, henv}, log)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Tup{+hq, +ha, +hb}:
      leaf_grows(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Val.Tup{hq, ha, hb}, log)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Enu{+hks}:
      leaf_grows(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Val.Enu{hks}, log)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Lab{+hj}:
      leaf_grows(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Val.Lab{hj}, log)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Eql{+ha, +hb, +hA}:
      leaf_grows(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Val.Eql{ha, hb, hA}, log)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Rfl{}:
      leaf_grows(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Val.Rfl{}, log)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Lazy{+ht, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Val.Lazy{ht, henv}, log)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Stop{}:
      leaf_grows(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Val.Stop{}, log)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Rigid{+hh, +hsp}:
      leaf_grows(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Rigid{hh, hsp}, log)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Lam{+hq, +hf, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Lam{hq, hf, henv}, log)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Prj{+hh, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Prj{hh, henv}, log)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Mat{hj, hh, hm, henv}, log)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Efq{}:
      leaf_grows(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Efq{}, log)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Typ{+hq}:
      leaf_grows(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Typ{hq}, log)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Min{+a, +b}:
      or_grows(log, C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.All{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Sig{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Tup{+hq, +ha, +hb}:
      leaf_grows(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Tup{hq, ha, hb}, log)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Enu{+hks}:
      leaf_grows(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Enu{hks}, log)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Lab{+hj}:
      leaf_grows(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Lab{hj}, log)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Eql{+ha, +hb, +hA}:
      leaf_grows(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Eql{ha, hb, hA}, log)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Rfl{}:
      leaf_grows(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Rfl{}, log)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Lazy{+ht, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Lazy{ht, henv}, log)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Stop{}:
      leaf_grows(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Stop{}, log)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Rigid{+hh, +hsp}:
      leaf_grows(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, l, M.Val.Tup{gq, ga, gb}, M.Val.Rigid{hh, hsp}, log)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Lam{+hq, +hf, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Tup{gq, ga, gb}, M.Val.Lam{hq, hf, henv}, log)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Prj{+hh, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Tup{gq, ga, gb}, M.Val.Prj{hh, henv}, log)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Tup{gq, ga, gb}, M.Val.Mat{hj, hh, hm, henv}, log)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Efq{}:
      leaf_grows(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Tup{gq, ga, gb}, M.Val.Efq{}, log)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Typ{+hq}:
      leaf_grows(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, l, M.Val.Tup{gq, ga, gb}, M.Val.Typ{hq}, log)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Min{+a, +b}:
      or_grows(log, C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Tup{gq, ga, gb}, M.Val.All{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Tup{gq, ga, gb}, M.Val.Sig{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Tup{+hq, +ha, +hb}:
      leaf_grows(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, l, M.Val.Tup{gq, ga, gb}, M.Val.Tup{hq, ha, hb}, log)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Enu{+hks}:
      leaf_grows(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, l, M.Val.Tup{gq, ga, gb}, M.Val.Enu{hks}, log)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Lab{+hj}:
      leaf_grows(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, l, M.Val.Tup{gq, ga, gb}, M.Val.Lab{hj}, log)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Eql{+ha, +hb, +hA}:
      leaf_grows(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, l, M.Val.Tup{gq, ga, gb}, M.Val.Eql{ha, hb, hA}, log)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Rfl{}:
      leaf_grows(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Tup{gq, ga, gb}, M.Val.Rfl{}, log)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Lazy{+ht, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Tup{gq, ga, gb}, M.Val.Lazy{ht, henv}, log)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Stop{}:
      leaf_grows(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Tup{gq, ga, gb}, M.Val.Stop{}, log)

    case 1n++p M.Val.Enu{+gks} M.Val.Rigid{+hh, +hsp}:
      leaf_grows(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, l, M.Val.Enu{gks}, M.Val.Rigid{hh, hsp}, log)

    case 1n++p M.Val.Enu{+gks} M.Val.Lam{+hq, +hf, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Enu{gks}, M.Val.Lam{hq, hf, henv}, log)

    case 1n++p M.Val.Enu{+gks} M.Val.Prj{+hh, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Enu{gks}, M.Val.Prj{hh, henv}, log)

    case 1n++p M.Val.Enu{+gks} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Enu{gks}, M.Val.Mat{hj, hh, hm, henv}, log)

    case 1n++p M.Val.Enu{+gks} M.Val.Efq{}:
      leaf_grows(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Enu{gks}, M.Val.Efq{}, log)

    case 1n++p M.Val.Enu{+gks} M.Val.Typ{+hq}:
      leaf_grows(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, l, M.Val.Enu{gks}, M.Val.Typ{hq}, log)

    case 1n++p M.Val.Enu{+gks} M.Val.Min{+a, +b}:
      or_grows(log, C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Enu{+gks} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Enu{gks}, M.Val.All{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Enu{+gks} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Enu{gks}, M.Val.Sig{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Enu{+gks} M.Val.Tup{+hq, +ha, +hb}:
      leaf_grows(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, l, M.Val.Enu{gks}, M.Val.Tup{hq, ha, hb}, log)

    case 1n++p M.Val.Enu{+gks} M.Val.Enu{+hks}:
      leaf_grows(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, l, M.Val.Enu{gks}, M.Val.Enu{hks}, log)

    case 1n++p M.Val.Enu{+gks} M.Val.Lab{+hj}:
      leaf_grows(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, l, M.Val.Enu{gks}, M.Val.Lab{hj}, log)

    case 1n++p M.Val.Enu{+gks} M.Val.Eql{+ha, +hb, +hA}:
      leaf_grows(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, l, M.Val.Enu{gks}, M.Val.Eql{ha, hb, hA}, log)

    case 1n++p M.Val.Enu{+gks} M.Val.Rfl{}:
      leaf_grows(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Enu{gks}, M.Val.Rfl{}, log)

    case 1n++p M.Val.Enu{+gks} M.Val.Lazy{+ht, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Enu{gks}, M.Val.Lazy{ht, henv}, log)

    case 1n++p M.Val.Enu{+gks} M.Val.Stop{}:
      leaf_grows(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Enu{gks}, M.Val.Stop{}, log)

    case 1n++p M.Val.Lab{+gj} M.Val.Rigid{+hh, +hsp}:
      leaf_grows(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lab{gj}, M.Val.Rigid{hh, hsp}, log)

    case 1n++p M.Val.Lab{+gj} M.Val.Lam{+hq, +hf, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lab{gj}, M.Val.Lam{hq, hf, henv}, log)

    case 1n++p M.Val.Lab{+gj} M.Val.Prj{+hh, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lab{gj}, M.Val.Prj{hh, henv}, log)

    case 1n++p M.Val.Lab{+gj} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lab{gj}, M.Val.Mat{hj, hh, hm, henv}, log)

    case 1n++p M.Val.Lab{+gj} M.Val.Efq{}:
      leaf_grows(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lab{gj}, M.Val.Efq{}, log)

    case 1n++p M.Val.Lab{+gj} M.Val.Typ{+hq}:
      leaf_grows(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lab{gj}, M.Val.Typ{hq}, log)

    case 1n++p M.Val.Lab{+gj} M.Val.Min{+a, +b}:
      or_grows(log, C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Lab{+gj} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lab{gj}, M.Val.All{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Lab{+gj} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lab{gj}, M.Val.Sig{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Lab{+gj} M.Val.Tup{+hq, +ha, +hb}:
      leaf_grows(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lab{gj}, M.Val.Tup{hq, ha, hb}, log)

    case 1n++p M.Val.Lab{+gj} M.Val.Enu{+hks}:
      leaf_grows(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lab{gj}, M.Val.Enu{hks}, log)

    case 1n++p M.Val.Lab{+gj} M.Val.Lab{+hj}:
      leaf_grows(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lab{gj}, M.Val.Lab{hj}, log)

    case 1n++p M.Val.Lab{+gj} M.Val.Eql{+ha, +hb, +hA}:
      leaf_grows(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lab{gj}, M.Val.Eql{ha, hb, hA}, log)

    case 1n++p M.Val.Lab{+gj} M.Val.Rfl{}:
      leaf_grows(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lab{gj}, M.Val.Rfl{}, log)

    case 1n++p M.Val.Lab{+gj} M.Val.Lazy{+ht, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lab{gj}, M.Val.Lazy{ht, henv}, log)

    case 1n++p M.Val.Lab{+gj} M.Val.Stop{}:
      leaf_grows(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lab{gj}, M.Val.Stop{}, log)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Rigid{+hh, +hsp}:
      leaf_grows(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, l, M.Val.Eql{ga, gb, gA}, M.Val.Rigid{hh, hsp}, log)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Lam{+hq, +hf, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Eql{ga, gb, gA}, M.Val.Lam{hq, hf, henv}, log)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Prj{+hh, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Eql{ga, gb, gA}, M.Val.Prj{hh, henv}, log)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Eql{ga, gb, gA}, M.Val.Mat{hj, hh, hm, henv}, log)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Efq{}:
      leaf_grows(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Eql{ga, gb, gA}, M.Val.Efq{}, log)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Typ{+hq}:
      leaf_grows(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, l, M.Val.Eql{ga, gb, gA}, M.Val.Typ{hq}, log)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Min{+a, +b}:
      or_grows(log, C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Eql{ga, gb, gA}, M.Val.All{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Eql{ga, gb, gA}, M.Val.Sig{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Tup{+hq, +ha, +hb}:
      leaf_grows(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, l, M.Val.Eql{ga, gb, gA}, M.Val.Tup{hq, ha, hb}, log)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Enu{+hks}:
      leaf_grows(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, l, M.Val.Eql{ga, gb, gA}, M.Val.Enu{hks}, log)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Lab{+hj}:
      leaf_grows(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, l, M.Val.Eql{ga, gb, gA}, M.Val.Lab{hj}, log)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Eql{+ha, +hb, +hA}:
      leaf_grows(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, l, M.Val.Eql{ga, gb, gA}, M.Val.Eql{ha, hb, hA}, log)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Rfl{}:
      leaf_grows(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Eql{ga, gb, gA}, M.Val.Rfl{}, log)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Lazy{+ht, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Eql{ga, gb, gA}, M.Val.Lazy{ht, henv}, log)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Stop{}:
      leaf_grows(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Eql{ga, gb, gA}, M.Val.Stop{}, log)

    case 1n++p M.Val.Rfl{} M.Val.Rigid{+hh, +hsp}:
      leaf_grows(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rfl{}, M.Val.Rigid{hh, hsp}, log)

    case 1n++p M.Val.Rfl{} M.Val.Lam{+hq, +hf, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rfl{}, M.Val.Lam{hq, hf, henv}, log)

    case 1n++p M.Val.Rfl{} M.Val.Prj{+hh, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rfl{}, M.Val.Prj{hh, henv}, log)

    case 1n++p M.Val.Rfl{} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rfl{}, M.Val.Mat{hj, hh, hm, henv}, log)

    case 1n++p M.Val.Rfl{} M.Val.Efq{}:
      leaf_grows(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rfl{}, M.Val.Efq{}, log)

    case 1n++p M.Val.Rfl{} M.Val.Typ{+hq}:
      leaf_grows(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rfl{}, M.Val.Typ{hq}, log)

    case 1n++p M.Val.Rfl{} M.Val.Min{+a, +b}:
      or_grows(log, C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Rfl{} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rfl{}, M.Val.All{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Rfl{} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rfl{}, M.Val.Sig{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Rfl{} M.Val.Tup{+hq, +ha, +hb}:
      leaf_grows(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rfl{}, M.Val.Tup{hq, ha, hb}, log)

    case 1n++p M.Val.Rfl{} M.Val.Enu{+hks}:
      leaf_grows(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rfl{}, M.Val.Enu{hks}, log)

    case 1n++p M.Val.Rfl{} M.Val.Lab{+hj}:
      leaf_grows(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rfl{}, M.Val.Lab{hj}, log)

    case 1n++p M.Val.Rfl{} M.Val.Eql{+ha, +hb, +hA}:
      leaf_grows(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rfl{}, M.Val.Eql{ha, hb, hA}, log)

    case 1n++p M.Val.Rfl{} M.Val.Rfl{}:
      leaf_grows(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rfl{}, M.Val.Rfl{}, log)

    case 1n++p M.Val.Rfl{} M.Val.Lazy{+ht, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rfl{}, M.Val.Lazy{ht, henv}, log)

    case 1n++p M.Val.Rfl{} M.Val.Stop{}:
      leaf_grows(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Rfl{}, M.Val.Stop{}, log)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Rigid{+hh, +hsp}:
      leaf_grows(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lazy{gt, genv}, M.Val.Rigid{hh, hsp}, log)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Lam{+hq, +hf, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lazy{gt, genv}, M.Val.Lam{hq, hf, henv}, log)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Prj{+hh, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lazy{gt, genv}, M.Val.Prj{hh, henv}, log)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lazy{gt, genv}, M.Val.Mat{hj, hh, hm, henv}, log)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Efq{}:
      leaf_grows(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lazy{gt, genv}, M.Val.Efq{}, log)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Typ{+hq}:
      leaf_grows(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lazy{gt, genv}, M.Val.Typ{hq}, log)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Min{+a, +b}:
      or_grows(log, C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lazy{gt, genv}, M.Val.All{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lazy{gt, genv}, M.Val.Sig{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Tup{+hq, +ha, +hb}:
      leaf_grows(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lazy{gt, genv}, M.Val.Tup{hq, ha, hb}, log)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Enu{+hks}:
      leaf_grows(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lazy{gt, genv}, M.Val.Enu{hks}, log)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Lab{+hj}:
      leaf_grows(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lazy{gt, genv}, M.Val.Lab{hj}, log)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Eql{+ha, +hb, +hA}:
      leaf_grows(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lazy{gt, genv}, M.Val.Eql{ha, hb, hA}, log)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Rfl{}:
      leaf_grows(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lazy{gt, genv}, M.Val.Rfl{}, log)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Lazy{+ht, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lazy{gt, genv}, M.Val.Lazy{ht, henv}, log)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Stop{}:
      leaf_grows(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Lazy{gt, genv}, M.Val.Stop{}, log)

    case 1n++p M.Val.Stop{} M.Val.Rigid{+hh, +hsp}:
      leaf_grows(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, l, M.Val.Stop{}, M.Val.Rigid{hh, hsp}, log)

    case 1n++p M.Val.Stop{} M.Val.Lam{+hq, +hf, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Stop{}, M.Val.Lam{hq, hf, henv}, log)

    case 1n++p M.Val.Stop{} M.Val.Prj{+hh, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Stop{}, M.Val.Prj{hh, henv}, log)

    case 1n++p M.Val.Stop{} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Stop{}, M.Val.Mat{hj, hh, hm, henv}, log)

    case 1n++p M.Val.Stop{} M.Val.Efq{}:
      leaf_grows(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Stop{}, M.Val.Efq{}, log)

    case 1n++p M.Val.Stop{} M.Val.Typ{+hq}:
      leaf_grows(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, l, M.Val.Stop{}, M.Val.Typ{hq}, log)

    case 1n++p M.Val.Stop{} M.Val.Min{+a, +b}:
      or_grows(log, C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, a, log), qge_grows(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))))

    case 1n++p M.Val.Stop{} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Stop{}, M.Val.All{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Stop{} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Stop{}, M.Val.Sig{hq, hA, hB, henv}, log)

    case 1n++p M.Val.Stop{} M.Val.Tup{+hq, +ha, +hb}:
      leaf_grows(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, l, M.Val.Stop{}, M.Val.Tup{hq, ha, hb}, log)

    case 1n++p M.Val.Stop{} M.Val.Enu{+hks}:
      leaf_grows(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, l, M.Val.Stop{}, M.Val.Enu{hks}, log)

    case 1n++p M.Val.Stop{} M.Val.Lab{+hj}:
      leaf_grows(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, l, M.Val.Stop{}, M.Val.Lab{hj}, log)

    case 1n++p M.Val.Stop{} M.Val.Eql{+ha, +hb, +hA}:
      leaf_grows(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, l, M.Val.Stop{}, M.Val.Eql{ha, hb, hA}, log)

    case 1n++p M.Val.Stop{} M.Val.Rfl{}:
      leaf_grows(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Stop{}, M.Val.Rfl{}, log)

    case 1n++p M.Val.Stop{} M.Val.Lazy{+ht, +henv}:
      leaf_grows(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, l, M.Val.Stop{}, M.Val.Lazy{ht, henv}, log)

    case 1n++p M.Val.Stop{} M.Val.Stop{}:
      leaf_grows(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, l, M.Val.Stop{}, M.Val.Stop{}, log)

# the order of two quantities reads only what it logs
def qge_same(n: Nat, +m: Nat, +tb: M.Table<T.Tm>, +ub: M.Table<T.Tm>, +l: Nat, g: M.Val, h0: M.Val, +log: List<&2, Nat>, +h: Rd.Log.Agrees(True{}, tb, ub, Got.log(C.Val.qge(n, m, tb, l, g, h0, log)))) -> {C.Val.qge(n, m, tb, l, g, h0, log) == C.Val.qge(n, m, ub, l, g, h0, log) : C.Got}:
  match n g h0:
    case 0n _ _:
      {==}

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Rigid{+hh, +hsp}:
      leaf_same(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Val.Rigid{hh, hsp}, log, h)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Lam{+hq, +hf, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Val.Lam{hq, hf, henv}, log, h)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Prj{+hh, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Val.Prj{hh, henv}, log, h)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Val.Mat{hj, hh, hm, henv}, log, h)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Efq{}:
      leaf_same(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Val.Efq{}, log, h)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Typ{+hq}:
      leaf_same(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Val.Typ{hq}, log, h)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Min{+a, +b}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))))), or_ext(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(C.Val.qge(p, m, ub, l, M.Val.Rigid{gh, gsp}, M.Ran.val(_), M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(_, lg => C.Val.qge(p, m, ub, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      or_same(tb, ub, C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Val.Rigid{gh, gsp}, M.Ran.val(_), M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rigid{gh, gsp}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Val.All{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Val.Sig{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Tup{+hq, +ha, +hb}:
      leaf_same(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Val.Tup{hq, ha, hb}, log, h)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Enu{+hks}:
      leaf_same(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Val.Enu{hks}, log, h)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Lab{+hj}:
      leaf_same(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Val.Lab{hj}, log, h)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Eql{+ha, +hb, +hA}:
      leaf_same(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Val.Eql{ha, hb, hA}, log, h)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Rfl{}:
      leaf_same(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Val.Rfl{}, log, h)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Lazy{+ht, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Val.Lazy{ht, henv}, log, h)

    case 1n++p M.Val.Rigid{+gh, +gsp} M.Val.Stop{}:
      leaf_same(M.Val.is_quan(M.Val.Rigid{gh, gsp}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rigid{gh, gsp}, M.Val.Stop{}, log, h)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Rigid{+hh, +hsp}:
      leaf_same(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Val.Rigid{hh, hsp}, log, h)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Lam{+hq, +hf, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Val.Lam{hq, hf, henv}, log, h)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Prj{+hh, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Val.Prj{hh, henv}, log, h)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Val.Mat{hj, hh, hm, henv}, log, h)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Efq{}:
      leaf_same(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Val.Efq{}, log, h)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Typ{+hq}:
      leaf_same(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Val.Typ{hq}, log, h)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Min{+a, +b}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))))), or_ext(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(C.Val.qge(p, m, ub, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(_), M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(_, lg => C.Val.qge(p, m, ub, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      or_same(tb, ub, C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(_), M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lam{gq, gf, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Val.All{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Val.Sig{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Tup{+hq, +ha, +hb}:
      leaf_same(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Val.Tup{hq, ha, hb}, log, h)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Enu{+hks}:
      leaf_same(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Val.Enu{hks}, log, h)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Lab{+hj}:
      leaf_same(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Val.Lab{hj}, log, h)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Eql{+ha, +hb, +hA}:
      leaf_same(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Val.Eql{ha, hb, hA}, log, h)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Rfl{}:
      leaf_same(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Val.Rfl{}, log, h)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Lazy{+ht, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Val.Lazy{ht, henv}, log, h)

    case 1n++p M.Val.Lam{+gq, +gf, +genv} M.Val.Stop{}:
      leaf_same(M.Val.is_quan(M.Val.Lam{gq, gf, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lam{gq, gf, genv}, M.Val.Stop{}, log, h)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Rigid{+hh, +hsp}:
      leaf_same(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Prj{gh, genv}, M.Val.Rigid{hh, hsp}, log, h)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Lam{+hq, +hf, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Prj{gh, genv}, M.Val.Lam{hq, hf, henv}, log, h)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Prj{+hh, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Prj{gh, genv}, M.Val.Prj{hh, henv}, log, h)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Prj{gh, genv}, M.Val.Mat{hj, hh, hm, henv}, log, h)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Efq{}:
      leaf_same(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Prj{gh, genv}, M.Val.Efq{}, log, h)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Typ{+hq}:
      leaf_same(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Prj{gh, genv}, M.Val.Typ{hq}, log, h)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Min{+a, +b}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))))), or_ext(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(C.Val.qge(p, m, ub, l, M.Val.Prj{gh, genv}, M.Ran.val(_), M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(_, lg => C.Val.qge(p, m, ub, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      or_same(tb, ub, C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Val.Prj{gh, genv}, M.Ran.val(_), M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Prj{gh, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Prj{gh, genv}, M.Val.All{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Prj{gh, genv}, M.Val.Sig{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Tup{+hq, +ha, +hb}:
      leaf_same(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Prj{gh, genv}, M.Val.Tup{hq, ha, hb}, log, h)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Enu{+hks}:
      leaf_same(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Prj{gh, genv}, M.Val.Enu{hks}, log, h)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Lab{+hj}:
      leaf_same(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Prj{gh, genv}, M.Val.Lab{hj}, log, h)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Eql{+ha, +hb, +hA}:
      leaf_same(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Prj{gh, genv}, M.Val.Eql{ha, hb, hA}, log, h)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Rfl{}:
      leaf_same(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Prj{gh, genv}, M.Val.Rfl{}, log, h)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Lazy{+ht, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Prj{gh, genv}, M.Val.Lazy{ht, henv}, log, h)

    case 1n++p M.Val.Prj{+gh, +genv} M.Val.Stop{}:
      leaf_same(M.Val.is_quan(M.Val.Prj{gh, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Prj{gh, genv}, M.Val.Stop{}, log, h)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Rigid{+hh, +hsp}:
      leaf_same(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Rigid{hh, hsp}, log, h)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Lam{+hq, +hf, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Lam{hq, hf, henv}, log, h)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Prj{+hh, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Prj{hh, henv}, log, h)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Mat{hj, hh, hm, henv}, log, h)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Efq{}:
      leaf_same(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Efq{}, log, h)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Typ{+hq}:
      leaf_same(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Typ{hq}, log, h)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Min{+a, +b}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))))), or_ext(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(C.Val.qge(p, m, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(_), M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(_, lg => C.Val.qge(p, m, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      or_same(tb, ub, C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(_), M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Mat{gj, gh, gm, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.All{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Sig{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Tup{+hq, +ha, +hb}:
      leaf_same(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Tup{hq, ha, hb}, log, h)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Enu{+hks}:
      leaf_same(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Enu{hks}, log, h)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Lab{+hj}:
      leaf_same(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Lab{hj}, log, h)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Eql{+ha, +hb, +hA}:
      leaf_same(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Eql{ha, hb, hA}, log, h)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Rfl{}:
      leaf_same(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Rfl{}, log, h)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Lazy{+ht, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Lazy{ht, henv}, log, h)

    case 1n++p M.Val.Mat{+gj, +gh, +gm, +genv} M.Val.Stop{}:
      leaf_same(M.Val.is_quan(M.Val.Mat{gj, gh, gm, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Mat{gj, gh, gm, genv}, M.Val.Stop{}, log, h)

    case 1n++p M.Val.Efq{} M.Val.Rigid{+hh, +hsp}:
      leaf_same(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Efq{}, M.Val.Rigid{hh, hsp}, log, h)

    case 1n++p M.Val.Efq{} M.Val.Lam{+hq, +hf, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Efq{}, M.Val.Lam{hq, hf, henv}, log, h)

    case 1n++p M.Val.Efq{} M.Val.Prj{+hh, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Efq{}, M.Val.Prj{hh, henv}, log, h)

    case 1n++p M.Val.Efq{} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Efq{}, M.Val.Mat{hj, hh, hm, henv}, log, h)

    case 1n++p M.Val.Efq{} M.Val.Efq{}:
      leaf_same(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Efq{}, M.Val.Efq{}, log, h)

    case 1n++p M.Val.Efq{} M.Val.Typ{+hq}:
      leaf_same(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Efq{}, M.Val.Typ{hq}, log, h)

    case 1n++p M.Val.Efq{} M.Val.Min{+a, +b}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))))), or_ext(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(C.Val.qge(p, m, ub, l, M.Val.Efq{}, M.Ran.val(_), M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(_, lg => C.Val.qge(p, m, ub, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      or_same(tb, ub, C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Val.Efq{}, M.Ran.val(_), M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Efq{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Efq{} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Efq{}, M.Val.All{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Efq{} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Efq{}, M.Val.Sig{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Efq{} M.Val.Tup{+hq, +ha, +hb}:
      leaf_same(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Efq{}, M.Val.Tup{hq, ha, hb}, log, h)

    case 1n++p M.Val.Efq{} M.Val.Enu{+hks}:
      leaf_same(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Efq{}, M.Val.Enu{hks}, log, h)

    case 1n++p M.Val.Efq{} M.Val.Lab{+hj}:
      leaf_same(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Efq{}, M.Val.Lab{hj}, log, h)

    case 1n++p M.Val.Efq{} M.Val.Eql{+ha, +hb, +hA}:
      leaf_same(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Efq{}, M.Val.Eql{ha, hb, hA}, log, h)

    case 1n++p M.Val.Efq{} M.Val.Rfl{}:
      leaf_same(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Efq{}, M.Val.Rfl{}, log, h)

    case 1n++p M.Val.Efq{} M.Val.Lazy{+ht, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Efq{}, M.Val.Lazy{ht, henv}, log, h)

    case 1n++p M.Val.Efq{} M.Val.Stop{}:
      leaf_same(M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Efq{}, M.Val.Stop{}, log, h)

    case 1n++p M.Val.Typ{+gq} M.Val.Rigid{+hh, +hsp}:
      leaf_same(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Typ{gq}, M.Val.Rigid{hh, hsp}, log, h)

    case 1n++p M.Val.Typ{+gq} M.Val.Lam{+hq, +hf, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Typ{gq}, M.Val.Lam{hq, hf, henv}, log, h)

    case 1n++p M.Val.Typ{+gq} M.Val.Prj{+hh, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Typ{gq}, M.Val.Prj{hh, henv}, log, h)

    case 1n++p M.Val.Typ{+gq} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Typ{gq}, M.Val.Mat{hj, hh, hm, henv}, log, h)

    case 1n++p M.Val.Typ{+gq} M.Val.Efq{}:
      leaf_same(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Typ{gq}, M.Val.Efq{}, log, h)

    case 1n++p M.Val.Typ{+gq} M.Val.Typ{+hq}:
      leaf_same(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Typ{gq}, M.Val.Typ{hq}, log, h)

    case 1n++p M.Val.Typ{+gq} M.Val.Min{+a, +b}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))))), or_ext(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(C.Val.qge(p, m, ub, l, M.Val.Typ{gq}, M.Ran.val(_), M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(_, lg => C.Val.qge(p, m, ub, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      or_same(tb, ub, C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Val.Typ{gq}, M.Ran.val(_), M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Typ{gq}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Typ{+gq} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Typ{gq}, M.Val.All{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Typ{+gq} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Typ{gq}, M.Val.Sig{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Typ{+gq} M.Val.Tup{+hq, +ha, +hb}:
      leaf_same(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Typ{gq}, M.Val.Tup{hq, ha, hb}, log, h)

    case 1n++p M.Val.Typ{+gq} M.Val.Enu{+hks}:
      leaf_same(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Typ{gq}, M.Val.Enu{hks}, log, h)

    case 1n++p M.Val.Typ{+gq} M.Val.Lab{+hj}:
      leaf_same(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Typ{gq}, M.Val.Lab{hj}, log, h)

    case 1n++p M.Val.Typ{+gq} M.Val.Eql{+ha, +hb, +hA}:
      leaf_same(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Typ{gq}, M.Val.Eql{ha, hb, hA}, log, h)

    case 1n++p M.Val.Typ{+gq} M.Val.Rfl{}:
      leaf_same(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Typ{gq}, M.Val.Rfl{}, log, h)

    case 1n++p M.Val.Typ{+gq} M.Val.Lazy{+ht, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Typ{gq}, M.Val.Lazy{ht, henv}, log, h)

    case 1n++p M.Val.Typ{+gq} M.Val.Stop{}:
      leaf_same(M.Val.is_quan(M.Val.Typ{gq}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Typ{gq}, M.Val.Stop{}, log, h)

    case 1n++p M.Val.Min{+a, +b} M.Val.Rigid{+hh, +hsp}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, b, lg))))), and_ext(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Rigid{hh, hsp}, M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(_, lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      and_same(tb, ub, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Rigid{hh, hsp}, M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rigid{hh, hsp}, M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Min{+a, +b} M.Val.Lam{+hq, +hf, +henv}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))))), and_ext(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Lam{hq, hf, henv}, M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(_, lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      and_same(tb, ub, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Lam{hq, hf, henv}, M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lam{hq, hf, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Min{+a, +b} M.Val.Prj{+hh, +henv}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))))), and_ext(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Prj{hh, henv}, M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(_, lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      and_same(tb, ub, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Prj{hh, henv}, M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Prj{hh, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Min{+a, +b} M.Val.Mat{+hj, +hh, +hm, +henv}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))))), and_ext(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(_, lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      and_same(tb, ub, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Mat{hj, hh, hm, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Min{+a, +b} M.Val.Efq{}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, b, lg))))), and_ext(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Efq{}, M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(_, lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      and_same(tb, ub, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Efq{}, M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Efq{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Min{+a, +b} M.Val.Typ{+hq}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, b, lg))))), and_ext(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Typ{hq}, M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(_, lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      and_same(tb, ub, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Typ{hq}, M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Typ{hq}, M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Min{+a, +b} M.Val.Min{+ha, +hb}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, b, lg))))), and_ext(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Min{ha, hb}, M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(_, lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      and_same(tb, ub, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Min{ha, hb}, M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Min{ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Min{+a, +b} M.Val.All{+hq, +hA, +hB, +henv}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))))), and_ext(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.All{hq, hA, hB, henv}, M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(_, lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      and_same(tb, ub, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.All{hq, hA, hB, henv}, M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.All{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Min{+a, +b} M.Val.Sig{+hq, +hA, +hB, +henv}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))))), and_ext(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(_, lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      and_same(tb, ub, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Sig{hq, hA, hB, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Min{+a, +b} M.Val.Tup{+hq, +ha, +hb}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, b, lg))))), and_ext(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Tup{hq, ha, hb}, M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(_, lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      and_same(tb, ub, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Tup{hq, ha, hb}, M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Tup{hq, ha, hb}, M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Min{+a, +b} M.Val.Enu{+hks}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, b, lg))))), and_ext(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Enu{hks}, M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(_, lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      and_same(tb, ub, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Enu{hks}, M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Enu{hks}, M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Min{+a, +b} M.Val.Lab{+hj}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, b, lg))))), and_ext(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Lab{hj}, M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(_, lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      and_same(tb, ub, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Lab{hj}, M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lab{hj}, M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Min{+a, +b} M.Val.Eql{+ha, +hb, +hA}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, b, lg))))), and_ext(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Eql{ha, hb, hA}, M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(_, lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      and_same(tb, ub, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Eql{ha, hb, hA}, M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Eql{ha, hb, hA}, M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Min{+a, +b} M.Val.Rfl{}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, b, lg))))), and_ext(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Rfl{}, M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(_, lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      and_same(tb, ub, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Rfl{}, M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Rfl{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Min{+a, +b} M.Val.Lazy{+ht, +henv}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))))), and_ext(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Lazy{ht, henv}, M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(_, lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      and_same(tb, ub, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Lazy{ht, henv}, M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Lazy{ht, henv}, M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Min{+a, +b} M.Val.Stop{}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, b, lg))))), and_ext(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Stop{}, M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.and(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.and(_, lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      and_same(tb, ub, C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Ran.val(_), M.Val.Stop{}, M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Rigid{+hh, +hsp}:
      leaf_same(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Val.Rigid{hh, hsp}, log, h)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Lam{+hq, +hf, +henv}:
      leaf_same(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Val.Lam{hq, hf, henv}, log, h)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Prj{+hh, +henv}:
      leaf_same(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Val.Prj{hh, henv}, log, h)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_same(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Val.Mat{hj, hh, hm, henv}, log, h)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Efq{}:
      leaf_same(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Val.Efq{}, log, h)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Typ{+hq}:
      leaf_same(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Val.Typ{hq}, log, h)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Min{+a, +b}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.or(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))))), or_ext(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(C.Val.qge(p, m, ub, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(_), M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(_, lg => C.Val.qge(p, m, ub, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      or_same(tb, ub, C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(_), M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.All{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Val.All{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Val.Sig{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Tup{+hq, +ha, +hb}:
      leaf_same(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Val.Tup{hq, ha, hb}, log, h)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Enu{+hks}:
      leaf_same(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Val.Enu{hks}, log, h)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Lab{+hj}:
      leaf_same(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Val.Lab{hj}, log, h)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Eql{+ha, +hb, +hA}:
      leaf_same(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Val.Eql{ha, hb, hA}, log, h)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Rfl{}:
      leaf_same(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Val.Rfl{}, log, h)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Lazy{+ht, +henv}:
      leaf_same(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Val.Lazy{ht, henv}, log, h)

    case 1n++p M.Val.All{+gq, +gA, +gB, +genv} M.Val.Stop{}:
      leaf_same(M.Val.is_quan(M.Val.All{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.All{gq, gA, gB, genv}, M.Val.Stop{}, log, h)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Rigid{+hh, +hsp}:
      leaf_same(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Rigid{hh, hsp}, log, h)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Lam{+hq, +hf, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Lam{hq, hf, henv}, log, h)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Prj{+hh, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Prj{hh, henv}, log, h)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Mat{hj, hh, hm, henv}, log, h)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Efq{}:
      leaf_same(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Efq{}, log, h)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Typ{+hq}:
      leaf_same(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Typ{hq}, log, h)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Min{+a, +b}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))))), or_ext(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(C.Val.qge(p, m, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(_), M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(_, lg => C.Val.qge(p, m, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      or_same(tb, ub, C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(_), M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Sig{gq, gA, gB, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.All{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Sig{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Tup{+hq, +ha, +hb}:
      leaf_same(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Tup{hq, ha, hb}, log, h)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Enu{+hks}:
      leaf_same(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Enu{hks}, log, h)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Lab{+hj}:
      leaf_same(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Lab{hj}, log, h)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Eql{+ha, +hb, +hA}:
      leaf_same(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Eql{ha, hb, hA}, log, h)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Rfl{}:
      leaf_same(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Rfl{}, log, h)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Lazy{+ht, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Lazy{ht, henv}, log, h)

    case 1n++p M.Val.Sig{+gq, +gA, +gB, +genv} M.Val.Stop{}:
      leaf_same(M.Val.is_quan(M.Val.Sig{gq, gA, gB, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Sig{gq, gA, gB, genv}, M.Val.Stop{}, log, h)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Rigid{+hh, +hsp}:
      leaf_same(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Val.Rigid{hh, hsp}, log, h)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Lam{+hq, +hf, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Val.Lam{hq, hf, henv}, log, h)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Prj{+hh, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Val.Prj{hh, henv}, log, h)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Val.Mat{hj, hh, hm, henv}, log, h)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Efq{}:
      leaf_same(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Val.Efq{}, log, h)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Typ{+hq}:
      leaf_same(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Val.Typ{hq}, log, h)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Min{+a, +b}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))))), or_ext(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(C.Val.qge(p, m, ub, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(_), M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(_, lg => C.Val.qge(p, m, ub, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      or_same(tb, ub, C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(_), M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Tup{gq, ga, gb}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Val.All{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Val.Sig{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Tup{+hq, +ha, +hb}:
      leaf_same(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Val.Tup{hq, ha, hb}, log, h)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Enu{+hks}:
      leaf_same(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Val.Enu{hks}, log, h)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Lab{+hj}:
      leaf_same(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Val.Lab{hj}, log, h)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Eql{+ha, +hb, +hA}:
      leaf_same(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Val.Eql{ha, hb, hA}, log, h)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Rfl{}:
      leaf_same(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Val.Rfl{}, log, h)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Lazy{+ht, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Val.Lazy{ht, henv}, log, h)

    case 1n++p M.Val.Tup{+gq, +ga, +gb} M.Val.Stop{}:
      leaf_same(M.Val.is_quan(M.Val.Tup{gq, ga, gb}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Tup{gq, ga, gb}, M.Val.Stop{}, log, h)

    case 1n++p M.Val.Enu{+gks} M.Val.Rigid{+hh, +hsp}:
      leaf_same(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Enu{gks}, M.Val.Rigid{hh, hsp}, log, h)

    case 1n++p M.Val.Enu{+gks} M.Val.Lam{+hq, +hf, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Enu{gks}, M.Val.Lam{hq, hf, henv}, log, h)

    case 1n++p M.Val.Enu{+gks} M.Val.Prj{+hh, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Enu{gks}, M.Val.Prj{hh, henv}, log, h)

    case 1n++p M.Val.Enu{+gks} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Enu{gks}, M.Val.Mat{hj, hh, hm, henv}, log, h)

    case 1n++p M.Val.Enu{+gks} M.Val.Efq{}:
      leaf_same(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Enu{gks}, M.Val.Efq{}, log, h)

    case 1n++p M.Val.Enu{+gks} M.Val.Typ{+hq}:
      leaf_same(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Enu{gks}, M.Val.Typ{hq}, log, h)

    case 1n++p M.Val.Enu{+gks} M.Val.Min{+a, +b}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))))), or_ext(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(C.Val.qge(p, m, ub, l, M.Val.Enu{gks}, M.Ran.val(_), M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(_, lg => C.Val.qge(p, m, ub, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      or_same(tb, ub, C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Val.Enu{gks}, M.Ran.val(_), M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Enu{gks}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Enu{+gks} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Enu{gks}, M.Val.All{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Enu{+gks} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Enu{gks}, M.Val.Sig{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Enu{+gks} M.Val.Tup{+hq, +ha, +hb}:
      leaf_same(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Enu{gks}, M.Val.Tup{hq, ha, hb}, log, h)

    case 1n++p M.Val.Enu{+gks} M.Val.Enu{+hks}:
      leaf_same(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Enu{gks}, M.Val.Enu{hks}, log, h)

    case 1n++p M.Val.Enu{+gks} M.Val.Lab{+hj}:
      leaf_same(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Enu{gks}, M.Val.Lab{hj}, log, h)

    case 1n++p M.Val.Enu{+gks} M.Val.Eql{+ha, +hb, +hA}:
      leaf_same(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Enu{gks}, M.Val.Eql{ha, hb, hA}, log, h)

    case 1n++p M.Val.Enu{+gks} M.Val.Rfl{}:
      leaf_same(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Enu{gks}, M.Val.Rfl{}, log, h)

    case 1n++p M.Val.Enu{+gks} M.Val.Lazy{+ht, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Enu{gks}, M.Val.Lazy{ht, henv}, log, h)

    case 1n++p M.Val.Enu{+gks} M.Val.Stop{}:
      leaf_same(M.Val.is_quan(M.Val.Enu{gks}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Enu{gks}, M.Val.Stop{}, log, h)

    case 1n++p M.Val.Lab{+gj} M.Val.Rigid{+hh, +hsp}:
      leaf_same(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lab{gj}, M.Val.Rigid{hh, hsp}, log, h)

    case 1n++p M.Val.Lab{+gj} M.Val.Lam{+hq, +hf, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lab{gj}, M.Val.Lam{hq, hf, henv}, log, h)

    case 1n++p M.Val.Lab{+gj} M.Val.Prj{+hh, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lab{gj}, M.Val.Prj{hh, henv}, log, h)

    case 1n++p M.Val.Lab{+gj} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lab{gj}, M.Val.Mat{hj, hh, hm, henv}, log, h)

    case 1n++p M.Val.Lab{+gj} M.Val.Efq{}:
      leaf_same(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lab{gj}, M.Val.Efq{}, log, h)

    case 1n++p M.Val.Lab{+gj} M.Val.Typ{+hq}:
      leaf_same(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lab{gj}, M.Val.Typ{hq}, log, h)

    case 1n++p M.Val.Lab{+gj} M.Val.Min{+a, +b}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))))), or_ext(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(C.Val.qge(p, m, ub, l, M.Val.Lab{gj}, M.Ran.val(_), M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(_, lg => C.Val.qge(p, m, ub, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      or_same(tb, ub, C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Val.Lab{gj}, M.Ran.val(_), M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lab{gj}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Lab{+gj} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lab{gj}, M.Val.All{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Lab{+gj} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lab{gj}, M.Val.Sig{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Lab{+gj} M.Val.Tup{+hq, +ha, +hb}:
      leaf_same(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lab{gj}, M.Val.Tup{hq, ha, hb}, log, h)

    case 1n++p M.Val.Lab{+gj} M.Val.Enu{+hks}:
      leaf_same(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lab{gj}, M.Val.Enu{hks}, log, h)

    case 1n++p M.Val.Lab{+gj} M.Val.Lab{+hj}:
      leaf_same(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lab{gj}, M.Val.Lab{hj}, log, h)

    case 1n++p M.Val.Lab{+gj} M.Val.Eql{+ha, +hb, +hA}:
      leaf_same(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lab{gj}, M.Val.Eql{ha, hb, hA}, log, h)

    case 1n++p M.Val.Lab{+gj} M.Val.Rfl{}:
      leaf_same(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lab{gj}, M.Val.Rfl{}, log, h)

    case 1n++p M.Val.Lab{+gj} M.Val.Lazy{+ht, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lab{gj}, M.Val.Lazy{ht, henv}, log, h)

    case 1n++p M.Val.Lab{+gj} M.Val.Stop{}:
      leaf_same(M.Val.is_quan(M.Val.Lab{gj}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lab{gj}, M.Val.Stop{}, log, h)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Rigid{+hh, +hsp}:
      leaf_same(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Val.Rigid{hh, hsp}, log, h)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Lam{+hq, +hf, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Val.Lam{hq, hf, henv}, log, h)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Prj{+hh, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Val.Prj{hh, henv}, log, h)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Val.Mat{hj, hh, hm, henv}, log, h)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Efq{}:
      leaf_same(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Val.Efq{}, log, h)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Typ{+hq}:
      leaf_same(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Val.Typ{hq}, log, h)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Min{+a, +b}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))))), or_ext(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(C.Val.qge(p, m, ub, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(_), M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(_, lg => C.Val.qge(p, m, ub, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      or_same(tb, ub, C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(_), M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Eql{ga, gb, gA}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Val.All{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Val.Sig{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Tup{+hq, +ha, +hb}:
      leaf_same(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Val.Tup{hq, ha, hb}, log, h)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Enu{+hks}:
      leaf_same(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Val.Enu{hks}, log, h)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Lab{+hj}:
      leaf_same(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Val.Lab{hj}, log, h)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Eql{+ha, +hb, +hA}:
      leaf_same(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Val.Eql{ha, hb, hA}, log, h)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Rfl{}:
      leaf_same(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Val.Rfl{}, log, h)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Lazy{+ht, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Val.Lazy{ht, henv}, log, h)

    case 1n++p M.Val.Eql{+ga, +gb, +gA} M.Val.Stop{}:
      leaf_same(M.Val.is_quan(M.Val.Eql{ga, gb, gA}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Eql{ga, gb, gA}, M.Val.Stop{}, log, h)

    case 1n++p M.Val.Rfl{} M.Val.Rigid{+hh, +hsp}:
      leaf_same(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rfl{}, M.Val.Rigid{hh, hsp}, log, h)

    case 1n++p M.Val.Rfl{} M.Val.Lam{+hq, +hf, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rfl{}, M.Val.Lam{hq, hf, henv}, log, h)

    case 1n++p M.Val.Rfl{} M.Val.Prj{+hh, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rfl{}, M.Val.Prj{hh, henv}, log, h)

    case 1n++p M.Val.Rfl{} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rfl{}, M.Val.Mat{hj, hh, hm, henv}, log, h)

    case 1n++p M.Val.Rfl{} M.Val.Efq{}:
      leaf_same(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rfl{}, M.Val.Efq{}, log, h)

    case 1n++p M.Val.Rfl{} M.Val.Typ{+hq}:
      leaf_same(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rfl{}, M.Val.Typ{hq}, log, h)

    case 1n++p M.Val.Rfl{} M.Val.Min{+a, +b}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))))), or_ext(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(C.Val.qge(p, m, ub, l, M.Val.Rfl{}, M.Ran.val(_), M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(_, lg => C.Val.qge(p, m, ub, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      or_same(tb, ub, C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Val.Rfl{}, M.Ran.val(_), M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Rfl{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Rfl{} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rfl{}, M.Val.All{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Rfl{} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rfl{}, M.Val.Sig{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Rfl{} M.Val.Tup{+hq, +ha, +hb}:
      leaf_same(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rfl{}, M.Val.Tup{hq, ha, hb}, log, h)

    case 1n++p M.Val.Rfl{} M.Val.Enu{+hks}:
      leaf_same(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rfl{}, M.Val.Enu{hks}, log, h)

    case 1n++p M.Val.Rfl{} M.Val.Lab{+hj}:
      leaf_same(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rfl{}, M.Val.Lab{hj}, log, h)

    case 1n++p M.Val.Rfl{} M.Val.Eql{+ha, +hb, +hA}:
      leaf_same(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rfl{}, M.Val.Eql{ha, hb, hA}, log, h)

    case 1n++p M.Val.Rfl{} M.Val.Rfl{}:
      leaf_same(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rfl{}, M.Val.Rfl{}, log, h)

    case 1n++p M.Val.Rfl{} M.Val.Lazy{+ht, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rfl{}, M.Val.Lazy{ht, henv}, log, h)

    case 1n++p M.Val.Rfl{} M.Val.Stop{}:
      leaf_same(M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Rfl{}, M.Val.Stop{}, log, h)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Rigid{+hh, +hsp}:
      leaf_same(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Val.Rigid{hh, hsp}, log, h)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Lam{+hq, +hf, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Val.Lam{hq, hf, henv}, log, h)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Prj{+hh, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Val.Prj{hh, henv}, log, h)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Val.Mat{hj, hh, hm, henv}, log, h)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Efq{}:
      leaf_same(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Val.Efq{}, log, h)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Typ{+hq}:
      leaf_same(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Val.Typ{hq}, log, h)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Min{+a, +b}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))))), or_ext(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(C.Val.qge(p, m, ub, l, M.Val.Lazy{gt, genv}, M.Ran.val(_), M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(_, lg => C.Val.qge(p, m, ub, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      or_same(tb, ub, C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Val.Lazy{gt, genv}, M.Ran.val(_), M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Lazy{gt, genv}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Val.All{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Val.Sig{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Tup{+hq, +ha, +hb}:
      leaf_same(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Val.Tup{hq, ha, hb}, log, h)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Enu{+hks}:
      leaf_same(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Val.Enu{hks}, log, h)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Lab{+hj}:
      leaf_same(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Val.Lab{hj}, log, h)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Eql{+ha, +hb, +hA}:
      leaf_same(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Val.Eql{ha, hb, hA}, log, h)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Rfl{}:
      leaf_same(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Val.Rfl{}, log, h)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Lazy{+ht, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Val.Lazy{ht, henv}, log, h)

    case 1n++p M.Val.Lazy{+gt, +genv} M.Val.Stop{}:
      leaf_same(M.Val.is_quan(M.Val.Lazy{gt, genv}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Lazy{gt, genv}, M.Val.Stop{}, log, h)

    case 1n++p M.Val.Stop{} M.Val.Rigid{+hh, +hsp}:
      leaf_same(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rigid{hh, hsp}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Stop{}, M.Val.Rigid{hh, hsp}, log, h)

    case 1n++p M.Val.Stop{} M.Val.Lam{+hq, +hf, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lam{hq, hf, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Stop{}, M.Val.Lam{hq, hf, henv}, log, h)

    case 1n++p M.Val.Stop{} M.Val.Prj{+hh, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Prj{hh, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Stop{}, M.Val.Prj{hh, henv}, log, h)

    case 1n++p M.Val.Stop{} M.Val.Mat{+hj, +hh, +hm, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Mat{hj, hh, hm, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Stop{}, M.Val.Mat{hj, hh, hm, henv}, log, h)

    case 1n++p M.Val.Stop{} M.Val.Efq{}:
      leaf_same(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Efq{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Stop{}, M.Val.Efq{}, log, h)

    case 1n++p M.Val.Stop{} M.Val.Typ{+hq}:
      leaf_same(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Typ{hq}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Stop{}, M.Val.Typ{hq}, log, h)

    case 1n++p M.Val.Stop{} M.Val.Min{+a, +b}:
      +hg = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))))), or_ext(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), Rd.runs_trans(Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), Rd.force_grows(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))), qge_grows(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), qge_grows(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), hg)) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(C.Val.qge(p, m, ub, l, M.Val.Stop{}, M.Ran.val(_), M.Ran.log(_)), lg => C.Val.qge(p, m, ub, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      %qge_same(p, m, tb, ub, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)), hg) : {C.Got.or(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg)))) == C.Got.or(_, lg => C.Val.qge(p, m, ub, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg)))) : C.Got}
      or_same(tb, ub, C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))), lg => C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, b, lg)), M.Ran.log(M.Val.force(m, tb, b, lg))), lg => C.Val.qge(p, m, ub, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, ub, b, lg)), M.Ran.log(M.Val.force(m, ub, b, lg))), h, hz => (
        +h2 = hz
        %Rd.force_same(m, tb, ub, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))))), qge_grows(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))), h2)) : {C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log))))))) == C.Val.qge(p, m, ub, l, M.Val.Stop{}, M.Ran.val(_), M.Ran.log(_)) : C.Got}
        qge_same(p, m, tb, ub, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), M.Ran.log(M.Val.force(m, tb, b, Got.log(C.Val.qge(p, m, tb, l, M.Val.Stop{}, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, a, log)))))), h2)
      ))

    case 1n++p M.Val.Stop{} M.Val.All{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.All{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Stop{}, M.Val.All{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Stop{} M.Val.Sig{+hq, +hA, +hB, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Sig{hq, hA, hB, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Stop{}, M.Val.Sig{hq, hA, hB, henv}, log, h)

    case 1n++p M.Val.Stop{} M.Val.Tup{+hq, +ha, +hb}:
      leaf_same(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Tup{hq, ha, hb}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Stop{}, M.Val.Tup{hq, ha, hb}, log, h)

    case 1n++p M.Val.Stop{} M.Val.Enu{+hks}:
      leaf_same(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Enu{hks}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Stop{}, M.Val.Enu{hks}, log, h)

    case 1n++p M.Val.Stop{} M.Val.Lab{+hj}:
      leaf_same(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lab{hj}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Stop{}, M.Val.Lab{hj}, log, h)

    case 1n++p M.Val.Stop{} M.Val.Eql{+ha, +hb, +hA}:
      leaf_same(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Eql{ha, hb, hA}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Stop{}, M.Val.Eql{ha, hb, hA}, log, h)

    case 1n++p M.Val.Stop{} M.Val.Rfl{}:
      leaf_same(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Rfl{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Stop{}, M.Val.Rfl{}, log, h)

    case 1n++p M.Val.Stop{} M.Val.Lazy{+ht, +henv}:
      leaf_same(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Lazy{ht, henv}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Stop{}, M.Val.Lazy{ht, henv}, log, h)

    case 1n++p M.Val.Stop{} M.Val.Stop{}:
      leaf_same(M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q2{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q0{}) || M.Val.is_quan(M.Val.Stop{}, Bk.Quan.Q1{}), m, tb, ub, l, M.Val.Stop{}, M.Val.Stop{}, log, h)

# Fitting
# -------

# the log of a fitting is its start log with reads of bodies put in front
def fits_all_grows(n: Nat, +m: Nat, +tb: M.Table<T.Tm>, todo: List<&2, C.Fit>, +log: List<&2, Nat>) -> Rd.Log.Runs(log, Got.log(C.Fits.all(n, m, tb, todo, log))):
  match n todo:
    case 0n Nil{}:
      Rd.runs_refl(log)
    case 0n Con{C.Fit.fail{}, rest}:
      Rd.runs_refl(log)
    case 0n Con{C.Fit.stop{}, rest}:
      Rd.runs_refl(log)
    case 0n Con{C.Fit.le{l, a, b}, rest}:
      Rd.runs_refl(log)
    case 0n Con{C.Fit.eq{todo}, rest}:
      Rd.runs_refl(log)
    case 0n Con{C.Fit.qge{l, g, h}, rest}:
      Rd.runs_refl(log)
    case 1n+p Nil{}:
      Rd.runs_refl(log)
    case 1n+p Con{C.Fit.fail{}, rest}:
      Rd.runs_refl(log)
    case 1n+p Con{C.Fit.stop{}, rest}:
      Rd.runs_refl(log)
    case 1n+p Con{C.Fit.le{+l, +a, +b}, +rest}:
      Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, a, log)), Got.log(C.Fits.all(p, m, tb, C.Fit.parts(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))))), Rd.force_grows(m, tb, a, log), Rd.runs_trans(M.Ran.log(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Fits.all(p, m, tb, C.Fit.parts(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))))), Rd.force_grows(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log))), fits_all_grows(p, m, tb, C.Fit.parts(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))))))
    case 1n++p Con{C.Fit.eq{+todo}, +rest}:
      and_grows(log, C.Conv.all(4000000000n, m, tb, todo, log), lg => C.Fits.all(p, m, tb, rest, lg), conv_grows(4000000000n, m, tb, todo, log), fits_all_grows(p, m, tb, rest, Got.log(C.Conv.all(4000000000n, m, tb, todo, log))))
    case 1n++p Con{C.Fit.qge{+l, +g, +hv}, +rest}:
      and_grows(log, C.Val.qge(4000000000n, m, tb, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log))))), lg => C.Fits.all(p, m, tb, rest, lg), Rd.runs_trans(log, M.Ran.log(M.Val.force(m, tb, g, log)), Got.log(C.Val.qge(4000000000n, m, tb, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))))), Rd.force_grows(m, tb, g, log), Rd.runs_trans(M.Ran.log(M.Val.force(m, tb, g, log)), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), Got.log(C.Val.qge(4000000000n, m, tb, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))))), Rd.force_grows(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log))), qge_grows(4000000000n, m, tb, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log))))))), fits_all_grows(p, m, tb, rest, Got.log(C.Val.qge(4000000000n, m, tb, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log))))))))

# a fitting reads only what it logs
def fits_all_same(n: Nat, +m: Nat, +tb: M.Table<T.Tm>, +ub: M.Table<T.Tm>, todo: List<&2, C.Fit>, +log: List<&2, Nat>, +h: Rd.Log.Agrees(True{}, tb, ub, Got.log(C.Fits.all(n, m, tb, todo, log)))) -> {C.Fits.all(n, m, tb, todo, log) == C.Fits.all(n, m, ub, todo, log) : C.Got}:
  match n todo:
    case 0n Nil{}:
      {==}
    case 0n Con{C.Fit.fail{}, rest}:
      {==}
    case 0n Con{C.Fit.stop{}, rest}:
      {==}
    case 0n Con{C.Fit.le{l, a, b}, rest}:
      {==}
    case 0n Con{C.Fit.eq{todo}, rest}:
      {==}
    case 0n Con{C.Fit.qge{l, g, h}, rest}:
      {==}
    case 1n+p Nil{}:
      {==}
    case 1n+p Con{C.Fit.fail{}, rest}:
      {==}
    case 1n+p Con{C.Fit.stop{}, rest}:
      {==}
    case 1n++p Con{C.Fit.le{+l, +a, +b}, +rest}:
      +hy = Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), Got.log(C.Fits.all(p, m, tb, C.Fit.parts(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))))), fits_all_grows(p, m, tb, C.Fit.parts(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log))))), h)
      %Rd.force_same(m, tb, ub, a, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, a, log)), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), Rd.force_grows(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log))), hy)) : {C.Fits.all(p, m, tb, C.Fit.parts(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log))))) == C.Fits.all(p, m, ub, C.Fit.parts(l, M.Ran.val(_), M.Ran.val(M.Val.force(m, ub, b, M.Ran.log(_))), rest), M.Ran.log(M.Val.force(m, ub, b, M.Ran.log(_)))) : C.Got}
      %Rd.force_same(m, tb, ub, b, M.Ran.log(M.Val.force(m, tb, a, log)), hy) : {C.Fits.all(p, m, tb, C.Fit.parts(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log))))) == C.Fits.all(p, m, ub, C.Fit.parts(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(_), rest), M.Ran.log(_)) : C.Got}
      fits_all_same(p, m, tb, ub, C.Fit.parts(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), h)
    case 1n++p Con{C.Fit.eq{+todo}, +rest}:
      %conv_same(4000000000n, m, tb, ub, todo, log, Rd.runs_agrees(True{}, tb, ub, Got.log(C.Conv.all(4000000000n, m, tb, todo, log)), Got.log(C.Got.and(C.Conv.all(4000000000n, m, tb, todo, log), lg => C.Fits.all(p, m, tb, rest, lg))), and_ext(C.Conv.all(4000000000n, m, tb, todo, log), lg => C.Fits.all(p, m, tb, rest, lg), fits_all_grows(p, m, tb, rest, Got.log(C.Conv.all(4000000000n, m, tb, todo, log)))), h)) : {C.Got.and(C.Conv.all(4000000000n, m, tb, todo, log), lg => C.Fits.all(p, m, tb, rest, lg)) == C.Got.and(_, lg => C.Fits.all(p, m, ub, rest, lg)) : C.Got}
      and_same(tb, ub, C.Conv.all(4000000000n, m, tb, todo, log), lg => C.Fits.all(p, m, tb, rest, lg), lg => C.Fits.all(p, m, ub, rest, lg), h, hz => fits_all_same(p, m, tb, ub, rest, Got.log(C.Conv.all(4000000000n, m, tb, todo, log)), hz))
    case 1n++p Con{C.Fit.qge{+l, +g, +hv}, +rest}:
      +hq = Rd.runs_agrees(True{}, tb, ub, Got.log(C.Val.qge(4000000000n, m, tb, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))))), Got.log(C.Got.and(C.Val.qge(4000000000n, m, tb, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log))))), lg => C.Fits.all(p, m, tb, rest, lg))), and_ext(C.Val.qge(4000000000n, m, tb, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log))))), lg => C.Fits.all(p, m, tb, rest, lg), fits_all_grows(p, m, tb, rest, Got.log(C.Val.qge(4000000000n, m, tb, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))))))), h)
      +hy = Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), Got.log(C.Val.qge(4000000000n, m, tb, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))))), qge_grows(4000000000n, m, tb, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log))))), hq)
      %Rd.force_same(m, tb, ub, g, log, Rd.runs_agrees(True{}, tb, ub, M.Ran.log(M.Val.force(m, tb, g, log)), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), Rd.force_grows(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log))), hy)) : {C.Got.and(C.Val.qge(4000000000n, m, tb, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log))))), lg => C.Fits.all(p, m, tb, rest, lg)) == C.Got.and(C.Val.qge(4000000000n, m, ub, l, M.Ran.val(_), M.Ran.val(M.Val.force(m, ub, hv, M.Ran.log(_))), M.Ran.log(M.Val.force(m, ub, hv, M.Ran.log(_)))), lg => C.Fits.all(p, m, ub, rest, lg)) : C.Got}
      %Rd.force_same(m, tb, ub, hv, M.Ran.log(M.Val.force(m, tb, g, log)), hy) : {C.Got.and(C.Val.qge(4000000000n, m, tb, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log))))), lg => C.Fits.all(p, m, tb, rest, lg)) == C.Got.and(C.Val.qge(4000000000n, m, ub, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(_), M.Ran.log(_)), lg => C.Fits.all(p, m, ub, rest, lg)) : C.Got}
      %qge_same(4000000000n, m, tb, ub, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), hq) : {C.Got.and(C.Val.qge(4000000000n, m, tb, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log))))), lg => C.Fits.all(p, m, tb, rest, lg)) == C.Got.and(_, lg => C.Fits.all(p, m, ub, rest, lg)) : C.Got}
      and_same(tb, ub, C.Val.qge(4000000000n, m, tb, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log))))), lg => C.Fits.all(p, m, tb, rest, lg), lg => C.Fits.all(p, m, ub, rest, lg), h, hz => fits_all_same(p, m, tb, ub, rest, Got.log(C.Val.qge(4000000000n, m, tb, l, M.Ran.val(M.Val.force(m, tb, g, log)), M.Ran.val(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))), M.Ran.log(M.Val.force(m, tb, hv, M.Ran.log(M.Val.force(m, tb, g, log)))))), hz))

# the log of C.Val.fits is its start log with reads of bodies put in front
def fits_grows(+m: Nat, +tb: M.Table<T.Tm>, l: Nat, a: M.Val, b: M.Val, +log: List<&2, Nat>) -> Rd.Log.Runs(log, Got.log(C.Val.fits(m, tb, l, a, b, log))):
  fits_all_grows(4000000000n, m, tb, Con{C.Fit.le{l, a, b}, Nil{}}, log)

# C.Val.fits reads only what it logs: under a table ub that agrees with tb on the log that it
# gave with tb, it gives the same answer and the same log
def fits_same(+m: Nat, +tb: M.Table<T.Tm>, +ub: M.Table<T.Tm>, l: Nat, a: M.Val, b: M.Val, +log: List<&2, Nat>, +h: Rd.Log.Agrees(True{}, tb, ub, Got.log(C.Val.fits(m, tb, l, a, b, log)))) -> {C.Val.fits(m, tb, l, a, b, log) == C.Val.fits(m, ub, l, a, b, log) : C.Got}:
  fits_all_same(4000000000n, m, tb, ub, Con{C.Fit.le{l, a, b}, Nil{}}, log, h)

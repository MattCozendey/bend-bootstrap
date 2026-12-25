import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Pk
import ../../Solver/Core/proofs/meaning.bend as Mg
import ../impl.bend as Th
import ./par.bend as P
import ./subst.bend as S
import ./meta_subst.bend as MS
import ./meta_par.bend as MP
import ./meta_fits.bend as MF
import ./typed_data.bend as TD

# Free variables that are Refs
# ============================
#
# The solver opens a binder with a Ref whose name no def has: Mg.Free.name(l), for the level l. Shifts and
# substitutions leave it alone. Term.bound puts the indexes back: the variables of the n levels from lo on become
# the n indexes around the term, the last level the index 0. A step, a run of steps, and what converts or fits stays so
# (par_bound to fits_bound), when the book is solid: no def has the name of a free variable, or one in its body.
# The cases of the terms and of the rules are made by a script from a table of them.
#
# With lo = 0 and n = l, all of the variables of a check at the level l get their index. With lo = l and n = 1 one
# variable does.

# Names
# -----

# the free variable of the level j
def Term.free(j: Nat) -> Bk.Term:
  Bk.Term.Ref{Con{Word.zero(8n), Mg.Zeros(j)}}

def Next(m: Maybe<Nat>) -> Maybe<Nat>:
  match m:
    case None{}:
      None{}
    case Some{i}:
      Some{1n+i}

def Top.if(last: Bool, r: Maybe<Nat>) -> Maybe<Nat>:
  match last:
    case True{}:
      Some{0n}
    case False{}:
      Next(r)

# the index of the level j under n binders, the first one of the level 0
def Top(n: Nat, +j: Nat) -> Maybe<Nat>:
  match n:
    case 0n:
      None{}
    case 1n++p:
      Top.if(Nat.is_eq(j, p), Top(p, j))

# the index of the level j under n binders, the first one of the level lo
def Pass(lo: Nat, n: Nat, j: Nat) -> Maybe<Nat>:
  match lo n j:
    case 0n n j:
      Top(n, j)
    case 1n+l n 0n:
      None{}
    case 1n+l n 1n+i:
      Pass(l, n, i)

def Index.if(free: Bool, lo: Nat, n: Nat, j: Nat) -> Maybe<Nat>:
  match free:
    case True{}:
      Pass(lo, n, j)
    case False{}:
      None{}

# the index of the name k, or none when it is no free variable of these levels
def Index(k: Mg.Name, lo: Nat, n: Nat) -> Maybe<Nat>:
  match k:
    case Nil{}:
      None{}
    case Con{b, rest}:
      Index.if(Nat.is_eq(Word.to_nat(8n, b), 0n), lo, n, List.length(&2, Word(8n), rest))

# d: the binders of the term around it
def Ref.bound(m: Maybe<Nat>, k: Mg.Name, d: Nat) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Ref{k}
    case Some{i}:
      Bk.Term.Var{Nat.add(i, d)}

# t under n binders more, whose indexes are in place of the free variables of the n levels from lo on
def Term.bound(t: Bk.Term, +lo: Nat, +n: Nat, +d: Nat) -> Bk.Term:
  match t:
    case Bk.Term.Var{+p0}:
      Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(p0, d), p0, n)}
    case Bk.Term.Ref{+p0}:
      Ref.bound(Index(p0, lo, n), p0, d)
    case Bk.Term.Ann{p0, p1}:
      Bk.Term.Ann{Term.bound(p0, lo, n, d), Term.bound(p1, lo, n, d)}
    case Bk.Term.Let{p0, p1, p2}:
      Bk.Term.Let{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, 1n+d)}
    case Bk.Term.Typ{p0}:
      Bk.Term.Typ{Term.bound(p0, lo, n, d)}
    case Bk.Term.Min{p0, p1}:
      Bk.Term.Min{Term.bound(p0, lo, n, d), Term.bound(p1, lo, n, d)}
    case Bk.Term.All{p0, p1, p2}:
      Bk.Term.All{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, 1n+d)}
    case Bk.Term.Lam{p0, p1}:
      Bk.Term.Lam{p0, Term.bound(p1, lo, n, 1n+d)}
    case Bk.Term.App{p0, p1, p2}:
      Bk.Term.App{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, d)}
    case Bk.Term.Sig{p0, p1, p2}:
      Bk.Term.Sig{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, 1n+d)}
    case Bk.Term.Tup{p0, p1, p2}:
      Bk.Term.Tup{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, d)}
    case Bk.Term.Prj{p0}:
      Bk.Term.Prj{Term.bound(p0, lo, n, d)}
    case Bk.Term.Enu{p0}:
      Bk.Term.Enu{p0}
    case Bk.Term.Lab{p0}:
      Bk.Term.Lab{p0}
    case Bk.Term.Mat{p0, p1, p2}:
      Bk.Term.Mat{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, d)}
    case Bk.Term.Efq{}:
      Bk.Term.Efq{}
    case Bk.Term.Eql{p0, p1, p2}:
      Bk.Term.Eql{Term.bound(p0, lo, n, d), Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, d)}
    case Bk.Term.Rfl{}:
      Bk.Term.Rfl{}
    case Bk.Term.Rwt{p0, p1, p2}:
      Bk.Term.Rwt{Term.bound(p0, lo, n, d), Term.bound(p1, lo, n, 2n+d), Term.bound(p2, lo, n, d)}

# no def has the name of a free variable, or one in its body
def Book.solid(ds: List<&2, Bk.Def>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{k, _, v, _}, rest}:
      Bool.and(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Book.solid(rest)))

def Solid(-ds: List<&2, Bk.Def>) -> Data:
  {Book.solid(ds) == True{} : Bool}

# Levels
# ------

def is_t_of(-a: Bool, h: {a == True{} : Bool}) -> {True{} == a : Bool}:
  Equal.sym(Bool, a, True{}, h)

# a level below lo has no index
def pass_below(lo: Nat, +n: Nat, j: Nat, h: {Nat.is_lt(j, lo) == True{} : Bool}) -> {None{} == Pass(lo, n, j) : Maybe<Nat>}:
  match lo j:
    case 0n j:
      K.lt.zero({None{} == Pass(0n, n, j) : Maybe<Nat>}, j, h)
    case 1n+l 0n:
      {==}
    case 1n+l 1n+i:
      pass_below(l, n, i, h)

def pass_none(lo: Nat, j: Nat) -> {None{} == Pass(lo, 0n, j) : Maybe<Nat>}:
  match lo j:
    case 0n j:
      {==}
    case 1n+l 0n:
      {==}
    case 1n+l 1n+i:
      pass_none(l, i)

# the last level has the index 0
def pass_last(lo: Nat, +n: Nat) -> {Some{0n} == Pass(lo, 1n+n, Nat.add(lo, n)) : Maybe<Nat>}:
  match lo:
    case 0n:
      %is_t_of(Nat.is_eq(n, n), K.eq.refl(n)) : {Some{0n} == Top.if(_, Top(n, n)) : Maybe<Nat>}
      {==}
    case 1n+l:
      pass_last(l, n)

# a level before the last one goes up by one when one more is added
def pass_next(lo: Nat, +n: Nat, +j: Nat, h: {Nat.is_lt(j, Nat.add(lo, n)) == True{} : Bool}) -> {Next(Pass(lo, n, j)) == Pass(lo, 1n+n, j) : Maybe<Nat>}:
  match lo j:
    case 0n +j:
      %Equal.sym(Bool, Nat.is_eq(j, n), False{}, K.lt.ne(j, n, h)) : {Next(Top(n, j)) == Top.if(_, Top(n, j)) : Maybe<Nat>}
      {==}
    case 1n+l 0n:
      {==}
    case 1n+l 1n+i:
      pass_next(l, n, i, h)

def zeros_len(j: Nat) -> {j == List.length(&2, Word(8n), Mg.Zeros(j)) : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, p, List.length(&2, Word(8n), Mg.Zeros(p)), zeros_len(p))

def index_free(+lo: Nat, +n: Nat, +j: Nat) -> {Pass(lo, n, j) == Index(Con{Word.zero(8n), Mg.Zeros(j)}, lo, n) : Maybe<Nat>}:
  %zeros_len(j) : {Pass(lo, n, j) == Pass(lo, n, _) : Maybe<Nat>}
  {==}

def index_below.if(free: Bool, +lo: Nat, +n: Nat, +j: Nat, h: {Bool.or(Bool.not(free), Nat.is_lt(j, lo)) == True{} : Bool}) -> {None{} == Index.if(free, lo, n, j) : Maybe<Nat>}:
  match free:
    case True{}:
      pass_below(lo, n, j, h)
    case False{}:
      {==}

# a name below lo has no index
def index_below(k: Mg.Name, +lo: Nat, +n: Nat, h: {Mg.Name.below(k, lo) == True{} : Bool}) -> {None{} == Index(k, lo, n) : Maybe<Nat>}:
  match k:
    case Nil{}:
      {==}
    case Con{b, rest}:
      index_below.if(Nat.is_eq(Word.to_nat(8n, b), 0n), lo, n, List.length(&2, Word(8n), rest), h)

def index_none.if(free: Bool, +lo: Nat, +j: Nat) -> {None{} == Index.if(free, lo, 0n, j) : Maybe<Nat>}:
  match free:
    case True{}:
      pass_none(lo, j)
    case False{}:
      {==}

def index_none(k: Mg.Name, +lo: Nat) -> {None{} == Index(k, lo, 0n) : Maybe<Nat>}:
  match k:
    case Nil{}:
      {==}
    case Con{b, rest}:
      index_none.if(Nat.is_eq(Word.to_nat(8n, b), 0n), lo, List.length(&2, Word(8n), rest))

def index_next.if(free: Bool, +lo: Nat, +n: Nat, +j: Nat, h: {Bool.or(Bool.not(free), Nat.is_lt(j, Nat.add(lo, n))) == True{} : Bool}) -> {Next(Index.if(free, lo, n, j)) == Index.if(free, lo, 1n+n, j) : Maybe<Nat>}:
  match free:
    case True{}:
      pass_next(lo, n, j, h)
    case False{}:
      {==}

def index_next(k: Mg.Name, +lo: Nat, +n: Nat, h: {Mg.Name.below(k, Nat.add(lo, n)) == True{} : Bool}) -> {Next(Index(k, lo, n)) == Index(k, lo, 1n+n) : Maybe<Nat>}:
  match k:
    case Nil{}:
      {==}
    case Con{b, rest}:
      index_next.if(Nat.is_eq(Word.to_nat(8n, b), 0n), lo, n, List.length(&2, Word(8n), rest), h)

# Shift and instance
# ------------------

def ge_first(k: Nat, +c: Nat) -> {False{} == Nat.is_lt(Nat.add(k, c), k) : Bool}:
  match k:
    case 0n:
      S.not_lt_zero(c)
    case 1n+p:
      ge_first(p, c)

# a level's index is not below the binders around it
def ge_in(+i: Nat, +k: Nat, +c: Nat) -> {False{} == Nat.is_lt(Nat.add(i, Nat.add(k, c)), k) : Bool}:
  %Equal.sym(Nat, Nat.add(i, Nat.add(k, c)), Nat.add(k, Nat.add(i, c)), K.add.swap(k, i, c)) : {False{} == Nat.is_lt(_, k) : Bool}
  ge_first(k, Nat.add(i, c))

def bound_shift.ref(m: Maybe<Nat>, -a: Mg.Name, +k: Nat, +b: Nat, +c: Nat) -> {Ref.bound(m, a, Nat.add(Nat.add(b, c), k)) == Ev.Term.shift(Ref.bound(m, a, Nat.add(b, c)), k, b) : Bk.Term}:
  match m:
    case None{}:
      {==}
    case Some{+i}:
      %ge_in(i, b, c) : {Bk.Term.Var{Nat.add(i, Nat.add(Nat.add(b, c), k))} == Bk.Term.Var{Ev.Term.shift.at(_, Nat.add(i, Nat.add(b, c)), k)} : Bk.Term}
      %K.add.assoc(i, Nat.add(b, c), k) : {Bk.Term.Var{_} == Bk.Term.Var{Nat.add(Nat.add(i, Nat.add(b, c)), k)} : Bk.Term}
      {==}

# a shift from a lower place on comes before or after (MS.shift_shift)
def bound_shift(+t: Bk.Term, +lo: Nat, +n: Nat, +k: Nat, +b: Nat, +c: Nat) -> {Term.bound(Ev.Term.shift(t, k, b), lo, n, Nat.add(Nat.add(b, c), k)) == Ev.Term.shift(Term.bound(t, lo, n, Nat.add(b, c)), k, b) : Bk.Term}:
  match t:
    case Bk.Term.Var{+p0}:
      MS.shift_shift.var(Nat.is_lt(p0, b), p0, k, b, n, c, {==})
    case Bk.Term.Ref{+p0}:
      bound_shift.ref(Index(p0, lo, n), p0, k, b, c)
    case Bk.Term.Ann{+p0, +p1}:
      MS.Cg.Ann(Term.bound(Ev.Term.shift(p0, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p0, lo, n, Nat.add(b, c)), k, b), Term.bound(Ev.Term.shift(p1, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p1, lo, n, Nat.add(b, c)), k, b), bound_shift(p0, lo, n, k, b, c), bound_shift(p1, lo, n, k, b, c))
    case Bk.Term.Let{+p0, +p1, +p2}:
      MS.Cg.Let(p0, Term.bound(Ev.Term.shift(p1, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p1, lo, n, Nat.add(b, c)), k, b), Term.bound(Ev.Term.shift(p2, k, 1n+b), lo, n, Nat.add(Nat.add(1n+b, c), k)), Ev.Term.shift(Term.bound(p2, lo, n, Nat.add(1n+b, c)), k, 1n+b), bound_shift(p1, lo, n, k, b, c), bound_shift(p2, lo, n, k, 1n+b, c))
    case Bk.Term.Typ{+p0}:
      MS.Cg.Typ(Term.bound(Ev.Term.shift(p0, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p0, lo, n, Nat.add(b, c)), k, b), bound_shift(p0, lo, n, k, b, c))
    case Bk.Term.Min{+p0, +p1}:
      MS.Cg.Min(Term.bound(Ev.Term.shift(p0, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p0, lo, n, Nat.add(b, c)), k, b), Term.bound(Ev.Term.shift(p1, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p1, lo, n, Nat.add(b, c)), k, b), bound_shift(p0, lo, n, k, b, c), bound_shift(p1, lo, n, k, b, c))
    case Bk.Term.All{+p0, +p1, +p2}:
      MS.Cg.All(p0, Term.bound(Ev.Term.shift(p1, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p1, lo, n, Nat.add(b, c)), k, b), Term.bound(Ev.Term.shift(p2, k, 1n+b), lo, n, Nat.add(Nat.add(1n+b, c), k)), Ev.Term.shift(Term.bound(p2, lo, n, Nat.add(1n+b, c)), k, 1n+b), bound_shift(p1, lo, n, k, b, c), bound_shift(p2, lo, n, k, 1n+b, c))
    case Bk.Term.Lam{+p0, +p1}:
      MS.Cg.Lam(p0, Term.bound(Ev.Term.shift(p1, k, 1n+b), lo, n, Nat.add(Nat.add(1n+b, c), k)), Ev.Term.shift(Term.bound(p1, lo, n, Nat.add(1n+b, c)), k, 1n+b), bound_shift(p1, lo, n, k, 1n+b, c))
    case Bk.Term.App{+p0, +p1, +p2}:
      MS.Cg.App(p0, Term.bound(Ev.Term.shift(p1, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p1, lo, n, Nat.add(b, c)), k, b), Term.bound(Ev.Term.shift(p2, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p2, lo, n, Nat.add(b, c)), k, b), bound_shift(p1, lo, n, k, b, c), bound_shift(p2, lo, n, k, b, c))
    case Bk.Term.Sig{+p0, +p1, +p2}:
      MS.Cg.Sig(p0, Term.bound(Ev.Term.shift(p1, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p1, lo, n, Nat.add(b, c)), k, b), Term.bound(Ev.Term.shift(p2, k, 1n+b), lo, n, Nat.add(Nat.add(1n+b, c), k)), Ev.Term.shift(Term.bound(p2, lo, n, Nat.add(1n+b, c)), k, 1n+b), bound_shift(p1, lo, n, k, b, c), bound_shift(p2, lo, n, k, 1n+b, c))
    case Bk.Term.Tup{+p0, +p1, +p2}:
      MS.Cg.Tup(p0, Term.bound(Ev.Term.shift(p1, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p1, lo, n, Nat.add(b, c)), k, b), Term.bound(Ev.Term.shift(p2, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p2, lo, n, Nat.add(b, c)), k, b), bound_shift(p1, lo, n, k, b, c), bound_shift(p2, lo, n, k, b, c))
    case Bk.Term.Prj{+p0}:
      MS.Cg.Prj(Term.bound(Ev.Term.shift(p0, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p0, lo, n, Nat.add(b, c)), k, b), bound_shift(p0, lo, n, k, b, c))
    case Bk.Term.Enu{+p0}:
      {==}
    case Bk.Term.Lab{+p0}:
      {==}
    case Bk.Term.Mat{+p0, +p1, +p2}:
      MS.Cg.Mat(p0, Term.bound(Ev.Term.shift(p1, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p1, lo, n, Nat.add(b, c)), k, b), Term.bound(Ev.Term.shift(p2, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p2, lo, n, Nat.add(b, c)), k, b), bound_shift(p1, lo, n, k, b, c), bound_shift(p2, lo, n, k, b, c))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+p0, +p1, +p2}:
      MS.Cg.Eql(Term.bound(Ev.Term.shift(p0, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p0, lo, n, Nat.add(b, c)), k, b), Term.bound(Ev.Term.shift(p1, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p1, lo, n, Nat.add(b, c)), k, b), Term.bound(Ev.Term.shift(p2, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p2, lo, n, Nat.add(b, c)), k, b), bound_shift(p0, lo, n, k, b, c), bound_shift(p1, lo, n, k, b, c), bound_shift(p2, lo, n, k, b, c))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+p0, +p1, +p2}:
      MS.Cg.Rwt(Term.bound(Ev.Term.shift(p0, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p0, lo, n, Nat.add(b, c)), k, b), Term.bound(Ev.Term.shift(p1, k, 2n+b), lo, n, Nat.add(Nat.add(2n+b, c), k)), Ev.Term.shift(Term.bound(p1, lo, n, Nat.add(2n+b, c)), k, 2n+b), Term.bound(Ev.Term.shift(p2, k, b), lo, n, Nat.add(Nat.add(b, c), k)), Ev.Term.shift(Term.bound(p2, lo, n, Nat.add(b, c)), k, b), bound_shift(p0, lo, n, k, b, c), bound_shift(p1, lo, n, k, 2n+b, c), bound_shift(p2, lo, n, k, b, c))

def bound_inst.var2(lt: Bool, +j: Nat, +k: Nat, +w: Bk.Term, +n: Nat, +h: {False{} == Nat.is_lt(j, k) : Bool}) -> {Bk.Term.Var{Ev.Term.shift.at(lt, j, n)} == Ev.Term.lift(Con{w, Nil{}}, k, Ev.Term.shift.at(lt, 1n+j, n)) : Bk.Term}:
  match lt:
    case True{}:
      S.lift_gt(w, k, j, h)
    case False{}:
      S.lift_gt(w, k, Nat.add(j, n), MS.ge_add_l(j, k, n, h))

def bound_inst.var(+i: Nat, +k: Nat, +v: Bk.Term, +lo: Nat, +n: Nat, +c: Nat, w: MS.Tri<i, k>) -> {Term.bound(Ev.Term.lift(Con{v, Nil{}}, k, i), lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(i, 1n+Nat.add(k, c)), i, n)) : Bk.Term}:
  match w:
    case MS.Tri.lt{+h}:
      %S.lift_lt(Con{v, Nil{}}, k, i, h) : {Term.bound(_, lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(i, 1n+Nat.add(k, c)), i, n)) : Bk.Term}
      %S.lt_add(i, k, c, h) : {Bk.Term.Var{Ev.Term.shift.at(_, i, n)} == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(i, 1n+Nat.add(k, c)), i, n)) : Bk.Term}
      %MS.lt_succ(i, Nat.add(k, c), S.lt_add(i, k, c, h)) : {Bk.Term.Var{i} == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(_, i, n)) : Bk.Term}
      S.lift_lt(Con{Term.bound(v, lo, n, c), Nil{}}, k, i, h)
    case MS.Tri.eq{e}:
      %e : {Term.bound(Ev.Term.lift(Con{v, Nil{}}, k, _), lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(_, 1n+Nat.add(k, c)), _, n)) : Bk.Term}
      %MS.lift_self(v, Nil{}, k) : {Term.bound(_, lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(k, 1n+Nat.add(k, c)), k, n)) : Bk.Term}
      %MS.lt_self_add(k, c) : {Term.bound(Ev.Term.shift(v, k, 0n), lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(_, k, n)) : Bk.Term}
      %MS.lift_self(Term.bound(v, lo, n, c), Nil{}, k) : {Term.bound(Ev.Term.shift(v, k, 0n), lo, n, Nat.add(k, c)) == _ : Bk.Term}
      %K.add.comm(c, k) : {Term.bound(Ev.Term.shift(v, k, 0n), lo, n, _) == Ev.Term.shift(Term.bound(v, lo, n, c), k, 0n) : Bk.Term}
      bound_shift(v, lo, n, k, 0n, c)
    case MS.Tri.gt{+j, e, +h}:
      %e : {Term.bound(Ev.Term.lift(Con{v, Nil{}}, k, _), lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(_, 1n+Nat.add(k, c)), _, n)) : Bk.Term}
      %S.lift_gt(v, k, j, h) : {Term.bound(_, lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(j, Nat.add(k, c)), 1n+j, n)) : Bk.Term}
      bound_inst.var2(Nat.is_lt(j, Nat.add(k, c)), j, k, Term.bound(v, lo, n, c), n, h)

def bound_inst.ref(m: Maybe<Nat>, -a: Mg.Name, +k: Nat, +c: Nat, +w: Bk.Term) -> {Ref.bound(m, a, Nat.add(k, c)) == Ev.Term.subst(Ref.bound(m, a, 1n+Nat.add(k, c)), Con{w, Nil{}}, k) : Bk.Term}:
  match m:
    case None{}:
      {==}
    case Some{+i}:
      %Equal.sym(Nat, Nat.add(i, 1n+Nat.add(k, c)), 1n+Nat.add(i, Nat.add(k, c)), K.add.succ(i, Nat.add(k, c))) : {Bk.Term.Var{Nat.add(i, Nat.add(k, c))} == Ev.Term.lift(Con{w, Nil{}}, k, _) : Bk.Term}
      S.lift_gt(w, k, Nat.add(i, Nat.add(k, c)), ge_in(i, k, c))

# the instance under k binders
def bound_inst.at(+t: Bk.Term, +v: Bk.Term, +lo: Nat, +n: Nat, +k: Nat, +c: Nat) -> {Term.bound(Ev.Term.subst(t, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)) == Ev.Term.subst(Term.bound(t, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k) : Bk.Term}:
  match t:
    case Bk.Term.Var{+p0}:
      bound_inst.var(p0, k, v, lo, n, c, MS.Tri.of(p0, k))
    case Bk.Term.Ref{+p0}:
      bound_inst.ref(Index(p0, lo, n), p0, k, c, Term.bound(v, lo, n, c))
    case Bk.Term.Ann{+p0, +p1}:
      MS.Cg.Ann(Term.bound(Ev.Term.subst(p0, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p0, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), Term.bound(Ev.Term.subst(p1, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p1, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), bound_inst.at(p0, v, lo, n, k, c), bound_inst.at(p1, v, lo, n, k, c))
    case Bk.Term.Let{+p0, +p1, +p2}:
      MS.Cg.Let(p0, Term.bound(Ev.Term.subst(p1, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p1, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), Term.bound(Ev.Term.subst(p2, Con{v, Nil{}}, 1n+k), lo, n, Nat.add(1n+k, c)), Ev.Term.subst(Term.bound(p2, lo, n, 1n+Nat.add(1n+k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, 1n+k), bound_inst.at(p1, v, lo, n, k, c), bound_inst.at(p2, v, lo, n, 1n+k, c))
    case Bk.Term.Typ{+p0}:
      MS.Cg.Typ(Term.bound(Ev.Term.subst(p0, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p0, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), bound_inst.at(p0, v, lo, n, k, c))
    case Bk.Term.Min{+p0, +p1}:
      MS.Cg.Min(Term.bound(Ev.Term.subst(p0, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p0, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), Term.bound(Ev.Term.subst(p1, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p1, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), bound_inst.at(p0, v, lo, n, k, c), bound_inst.at(p1, v, lo, n, k, c))
    case Bk.Term.All{+p0, +p1, +p2}:
      MS.Cg.All(p0, Term.bound(Ev.Term.subst(p1, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p1, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), Term.bound(Ev.Term.subst(p2, Con{v, Nil{}}, 1n+k), lo, n, Nat.add(1n+k, c)), Ev.Term.subst(Term.bound(p2, lo, n, 1n+Nat.add(1n+k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, 1n+k), bound_inst.at(p1, v, lo, n, k, c), bound_inst.at(p2, v, lo, n, 1n+k, c))
    case Bk.Term.Lam{+p0, +p1}:
      MS.Cg.Lam(p0, Term.bound(Ev.Term.subst(p1, Con{v, Nil{}}, 1n+k), lo, n, Nat.add(1n+k, c)), Ev.Term.subst(Term.bound(p1, lo, n, 1n+Nat.add(1n+k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, 1n+k), bound_inst.at(p1, v, lo, n, 1n+k, c))
    case Bk.Term.App{+p0, +p1, +p2}:
      MS.Cg.App(p0, Term.bound(Ev.Term.subst(p1, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p1, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), Term.bound(Ev.Term.subst(p2, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p2, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), bound_inst.at(p1, v, lo, n, k, c), bound_inst.at(p2, v, lo, n, k, c))
    case Bk.Term.Sig{+p0, +p1, +p2}:
      MS.Cg.Sig(p0, Term.bound(Ev.Term.subst(p1, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p1, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), Term.bound(Ev.Term.subst(p2, Con{v, Nil{}}, 1n+k), lo, n, Nat.add(1n+k, c)), Ev.Term.subst(Term.bound(p2, lo, n, 1n+Nat.add(1n+k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, 1n+k), bound_inst.at(p1, v, lo, n, k, c), bound_inst.at(p2, v, lo, n, 1n+k, c))
    case Bk.Term.Tup{+p0, +p1, +p2}:
      MS.Cg.Tup(p0, Term.bound(Ev.Term.subst(p1, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p1, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), Term.bound(Ev.Term.subst(p2, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p2, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), bound_inst.at(p1, v, lo, n, k, c), bound_inst.at(p2, v, lo, n, k, c))
    case Bk.Term.Prj{+p0}:
      MS.Cg.Prj(Term.bound(Ev.Term.subst(p0, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p0, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), bound_inst.at(p0, v, lo, n, k, c))
    case Bk.Term.Enu{+p0}:
      {==}
    case Bk.Term.Lab{+p0}:
      {==}
    case Bk.Term.Mat{+p0, +p1, +p2}:
      MS.Cg.Mat(p0, Term.bound(Ev.Term.subst(p1, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p1, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), Term.bound(Ev.Term.subst(p2, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p2, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), bound_inst.at(p1, v, lo, n, k, c), bound_inst.at(p2, v, lo, n, k, c))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+p0, +p1, +p2}:
      MS.Cg.Eql(Term.bound(Ev.Term.subst(p0, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p0, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), Term.bound(Ev.Term.subst(p1, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p1, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), Term.bound(Ev.Term.subst(p2, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p2, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), bound_inst.at(p0, v, lo, n, k, c), bound_inst.at(p1, v, lo, n, k, c), bound_inst.at(p2, v, lo, n, k, c))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+p0, +p1, +p2}:
      MS.Cg.Rwt(Term.bound(Ev.Term.subst(p0, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p0, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), Term.bound(Ev.Term.subst(p1, Con{v, Nil{}}, 2n+k), lo, n, Nat.add(2n+k, c)), Ev.Term.subst(Term.bound(p1, lo, n, 1n+Nat.add(2n+k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, 2n+k), Term.bound(Ev.Term.subst(p2, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)), Ev.Term.subst(Term.bound(p2, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k), bound_inst.at(p0, v, lo, n, k, c), bound_inst.at(p1, v, lo, n, 2n+k, c), bound_inst.at(p2, v, lo, n, k, c))

# an instance is one of the two bound terms (MS.shift_inst)
def bound_inst(+f: Bk.Term, +v: Bk.Term, +lo: Nat, +n: Nat, +d: Nat) -> {Term.bound(Ev.Term.inst(f, v), lo, n, d) == Ev.Term.inst(Term.bound(f, lo, n, 1n+d), Term.bound(v, lo, n, d)) : Bk.Term}:
  bound_inst.at(f, v, lo, n, 0n, d)

# Terms without these variables
# -----------------------------

def bound_none.ref(m: Maybe<Nat>, e: {None{} == m : Maybe<Nat>}, -k: Mg.Name, -d: Nat) -> {Bk.Term.Ref{k} == Ref.bound(m, k, d) : Bk.Term}:
  %e : {Bk.Term.Ref{k} == Ref.bound(_, k, d) : Bk.Term}
  {==}

# no level: the term stays
def bound_none(+t: Bk.Term, +lo: Nat, +d: Nat) -> {t == Term.bound(t, lo, 0n, d) : Bk.Term}:
  match t:
    case Bk.Term.Var{+p0}:
      S.shift_zero.at(Nat.is_lt(p0, d), p0)
    case Bk.Term.Ref{+p0}:
      bound_none.ref(Index(p0, lo, 0n), index_none(p0, lo), p0, d)
    case Bk.Term.Ann{+p0, +p1}:
      MS.Cg.Ann(p0, Term.bound(p0, lo, 0n, d), p1, Term.bound(p1, lo, 0n, d), bound_none(p0, lo, d), bound_none(p1, lo, d))
    case Bk.Term.Let{+p0, +p1, +p2}:
      MS.Cg.Let(p0, p1, Term.bound(p1, lo, 0n, d), p2, Term.bound(p2, lo, 0n, 1n+d), bound_none(p1, lo, d), bound_none(p2, lo, 1n+d))
    case Bk.Term.Typ{+p0}:
      MS.Cg.Typ(p0, Term.bound(p0, lo, 0n, d), bound_none(p0, lo, d))
    case Bk.Term.Min{+p0, +p1}:
      MS.Cg.Min(p0, Term.bound(p0, lo, 0n, d), p1, Term.bound(p1, lo, 0n, d), bound_none(p0, lo, d), bound_none(p1, lo, d))
    case Bk.Term.All{+p0, +p1, +p2}:
      MS.Cg.All(p0, p1, Term.bound(p1, lo, 0n, d), p2, Term.bound(p2, lo, 0n, 1n+d), bound_none(p1, lo, d), bound_none(p2, lo, 1n+d))
    case Bk.Term.Lam{+p0, +p1}:
      MS.Cg.Lam(p0, p1, Term.bound(p1, lo, 0n, 1n+d), bound_none(p1, lo, 1n+d))
    case Bk.Term.App{+p0, +p1, +p2}:
      MS.Cg.App(p0, p1, Term.bound(p1, lo, 0n, d), p2, Term.bound(p2, lo, 0n, d), bound_none(p1, lo, d), bound_none(p2, lo, d))
    case Bk.Term.Sig{+p0, +p1, +p2}:
      MS.Cg.Sig(p0, p1, Term.bound(p1, lo, 0n, d), p2, Term.bound(p2, lo, 0n, 1n+d), bound_none(p1, lo, d), bound_none(p2, lo, 1n+d))
    case Bk.Term.Tup{+p0, +p1, +p2}:
      MS.Cg.Tup(p0, p1, Term.bound(p1, lo, 0n, d), p2, Term.bound(p2, lo, 0n, d), bound_none(p1, lo, d), bound_none(p2, lo, d))
    case Bk.Term.Prj{+p0}:
      MS.Cg.Prj(p0, Term.bound(p0, lo, 0n, d), bound_none(p0, lo, d))
    case Bk.Term.Enu{+p0}:
      {==}
    case Bk.Term.Lab{+p0}:
      {==}
    case Bk.Term.Mat{+p0, +p1, +p2}:
      MS.Cg.Mat(p0, p1, Term.bound(p1, lo, 0n, d), p2, Term.bound(p2, lo, 0n, d), bound_none(p1, lo, d), bound_none(p2, lo, d))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+p0, +p1, +p2}:
      MS.Cg.Eql(p0, Term.bound(p0, lo, 0n, d), p1, Term.bound(p1, lo, 0n, d), p2, Term.bound(p2, lo, 0n, d), bound_none(p0, lo, d), bound_none(p1, lo, d), bound_none(p2, lo, d))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+p0, +p1, +p2}:
      MS.Cg.Rwt(p0, Term.bound(p0, lo, 0n, d), p1, Term.bound(p1, lo, 0n, 2n+d), p2, Term.bound(p2, lo, 0n, d), bound_none(p0, lo, d), bound_none(p1, lo, 2n+d), bound_none(p2, lo, d))

def bound_same.var(-i: Nat, -d: Nat, -n: Nat, h: {Nat.is_lt(i, d) == True{} : Bool}) -> {Bk.Term.Var{i} == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, d), i, n)} : Bk.Term}:
  %is_t_of(Nat.is_lt(i, d), h) : {Bk.Term.Var{i} == Bk.Term.Var{Ev.Term.shift.at(_, i, n)} : Bk.Term}
  {==}

# a term with no other index and no variable of these levels or above stays
def bound_same(+t: Bk.Term, +lo: Nat, +n: Nat, +d: Nat, +hc: {Th.Term.is_closed(t, d) == True{} : Bool}, +hb: {Mg.Term.below(t, lo) == True{} : Bool}) -> {t == Term.bound(t, lo, n, d) : Bk.Term}:
  match t:
    case Bk.Term.Var{+p0}:
      bound_same.var(p0, d, n, hc)
    case Bk.Term.Ref{+p0}:
      bound_none.ref(Index(p0, lo, n), index_below(p0, lo, n, hb), p0, d)
    case Bk.Term.Ann{+p0, +p1}:
      MS.Cg.Ann(p0, Term.bound(p0, lo, n, d), p1, Term.bound(p1, lo, n, d), bound_same(p0, lo, n, d, K.and.l(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, d), hc), K.and.l(Mg.Term.below(p0, lo), Mg.Term.below(p1, lo), hb)), bound_same(p1, lo, n, d, K.and.r(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, d), hc), K.and.r(Mg.Term.below(p0, lo), Mg.Term.below(p1, lo), hb)))
    case Bk.Term.Let{+p0, +p1, +p2}:
      MS.Cg.Let(p0, p1, Term.bound(p1, lo, n, d), p2, Term.bound(p2, lo, n, 1n+d), bound_same(p1, lo, n, d, K.and.l(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, 1n+d), hc), K.and.l(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo), hb)), bound_same(p2, lo, n, 1n+d, K.and.r(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, 1n+d), hc), K.and.r(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo), hb)))
    case Bk.Term.Typ{+p0}:
      MS.Cg.Typ(p0, Term.bound(p0, lo, n, d), bound_same(p0, lo, n, d, hc, hb))
    case Bk.Term.Min{+p0, +p1}:
      MS.Cg.Min(p0, Term.bound(p0, lo, n, d), p1, Term.bound(p1, lo, n, d), bound_same(p0, lo, n, d, K.and.l(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, d), hc), K.and.l(Mg.Term.below(p0, lo), Mg.Term.below(p1, lo), hb)), bound_same(p1, lo, n, d, K.and.r(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, d), hc), K.and.r(Mg.Term.below(p0, lo), Mg.Term.below(p1, lo), hb)))
    case Bk.Term.All{+p0, +p1, +p2}:
      MS.Cg.All(p0, p1, Term.bound(p1, lo, n, d), p2, Term.bound(p2, lo, n, 1n+d), bound_same(p1, lo, n, d, K.and.l(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, 1n+d), hc), K.and.l(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo), hb)), bound_same(p2, lo, n, 1n+d, K.and.r(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, 1n+d), hc), K.and.r(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo), hb)))
    case Bk.Term.Lam{+p0, +p1}:
      MS.Cg.Lam(p0, p1, Term.bound(p1, lo, n, 1n+d), bound_same(p1, lo, n, 1n+d, hc, hb))
    case Bk.Term.App{+p0, +p1, +p2}:
      MS.Cg.App(p0, p1, Term.bound(p1, lo, n, d), p2, Term.bound(p2, lo, n, d), bound_same(p1, lo, n, d, K.and.l(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, d), hc), K.and.l(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo), hb)), bound_same(p2, lo, n, d, K.and.r(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, d), hc), K.and.r(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo), hb)))
    case Bk.Term.Sig{+p0, +p1, +p2}:
      MS.Cg.Sig(p0, p1, Term.bound(p1, lo, n, d), p2, Term.bound(p2, lo, n, 1n+d), bound_same(p1, lo, n, d, K.and.l(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, 1n+d), hc), K.and.l(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo), hb)), bound_same(p2, lo, n, 1n+d, K.and.r(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, 1n+d), hc), K.and.r(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo), hb)))
    case Bk.Term.Tup{+p0, +p1, +p2}:
      MS.Cg.Tup(p0, p1, Term.bound(p1, lo, n, d), p2, Term.bound(p2, lo, n, d), bound_same(p1, lo, n, d, K.and.l(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, d), hc), K.and.l(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo), hb)), bound_same(p2, lo, n, d, K.and.r(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, d), hc), K.and.r(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo), hb)))
    case Bk.Term.Prj{+p0}:
      MS.Cg.Prj(p0, Term.bound(p0, lo, n, d), bound_same(p0, lo, n, d, hc, hb))
    case Bk.Term.Enu{+p0}:
      {==}
    case Bk.Term.Lab{+p0}:
      {==}
    case Bk.Term.Mat{+p0, +p1, +p2}:
      MS.Cg.Mat(p0, p1, Term.bound(p1, lo, n, d), p2, Term.bound(p2, lo, n, d), bound_same(p1, lo, n, d, K.and.l(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, d), hc), K.and.l(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo), hb)), bound_same(p2, lo, n, d, K.and.r(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, d), hc), K.and.r(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo), hb)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+p0, +p1, +p2}:
      MS.Cg.Eql(p0, Term.bound(p0, lo, n, d), p1, Term.bound(p1, lo, n, d), p2, Term.bound(p2, lo, n, d), bound_same(p0, lo, n, d, K.and.l(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, d), K.and.l(Bool.and(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, d)), Th.Term.is_closed(p2, d), hc)), K.and.l(Mg.Term.below(p0, lo), Bool.and(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo)), hb)), bound_same(p1, lo, n, d, K.and.r(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, d), K.and.l(Bool.and(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, d)), Th.Term.is_closed(p2, d), hc)), K.and.l(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo), K.and.r(Mg.Term.below(p0, lo), Bool.and(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo)), hb))), bound_same(p2, lo, n, d, K.and.r(Bool.and(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, d)), Th.Term.is_closed(p2, d), hc), K.and.r(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo), K.and.r(Mg.Term.below(p0, lo), Bool.and(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo)), hb))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+p0, +p1, +p2}:
      MS.Cg.Rwt(p0, Term.bound(p0, lo, n, d), p1, Term.bound(p1, lo, n, 2n+d), p2, Term.bound(p2, lo, n, d), bound_same(p0, lo, n, d, K.and.l(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, 2n+d), K.and.l(Bool.and(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, 2n+d)), Th.Term.is_closed(p2, d), hc)), K.and.l(Mg.Term.below(p0, lo), Bool.and(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo)), hb)), bound_same(p1, lo, n, 2n+d, K.and.r(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, 2n+d), K.and.l(Bool.and(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, 2n+d)), Th.Term.is_closed(p2, d), hc)), K.and.l(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo), K.and.r(Mg.Term.below(p0, lo), Bool.and(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo)), hb))), bound_same(p2, lo, n, d, K.and.r(Bool.and(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, 2n+d)), Th.Term.is_closed(p2, d), hc), K.and.r(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo), K.and.r(Mg.Term.below(p0, lo), Bool.and(Mg.Term.below(p1, lo), Mg.Term.below(p2, lo)), hb))))

# One more binder
# ---------------

def bound_open.var(+i: Nat, +lo: Nat, +n: Nat, +k: Nat, w: MS.Tri<i, k>) -> {Term.bound(Ev.Term.lift(Con{Term.free(Nat.add(lo, n)), Nil{}}, k, i), lo, 1n+n, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, 1n+k), i, n)} : Bk.Term}:
  match w:
    case MS.Tri.lt{+h}:
      %S.lift_lt(Con{Term.free(Nat.add(lo, n)), Nil{}}, k, i, h) : {Term.bound(_, lo, 1n+n, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, 1n+k), i, n)} : Bk.Term}
      %h : {Bk.Term.Var{Ev.Term.shift.at(_, i, 1n+n)} == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, 1n+k), i, n)} : Bk.Term}
      %MS.lt_succ(i, k, h) : {Bk.Term.Var{i} == Bk.Term.Var{Ev.Term.shift.at(_, i, n)} : Bk.Term}
      {==}
    case MS.Tri.eq{e}:
      %e : {Term.bound(Ev.Term.lift(Con{Term.free(Nat.add(lo, n)), Nil{}}, k, _), lo, 1n+n, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(_, 1n+k), _, n)} : Bk.Term}
      %MS.lift_self(Term.free(Nat.add(lo, n)), Nil{}, k) : {Term.bound(_, lo, 1n+n, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(k, 1n+k), k, n)} : Bk.Term}
      %index_free(lo, 1n+n, Nat.add(lo, n)) : {Ref.bound(_, Con{Word.zero(8n), Mg.Zeros(Nat.add(lo, n))}, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(k, 1n+k), k, n)} : Bk.Term}
      %pass_last(lo, n) : {Ref.bound(_, Con{Word.zero(8n), Mg.Zeros(Nat.add(lo, n))}, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(k, 1n+k), k, n)} : Bk.Term}
      %MS.lt_self(k) : {Bk.Term.Var{k} == Bk.Term.Var{Ev.Term.shift.at(_, k, n)} : Bk.Term}
      {==}
    case MS.Tri.gt{+j, e, +h}:
      %e : {Term.bound(Ev.Term.lift(Con{Term.free(Nat.add(lo, n)), Nil{}}, k, _), lo, 1n+n, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(_, 1n+k), _, n)} : Bk.Term}
      %S.lift_gt(Term.free(Nat.add(lo, n)), k, j, h) : {Term.bound(_, lo, 1n+n, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(j, k), 1n+j, n)} : Bk.Term}
      %h : {Bk.Term.Var{Ev.Term.shift.at(_, j, 1n+n)} == Bk.Term.Var{Ev.Term.shift.at(_, 1n+j, n)} : Bk.Term}
      Equal.cong(Nat, Bk.Term, s => Bk.Term.Var{s}, Nat.add(j, 1n+n), 1n+Nat.add(j, n), K.add.succ(j, n))

def bound_open.ref2(m: Maybe<Nat>, -a: Mg.Name, +k: Nat) -> {Ref.bound(Next(m), a, k) == Ref.bound(m, a, 1n+k) : Bk.Term}:
  match m:
    case None{}:
      {==}
    case Some{+i}:
      Equal.cong(Nat, Bk.Term, s => Bk.Term.Var{s}, 1n+Nat.add(i, k), Nat.add(i, 1n+k), Equal.sym(Nat, Nat.add(i, 1n+k), 1n+Nat.add(i, k), K.add.succ(i, k)))

def bound_open.ref(+a: Mg.Name, +lo: Nat, +n: Nat, +k: Nat, h: {Mg.Name.below(a, Nat.add(lo, n)) == True{} : Bool}) -> {Ref.bound(Index(a, lo, 1n+n), a, k) == Ref.bound(Index(a, lo, n), a, 1n+k) : Bk.Term}:
  %index_next(a, lo, n, h) : {Ref.bound(_, a, k) == Ref.bound(Index(a, lo, n), a, 1n+k) : Bk.Term}
  bound_open.ref2(Index(a, lo, n), a, k)

# the index k opened with the variable of the next level, which is in t nowhere else, and bound again, is the same index
def bound_open.at(+t: Bk.Term, +lo: Nat, +n: Nat, +k: Nat, +h: {Mg.Term.below(t, Nat.add(lo, n)) == True{} : Bool}) -> {Term.bound(Ev.Term.subst(t, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k) == Term.bound(t, lo, n, 1n+k) : Bk.Term}:
  match t:
    case Bk.Term.Var{+p0}:
      bound_open.var(p0, lo, n, k, MS.Tri.of(p0, k))
    case Bk.Term.Ref{+p0}:
      bound_open.ref(p0, lo, n, k, h)
    case Bk.Term.Ann{+p0, +p1}:
      MS.Cg.Ann(Term.bound(Ev.Term.subst(p0, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p0, lo, n, 1n+k), Term.bound(Ev.Term.subst(p1, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p1, lo, n, 1n+k), bound_open.at(p0, lo, n, k, K.and.l(Mg.Term.below(p0, Nat.add(lo, n)), Mg.Term.below(p1, Nat.add(lo, n)), h)), bound_open.at(p1, lo, n, k, K.and.r(Mg.Term.below(p0, Nat.add(lo, n)), Mg.Term.below(p1, Nat.add(lo, n)), h)))
    case Bk.Term.Let{+p0, +p1, +p2}:
      MS.Cg.Let(p0, Term.bound(Ev.Term.subst(p1, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p1, lo, n, 1n+k), Term.bound(Ev.Term.subst(p2, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n+k), lo, 1n+n, 1n+k), Term.bound(p2, lo, n, 2n+k), bound_open.at(p1, lo, n, k, K.and.l(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n)), h)), bound_open.at(p2, lo, n, 1n+k, K.and.r(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n)), h)))
    case Bk.Term.Typ{+p0}:
      MS.Cg.Typ(Term.bound(Ev.Term.subst(p0, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p0, lo, n, 1n+k), bound_open.at(p0, lo, n, k, h))
    case Bk.Term.Min{+p0, +p1}:
      MS.Cg.Min(Term.bound(Ev.Term.subst(p0, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p0, lo, n, 1n+k), Term.bound(Ev.Term.subst(p1, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p1, lo, n, 1n+k), bound_open.at(p0, lo, n, k, K.and.l(Mg.Term.below(p0, Nat.add(lo, n)), Mg.Term.below(p1, Nat.add(lo, n)), h)), bound_open.at(p1, lo, n, k, K.and.r(Mg.Term.below(p0, Nat.add(lo, n)), Mg.Term.below(p1, Nat.add(lo, n)), h)))
    case Bk.Term.All{+p0, +p1, +p2}:
      MS.Cg.All(p0, Term.bound(Ev.Term.subst(p1, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p1, lo, n, 1n+k), Term.bound(Ev.Term.subst(p2, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n+k), lo, 1n+n, 1n+k), Term.bound(p2, lo, n, 2n+k), bound_open.at(p1, lo, n, k, K.and.l(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n)), h)), bound_open.at(p2, lo, n, 1n+k, K.and.r(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n)), h)))
    case Bk.Term.Lam{+p0, +p1}:
      MS.Cg.Lam(p0, Term.bound(Ev.Term.subst(p1, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n+k), lo, 1n+n, 1n+k), Term.bound(p1, lo, n, 2n+k), bound_open.at(p1, lo, n, 1n+k, h))
    case Bk.Term.App{+p0, +p1, +p2}:
      MS.Cg.App(p0, Term.bound(Ev.Term.subst(p1, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p1, lo, n, 1n+k), Term.bound(Ev.Term.subst(p2, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p2, lo, n, 1n+k), bound_open.at(p1, lo, n, k, K.and.l(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n)), h)), bound_open.at(p2, lo, n, k, K.and.r(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n)), h)))
    case Bk.Term.Sig{+p0, +p1, +p2}:
      MS.Cg.Sig(p0, Term.bound(Ev.Term.subst(p1, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p1, lo, n, 1n+k), Term.bound(Ev.Term.subst(p2, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n+k), lo, 1n+n, 1n+k), Term.bound(p2, lo, n, 2n+k), bound_open.at(p1, lo, n, k, K.and.l(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n)), h)), bound_open.at(p2, lo, n, 1n+k, K.and.r(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n)), h)))
    case Bk.Term.Tup{+p0, +p1, +p2}:
      MS.Cg.Tup(p0, Term.bound(Ev.Term.subst(p1, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p1, lo, n, 1n+k), Term.bound(Ev.Term.subst(p2, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p2, lo, n, 1n+k), bound_open.at(p1, lo, n, k, K.and.l(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n)), h)), bound_open.at(p2, lo, n, k, K.and.r(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n)), h)))
    case Bk.Term.Prj{+p0}:
      MS.Cg.Prj(Term.bound(Ev.Term.subst(p0, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p0, lo, n, 1n+k), bound_open.at(p0, lo, n, k, h))
    case Bk.Term.Enu{+p0}:
      {==}
    case Bk.Term.Lab{+p0}:
      {==}
    case Bk.Term.Mat{+p0, +p1, +p2}:
      MS.Cg.Mat(p0, Term.bound(Ev.Term.subst(p1, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p1, lo, n, 1n+k), Term.bound(Ev.Term.subst(p2, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p2, lo, n, 1n+k), bound_open.at(p1, lo, n, k, K.and.l(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n)), h)), bound_open.at(p2, lo, n, k, K.and.r(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n)), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+p0, +p1, +p2}:
      MS.Cg.Eql(Term.bound(Ev.Term.subst(p0, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p0, lo, n, 1n+k), Term.bound(Ev.Term.subst(p1, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p1, lo, n, 1n+k), Term.bound(Ev.Term.subst(p2, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p2, lo, n, 1n+k), bound_open.at(p0, lo, n, k, K.and.l(Mg.Term.below(p0, Nat.add(lo, n)), Bool.and(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n))), h)), bound_open.at(p1, lo, n, k, K.and.l(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n)), K.and.r(Mg.Term.below(p0, Nat.add(lo, n)), Bool.and(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n))), h))), bound_open.at(p2, lo, n, k, K.and.r(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n)), K.and.r(Mg.Term.below(p0, Nat.add(lo, n)), Bool.and(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n))), h))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+p0, +p1, +p2}:
      MS.Cg.Rwt(Term.bound(Ev.Term.subst(p0, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p0, lo, n, 1n+k), Term.bound(Ev.Term.subst(p1, Con{Term.free(Nat.add(lo, n)), Nil{}}, 2n+k), lo, 1n+n, 2n+k), Term.bound(p1, lo, n, 3n+k), Term.bound(Ev.Term.subst(p2, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k), Term.bound(p2, lo, n, 1n+k), bound_open.at(p0, lo, n, k, K.and.l(Mg.Term.below(p0, Nat.add(lo, n)), Bool.and(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n))), h)), bound_open.at(p1, lo, n, 2n+k, K.and.l(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n)), K.and.r(Mg.Term.below(p0, Nat.add(lo, n)), Bool.and(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n))), h))), bound_open.at(p2, lo, n, k, K.and.r(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n)), K.and.r(Mg.Term.below(p0, Nat.add(lo, n)), Bool.and(Mg.Term.below(p1, Nat.add(lo, n)), Mg.Term.below(p2, Nat.add(lo, n))), h))))

# a body opened with the variable of the next level: the body, under its binder and the others
def bound_open(+f: Bk.Term, +lo: Nat, +n: Nat, +h: {Mg.Term.below(f, Nat.add(lo, n)) == True{} : Bool}) -> {Term.bound(Ev.Term.inst(f, Term.free(Nat.add(lo, n))), lo, 1n+n, 0n) == Term.bound(f, lo, n, 1n) : Bk.Term}:
  bound_open.at(f, lo, n, 0n, h)

# a body opened with a variable that it has not, which is then bound, is the body
def undo(+f: Bk.Term, +l: Nat, +h: {Mg.Term.below(f, l) == True{} : Bool}) -> {f == Term.bound(Ev.Term.inst(f, Term.free(l)), l, 1n, 0n) : Bk.Term}:
  %K.add.zero(l) : {f == Term.bound(Ev.Term.inst(f, Term.free(_)), l, 1n, 0n) : Bk.Term}
  %Equal.sym(Bk.Term, Term.bound(Ev.Term.inst(f, Term.free(Nat.add(l, 0n))), l, 1n, 0n), Term.bound(f, l, 0n, 1n), bound_open(f, l, 0n, (%Equal.sym(Nat, Nat.add(l, 0n), l, K.add.zero(l)) : {Mg.Term.below(f, _) == True{} : Bool}; h))) : {f == _ : Bk.Term}
  bound_none(f, l, 1n)

# Levels and steps
# ----------------

def below_up.or(a: Bool, -b: Bool, -c: Bool, h: {Bool.or(a, b) == True{} : Bool}, g: @h: {b == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.or(a, c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      g(h)

def below_up.name(k: Mg.Name, +l: Nat, +l2: Nat, +le: {Nat.is_le(l, l2) == True{} : Bool}, h: {Mg.Name.below(k, l) == True{} : Bool}) -> {Mg.Name.below(k, l2) == True{} : Bool}:
  match k:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      below_up.or(Bool.not(Nat.is_eq(Word.to_nat(8n, b), 0n)), Nat.is_lt(List.length(&2, Word(8n), rest), l), Nat.is_lt(List.length(&2, Word(8n), rest), l2), h, g => K.lt.le.lt(List.length(&2, Word(8n), rest), l, l2, g, le))

# a level more is no harm
def below_up(+t: Bk.Term, +l: Nat, +l2: Nat, +le: {Nat.is_le(l, l2) == True{} : Bool}, +h: {Mg.Term.below(t, l) == True{} : Bool}) -> {Mg.Term.below(t, l2) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+p0}:
      {==}
    case Bk.Term.Ref{+p0}:
      below_up.name(p0, l, l2, le, h)
    case Bk.Term.Ann{+p0, +p1}:
      K.and.i(Mg.Term.below(p0, l2), Mg.Term.below(p1, l2), below_up(p0, l, l2, le, K.and.l(Mg.Term.below(p0, l), Mg.Term.below(p1, l), h)), below_up(p1, l, l2, le, K.and.r(Mg.Term.below(p0, l), Mg.Term.below(p1, l), h)))
    case Bk.Term.Let{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l2), Mg.Term.below(p2, l2), below_up(p1, l, l2, le, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)), below_up(p2, l, l2, le, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)))
    case Bk.Term.Typ{+p0}:
      below_up(p0, l, l2, le, h)
    case Bk.Term.Min{+p0, +p1}:
      K.and.i(Mg.Term.below(p0, l2), Mg.Term.below(p1, l2), below_up(p0, l, l2, le, K.and.l(Mg.Term.below(p0, l), Mg.Term.below(p1, l), h)), below_up(p1, l, l2, le, K.and.r(Mg.Term.below(p0, l), Mg.Term.below(p1, l), h)))
    case Bk.Term.All{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l2), Mg.Term.below(p2, l2), below_up(p1, l, l2, le, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)), below_up(p2, l, l2, le, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)))
    case Bk.Term.Lam{+p0, +p1}:
      below_up(p1, l, l2, le, h)
    case Bk.Term.App{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l2), Mg.Term.below(p2, l2), below_up(p1, l, l2, le, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)), below_up(p2, l, l2, le, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)))
    case Bk.Term.Sig{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l2), Mg.Term.below(p2, l2), below_up(p1, l, l2, le, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)), below_up(p2, l, l2, le, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)))
    case Bk.Term.Tup{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l2), Mg.Term.below(p2, l2), below_up(p1, l, l2, le, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)), below_up(p2, l, l2, le, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)))
    case Bk.Term.Prj{+p0}:
      below_up(p0, l, l2, le, h)
    case Bk.Term.Enu{+p0}:
      {==}
    case Bk.Term.Lab{+p0}:
      {==}
    case Bk.Term.Mat{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l2), Mg.Term.below(p2, l2), below_up(p1, l, l2, le, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)), below_up(p2, l, l2, le, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(p0, l2), Bool.and(Mg.Term.below(p1, l2), Mg.Term.below(p2, l2)), below_up(p0, l, l2, le, K.and.l(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h)), K.and.i(Mg.Term.below(p1, l2), Mg.Term.below(p2, l2), below_up(p1, l, l2, le, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), K.and.r(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h))), below_up(p2, l, l2, le, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), K.and.r(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h)))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(p0, l2), Bool.and(Mg.Term.below(p1, l2), Mg.Term.below(p2, l2)), below_up(p0, l, l2, le, K.and.l(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h)), K.and.i(Mg.Term.below(p1, l2), Mg.Term.below(p2, l2), below_up(p1, l, l2, le, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), K.and.r(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h))), below_up(p2, l, l2, le, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), K.and.r(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h)))))

def below_shift(+t: Bk.Term, +l: Nat, +d: Nat, +c: Nat, +h: {Mg.Term.below(t, l) == True{} : Bool}) -> {Mg.Term.below(Ev.Term.shift(t, d, c), l) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+p0}:
      {==}
    case Bk.Term.Ref{+p0}:
      h
    case Bk.Term.Ann{+p0, +p1}:
      K.and.i(Mg.Term.below(Ev.Term.shift(p0, d, c), l), Mg.Term.below(Ev.Term.shift(p1, d, c), l), below_shift(p0, l, d, c, K.and.l(Mg.Term.below(p0, l), Mg.Term.below(p1, l), h)), below_shift(p1, l, d, c, K.and.r(Mg.Term.below(p0, l), Mg.Term.below(p1, l), h)))
    case Bk.Term.Let{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(Ev.Term.shift(p1, d, c), l), Mg.Term.below(Ev.Term.shift(p2, d, 1n+c), l), below_shift(p1, l, d, c, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)), below_shift(p2, l, d, 1n+c, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)))
    case Bk.Term.Typ{+p0}:
      below_shift(p0, l, d, c, h)
    case Bk.Term.Min{+p0, +p1}:
      K.and.i(Mg.Term.below(Ev.Term.shift(p0, d, c), l), Mg.Term.below(Ev.Term.shift(p1, d, c), l), below_shift(p0, l, d, c, K.and.l(Mg.Term.below(p0, l), Mg.Term.below(p1, l), h)), below_shift(p1, l, d, c, K.and.r(Mg.Term.below(p0, l), Mg.Term.below(p1, l), h)))
    case Bk.Term.All{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(Ev.Term.shift(p1, d, c), l), Mg.Term.below(Ev.Term.shift(p2, d, 1n+c), l), below_shift(p1, l, d, c, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)), below_shift(p2, l, d, 1n+c, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)))
    case Bk.Term.Lam{+p0, +p1}:
      below_shift(p1, l, d, 1n+c, h)
    case Bk.Term.App{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(Ev.Term.shift(p1, d, c), l), Mg.Term.below(Ev.Term.shift(p2, d, c), l), below_shift(p1, l, d, c, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)), below_shift(p2, l, d, c, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)))
    case Bk.Term.Sig{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(Ev.Term.shift(p1, d, c), l), Mg.Term.below(Ev.Term.shift(p2, d, 1n+c), l), below_shift(p1, l, d, c, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)), below_shift(p2, l, d, 1n+c, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)))
    case Bk.Term.Tup{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(Ev.Term.shift(p1, d, c), l), Mg.Term.below(Ev.Term.shift(p2, d, c), l), below_shift(p1, l, d, c, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)), below_shift(p2, l, d, c, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)))
    case Bk.Term.Prj{+p0}:
      below_shift(p0, l, d, c, h)
    case Bk.Term.Enu{+p0}:
      {==}
    case Bk.Term.Lab{+p0}:
      {==}
    case Bk.Term.Mat{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(Ev.Term.shift(p1, d, c), l), Mg.Term.below(Ev.Term.shift(p2, d, c), l), below_shift(p1, l, d, c, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)), below_shift(p2, l, d, c, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(Ev.Term.shift(p0, d, c), l), Bool.and(Mg.Term.below(Ev.Term.shift(p1, d, c), l), Mg.Term.below(Ev.Term.shift(p2, d, c), l)), below_shift(p0, l, d, c, K.and.l(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h)), K.and.i(Mg.Term.below(Ev.Term.shift(p1, d, c), l), Mg.Term.below(Ev.Term.shift(p2, d, c), l), below_shift(p1, l, d, c, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), K.and.r(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h))), below_shift(p2, l, d, c, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), K.and.r(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h)))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(Ev.Term.shift(p0, d, c), l), Bool.and(Mg.Term.below(Ev.Term.shift(p1, d, 2n+c), l), Mg.Term.below(Ev.Term.shift(p2, d, c), l)), below_shift(p0, l, d, c, K.and.l(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h)), K.and.i(Mg.Term.below(Ev.Term.shift(p1, d, 2n+c), l), Mg.Term.below(Ev.Term.shift(p2, d, c), l), below_shift(p1, l, d, 2n+c, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), K.and.r(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h))), below_shift(p2, l, d, c, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), K.and.r(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h)))))

# each term of e has levels below l only
def Env.below(e: List<&2, Bk.Term>, +l: Nat) -> Bool:
  match e:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.and(Mg.Term.below(x, l), Env.below(rest, l))

def below_env(e: List<&2, Bk.Term>, +l: Nat, h: {Env.below(e, l) == True{} : Bool}, i: Nat) -> {Mg.Term.below(Ev.Env.sub(e, i), l) == True{} : Bool}:
  match e i:
    case Nil{} j:
      {==}
    case Con{x, rest} 0n:
      K.and.l(Mg.Term.below(x, l), Env.below(rest, l), h)
    case Con{x, rest} 1n+j:
      below_env(rest, l, K.and.r(Mg.Term.below(x, l), Env.below(rest, l), h), j)

def below_lift.at(lt: Bool, -i: Nat, -v: Bk.Term, -l: Nat, h: {Mg.Term.below(v, l) == True{} : Bool}) -> {Mg.Term.below(Ev.Term.lift.at(lt, i, v), l) == True{} : Bool}:
  match lt:
    case True{}:
      {==}
    case False{}:
      h

def below_lift(+e: List<&2, Bk.Term>, +l: Nat, +h: {Env.below(e, l) == True{} : Bool}, d: Nat, +i: Nat) -> {Mg.Term.below(Ev.Term.lift(e, d, i), l) == True{} : Bool}:
  match d:
    case 0n:
      below_env(e, l, h, i)
    case 1n++p:
      below_lift.at(Nat.is_lt(i, 1n+p), i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n), l, below_shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), l, 1n+p, 0n, below_env(e, l, h, Nat.sub(i, 1n+p))))

def below_subst(+t: Bk.Term, +e: List<&2, Bk.Term>, +l: Nat, +d: Nat, +h: {Mg.Term.below(t, l) == True{} : Bool}, +he: {Env.below(e, l) == True{} : Bool}) -> {Mg.Term.below(Ev.Term.subst(t, e, d), l) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+p0}:
      below_lift(e, l, he, d, p0)
    case Bk.Term.Ref{+p0}:
      h
    case Bk.Term.Ann{+p0, +p1}:
      K.and.i(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Mg.Term.below(Ev.Term.subst(p1, e, d), l), below_subst(p0, e, l, d, K.and.l(Mg.Term.below(p0, l), Mg.Term.below(p1, l), h), he), below_subst(p1, e, l, d, K.and.r(Mg.Term.below(p0, l), Mg.Term.below(p1, l), h), he))
    case Bk.Term.Let{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, 1n+d), l), below_subst(p1, e, l, d, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h), he), below_subst(p2, e, l, 1n+d, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h), he))
    case Bk.Term.Typ{+p0}:
      below_subst(p0, e, l, d, h, he)
    case Bk.Term.Min{+p0, +p1}:
      K.and.i(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Mg.Term.below(Ev.Term.subst(p1, e, d), l), below_subst(p0, e, l, d, K.and.l(Mg.Term.below(p0, l), Mg.Term.below(p1, l), h), he), below_subst(p1, e, l, d, K.and.r(Mg.Term.below(p0, l), Mg.Term.below(p1, l), h), he))
    case Bk.Term.All{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, 1n+d), l), below_subst(p1, e, l, d, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h), he), below_subst(p2, e, l, 1n+d, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h), he))
    case Bk.Term.Lam{+p0, +p1}:
      below_subst(p1, e, l, 1n+d, h, he)
    case Bk.Term.App{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), below_subst(p1, e, l, d, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h), he), below_subst(p2, e, l, d, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h), he))
    case Bk.Term.Sig{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, 1n+d), l), below_subst(p1, e, l, d, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h), he), below_subst(p2, e, l, 1n+d, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h), he))
    case Bk.Term.Tup{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), below_subst(p1, e, l, d, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h), he), below_subst(p2, e, l, d, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h), he))
    case Bk.Term.Prj{+p0}:
      below_subst(p0, e, l, d, h, he)
    case Bk.Term.Enu{+p0}:
      {==}
    case Bk.Term.Lab{+p0}:
      {==}
    case Bk.Term.Mat{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), below_subst(p1, e, l, d, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h), he), below_subst(p2, e, l, d, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), h), he))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Bool.and(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l)), below_subst(p0, e, l, d, K.and.l(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h), he), K.and.i(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), below_subst(p1, e, l, d, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), K.and.r(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h)), he), below_subst(p2, e, l, d, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), K.and.r(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h)), he)))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Bool.and(Mg.Term.below(Ev.Term.subst(p1, e, 2n+d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l)), below_subst(p0, e, l, d, K.and.l(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h), he), K.and.i(Mg.Term.below(Ev.Term.subst(p1, e, 2n+d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), below_subst(p1, e, l, 2n+d, K.and.l(Mg.Term.below(p1, l), Mg.Term.below(p2, l), K.and.r(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h)), he), below_subst(p2, e, l, d, K.and.r(Mg.Term.below(p1, l), Mg.Term.below(p2, l), K.and.r(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), h)), he)))

def below_inst(+f: Bk.Term, +v: Bk.Term, +l: Nat, +hf: {Mg.Term.below(f, l) == True{} : Bool}, +hv: {Mg.Term.below(v, l) == True{} : Bool}) -> {Mg.Term.below(Ev.Term.inst(f, v), l) == True{} : Bool}:
  below_subst(f, Con{v, Nil{}}, l, 0n, hf, K.and.i(Mg.Term.below(v, l), True{}, hv, {==}))

# the variable of the level l is below 1 + l
def below_free(+l: Nat) -> {Mg.Term.below(Term.free(l), 1n+l) == True{} : Bool}:
  %zeros_len(l) : {Nat.is_lt(_, 1n+l) == True{} : Bool}
  Equal.sym(Bool, True{}, Nat.is_lt(l, 1n+l), MS.lt_self(l))

# What needs no index
# -------------------

def most_l(a: Nat, b: Nat, d: Nat, h: {Nat.is_le(Mg.Most(a, b), d) == True{} : Bool}) -> {Nat.is_le(a, d) == True{} : Bool}:
  match a b d:
    case 0n b d:
      K.le.of_zero(d)
    case 1n+a 0n d:
      h
    case 1n+a 1n+b 0n:
      h
    case 1n+a 1n+b 1n+d:
      most_l(a, b, d, h)

def most_r(a: Nat, b: Nat, d: Nat, h: {Nat.is_le(Mg.Most(a, b), d) == True{} : Bool}) -> {Nat.is_le(b, d) == True{} : Bool}:
  match a b d:
    case 0n b d:
      h
    case 1n+a 0n d:
      K.le.of_zero(d)
    case 1n+a 1n+b 0n:
      h
    case 1n+a 1n+b 1n+d:
      most_r(a, b, d, h)

def under(k: Nat, a: Nat, +d: Nat, h: {Nat.is_le(Nat.sub(a, k), d) == True{} : Bool}) -> {Nat.is_le(a, Nat.add(k, d)) == True{} : Bool}:
  match k a:
    case 0n +a:
      (%K.sub.zero(a) : {Nat.is_le(_, d) == True{} : Bool}; h)
    case 1n+k 0n:
      {==}
    case 1n+k 1n+a:
      under(k, a, d, h)

# a term that needs d indexes at most is closed under d binders
def loose_closed(+t: Bk.Term, +d: Nat, +h: {Nat.is_le(Mg.Term.loose(t), d) == True{} : Bool}) -> {Th.Term.is_closed(t, d) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+p0}:
      K.le.lt(p0, d, h)
    case Bk.Term.Ref{+p0}:
      {==}
    case Bk.Term.Ann{+p0, +p1}:
      K.and.i(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, d), loose_closed(p0, d, most_l(Mg.Term.loose(p0), Mg.Term.loose(p1), d, h)), loose_closed(p1, d, most_r(Mg.Term.loose(p0), Mg.Term.loose(p1), d, h)))
    case Bk.Term.Let{+p0, +p1, +p2}:
      K.and.i(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, 1n+d), loose_closed(p1, d, most_l(Mg.Term.loose(p1), Nat.sub(Mg.Term.loose(p2), 1n), d, h)), loose_closed(p2, 1n+d, under(1n, Mg.Term.loose(p2), d, most_r(Mg.Term.loose(p1), Nat.sub(Mg.Term.loose(p2), 1n), d, h))))
    case Bk.Term.Typ{+p0}:
      loose_closed(p0, d, h)
    case Bk.Term.Min{+p0, +p1}:
      K.and.i(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, d), loose_closed(p0, d, most_l(Mg.Term.loose(p0), Mg.Term.loose(p1), d, h)), loose_closed(p1, d, most_r(Mg.Term.loose(p0), Mg.Term.loose(p1), d, h)))
    case Bk.Term.All{+p0, +p1, +p2}:
      K.and.i(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, 1n+d), loose_closed(p1, d, most_l(Mg.Term.loose(p1), Nat.sub(Mg.Term.loose(p2), 1n), d, h)), loose_closed(p2, 1n+d, under(1n, Mg.Term.loose(p2), d, most_r(Mg.Term.loose(p1), Nat.sub(Mg.Term.loose(p2), 1n), d, h))))
    case Bk.Term.Lam{+p0, +p1}:
      loose_closed(p1, 1n+d, under(1n, Mg.Term.loose(p1), d, h))
    case Bk.Term.App{+p0, +p1, +p2}:
      K.and.i(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, d), loose_closed(p1, d, most_l(Mg.Term.loose(p1), Mg.Term.loose(p2), d, h)), loose_closed(p2, d, most_r(Mg.Term.loose(p1), Mg.Term.loose(p2), d, h)))
    case Bk.Term.Sig{+p0, +p1, +p2}:
      K.and.i(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, 1n+d), loose_closed(p1, d, most_l(Mg.Term.loose(p1), Nat.sub(Mg.Term.loose(p2), 1n), d, h)), loose_closed(p2, 1n+d, under(1n, Mg.Term.loose(p2), d, most_r(Mg.Term.loose(p1), Nat.sub(Mg.Term.loose(p2), 1n), d, h))))
    case Bk.Term.Tup{+p0, +p1, +p2}:
      K.and.i(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, d), loose_closed(p1, d, most_l(Mg.Term.loose(p1), Mg.Term.loose(p2), d, h)), loose_closed(p2, d, most_r(Mg.Term.loose(p1), Mg.Term.loose(p2), d, h)))
    case Bk.Term.Prj{+p0}:
      loose_closed(p0, d, h)
    case Bk.Term.Enu{+p0}:
      {==}
    case Bk.Term.Lab{+p0}:
      {==}
    case Bk.Term.Mat{+p0, +p1, +p2}:
      K.and.i(Th.Term.is_closed(p1, d), Th.Term.is_closed(p2, d), loose_closed(p1, d, most_l(Mg.Term.loose(p1), Mg.Term.loose(p2), d, h)), loose_closed(p2, d, most_r(Mg.Term.loose(p1), Mg.Term.loose(p2), d, h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+p0, +p1, +p2}:
      K.and.i(Bool.and(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, d)), Th.Term.is_closed(p2, d), K.and.i(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, d), loose_closed(p0, d, most_l(Mg.Term.loose(p0), Mg.Term.loose(p1), d, most_l(Mg.Most(Mg.Term.loose(p0), Mg.Term.loose(p1)), Mg.Term.loose(p2), d, h))), loose_closed(p1, d, most_r(Mg.Term.loose(p0), Mg.Term.loose(p1), d, most_l(Mg.Most(Mg.Term.loose(p0), Mg.Term.loose(p1)), Mg.Term.loose(p2), d, h)))), loose_closed(p2, d, most_r(Mg.Most(Mg.Term.loose(p0), Mg.Term.loose(p1)), Mg.Term.loose(p2), d, h)))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+p0, +p1, +p2}:
      K.and.i(Bool.and(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, 2n+d)), Th.Term.is_closed(p2, d), K.and.i(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, 2n+d), loose_closed(p0, d, most_l(Mg.Term.loose(p0), Nat.sub(Mg.Term.loose(p1), 2n), d, most_l(Mg.Most(Mg.Term.loose(p0), Nat.sub(Mg.Term.loose(p1), 2n)), Mg.Term.loose(p2), d, h))), loose_closed(p1, 2n+d, under(2n, Mg.Term.loose(p1), d, most_r(Mg.Term.loose(p0), Nat.sub(Mg.Term.loose(p1), 2n), d, most_l(Mg.Most(Mg.Term.loose(p0), Nat.sub(Mg.Term.loose(p1), 2n)), Mg.Term.loose(p2), d, h))))), loose_closed(p2, d, most_r(Mg.Most(Mg.Term.loose(p0), Nat.sub(Mg.Term.loose(p1), 2n)), Mg.Term.loose(p2), d, h)))

# a term without an index, and with levels below lo only
def bound_tight(+t: Bk.Term, +lo: Nat, +n: Nat, +d: Nat, +ht: {Mg.Term.loose(t) == 0n : Nat}, +hb: {Mg.Term.below(t, lo) == True{} : Bool}) -> {t == Term.bound(t, lo, n, d) : Bk.Term}:
  bound_same(t, lo, n, d, loose_closed(t, d, (%Equal.sym(Nat, Mg.Term.loose(t), 0n, ht) : {Nat.is_le(_, d) == True{} : Bool}; K.le.of_zero(d))), hb)

# Two binders at once
# -------------------

# an index above the binders and the first term is one of the other terms
def lift_tail(+x: Bk.Term, +e: List<&2, Bk.Term>, +k: Nat, +j: Nat, +h: {False{} == Nat.is_lt(j, k) : Bool}) -> {Ev.Term.lift(Con{x, e}, k, 1n+j) == Ev.Term.lift(e, k, j) : Bk.Term}:
  %MS.lift_eq(Con{x, e}, k, 1n+j) : {_ == Ev.Term.lift(e, k, j) : Bk.Term}
  %MS.lift_eq(e, k, j) : {Ev.Term.lift.at(Nat.is_lt(1n+j, k), 1n+j, Ev.Term.shift(Ev.Env.sub(Con{x, e}, Nat.sub(1n+j, k)), k, 0n)) == _ : Bk.Term}
  %S.ge_succ(j, k, h) : {Ev.Term.lift.at(_, 1n+j, Ev.Term.shift(Ev.Env.sub(Con{x, e}, Nat.sub(1n+j, k)), k, 0n)) == Ev.Term.lift.at(Nat.is_lt(j, k), j, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(j, k)), k, 0n)) : Bk.Term}
  %h : {Ev.Term.shift(Ev.Env.sub(Con{x, e}, Nat.sub(1n+j, k)), k, 0n) == Ev.Term.lift.at(_, j, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(j, k)), k, 0n)) : Bk.Term}
  %S.sub_succ(1n+j, k, h) : {Ev.Term.shift(Ev.Env.sub(Con{x, e}, _), k, 0n) == Ev.Term.shift(Ev.Env.sub(e, Nat.sub(j, k)), k, 0n) : Bk.Term}
  {==}

def two_inst.high(+j: Nat, +k: Nat, +ka: Mg.Name, +kb: Mg.Name, +h: {False{} == Nat.is_lt(j, k) : Bool}, w: MS.Tri<j, k>) -> {Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, k, j) == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, 1n+j), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}:
  match w:
    case MS.Tri.lt{h2}:
      K.ft({Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, k, j) == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, 1n+j), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}, Equal.trans(Bool, True{}, Nat.is_lt(j, k), False{}, h2, Equal.sym(Bool, False{}, Nat.is_lt(j, k), h)))
    case MS.Tri.eq{e}:
      %e : {Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, k, _) == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, 1n+_), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}
      %MS.lift_self(Bk.Term.Ref{kb}, Nil{}, k) : {_ == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}
      %MS.lift_self(Bk.Term.Ref{kb}, Nil{}, 1n+k) : {Bk.Term.Ref{kb} == Ev.Term.subst(_, Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}
      {==}
    case MS.Tri.gt{+m, e, +h3}:
      %e : {Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, k, _) == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, 1n+_), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}
      %S.lift_gt(Bk.Term.Ref{kb}, k, m, h3) : {_ == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, 2n+m), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}
      %S.lift_gt(Bk.Term.Ref{kb}, 1n+k, 1n+m, h3) : {Bk.Term.Var{m} == Ev.Term.subst(_, Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}
      S.lift_gt(Bk.Term.Ref{ka}, k, m, h3)

def two_inst.var(+i: Nat, +k: Nat, +ka: Mg.Name, +kb: Mg.Name, w: MS.Tri<i, k>) -> {Ev.Term.subst(Bk.Term.Var{i}, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k) == Ev.Term.subst(Ev.Term.subst(Bk.Term.Var{i}, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}:
  match w:
    case MS.Tri.lt{+h}:
      %S.lift_lt(Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k, i, h) : {_ == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, i), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}
      %S.lift_lt(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, i, MS.lt_succ(i, k, h)) : {Bk.Term.Var{i} == Ev.Term.subst(_, Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}
      S.lift_lt(Con{Bk.Term.Ref{ka}, Nil{}}, k, i, h)
    case MS.Tri.eq{e}:
      %e : {Ev.Term.lift(Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k, _) == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, _), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}
      %MS.lift_self(Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}, k) : {_ == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, k), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}
      %S.lift_lt(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, k, MS.lt_self(k)) : {Bk.Term.Ref{ka} == Ev.Term.subst(_, Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}
      MS.lift_self(Bk.Term.Ref{ka}, Nil{}, k)
    case MS.Tri.gt{+j, e, +h}:
      %e : {Ev.Term.lift(Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k, _) == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, _), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}
      %Equal.sym(Bk.Term, Ev.Term.lift(Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k, 1n+j), Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, k, j), lift_tail(Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}, k, j, h)) : {_ == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, 1n+j), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}
      two_inst.high(j, k, ka, kb, h, MS.Tri.of(j, k))

# two variables put in at once, or one after the other, the outer one first
def two_inst(+t: Bk.Term, +ka: Mg.Name, +kb: Mg.Name, +k: Nat) -> {Ev.Term.subst(t, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k) == Ev.Term.subst(Ev.Term.subst(t, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}:
  match t:
    case Bk.Term.Var{+p0}:
      two_inst.var(p0, k, ka, kb, MS.Tri.of(p0, k))
    case Bk.Term.Ref{+p0}:
      {==}
    case Bk.Term.Ann{+p0, +p1}:
      MS.Cg.Ann(Ev.Term.subst(p0, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p0, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), Ev.Term.subst(p1, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p1, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), two_inst(p0, ka, kb, k), two_inst(p1, ka, kb, k))
    case Bk.Term.Let{+p0, +p1, +p2}:
      MS.Cg.Let(p0, Ev.Term.subst(p1, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p1, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), Ev.Term.subst(p2, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, 1n+k), Ev.Term.subst(Ev.Term.subst(p2, Con{Bk.Term.Ref{kb}, Nil{}}, 2n+k), Con{Bk.Term.Ref{ka}, Nil{}}, 1n+k), two_inst(p1, ka, kb, k), two_inst(p2, ka, kb, 1n+k))
    case Bk.Term.Typ{+p0}:
      MS.Cg.Typ(Ev.Term.subst(p0, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p0, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), two_inst(p0, ka, kb, k))
    case Bk.Term.Min{+p0, +p1}:
      MS.Cg.Min(Ev.Term.subst(p0, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p0, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), Ev.Term.subst(p1, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p1, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), two_inst(p0, ka, kb, k), two_inst(p1, ka, kb, k))
    case Bk.Term.All{+p0, +p1, +p2}:
      MS.Cg.All(p0, Ev.Term.subst(p1, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p1, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), Ev.Term.subst(p2, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, 1n+k), Ev.Term.subst(Ev.Term.subst(p2, Con{Bk.Term.Ref{kb}, Nil{}}, 2n+k), Con{Bk.Term.Ref{ka}, Nil{}}, 1n+k), two_inst(p1, ka, kb, k), two_inst(p2, ka, kb, 1n+k))
    case Bk.Term.Lam{+p0, +p1}:
      MS.Cg.Lam(p0, Ev.Term.subst(p1, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, 1n+k), Ev.Term.subst(Ev.Term.subst(p1, Con{Bk.Term.Ref{kb}, Nil{}}, 2n+k), Con{Bk.Term.Ref{ka}, Nil{}}, 1n+k), two_inst(p1, ka, kb, 1n+k))
    case Bk.Term.App{+p0, +p1, +p2}:
      MS.Cg.App(p0, Ev.Term.subst(p1, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p1, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), Ev.Term.subst(p2, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p2, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), two_inst(p1, ka, kb, k), two_inst(p2, ka, kb, k))
    case Bk.Term.Sig{+p0, +p1, +p2}:
      MS.Cg.Sig(p0, Ev.Term.subst(p1, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p1, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), Ev.Term.subst(p2, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, 1n+k), Ev.Term.subst(Ev.Term.subst(p2, Con{Bk.Term.Ref{kb}, Nil{}}, 2n+k), Con{Bk.Term.Ref{ka}, Nil{}}, 1n+k), two_inst(p1, ka, kb, k), two_inst(p2, ka, kb, 1n+k))
    case Bk.Term.Tup{+p0, +p1, +p2}:
      MS.Cg.Tup(p0, Ev.Term.subst(p1, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p1, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), Ev.Term.subst(p2, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p2, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), two_inst(p1, ka, kb, k), two_inst(p2, ka, kb, k))
    case Bk.Term.Prj{+p0}:
      MS.Cg.Prj(Ev.Term.subst(p0, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p0, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), two_inst(p0, ka, kb, k))
    case Bk.Term.Enu{+p0}:
      {==}
    case Bk.Term.Lab{+p0}:
      {==}
    case Bk.Term.Mat{+p0, +p1, +p2}:
      MS.Cg.Mat(p0, Ev.Term.subst(p1, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p1, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), Ev.Term.subst(p2, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p2, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), two_inst(p1, ka, kb, k), two_inst(p2, ka, kb, k))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+p0, +p1, +p2}:
      MS.Cg.Eql(Ev.Term.subst(p0, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p0, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), Ev.Term.subst(p1, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p1, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), Ev.Term.subst(p2, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p2, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), two_inst(p0, ka, kb, k), two_inst(p1, ka, kb, k), two_inst(p2, ka, kb, k))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+p0, +p1, +p2}:
      MS.Cg.Rwt(Ev.Term.subst(p0, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p0, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), Ev.Term.subst(p1, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, 2n+k), Ev.Term.subst(Ev.Term.subst(p1, Con{Bk.Term.Ref{kb}, Nil{}}, 3n+k), Con{Bk.Term.Ref{ka}, Nil{}}, 2n+k), Ev.Term.subst(p2, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k), Ev.Term.subst(Ev.Term.subst(p2, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k), two_inst(p0, ka, kb, k), two_inst(p1, ka, kb, 2n+k), two_inst(p2, ka, kb, k))

# the same as bound_open and undo, for a term under two binders, the inner one with the higher level
def bound_open2(+f: Bk.Term, +lo: Nat, +n: Nat, +h: {Mg.Term.below(f, Nat.add(lo, n)) == True{} : Bool}) -> {Term.bound(Ev.Term.subst(f, Con{Term.free(1n+Nat.add(lo, n)), Con{Term.free(Nat.add(lo, n)), Nil{}}}, 0n), lo, 2n+n, 0n) == Term.bound(f, lo, n, 2n) : Bk.Term}:
  +hq = below_subst(f, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n+Nat.add(lo, n), 1n, below_up(f, Nat.add(lo, n), 1n+Nat.add(lo, n), K.le.succ(Nat.add(lo, n), Nat.add(lo, n), K.le.refl(Nat.add(lo, n))), h), K.and.i(Mg.Term.below(Term.free(Nat.add(lo, n)), 1n+Nat.add(lo, n)), True{}, below_free(Nat.add(lo, n)), {==}))
  %Equal.sym(Bk.Term, Ev.Term.subst(f, Con{Term.free(1n+Nat.add(lo, n)), Con{Term.free(Nat.add(lo, n)), Nil{}}}, 0n), Ev.Term.subst(Ev.Term.subst(f, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n), Con{Term.free(1n+Nat.add(lo, n)), Nil{}}, 0n), two_inst(f, Con{Word.zero(8n), Mg.Zeros(1n+Nat.add(lo, n))}, Con{Word.zero(8n), Mg.Zeros(Nat.add(lo, n))}, 0n)) : {Term.bound(_, lo, 2n+n, 0n) == Term.bound(f, lo, n, 2n) : Bk.Term}
  %K.add.succ(lo, n) : {Term.bound(Ev.Term.subst(Ev.Term.subst(f, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n), Con{Term.free(_), Nil{}}, 0n), lo, 2n+n, 0n) == Term.bound(f, lo, n, 2n) : Bk.Term}
  %Equal.sym(Bk.Term, Term.bound(Ev.Term.subst(Ev.Term.subst(f, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n), Con{Term.free(Nat.add(lo, 1n+n)), Nil{}}, 0n), lo, 2n+n, 0n), Term.bound(Ev.Term.subst(f, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n), lo, 1n+n, 1n), bound_open.at(Ev.Term.subst(f, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n), lo, 1n+n, 0n, (%Equal.sym(Nat, Nat.add(lo, 1n+n), 1n+Nat.add(lo, n), K.add.succ(lo, n)) : {Mg.Term.below(Ev.Term.subst(f, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n), _) == True{} : Bool}; hq))) : {_ == Term.bound(f, lo, n, 2n) : Bk.Term}
  bound_open.at(f, lo, n, 1n, h)

def undo2(+f: Bk.Term, +l: Nat, +h: {Mg.Term.below(f, l) == True{} : Bool}) -> {f == Term.bound(Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), l, 2n, 0n) : Bk.Term}:
  %K.add.zero(l) : {f == Term.bound(Ev.Term.subst(f, Con{Term.free(1n+_), Con{Term.free(_), Nil{}}}, 0n), l, 2n, 0n) : Bk.Term}
  %Equal.sym(Bk.Term, Term.bound(Ev.Term.subst(f, Con{Term.free(1n+Nat.add(l, 0n)), Con{Term.free(Nat.add(l, 0n)), Nil{}}}, 0n), l, 2n, 0n), Term.bound(f, l, 0n, 2n), bound_open2(f, l, 0n, (%Equal.sym(Nat, Nat.add(l, 0n), l, K.add.zero(l)) : {Mg.Term.below(f, _) == True{} : Bool}; h))) : {f == _ : Bk.Term}
  bound_none(f, l, 2n)

# more binders around a term are no harm
def closed_add(+t: Bk.Term, +a: Nat, +d: Nat, +h: {Th.Term.is_closed(t, a) == True{} : Bool}) -> {Th.Term.is_closed(t, Nat.add(a, d)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+p0}:
      Equal.sym(Bool, True{}, Nat.is_lt(p0, Nat.add(a, d)), S.lt_add(p0, a, d, is_t_of(Nat.is_lt(p0, a), h)))
    case Bk.Term.Ref{+p0}:
      {==}
    case Bk.Term.Ann{+p0, +p1}:
      K.and.i(Th.Term.is_closed(p0, Nat.add(a, d)), Th.Term.is_closed(p1, Nat.add(a, d)), closed_add(p0, a, d, K.and.l(Th.Term.is_closed(p0, a), Th.Term.is_closed(p1, a), h)), closed_add(p1, a, d, K.and.r(Th.Term.is_closed(p0, a), Th.Term.is_closed(p1, a), h)))
    case Bk.Term.Let{+p0, +p1, +p2}:
      K.and.i(Th.Term.is_closed(p1, Nat.add(a, d)), Th.Term.is_closed(p2, Nat.add(1n+a, d)), closed_add(p1, a, d, K.and.l(Th.Term.is_closed(p1, a), Th.Term.is_closed(p2, 1n+a), h)), closed_add(p2, 1n+a, d, K.and.r(Th.Term.is_closed(p1, a), Th.Term.is_closed(p2, 1n+a), h)))
    case Bk.Term.Typ{+p0}:
      closed_add(p0, a, d, h)
    case Bk.Term.Min{+p0, +p1}:
      K.and.i(Th.Term.is_closed(p0, Nat.add(a, d)), Th.Term.is_closed(p1, Nat.add(a, d)), closed_add(p0, a, d, K.and.l(Th.Term.is_closed(p0, a), Th.Term.is_closed(p1, a), h)), closed_add(p1, a, d, K.and.r(Th.Term.is_closed(p0, a), Th.Term.is_closed(p1, a), h)))
    case Bk.Term.All{+p0, +p1, +p2}:
      K.and.i(Th.Term.is_closed(p1, Nat.add(a, d)), Th.Term.is_closed(p2, Nat.add(1n+a, d)), closed_add(p1, a, d, K.and.l(Th.Term.is_closed(p1, a), Th.Term.is_closed(p2, 1n+a), h)), closed_add(p2, 1n+a, d, K.and.r(Th.Term.is_closed(p1, a), Th.Term.is_closed(p2, 1n+a), h)))
    case Bk.Term.Lam{+p0, +p1}:
      closed_add(p1, 1n+a, d, h)
    case Bk.Term.App{+p0, +p1, +p2}:
      K.and.i(Th.Term.is_closed(p1, Nat.add(a, d)), Th.Term.is_closed(p2, Nat.add(a, d)), closed_add(p1, a, d, K.and.l(Th.Term.is_closed(p1, a), Th.Term.is_closed(p2, a), h)), closed_add(p2, a, d, K.and.r(Th.Term.is_closed(p1, a), Th.Term.is_closed(p2, a), h)))
    case Bk.Term.Sig{+p0, +p1, +p2}:
      K.and.i(Th.Term.is_closed(p1, Nat.add(a, d)), Th.Term.is_closed(p2, Nat.add(1n+a, d)), closed_add(p1, a, d, K.and.l(Th.Term.is_closed(p1, a), Th.Term.is_closed(p2, 1n+a), h)), closed_add(p2, 1n+a, d, K.and.r(Th.Term.is_closed(p1, a), Th.Term.is_closed(p2, 1n+a), h)))
    case Bk.Term.Tup{+p0, +p1, +p2}:
      K.and.i(Th.Term.is_closed(p1, Nat.add(a, d)), Th.Term.is_closed(p2, Nat.add(a, d)), closed_add(p1, a, d, K.and.l(Th.Term.is_closed(p1, a), Th.Term.is_closed(p2, a), h)), closed_add(p2, a, d, K.and.r(Th.Term.is_closed(p1, a), Th.Term.is_closed(p2, a), h)))
    case Bk.Term.Prj{+p0}:
      closed_add(p0, a, d, h)
    case Bk.Term.Enu{+p0}:
      {==}
    case Bk.Term.Lab{+p0}:
      {==}
    case Bk.Term.Mat{+p0, +p1, +p2}:
      K.and.i(Th.Term.is_closed(p1, Nat.add(a, d)), Th.Term.is_closed(p2, Nat.add(a, d)), closed_add(p1, a, d, K.and.l(Th.Term.is_closed(p1, a), Th.Term.is_closed(p2, a), h)), closed_add(p2, a, d, K.and.r(Th.Term.is_closed(p1, a), Th.Term.is_closed(p2, a), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+p0, +p1, +p2}:
      K.and.i(Bool.and(Th.Term.is_closed(p0, Nat.add(a, d)), Th.Term.is_closed(p1, Nat.add(a, d))), Th.Term.is_closed(p2, Nat.add(a, d)), K.and.i(Th.Term.is_closed(p0, Nat.add(a, d)), Th.Term.is_closed(p1, Nat.add(a, d)), closed_add(p0, a, d, K.and.l(Th.Term.is_closed(p0, a), Th.Term.is_closed(p1, a), K.and.l(Bool.and(Th.Term.is_closed(p0, a), Th.Term.is_closed(p1, a)), Th.Term.is_closed(p2, a), h))), closed_add(p1, a, d, K.and.r(Th.Term.is_closed(p0, a), Th.Term.is_closed(p1, a), K.and.l(Bool.and(Th.Term.is_closed(p0, a), Th.Term.is_closed(p1, a)), Th.Term.is_closed(p2, a), h)))), closed_add(p2, a, d, K.and.r(Bool.and(Th.Term.is_closed(p0, a), Th.Term.is_closed(p1, a)), Th.Term.is_closed(p2, a), h)))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+p0, +p1, +p2}:
      K.and.i(Bool.and(Th.Term.is_closed(p0, Nat.add(a, d)), Th.Term.is_closed(p1, Nat.add(2n+a, d))), Th.Term.is_closed(p2, Nat.add(a, d)), K.and.i(Th.Term.is_closed(p0, Nat.add(a, d)), Th.Term.is_closed(p1, Nat.add(2n+a, d)), closed_add(p0, a, d, K.and.l(Th.Term.is_closed(p0, a), Th.Term.is_closed(p1, 2n+a), K.and.l(Bool.and(Th.Term.is_closed(p0, a), Th.Term.is_closed(p1, 2n+a)), Th.Term.is_closed(p2, a), h))), closed_add(p1, 2n+a, d, K.and.r(Th.Term.is_closed(p0, a), Th.Term.is_closed(p1, 2n+a), K.and.l(Bool.and(Th.Term.is_closed(p0, a), Th.Term.is_closed(p1, 2n+a)), Th.Term.is_closed(p2, a), h)))), closed_add(p2, a, d, K.and.r(Bool.and(Th.Term.is_closed(p0, a), Th.Term.is_closed(p1, 2n+a)), Th.Term.is_closed(p2, a), h)))

def closed_more(+t: Bk.Term, +d: Nat, +h: {Th.Term.is_closed(t, 0n) == True{} : Bool}) -> {Th.Term.is_closed(t, d) == True{} : Bool}:
  closed_add(t, 0n, d, h)

# Steps
# -----

type Solids<-k: Mg.Name, -v: Bk.Term> is Data:
  Solids{hk: {Mg.Name.below(k, 0n) == True{} : Bool}, hv: {Mg.Term.below(v, 0n) == True{} : Bool}}

def Def.name(m: Maybe<Bk.Def>) -> Mg.Name:
  match m:
    case None{}:
      Nil{}
    case Some{Bk.Def{k, _, _, _}}:
      k

def Solids.k(-k: Mg.Name, -v: Bk.Term, s: Solids<k, v>) -> {Mg.Name.below(k, 0n) == True{} : Bool}:
  match s:
    case Solids{hk, _}:
      hk

def Solids.v(-k: Mg.Name, -v: Bk.Term, s: Solids<k, v>) -> {Mg.Term.below(v, 0n) == True{} : Bool}:
  match s:
    case Solids{_, hv}:
      hv

def solid_get.if(b: Bool, -ds: List<&2, Bk.Def>, +k: Mg.Name, +n: Mg.Name, -T: Bk.Term, -v: Bk.Term, -o: Bool, -r: Maybe<Bk.Def>, eb: {Sd.Name.is_eq(n, k) == b : Bool}, hn: {Mg.Name.below(n, 0n) == True{} : Bool}, hv: {Mg.Term.below(v, 0n) == True{} : Bool}, -n0: Mg.Name, -T0: Bk.Term, -u: Bk.Term, -o0: Bool, +e: {Ev.Book.get.if(b, Bk.Def{n, T, v, o}, r) == Some{Bk.Def{n0, T0, u, o0}} : Maybe<Bk.Def>}, f: @e2: {r == Some{Bk.Def{n0, T0, u, o0}} : Maybe<Bk.Def>} -> Solids<k, u>) -> Solids<k, u>:
  match b:
    case True{}:
      Solids{(%Pk.name.eq(n, k, eb) : {Mg.Name.below(_, 0n) == True{} : Bool}; hn), (%Equal.cong(Maybe<Bk.Def>, Bk.Term, x => MP.Got.body(x), Some{Bk.Def{n, T, v, o}}, Some{Bk.Def{n0, T0, u, o0}}, e) : {Mg.Term.below(_, 0n) == True{} : Bool}; hv)}
    case False{}:
      f(e)

# a def that a solid book has: its name and its body have no free variable
def solid_get(ds: List<&2, Bk.Def>, +so: Solid(ds), +k: Mg.Name, -n0: Mg.Name, -T0: Bk.Term, -u: Bk.Term, -o0: Bool, e: {Ev.Book.get(ds, k) == Some{Bk.Def{n0, T0, u, o0}} : Maybe<Bk.Def>}) -> Solids<k, u>:
  match ds:
    case Nil{}:
      Empty.absurd(Solids<k, u>, (%e : MP.Got.none(_); Unit{} : Empty))
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      +h2 = K.and.r(Mg.Name.below(n, 0n), Bool.and(Mg.Term.below(v, 0n), Book.solid(rest)), so)
      solid_get.if(Sd.Name.is_eq(n, k), rest, k, n, T, v, o, Ev.Book.get(rest, k), {==}, K.and.l(Mg.Name.below(n, 0n), Bool.and(Mg.Term.below(v, 0n), Book.solid(rest)), so), K.and.l(Mg.Term.below(v, 0n), Book.solid(rest), h2), n0, T0, u, o0, e, e2 => solid_get(rest, K.and.r(Mg.Term.below(v, 0n), Book.solid(rest), h2), k, n0, T0, u, o0, e2))

def solid_name(+ds: List<&2, Bk.Def>, +k: Mg.Name, -n: Mg.Name, -T: Bk.Term, -u: Bk.Term, -o: Bool, +so: Solid(ds), e: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, u, o}} : Maybe<Bk.Def>}) -> {Mg.Name.below(k, 0n) == True{} : Bool}:
  Solids.k(k, u, solid_get(ds, so, k, n, T, u, o, e))

def solid_body(+ds: List<&2, Bk.Def>, +k: Mg.Name, -n: Mg.Name, -T: Bk.Term, -u: Bk.Term, -o: Bool, +so: Solid(ds), e: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, u, o}} : Maybe<Bk.Def>}) -> {Mg.Term.below(u, 0n) == True{} : Bool}:
  Solids.v(k, u, solid_get(ds, so, k, n, T, u, o, e))

def got_same(-u: Bk.Term, g: MP.Got<u>, +lo: Nat, +n: Nat, +d: Nat, ec: {Th.Term.is_closed(u, 0n) == True{} : Bool}, eb: {Mg.Term.below(u, 0n) == True{} : Bool}) -> {u == Term.bound(u, lo, n, d) : Bk.Term}:
  match g:
    case MP.Got{+v, +e}:
      %e : {_ == Term.bound(_, lo, n, d) : Bk.Term}
      bound_same(v, lo, n, d, closed_more(v, d, (%Equal.sym(Bk.Term, v, u, e) : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ec)), below_up(v, 0n, lo, K.le.of_zero(lo), (%Equal.sym(Bk.Term, v, u, e) : {Mg.Term.below(_, 0n) == True{} : Bool}; eb)))

def par_bound.meet(-ds: List<&2, Bk.Def>, +A: Bk.Term, +B: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +lo: Nat, +n: Nat, +c: Nat, pa: Th.Par<ds, A, Term.bound(a2, lo, n, c)>, pb: Th.Par<ds, B, Term.bound(b2, lo, n, c)>, v: MP.QV<a2, b2>) -> Th.Par<ds, Bk.Term.Min{A, B}, Term.bound(Th.Term.qmin(a2, b2), lo, n, c)>:
  match v:
    case MP.QV.l2{ea}:
      Th.Par.meet{A, Term.bound(a2, lo, n, c), B, Term.bound(b2, lo, n, c), pa, pb, {==}, (%ea : {Term.bound(Th.Term.qmin(_, b2), lo, n, c) == Th.Term.qmin(Term.bound(_, lo, n, c), Term.bound(b2, lo, n, c)) : Bk.Term}; {==})}
    case MP.QV.r2{eb}:
      Th.Par.meet{A, Term.bound(a2, lo, n, c), B, Term.bound(b2, lo, n, c), pa, pb, {==}, (%eb : {Term.bound(Th.Term.qmin(a2, _), lo, n, c) == Th.Term.qmin(Term.bound(a2, lo, n, c), Term.bound(_, lo, n, c)) : Bk.Term}; %MP.qmin_r2(a2) : {Term.bound(_, lo, n, c) == Th.Term.qmin(Term.bound(a2, lo, n, c), Th.Term.quan(Bk.Quan.Q2{})) : Bk.Term}; MP.qmin_r2(Term.bound(a2, lo, n, c)))}
    case MP.QV.l0{ea}:
      Th.Par.meet{A, Term.bound(a2, lo, n, c), B, Term.bound(b2, lo, n, c), pa, pb, {==}, (%ea : {Term.bound(Th.Term.qmin(_, b2), lo, n, c) == Th.Term.qmin(Term.bound(_, lo, n, c), Term.bound(b2, lo, n, c)) : Bk.Term}; %MP.qmin_l0(b2) : {Term.bound(_, lo, n, c) == Th.Term.qmin(Th.Term.quan(Bk.Quan.Q0{}), Term.bound(b2, lo, n, c)) : Bk.Term}; MP.qmin_l0(Term.bound(b2, lo, n, c)))}
    case MP.QV.r0{eb}:
      Th.Par.meet{A, Term.bound(a2, lo, n, c), B, Term.bound(b2, lo, n, c), pa, pb, {==}, (%eb : {Term.bound(Th.Term.qmin(a2, _), lo, n, c) == Th.Term.qmin(Term.bound(a2, lo, n, c), Term.bound(_, lo, n, c)) : Bk.Term}; %MP.qmin_r0(a2) : {Term.bound(_, lo, n, c) == Th.Term.qmin(Term.bound(a2, lo, n, c), Th.Term.quan(Bk.Quan.Q0{})) : Bk.Term}; MP.qmin_r0(Term.bound(a2, lo, n, c)))}
    case MP.QV.b1{ea, eb}:
      Th.Par.meet{A, Term.bound(a2, lo, n, c), B, Term.bound(b2, lo, n, c), pa, pb, {==}, (%ea : {Term.bound(Th.Term.qmin(_, b2), lo, n, c) == Th.Term.qmin(Term.bound(_, lo, n, c), Term.bound(b2, lo, n, c)) : Bk.Term}; %eb : {Term.bound(Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _), lo, n, c) == Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), Term.bound(_, lo, n, c)) : Bk.Term}; {==})}
    case MP.QV.min{e}:
      %e : Th.Par<ds, Bk.Term.Min{A, B}, Term.bound(_, lo, n, c)>
      Th.Par.min{A, Term.bound(a2, lo, n, c), B, Term.bound(b2, lo, n, c), pa, pb, {==}, {==}}

# a step stays a step (MP.par_shift)
def par_bound(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>, +so: Solid(ds), +lo: Nat, +n: Nat, +c: Nat) -> Th.Par<ds, Term.bound(t, lo, n, c), Term.bound(u, lo, n, c)>:
  match p:
    case Th.Par.var{+i, +et, +eu}:
      Th.Par.var{Ev.Term.shift.at(Nat.is_lt(i, c), i, n), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Var{i}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.Var{i}, eu)}
    case Th.Par.ref{+k, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : Th.Par<ds, Term.bound(_, lo, n, c), Term.bound(u, lo, n, c)>
      %Equal.sym(Bk.Term, u, Bk.Term.Ref{k}, eu) : Th.Par<ds, Term.bound(Bk.Term.Ref{k}, lo, n, c), Term.bound(_, lo, n, c)>
      P.refl(ds, Term.bound(Bk.Term.Ref{k}, lo, n, c))
    case Th.Par.ann{+x, +x2, +T, +T2, px, pT, +et, +eu}:
      Th.Par.ann{Term.bound(x, lo, n, c), Term.bound(x2, lo, n, c), Term.bound(T, lo, n, c), Term.bound(T2, lo, n, c), par_bound(ds, x, x2, px, so, lo, n, c), par_bound(ds, T, T2, pT, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Ann{x, T}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.Ann{x2, T2}, eu)}
    case Th.Par.lett{+q, +v, +v2, +f, +f2, pv, pf, +et, +eu}:
      Th.Par.lett{q, Term.bound(v, lo, n, c), Term.bound(v2, lo, n, c), Term.bound(f, lo, n, 1n+c), Term.bound(f2, lo, n, 1n+c), par_bound(ds, v, v2, pv, so, lo, n, c), par_bound(ds, f, f2, pf, so, lo, n, 1n+c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Let{q, v, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.Let{q, v2, f2}, eu)}
    case Th.Par.typ{+q, +q2, pq, +et, +eu}:
      Th.Par.typ{Term.bound(q, lo, n, c), Term.bound(q2, lo, n, c), par_bound(ds, q, q2, pq, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Typ{q}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.Typ{q2}, eu)}
    case Th.Par.min{+a, +a2, +b, +b2, pa, pb, +et, +eu}:
      Th.Par.min{Term.bound(a, lo, n, c), Term.bound(a2, lo, n, c), Term.bound(b, lo, n, c), Term.bound(b2, lo, n, c), par_bound(ds, a, a2, pa, so, lo, n, c), par_bound(ds, b, b2, pb, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Min{a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.Min{a2, b2}, eu)}
    case Th.Par.all{+q, +A, +A2, +B, +B2, pA, pB, +et, +eu}:
      Th.Par.all{q, Term.bound(A, lo, n, c), Term.bound(A2, lo, n, c), Term.bound(B, lo, n, 1n+c), Term.bound(B2, lo, n, 1n+c), par_bound(ds, A, A2, pA, so, lo, n, c), par_bound(ds, B, B2, pB, so, lo, n, 1n+c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.All{q, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.All{q, A2, B2}, eu)}
    case Th.Par.lam{+q, +p, +f, +f2, pf, +ep, +et, +eu}:
      Th.Par.lam{q, p, Term.bound(f, lo, n, 1n+c), Term.bound(f2, lo, n, 1n+c), par_bound(ds, f, f2, pf, so, lo, n, 1n+c), ep, Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Lam{q, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.Lam{p, f2}, eu)}
    case Th.Par.app{+q, +f, +f2, +x, +x2, pf, px, +et, +eu}:
      Th.Par.app{q, Term.bound(f, lo, n, c), Term.bound(f2, lo, n, c), Term.bound(x, lo, n, c), Term.bound(x2, lo, n, c), par_bound(ds, f, f2, pf, so, lo, n, c), par_bound(ds, x, x2, px, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.App{q, f, x}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.App{q, f2, x2}, eu)}
    case Th.Par.sig{+q, +A, +A2, +B, +B2, pA, pB, +et, +eu}:
      Th.Par.sig{q, Term.bound(A, lo, n, c), Term.bound(A2, lo, n, c), Term.bound(B, lo, n, 1n+c), Term.bound(B2, lo, n, 1n+c), par_bound(ds, A, A2, pA, so, lo, n, c), par_bound(ds, B, B2, pB, so, lo, n, 1n+c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Sig{q, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.Sig{q, A2, B2}, eu)}
    case Th.Par.tup{+q, +a, +a2, +b, +b2, pa, pb, +et, +eu}:
      Th.Par.tup{q, Term.bound(a, lo, n, c), Term.bound(a2, lo, n, c), Term.bound(b, lo, n, c), Term.bound(b2, lo, n, c), par_bound(ds, a, a2, pa, so, lo, n, c), par_bound(ds, b, b2, pb, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Tup{q, a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.Tup{q, a2, b2}, eu)}
    case Th.Par.prj{+h, +h2, ph, +et, +eu}:
      Th.Par.prj{Term.bound(h, lo, n, c), Term.bound(h2, lo, n, c), par_bound(ds, h, h2, ph, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Prj{h}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.Prj{h2}, eu)}
    case Th.Par.enu{+ks, +et, +eu}:
      Th.Par.enu{ks, Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Enu{ks}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.Enu{ks}, eu)}
    case Th.Par.lab{+k, +et, +eu}:
      Th.Par.lab{k, Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Lab{k}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.Lab{k}, eu)}
    case Th.Par.mat{+k, +h, +h2, +m, +m2, ph, pm, +et, +eu}:
      Th.Par.mat{k, Term.bound(h, lo, n, c), Term.bound(h2, lo, n, c), Term.bound(m, lo, n, c), Term.bound(m2, lo, n, c), par_bound(ds, h, h2, ph, so, lo, n, c), par_bound(ds, m, m2, pm, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Mat{k, h, m}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.Mat{k, h2, m2}, eu)}
    case Th.Par.efq{+et, +eu}:
      Th.Par.efq{Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Efq{}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.Efq{}, eu)}
    case Th.Par.eql{+a, +a2, +b, +b2, +T, +T2, pa, pb, pT, +et, +eu}:
      Th.Par.eql{Term.bound(a, lo, n, c), Term.bound(a2, lo, n, c), Term.bound(b, lo, n, c), Term.bound(b2, lo, n, c), Term.bound(T, lo, n, c), Term.bound(T2, lo, n, c), par_bound(ds, a, a2, pa, so, lo, n, c), par_bound(ds, b, b2, pb, so, lo, n, c), par_bound(ds, T, T2, pT, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Eql{a, b, T}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.Eql{a2, b2, T2}, eu)}
    case Th.Par.rfl{+et, +eu}:
      Th.Par.rfl{Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Rfl{}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.Rfl{}, eu)}
    case Th.Par.rwt{+e, +e2, +P, +P2, +f, +f2, pe, pP, pf, +et, +eu}:
      Th.Par.rwt{Term.bound(e, lo, n, c), Term.bound(e2, lo, n, c), Term.bound(P, lo, n, 2n+c), Term.bound(P2, lo, n, 2n+c), Term.bound(f, lo, n, c), Term.bound(f2, lo, n, c), par_bound(ds, e, e2, pe, so, lo, n, c), par_bound(ds, P, P2, pP, so, lo, n, 2n+c), par_bound(ds, f, f2, pf, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Rwt{e, P, f}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.Rwt{e2, P2, f2}, eu)}
    case Th.Par.delta{+k, +n0, +T, +o, +eg, +ec, +et}:
      %got_same(u, MP.Got.of(u, Ev.Book.get(ds, k), n0, T, o, eg), lo, n, c, ec, solid_body(ds, k, n0, T, u, o, so, eg)) : Th.Par<ds, Term.bound(t, lo, n, c), _>
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : Th.Par<ds, Term.bound(_, lo, n, c), u>
      %index_below(k, lo, n, below_up.name(k, 0n, lo, K.le.of_zero(lo), solid_name(ds, k, n0, T, u, o, so, eg))) : Th.Par<ds, Ref.bound(_, k, c), u>
      Th.Par.delta{k, n0, T, o, eg, ec, {==}}
    case Th.Par.unann{+x, +T, px, +et}:
      Th.Par.unann{Term.bound(x, lo, n, c), Term.bound(T, lo, n, c), par_bound(ds, x, u, px, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Ann{x, T}, et)}
    case Th.Par.unlet{+q, +v, +v2, +f, +f2, pv, pf, +et, +eu}:
      Th.Par.unlet{q, Term.bound(v, lo, n, c), Term.bound(v2, lo, n, c), Term.bound(f, lo, n, 1n+c), Term.bound(f2, lo, n, 1n+c), par_bound(ds, v, v2, pv, so, lo, n, c), par_bound(ds, f, f2, pf, so, lo, n, 1n+c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Let{q, v, f}, et), Equal.trans(Bk.Term, Term.bound(u, lo, n, c), Term.bound(Ev.Term.inst(f2, v2), lo, n, c), Ev.Term.inst(Term.bound(f2, lo, n, 1n+c), Term.bound(v2, lo, n, c)), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Ev.Term.inst(f2, v2), eu), bound_inst(f2, v2, lo, n, c))}
    case Th.Par.beta{+q, +p, +f, +f2, +x, +x2, pf, px, +et, +eu}:
      Th.Par.beta{q, p, Term.bound(f, lo, n, 1n+c), Term.bound(f2, lo, n, 1n+c), Term.bound(x, lo, n, c), Term.bound(x2, lo, n, c), par_bound(ds, f, f2, pf, so, lo, n, 1n+c), par_bound(ds, x, x2, px, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, et), Equal.trans(Bk.Term, Term.bound(u, lo, n, c), Term.bound(Ev.Term.inst(f2, x2), lo, n, c), Ev.Term.inst(Term.bound(f2, lo, n, 1n+c), Term.bound(x2, lo, n, c)), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Ev.Term.inst(f2, x2), eu), bound_inst(f2, x2, lo, n, c))}
    case Th.Par.split{+q, +r, +h, +h2, +a, +a2, +b, +b2, ph, pa, pb, +et, +eu}:
      Th.Par.split{q, r, Term.bound(h, lo, n, c), Term.bound(h2, lo, n, c), Term.bound(a, lo, n, c), Term.bound(a2, lo, n, c), Term.bound(b, lo, n, c), Term.bound(b2, lo, n, c), par_bound(ds, h, h2, ph, so, lo, n, c), par_bound(ds, a, a2, pa, so, lo, n, c), par_bound(ds, b, b2, pb, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2}, eu)}
    case Th.Par.hit{+q, +k, +h, +m, ph, +et}:
      Th.Par.hit{q, k, Term.bound(h, lo, n, c), Term.bound(m, lo, n, c), par_bound(ds, h, u, ph, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, et)}
    case Th.Par.miss{+q, +j, +k, +h, +m, +m2, pm, +ne, +et, +eu}:
      Th.Par.miss{q, j, k, Term.bound(h, lo, n, c), Term.bound(m, lo, n, c), Term.bound(m2, lo, n, c), par_bound(ds, m, m2, pm, so, lo, n, c), ne, Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, et), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), u, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, eu)}
    case Th.Par.cast{+P, +f, pf, +et}:
      Th.Par.cast{Term.bound(P, lo, n, 2n+c), Term.bound(f, lo, n, c), par_bound(ds, f, u, pf, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, et)}
    case Th.Par.meet{+a, +a2, +b, +b2, pa, pb, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Th.Par<ds, Term.bound(_, lo, n, c), Term.bound(u, lo, n, c)>
      %Equal.sym(Bk.Term, u, Th.Term.qmin(a2, b2), eu) : Th.Par<ds, Term.bound(Bk.Term.Min{a, b}, lo, n, c), Term.bound(_, lo, n, c)>
      par_bound.meet(ds, Term.bound(a, lo, n, c), Term.bound(b, lo, n, c), a2, b2, lo, n, c, par_bound(ds, a, a2, pa, so, lo, n, c), par_bound(ds, b, b2, pb, so, lo, n, c), MP.QV.of(a2, b2))

# What is kept
# ------------

def pars_bound(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, ps: Th.Pars<ds, t, u>, +so: Solid(ds), +lo: Nat, +n: Nat, +c: Nat) -> Th.Pars<ds, Term.bound(t, lo, n, c), Term.bound(u, lo, n, c)>:
  match ps:
    case Th.Pars.refl{e}:
      Th.Pars.refl{Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, u, e)}
    case Th.Pars.step{+m, p, rest}:
      Th.Pars.step{Term.bound(m, lo, n, c), par_bound(ds, t, m, p, so, lo, n, c), pars_bound(ds, m, u, rest, so, lo, n, c)}

def run_bound(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +so: Solid(ds), +lo: Nat, +n: Nat, +c: Nat) -> MF.Run<ds, Term.bound(t, lo, n, c), Term.bound(u, lo, n, c)>:
  MF.Run.of(ds, Term.bound(t, lo, n, c), Term.bound(u, lo, n, c), pars_bound(ds, t, u, MF.Run.pars(ds, t, u, r), so, lo, n, c))

def conv_bound(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, c0: TD.ConvD<ds, a, b>, +so: Solid(ds), +lo: Nat, +n: Nat, +c: Nat) -> TD.ConvD<ds, Term.bound(a, lo, n, c), Term.bound(b, lo, n, c)>:
  match c0:
    case TD.ConvD{+m, pa, pb}:
      TD.ConvD{Term.bound(m, lo, n, c), run_bound(ds, a, m, pa, so, lo, n, c), run_bound(ds, b, m, pb, so, lo, n, c)}

def above_bound(+ds: List<&2, Bk.Def>, -g: Bk.Term, -h: Bk.Term, p: TD.AboveD<ds, g, h>, +so: Solid(ds), +lo: Nat, +n: Nat, +c: Nat) -> TD.AboveD<ds, Term.bound(g, lo, n, c), Term.bound(h, lo, n, c)>:
  match p:
    case TD.AboveD.conv{c1}:
      TD.AboveD.conv{conv_bound(ds, g, h, c1, so, lo, n, c)}
    case TD.AboveD.q2{eg}:
      TD.AboveD.q2{Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), g, Th.Term.quan(Bk.Quan.Q2{}), eg)}
    case TD.AboveD.low{+q, lw, eh}:
      TD.AboveD.low{q, lw, Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), h, Th.Term.quan(q), eh)}
    case TD.AboveD.min{+a, +b, pa, pb, eg}:
      TD.AboveD.min{Term.bound(a, lo, n, c), Term.bound(b, lo, n, c), above_bound(ds, a, h, pa, so, lo, n, c), above_bound(ds, b, h, pb, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), g, Bk.Term.Min{a, b}, eg)}
    case TD.AboveD.min_a{+a, +b, pa, eh}:
      TD.AboveD.min_a{Term.bound(a, lo, n, c), Term.bound(b, lo, n, c), above_bound(ds, g, a, pa, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), h, Bk.Term.Min{a, b}, eh)}
    case TD.AboveD.min_b{+a, +b, pb, eh}:
      TD.AboveD.min_b{Term.bound(a, lo, n, c), Term.bound(b, lo, n, c), above_bound(ds, g, b, pb, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), h, Bk.Term.Min{a, b}, eh)}
    case TD.AboveD.pre{+g2, +h2, rg, rh, q}:
      TD.AboveD.pre{Term.bound(g2, lo, n, c), Term.bound(h2, lo, n, c), run_bound(ds, g, g2, rg, so, lo, n, c), run_bound(ds, h, h2, rh, so, lo, n, c), above_bound(ds, g2, h2, q, so, lo, n, c)}

def fits_bound(+ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term, p: TD.FitsD<ds, U, T>, +so: Solid(ds), +lo: Nat, +n: Nat, +c: Nat) -> TD.FitsD<ds, Term.bound(U, lo, n, c), Term.bound(T, lo, n, c)>:
  match p:
    case TD.FitsD.conv{c1}:
      TD.FitsD.conv{conv_bound(ds, U, T, c1, so, lo, n, c)}
    case TD.FitsD.typ{+g, +h, f, eU, eT}:
      TD.FitsD.typ{Term.bound(g, lo, n, c), Term.bound(h, lo, n, c), above_bound(ds, g, h, f, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), U, Bk.Term.Typ{g}, eU), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), T, Bk.Term.Typ{h}, eT)}
    case TD.FitsD.enu{+ks, +js, es, eU, eT}:
      TD.FitsD.enu{ks, js, es, Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), U, Bk.Term.Enu{ks}, eU), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), T, Bk.Term.Enu{js}, eT)}
    case TD.FitsD.all{+q, +A, +B, +C, +D, pA, pB, eU, eT}:
      TD.FitsD.all{q, Term.bound(A, lo, n, c), Term.bound(B, lo, n, 1n+c), Term.bound(C, lo, n, c), Term.bound(D, lo, n, 1n+c), fits_bound(ds, C, A, pA, so, lo, n, c), fits_bound(ds, B, D, pB, so, lo, n, 1n+c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), U, Bk.Term.All{q, A, B}, eU), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), T, Bk.Term.All{q, C, D}, eT)}
    case TD.FitsD.trans{+M, p1, p2}:
      TD.FitsD.trans{Term.bound(M, lo, n, c), fits_bound(ds, U, M, p1, so, lo, n, c), fits_bound(ds, M, T, p2, so, lo, n, c)}

def below_is(-t: Bk.Term, -t2: Bk.Term, -l: Nat, e: {t == t2 : Bk.Term}, h: {Mg.Term.below(t, l) == True{} : Bool}) -> {Mg.Term.below(t2, l) == True{} : Bool}:
  %e : {Mg.Term.below(_, l) == True{} : Bool}
  h

def below_body(-u: Bk.Term, g: MP.Got<u>, +l: Nat, h: {Mg.Term.below(u, 0n) == True{} : Bool}) -> {Mg.Term.below(u, l) == True{} : Bool}:
  match g:
    case MP.Got{+v, +e}:
      %e : {Mg.Term.below(_, l) == True{} : Bool}
      below_up(v, 0n, l, K.le.of_zero(l), (%Equal.sym(Bk.Term, v, u, e) : {Mg.Term.below(_, 0n) == True{} : Bool}; h))

def below_qmin(+a: Bk.Term, +b: Bk.Term, +l: Nat, ha: {Mg.Term.below(a, l) == True{} : Bool}, hb: {Mg.Term.below(b, l) == True{} : Bool}, v: MP.QV<a, b>) -> {Mg.Term.below(Th.Term.qmin(a, b), l) == True{} : Bool}:
  match v:
    case MP.QV.l2{ea}:
      %ea : {Mg.Term.below(Th.Term.qmin(_, b), l) == True{} : Bool}
      hb
    case MP.QV.r2{eb}:
      %eb : {Mg.Term.below(Th.Term.qmin(a, _), l) == True{} : Bool}
      %MP.qmin_r2(a) : {Mg.Term.below(_, l) == True{} : Bool}
      ha
    case MP.QV.l0{ea}:
      %ea : {Mg.Term.below(Th.Term.qmin(_, b), l) == True{} : Bool}
      %MP.qmin_l0(b) : {Mg.Term.below(_, l) == True{} : Bool}
      {==}
    case MP.QV.r0{eb}:
      %eb : {Mg.Term.below(Th.Term.qmin(a, _), l) == True{} : Bool}
      %MP.qmin_r0(a) : {Mg.Term.below(_, l) == True{} : Bool}
      {==}
    case MP.QV.b1{ea, eb}:
      %ea : {Mg.Term.below(Th.Term.qmin(_, b), l) == True{} : Bool}
      %eb : {Mg.Term.below(Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _), l) == True{} : Bool}
      {==}
    case MP.QV.min{e}:
      %e : {Mg.Term.below(_, l) == True{} : Bool}
      K.and.i(Mg.Term.below(a, l), Mg.Term.below(b, l), ha, hb)

# a step puts in no variable of a new level
def par_below(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>, +so: Solid(ds), +l: Nat, +hh: {Mg.Term.below(t, l) == True{} : Bool}) -> {Mg.Term.below(u, l) == True{} : Bool}:
  match p:
    case Th.Par.var{+i, +et, +eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Var{i}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      {==}
    case Th.Par.ref{+k, +et, +eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Ref{k}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      (%et : {Mg.Term.below(_, l) == True{} : Bool}; hh)
    case Th.Par.ann{+x, +x2, +T, +T2, px, pT, +et, +eu}:
      +h1 = below_is(t, Bk.Term.Ann{x, T}, l, et, hh)
      %Equal.sym(Bk.Term, u, Bk.Term.Ann{x2, T2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      K.and.i(Mg.Term.below(x2, l), Mg.Term.below(T2, l), par_below(ds, x, x2, px, so, l, K.and.l(Mg.Term.below(x, l), Mg.Term.below(T, l), h1)), par_below(ds, T, T2, pT, so, l, K.and.r(Mg.Term.below(x, l), Mg.Term.below(T, l), h1)))
    case Th.Par.lett{+q, +v, +v2, +f, +f2, pv, pf, +et, +eu}:
      +h1 = below_is(t, Bk.Term.Let{q, v, f}, l, et, hh)
      %Equal.sym(Bk.Term, u, Bk.Term.Let{q, v2, f2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      K.and.i(Mg.Term.below(v2, l), Mg.Term.below(f2, l), par_below(ds, v, v2, pv, so, l, K.and.l(Mg.Term.below(v, l), Mg.Term.below(f, l), h1)), par_below(ds, f, f2, pf, so, l, K.and.r(Mg.Term.below(v, l), Mg.Term.below(f, l), h1)))
    case Th.Par.typ{+q, +q2, pq, +et, +eu}:
      +h1 = below_is(t, Bk.Term.Typ{q}, l, et, hh)
      %Equal.sym(Bk.Term, u, Bk.Term.Typ{q2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      par_below(ds, q, q2, pq, so, l, h1)
    case Th.Par.min{+a, +a2, +b, +b2, pa, pb, +et, +eu}:
      +h1 = below_is(t, Bk.Term.Min{a, b}, l, et, hh)
      %Equal.sym(Bk.Term, u, Bk.Term.Min{a2, b2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      K.and.i(Mg.Term.below(a2, l), Mg.Term.below(b2, l), par_below(ds, a, a2, pa, so, l, K.and.l(Mg.Term.below(a, l), Mg.Term.below(b, l), h1)), par_below(ds, b, b2, pb, so, l, K.and.r(Mg.Term.below(a, l), Mg.Term.below(b, l), h1)))
    case Th.Par.all{+q, +A, +A2, +B, +B2, pA, pB, +et, +eu}:
      +h1 = below_is(t, Bk.Term.All{q, A, B}, l, et, hh)
      %Equal.sym(Bk.Term, u, Bk.Term.All{q, A2, B2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      K.and.i(Mg.Term.below(A2, l), Mg.Term.below(B2, l), par_below(ds, A, A2, pA, so, l, K.and.l(Mg.Term.below(A, l), Mg.Term.below(B, l), h1)), par_below(ds, B, B2, pB, so, l, K.and.r(Mg.Term.below(A, l), Mg.Term.below(B, l), h1)))
    case Th.Par.lam{+q, +p, +f, +f2, pf, +ep, +et, +eu}:
      +h1 = below_is(t, Bk.Term.Lam{q, f}, l, et, hh)
      %Equal.sym(Bk.Term, u, Bk.Term.Lam{p, f2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      par_below(ds, f, f2, pf, so, l, h1)
    case Th.Par.app{+q, +f, +f2, +x, +x2, pf, px, +et, +eu}:
      +h1 = below_is(t, Bk.Term.App{q, f, x}, l, et, hh)
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, f2, x2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      K.and.i(Mg.Term.below(f2, l), Mg.Term.below(x2, l), par_below(ds, f, f2, pf, so, l, K.and.l(Mg.Term.below(f, l), Mg.Term.below(x, l), h1)), par_below(ds, x, x2, px, so, l, K.and.r(Mg.Term.below(f, l), Mg.Term.below(x, l), h1)))
    case Th.Par.sig{+q, +A, +A2, +B, +B2, pA, pB, +et, +eu}:
      +h1 = below_is(t, Bk.Term.Sig{q, A, B}, l, et, hh)
      %Equal.sym(Bk.Term, u, Bk.Term.Sig{q, A2, B2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      K.and.i(Mg.Term.below(A2, l), Mg.Term.below(B2, l), par_below(ds, A, A2, pA, so, l, K.and.l(Mg.Term.below(A, l), Mg.Term.below(B, l), h1)), par_below(ds, B, B2, pB, so, l, K.and.r(Mg.Term.below(A, l), Mg.Term.below(B, l), h1)))
    case Th.Par.tup{+q, +a, +a2, +b, +b2, pa, pb, +et, +eu}:
      +h1 = below_is(t, Bk.Term.Tup{q, a, b}, l, et, hh)
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, a2, b2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      K.and.i(Mg.Term.below(a2, l), Mg.Term.below(b2, l), par_below(ds, a, a2, pa, so, l, K.and.l(Mg.Term.below(a, l), Mg.Term.below(b, l), h1)), par_below(ds, b, b2, pb, so, l, K.and.r(Mg.Term.below(a, l), Mg.Term.below(b, l), h1)))
    case Th.Par.prj{+h, +h2, ph, +et, +eu}:
      +h1 = below_is(t, Bk.Term.Prj{h}, l, et, hh)
      %Equal.sym(Bk.Term, u, Bk.Term.Prj{h2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      par_below(ds, h, h2, ph, so, l, h1)
    case Th.Par.enu{+ks, +et, +eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Enu{ks}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      {==}
    case Th.Par.lab{+k, +et, +eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Lab{k}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      {==}
    case Th.Par.mat{+k, +h, +h2, +m, +m2, ph, pm, +et, +eu}:
      +h1 = below_is(t, Bk.Term.Mat{k, h, m}, l, et, hh)
      %Equal.sym(Bk.Term, u, Bk.Term.Mat{k, h2, m2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      K.and.i(Mg.Term.below(h2, l), Mg.Term.below(m2, l), par_below(ds, h, h2, ph, so, l, K.and.l(Mg.Term.below(h, l), Mg.Term.below(m, l), h1)), par_below(ds, m, m2, pm, so, l, K.and.r(Mg.Term.below(h, l), Mg.Term.below(m, l), h1)))
    case Th.Par.efq{+et, +eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Efq{}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      {==}
    case Th.Par.eql{+a, +a2, +b, +b2, +T, +T2, pa, pb, pT, +et, +eu}:
      +h1 = below_is(t, Bk.Term.Eql{a, b, T}, l, et, hh)
      %Equal.sym(Bk.Term, u, Bk.Term.Eql{a2, b2, T2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      K.and.i(Mg.Term.below(a2, l), Bool.and(Mg.Term.below(b2, l), Mg.Term.below(T2, l)), par_below(ds, a, a2, pa, so, l, K.and.l(Mg.Term.below(a, l), Bool.and(Mg.Term.below(b, l), Mg.Term.below(T, l)), h1)), K.and.i(Mg.Term.below(b2, l), Mg.Term.below(T2, l), par_below(ds, b, b2, pb, so, l, K.and.l(Mg.Term.below(b, l), Mg.Term.below(T, l), K.and.r(Mg.Term.below(a, l), Bool.and(Mg.Term.below(b, l), Mg.Term.below(T, l)), h1))), par_below(ds, T, T2, pT, so, l, K.and.r(Mg.Term.below(b, l), Mg.Term.below(T, l), K.and.r(Mg.Term.below(a, l), Bool.and(Mg.Term.below(b, l), Mg.Term.below(T, l)), h1)))))
    case Th.Par.rfl{+et, +eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Rfl{}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      {==}
    case Th.Par.rwt{+e, +e2, +P, +P2, +f, +f2, pe, pP, pf, +et, +eu}:
      +h1 = below_is(t, Bk.Term.Rwt{e, P, f}, l, et, hh)
      %Equal.sym(Bk.Term, u, Bk.Term.Rwt{e2, P2, f2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      K.and.i(Mg.Term.below(e2, l), Bool.and(Mg.Term.below(P2, l), Mg.Term.below(f2, l)), par_below(ds, e, e2, pe, so, l, K.and.l(Mg.Term.below(e, l), Bool.and(Mg.Term.below(P, l), Mg.Term.below(f, l)), h1)), K.and.i(Mg.Term.below(P2, l), Mg.Term.below(f2, l), par_below(ds, P, P2, pP, so, l, K.and.l(Mg.Term.below(P, l), Mg.Term.below(f, l), K.and.r(Mg.Term.below(e, l), Bool.and(Mg.Term.below(P, l), Mg.Term.below(f, l)), h1))), par_below(ds, f, f2, pf, so, l, K.and.r(Mg.Term.below(P, l), Mg.Term.below(f, l), K.and.r(Mg.Term.below(e, l), Bool.and(Mg.Term.below(P, l), Mg.Term.below(f, l)), h1)))))
    case Th.Par.delta{+k, +n0, +T, +o, +eg, +ec, +et}:
      below_body(u, MP.Got.of(u, Ev.Book.get(ds, k), n0, T, o, eg), l, solid_body(ds, k, n0, T, u, o, so, eg))
    case Th.Par.unann{+x, +T, px, +et}:
      +h1 = below_is(t, Bk.Term.Ann{x, T}, l, et, hh)
      par_below(ds, x, u, px, so, l, K.and.l(Mg.Term.below(x, l), Mg.Term.below(T, l), h1))
    case Th.Par.unlet{+q, +v, +v2, +f, +f2, pv, pf, +et, +eu}:
      +h1 = below_is(t, Bk.Term.Let{q, v, f}, l, et, hh)
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, v2), eu) : {Mg.Term.below(_, l) == True{} : Bool}
      below_inst(f2, v2, l, par_below(ds, f, f2, pf, so, l, K.and.r(Mg.Term.below(v, l), Mg.Term.below(f, l), h1)), par_below(ds, v, v2, pv, so, l, K.and.l(Mg.Term.below(v, l), Mg.Term.below(f, l), h1)))
    case Th.Par.beta{+q, +p, +f, +f2, +x, +x2, pf, px, +et, +eu}:
      +h1 = below_is(t, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, l, et, hh)
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, x2), eu) : {Mg.Term.below(_, l) == True{} : Bool}
      below_inst(f2, x2, l, par_below(ds, f, f2, pf, so, l, K.and.l(Mg.Term.below(f, l), Mg.Term.below(x, l), h1)), par_below(ds, x, x2, px, so, l, K.and.r(Mg.Term.below(f, l), Mg.Term.below(x, l), h1)))
    case Th.Par.split{+q, +r, +h, +h2, +a, +a2, +b, +b2, ph, pa, pb, +et, +eu}:
      +h1 = below_is(t, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, l, et, hh)
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      K.and.i(Bool.and(Mg.Term.below(h2, l), Mg.Term.below(a2, l)), Mg.Term.below(b2, l), K.and.i(Mg.Term.below(h2, l), Mg.Term.below(a2, l), par_below(ds, h, h2, ph, so, l, K.and.l(Mg.Term.below(h, l), Bool.and(Mg.Term.below(a, l), Mg.Term.below(b, l)), h1)), par_below(ds, a, a2, pa, so, l, K.and.l(Mg.Term.below(a, l), Mg.Term.below(b, l), K.and.r(Mg.Term.below(h, l), Bool.and(Mg.Term.below(a, l), Mg.Term.below(b, l)), h1)))), par_below(ds, b, b2, pb, so, l, K.and.r(Mg.Term.below(a, l), Mg.Term.below(b, l), K.and.r(Mg.Term.below(h, l), Bool.and(Mg.Term.below(a, l), Mg.Term.below(b, l)), h1))))
    case Th.Par.hit{+q, +k, +h, +m, ph, +et}:
      +h1 = below_is(t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, l, et, hh)
      par_below(ds, h, u, ph, so, l, K.and.l(Mg.Term.below(h, l), Mg.Term.below(m, l), K.and.l(Bool.and(Mg.Term.below(h, l), Mg.Term.below(m, l)), True{}, h1)))
    case Th.Par.miss{+q, +j, +k, +h, +m, +m2, pm, +ne, +et, +eu}:
      +h1 = below_is(t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, l, et, hh)
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, eu) : {Mg.Term.below(_, l) == True{} : Bool}
      K.and.i(Mg.Term.below(m2, l), True{}, par_below(ds, m, m2, pm, so, l, K.and.r(Mg.Term.below(h, l), Mg.Term.below(m, l), K.and.l(Bool.and(Mg.Term.below(h, l), Mg.Term.below(m, l)), True{}, h1))), {==})
    case Th.Par.cast{+P, +f, pf, +et}:
      +h1 = below_is(t, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, l, et, hh)
      par_below(ds, f, u, pf, so, l, K.and.r(Mg.Term.below(P, l), Mg.Term.below(f, l), K.and.r(True{}, Bool.and(Mg.Term.below(P, l), Mg.Term.below(f, l)), h1)))
    case Th.Par.meet{+a, +a2, +b, +b2, pa, pb, +et, +eu}:
      +h1 = below_is(t, Bk.Term.Min{a, b}, l, et, hh)
      %Equal.sym(Bk.Term, u, Th.Term.qmin(a2, b2), eu) : {Mg.Term.below(_, l) == True{} : Bool}
      below_qmin(a2, b2, l, par_below(ds, a, a2, pa, so, l, K.and.l(Mg.Term.below(a, l), Mg.Term.below(b, l), h1)), par_below(ds, b, b2, pb, so, l, K.and.r(Mg.Term.below(a, l), Mg.Term.below(b, l), h1)), MP.QV.of(a2, b2))

def run_below(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +so: Solid(ds), +l: Nat, +h: {Mg.Term.below(t, l) == True{} : Bool}) -> {Mg.Term.below(u, l) == True{} : Bool}:
  match r:
    case MF.Run.refl{e}:
      %e : {Mg.Term.below(_, l) == True{} : Bool}
      h
    case MF.Run.step{+m, p, rest}:
      run_below(ds, m, u, rest, so, l, par_below(ds, t, m, MP.Step.par(ds, t, m, p), so, l, h))

# Under a binder
# --------------
#
# What holds of two bodies opened with a variable that they have not holds of the bodies.

def conv_body(+ds: List<&2, Bk.Def>, +so: Solid(ds), +f: Bk.Term, +g: Bk.Term, +l: Nat, hf: {Mg.Term.below(f, l) == True{} : Bool}, hg: {Mg.Term.below(g, l) == True{} : Bool}, c: TD.ConvD<ds, Ev.Term.inst(f, Term.free(l)), Ev.Term.inst(g, Term.free(l))>) -> TD.ConvD<ds, f, g>:
  %Equal.sym(Bk.Term, f, Term.bound(Ev.Term.inst(f, Term.free(l)), l, 1n, 0n), undo(f, l, hf)) : TD.ConvD<ds, _, g>
  %Equal.sym(Bk.Term, g, Term.bound(Ev.Term.inst(g, Term.free(l)), l, 1n, 0n), undo(g, l, hg)) : TD.ConvD<ds, Term.bound(Ev.Term.inst(f, Term.free(l)), l, 1n, 0n), _>
  conv_bound(ds, Ev.Term.inst(f, Term.free(l)), Ev.Term.inst(g, Term.free(l)), c, so, l, 1n, 0n)

def conv_body2(+ds: List<&2, Bk.Def>, +so: Solid(ds), +f: Bk.Term, +g: Bk.Term, +l: Nat, hf: {Mg.Term.below(f, l) == True{} : Bool}, hg: {Mg.Term.below(g, l) == True{} : Bool}, c: TD.ConvD<ds, Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), Ev.Term.subst(g, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n)>) -> TD.ConvD<ds, f, g>:
  %Equal.sym(Bk.Term, f, Term.bound(Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), l, 2n, 0n), undo2(f, l, hf)) : TD.ConvD<ds, _, g>
  %Equal.sym(Bk.Term, g, Term.bound(Ev.Term.subst(g, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), l, 2n, 0n), undo2(g, l, hg)) : TD.ConvD<ds, Term.bound(Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), l, 2n, 0n), _>
  conv_bound(ds, Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), Ev.Term.subst(g, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), c, so, l, 2n, 0n)

def above_body(+ds: List<&2, Bk.Def>, +so: Solid(ds), +f: Bk.Term, +g: Bk.Term, +l: Nat, hf: {Mg.Term.below(f, l) == True{} : Bool}, hg: {Mg.Term.below(g, l) == True{} : Bool}, c: TD.AboveD<ds, Ev.Term.inst(f, Term.free(l)), Ev.Term.inst(g, Term.free(l))>) -> TD.AboveD<ds, f, g>:
  %Equal.sym(Bk.Term, f, Term.bound(Ev.Term.inst(f, Term.free(l)), l, 1n, 0n), undo(f, l, hf)) : TD.AboveD<ds, _, g>
  %Equal.sym(Bk.Term, g, Term.bound(Ev.Term.inst(g, Term.free(l)), l, 1n, 0n), undo(g, l, hg)) : TD.AboveD<ds, Term.bound(Ev.Term.inst(f, Term.free(l)), l, 1n, 0n), _>
  above_bound(ds, Ev.Term.inst(f, Term.free(l)), Ev.Term.inst(g, Term.free(l)), c, so, l, 1n, 0n)

def above_body2(+ds: List<&2, Bk.Def>, +so: Solid(ds), +f: Bk.Term, +g: Bk.Term, +l: Nat, hf: {Mg.Term.below(f, l) == True{} : Bool}, hg: {Mg.Term.below(g, l) == True{} : Bool}, c: TD.AboveD<ds, Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), Ev.Term.subst(g, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n)>) -> TD.AboveD<ds, f, g>:
  %Equal.sym(Bk.Term, f, Term.bound(Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), l, 2n, 0n), undo2(f, l, hf)) : TD.AboveD<ds, _, g>
  %Equal.sym(Bk.Term, g, Term.bound(Ev.Term.subst(g, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), l, 2n, 0n), undo2(g, l, hg)) : TD.AboveD<ds, Term.bound(Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), l, 2n, 0n), _>
  above_bound(ds, Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), Ev.Term.subst(g, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), c, so, l, 2n, 0n)

def fits_body(+ds: List<&2, Bk.Def>, +so: Solid(ds), +f: Bk.Term, +g: Bk.Term, +l: Nat, hf: {Mg.Term.below(f, l) == True{} : Bool}, hg: {Mg.Term.below(g, l) == True{} : Bool}, c: TD.FitsD<ds, Ev.Term.inst(f, Term.free(l)), Ev.Term.inst(g, Term.free(l))>) -> TD.FitsD<ds, f, g>:
  %Equal.sym(Bk.Term, f, Term.bound(Ev.Term.inst(f, Term.free(l)), l, 1n, 0n), undo(f, l, hf)) : TD.FitsD<ds, _, g>
  %Equal.sym(Bk.Term, g, Term.bound(Ev.Term.inst(g, Term.free(l)), l, 1n, 0n), undo(g, l, hg)) : TD.FitsD<ds, Term.bound(Ev.Term.inst(f, Term.free(l)), l, 1n, 0n), _>
  fits_bound(ds, Ev.Term.inst(f, Term.free(l)), Ev.Term.inst(g, Term.free(l)), c, so, l, 1n, 0n)

def fits_body2(+ds: List<&2, Bk.Def>, +so: Solid(ds), +f: Bk.Term, +g: Bk.Term, +l: Nat, hf: {Mg.Term.below(f, l) == True{} : Bool}, hg: {Mg.Term.below(g, l) == True{} : Bool}, c: TD.FitsD<ds, Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), Ev.Term.subst(g, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n)>) -> TD.FitsD<ds, f, g>:
  %Equal.sym(Bk.Term, f, Term.bound(Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), l, 2n, 0n), undo2(f, l, hf)) : TD.FitsD<ds, _, g>
  %Equal.sym(Bk.Term, g, Term.bound(Ev.Term.subst(g, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), l, 2n, 0n), undo2(g, l, hg)) : TD.FitsD<ds, Term.bound(Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), l, 2n, 0n), _>
  fits_bound(ds, Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), Ev.Term.subst(g, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), c, so, l, 2n, 0n)

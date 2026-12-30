import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Book/proofs/view_term.bend as Vt
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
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
    case None{}: None{}
    case Some{i}: Some{1n+i}

def Top.if(last: Bool, r: Maybe<Nat>) -> Maybe<Nat>:
  match last:
    case True{}: Some{0n}
    case False{}: Next(r)

# the index of the level j under n binders, the first one of the level 0
def Top(n: Nat, +j: Nat) -> Maybe<Nat>:
  match n:
    case 0n: None{}
    case 1n++p: Top.if(Nat.is_eq(j, p), Top(p, j))

# the index of the level j under n binders, the first one of the level lo
def Pass(lo: Nat, n: Nat, j: Nat) -> Maybe<Nat>:
  match lo n j:
    case 0n n j: Top(n, j)
    case 1n+l n 0n: None{}
    case 1n+l n 1n+i: Pass(l, n, i)

def Index.if(free: Bool, lo: Nat, n: Nat, j: Nat) -> Maybe<Nat>:
  match free:
    case True{}: Pass(lo, n, j)
    case False{}: None{}

# the index of the name k, or none when it is no free variable of these levels
def Index(k: Mg.Name, lo: Nat, n: Nat) -> Maybe<Nat>:
  match k:
    case Nil{}: None{}
    case Con{b, rest}: Index.if(Nat.is_eq(Word.to_nat(8n, b), 0n), lo, n, List.length(&2, Word(8n), rest))

# d: the binders of the term around it
def Ref.bound(m: Maybe<Nat>, k: Mg.Name, d: Nat) -> Bk.Term:
  match m:
    case None{}: Bk.Term.Ref{k}
    case Some{i}: Bk.Term.Var{Nat.add(i, d)}

# t under n binders more, whose indexes are in place of the free variables of the n levels from lo on
def Term.bound(t: Bk.Term, +lo: Nat, +n: Nat, +d: Nat) -> Bk.Term:
  match t:
    case Bk.Term.Var{+p0}: Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(p0, d), p0, n)}
    case Bk.Term.Ref{+p0}: Ref.bound(Index(p0, lo, n), p0, d)
    case Bk.Term.Ann{p0, p1}: Bk.Term.Ann{Term.bound(p0, lo, n, d), Term.bound(p1, lo, n, d)}
    case Bk.Term.Let{p0, p1, p2}: Bk.Term.Let{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, 1n+d)}
    case Bk.Term.Typ{p0}: Bk.Term.Typ{Term.bound(p0, lo, n, d)}
    case Bk.Term.Min{p0, p1}: Bk.Term.Min{Term.bound(p0, lo, n, d), Term.bound(p1, lo, n, d)}
    case Bk.Term.All{p0, p1, p2}: Bk.Term.All{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, 1n+d)}
    case Bk.Term.Lam{p0, p1}: Bk.Term.Lam{p0, Term.bound(p1, lo, n, 1n+d)}
    case Bk.Term.App{p0, p1, p2}: Bk.Term.App{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, d)}
    case Bk.Term.Sig{p0, p1, p2}: Bk.Term.Sig{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, 1n+d)}
    case Bk.Term.Tup{p0, p1, p2}: Bk.Term.Tup{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, d)}
    case Bk.Term.Prj{p0}: Bk.Term.Prj{Term.bound(p0, lo, n, d)}
    case Bk.Term.Enu{p0}: Bk.Term.Enu{p0}
    case Bk.Term.Lab{p0}: Bk.Term.Lab{p0}
    case Bk.Term.Mat{p0, p1, p2}: Bk.Term.Mat{p0, Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, d)}
    case Bk.Term.Efq{}: Bk.Term.Efq{}
    case Bk.Term.Eql{p0, p1, p2}: Bk.Term.Eql{Term.bound(p0, lo, n, d), Term.bound(p1, lo, n, d), Term.bound(p2, lo, n, d)}
    case Bk.Term.Rfl{}: Bk.Term.Rfl{}
    case Bk.Term.Rwt{p0, p1, p2}: Bk.Term.Rwt{Term.bound(p0, lo, n, d), Term.bound(p1, lo, n, 2n+d), Term.bound(p2, lo, n, d)}

# no def has the name of a free variable, or one in its body
def Book.solid(ds: List<&2, Bk.Def>) -> Bool:
  match ds:
    case Nil{}: True{}
    case Con{Bk.Def{k, _, v, _}, rest}: Bool.and(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Book.solid(rest)))

def Solid(-ds: List<&2, Bk.Def>) -> Data:
  {Book.solid(ds) == True{} : Bool}

# Levels
# ------

def is_t_of(-a: Bool, h: {a == True{} : Bool}) -> {True{} == a : Bool}:
  Equal.sym(Bool, a, True{}, h)

# a level below lo has no index
def pass_below(lo: Nat, +n: Nat, j: Nat, h: {Nat.is_lt(j, lo) == True{} : Bool}) -> {None{} == Pass(lo, n, j) : Maybe<Nat>}:
  match lo j:
    case 0n j: K.lt.zero({None{} == Pass(0n, n, j) : Maybe<Nat>}, j, h)
    case 1n+l 0n: {==}
    case 1n+l 1n+i: pass_below(l, n, i, h)

def pass_none(lo: Nat, j: Nat) -> {None{} == Pass(lo, 0n, j) : Maybe<Nat>}:
  match lo j:
    case 0n j: {==}
    case 1n+l 0n: {==}
    case 1n+l 1n+i: pass_none(l, i)

# the last level has the index 0
def pass_last(lo: Nat, +n: Nat) -> {Some{0n} == Pass(lo, 1n+n, Nat.add(lo, n)) : Maybe<Nat>}:
  match lo:
    case 0n: (%is_t_of(Nat.is_eq(n, n), K.eq.refl(n)) : {Some{0n} == Top.if(_, Top(n, n)) : Maybe<Nat>}; {==})
    case 1n+l: pass_last(l, n)

# a level before the last one goes up by one when one more is added
def pass_next(lo: Nat, +n: Nat, +j: Nat, h: {Nat.is_lt(j, Nat.add(lo, n)) == True{} : Bool}) -> {Next(Pass(lo, n, j)) == Pass(lo, 1n+n, j) : Maybe<Nat>}:
  match lo j:
    case 0n +j: (%Equal.sym(Bool, Nat.is_eq(j, n), False{}, K.lt.ne(j, n, h)) : {Next(Top(n, j)) == Top.if(_, Top(n, j)) : Maybe<Nat>}; {==})
    case 1n+l 0n: {==}
    case 1n+l 1n+i: pass_next(l, n, i, h)

def zeros_len(j: Nat) -> {j == List.length(&2, Word(8n), Mg.Zeros(j)) : Nat}:
  match j:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, n => 1n+n, p, List.length(&2, Word(8n), Mg.Zeros(p)), zeros_len(p))

def index_free(+lo: Nat, +n: Nat, +j: Nat) -> {Pass(lo, n, j) == Index(Con{Word.zero(8n), Mg.Zeros(j)}, lo, n) : Maybe<Nat>}:
  (%zeros_len(j) : {Pass(lo, n, j) == Pass(lo, n, _) : Maybe<Nat>}; {==})

def index_below.if(free: Bool, +lo: Nat, +n: Nat, +j: Nat, h: {Bool.or(Bool.not(free), Nat.is_lt(j, lo)) == True{} : Bool}) -> {None{} == Index.if(free, lo, n, j) : Maybe<Nat>}:
  match free:
    case True{}: pass_below(lo, n, j, h)
    case False{}: {==}

# a name below lo has no index
def index_below(k: Mg.Name, +lo: Nat, +n: Nat, h: {Mg.Name.below(k, lo) == True{} : Bool}) -> {None{} == Index(k, lo, n) : Maybe<Nat>}:
  match k:
    case Nil{}: {==}
    case Con{b, rest}: index_below.if(Nat.is_eq(Word.to_nat(8n, b), 0n), lo, n, List.length(&2, Word(8n), rest), h)

def index_none.if(free: Bool, +lo: Nat, +j: Nat) -> {None{} == Index.if(free, lo, 0n, j) : Maybe<Nat>}:
  match free:
    case True{}: pass_none(lo, j)
    case False{}: {==}

def index_none(k: Mg.Name, +lo: Nat) -> {None{} == Index(k, lo, 0n) : Maybe<Nat>}:
  match k:
    case Nil{}: {==}
    case Con{b, rest}: index_none.if(Nat.is_eq(Word.to_nat(8n, b), 0n), lo, List.length(&2, Word(8n), rest))

def index_next.if(free: Bool, +lo: Nat, +n: Nat, +j: Nat, h: {Bool.or(Bool.not(free), Nat.is_lt(j, Nat.add(lo, n))) == True{} : Bool}) -> {Next(Index.if(free, lo, n, j)) == Index.if(free, lo, 1n+n, j) : Maybe<Nat>}:
  match free:
    case True{}: pass_next(lo, n, j, h)
    case False{}: {==}

def index_next(k: Mg.Name, +lo: Nat, +n: Nat, h: {Mg.Name.below(k, Nat.add(lo, n)) == True{} : Bool}) -> {Next(Index(k, lo, n)) == Index(k, lo, 1n+n) : Maybe<Nat>}:
  match k:
    case Nil{}: {==}
    case Con{b, rest}: index_next.if(Nat.is_eq(Word.to_nat(8n, b), 0n), lo, n, List.length(&2, Word(8n), rest), h)

# Shift and instance
# ------------------

def ge_first(k: Nat, +c: Nat) -> {False{} == Nat.is_lt(Nat.add(k, c), k) : Bool}:
  match k:
    case 0n: S.not_lt_zero(c)
    case 1n+p: ge_first(p, c)

# a level's index is not below the binders around it
def ge_in(+i: Nat, +k: Nat, +c: Nat) -> {False{} == Nat.is_lt(Nat.add(i, Nat.add(k, c)), k) : Bool}:
  (%Equal.sym(Nat, Nat.add(i, Nat.add(k, c)), Nat.add(k, Nat.add(i, c)), K.add.swap(k, i, c)) : {False{} == Nat.is_lt(_, k) : Bool}; ge_first(k, Nat.add(i, c)))

def bound_shift.ref(m: Maybe<Nat>, -a: Mg.Name, +k: Nat, +b: Nat, +c: Nat) -> {Ref.bound(m, a, Nat.add(Nat.add(b, c), k)) == Ev.Term.shift(Ref.bound(m, a, Nat.add(b, c)), k, b) : Bk.Term}:
  match m:
    case None{}: {==}
    case Some{+i}: (%ge_in(i, b, c) : {Bk.Term.Var{Nat.add(i, Nat.add(Nat.add(b, c), k))} == Bk.Term.Var{Ev.Term.shift.at(_, Nat.add(i, Nat.add(b, c)), k)} : Bk.Term}; %K.add.assoc(i, Nat.add(b, c), k) : {Bk.Term.Var{_} == Bk.Term.Var{Nat.add(Nat.add(i, Nat.add(b, c)), k)} : Bk.Term}; {==})

# a shift from a lower place on comes before or after (MS.shift_shift)
def bound_shift(+t: Bk.Term, +lo: Nat, +n: Nat, +k: Nat, +b: Nat, +c: Nat) -> {Term.bound(Ev.Term.shift(t, k, b), lo, n, Nat.add(Nat.add(b, c), k)) == Ev.Term.shift(Term.bound(t, lo, n, Nat.add(b, c)), k, b) : Bk.Term}:
  Vt.term.hom_eq(
    ~K.P2(Nat, K.P2(Nat, K.P2(Nat, Nat))), ~Nat, ~Nat.add,
    ~(x => e => u => Term.bound(Ev.Term.shift(u, K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x))), e), K.p2.fst(Nat, K.P2(Nat, K.P2(Nat, Nat)), x), K.p2.fst(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x)), Nat.add(Nat.add(e, K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x)))), K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x)))))),
    ~(x => e => u => Ev.Term.shift(Term.bound(u, K.p2.fst(Nat, K.P2(Nat, K.P2(Nat, Nat)), x), K.p2.fst(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x)), Nat.add(e, K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x))))), K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x))), e)),
    ~(x => e => i => Term.bound(Ev.Term.shift(Bk.Term.Var{i}, K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x))), e), K.p2.fst(Nat, K.P2(Nat, K.P2(Nat, Nat)), x), K.p2.fst(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x)), Nat.add(Nat.add(e, K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x)))), K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x)))))),
    ~(x => e => i => Ev.Term.shift(Term.bound(Bk.Term.Var{i}, K.p2.fst(Nat, K.P2(Nat, K.P2(Nat, Nat)), x), K.p2.fst(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x)), Nat.add(e, K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x))))), K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x))), e)),
    ~(x => e => a => Term.bound(Bk.Term.Ref{a}, K.p2.fst(Nat, K.P2(Nat, K.P2(Nat, Nat)), x), K.p2.fst(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x)), Nat.add(Nat.add(e, K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x)))), K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x)))))),
    ~(x => e => a => Ev.Term.shift(Term.bound(Bk.Term.Ref{a}, K.p2.fst(Nat, K.P2(Nat, K.P2(Nat, Nat)), x), K.p2.fst(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x)), Nat.add(e, K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x))))), K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x))), e)),
    ~(x => e => i => MS.shift_shift.var(Nat.is_lt(i, e), i, K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x))), e, K.p2.fst(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x)), K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x))), {==})),
    ~(x => e => a => bound_shift.ref(Index(a, K.p2.fst(Nat, K.P2(Nat, K.P2(Nat, Nat)), x), K.p2.fst(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x))), a, K.p2.fst(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x))), e, K.p2.snd(Nat, Nat, K.p2.snd(Nat, K.P2(Nat, Nat), K.p2.snd(Nat, K.P2(Nat, K.P2(Nat, Nat)), x))))),
    t, (lo, (n, (k, c))), b, {==}, {==})

def bound_inst.var2(lt: Bool, +j: Nat, +k: Nat, +w: Bk.Term, +n: Nat, +h: {False{} == Nat.is_lt(j, k) : Bool}) -> {Bk.Term.Var{Ev.Term.shift.at(lt, j, n)} == Ev.Term.lift(Con{w, Nil{}}, k, Ev.Term.shift.at(lt, 1n+j, n)) : Bk.Term}:
  match lt:
    case True{}: S.lift_gt(w, k, j, h)
    case False{}: S.lift_gt(w, k, Nat.add(j, n), MS.ge_add_l(j, k, n, h))

def bound_inst.var(+i: Nat, +k: Nat, +v: Bk.Term, +lo: Nat, +n: Nat, +c: Nat, w: MS.Tri<i, k>) -> {Term.bound(Ev.Term.lift(Con{v, Nil{}}, k, i), lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(i, 1n+Nat.add(k, c)), i, n)) : Bk.Term}:
  match w:
    case MS.Tri.lt{+h}: (%S.lift_lt(Con{v, Nil{}}, k, i, h) : {Term.bound(_, lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(i, 1n+Nat.add(k, c)), i, n)) : Bk.Term}; %S.lt_add(i, k, c, h) : {Bk.Term.Var{Ev.Term.shift.at(_, i, n)} == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(i, 1n+Nat.add(k, c)), i, n)) : Bk.Term}; %MS.lt_succ(i, Nat.add(k, c), S.lt_add(i, k, c, h)) : {Bk.Term.Var{i} == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(_, i, n)) : Bk.Term}; S.lift_lt(Con{Term.bound(v, lo, n, c), Nil{}}, k, i, h))
    case MS.Tri.eq{e}: (%e : {Term.bound(Ev.Term.lift(Con{v, Nil{}}, k, _), lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(_, 1n+Nat.add(k, c)), _, n)) : Bk.Term}; %MS.lift_self(v, Nil{}, k) : {Term.bound(_, lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(k, 1n+Nat.add(k, c)), k, n)) : Bk.Term}; %MS.lt_self_add(k, c) : {Term.bound(Ev.Term.shift(v, k, 0n), lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(_, k, n)) : Bk.Term}; %MS.lift_self(Term.bound(v, lo, n, c), Nil{}, k) : {Term.bound(Ev.Term.shift(v, k, 0n), lo, n, Nat.add(k, c)) == _ : Bk.Term}; %K.add.comm(c, k) : {Term.bound(Ev.Term.shift(v, k, 0n), lo, n, _) == Ev.Term.shift(Term.bound(v, lo, n, c), k, 0n) : Bk.Term}; bound_shift(v, lo, n, k, 0n, c))
    case MS.Tri.gt{+j, e, +h}: (%e : {Term.bound(Ev.Term.lift(Con{v, Nil{}}, k, _), lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(_, 1n+Nat.add(k, c)), _, n)) : Bk.Term}; %S.lift_gt(v, k, j, h) : {Term.bound(_, lo, n, Nat.add(k, c)) == Ev.Term.lift(Con{Term.bound(v, lo, n, c), Nil{}}, k, Ev.Term.shift.at(Nat.is_lt(j, Nat.add(k, c)), 1n+j, n)) : Bk.Term}; bound_inst.var2(Nat.is_lt(j, Nat.add(k, c)), j, k, Term.bound(v, lo, n, c), n, h))

def bound_inst.ref(m: Maybe<Nat>, -a: Mg.Name, +k: Nat, +c: Nat, +w: Bk.Term) -> {Ref.bound(m, a, Nat.add(k, c)) == Ev.Term.subst(Ref.bound(m, a, 1n+Nat.add(k, c)), Con{w, Nil{}}, k) : Bk.Term}:
  match m:
    case None{}: {==}
    case Some{+i}: (%Equal.sym(Nat, Nat.add(i, 1n+Nat.add(k, c)), 1n+Nat.add(i, Nat.add(k, c)), K.add.succ(i, Nat.add(k, c))) : {Bk.Term.Var{Nat.add(i, Nat.add(k, c))} == Ev.Term.lift(Con{w, Nil{}}, k, _) : Bk.Term}; S.lift_gt(w, k, Nat.add(i, Nat.add(k, c)), ge_in(i, k, c)))

# the instance under k binders
def bound_inst.at(+t: Bk.Term, +v: Bk.Term, +lo: Nat, +n: Nat, +k: Nat, +c: Nat) -> {Term.bound(Ev.Term.subst(t, Con{v, Nil{}}, k), lo, n, Nat.add(k, c)) == Ev.Term.subst(Term.bound(t, lo, n, 1n+Nat.add(k, c)), Con{Term.bound(v, lo, n, c), Nil{}}, k) : Bk.Term}:
  Vt.term.hom_eq(
    ~K.P2(K.P2(Bk.Term, Nat), K.P2(Nat, Nat)), ~Nat, ~Nat.add,
    ~(x => e => u => Term.bound(Ev.Term.subst(u, Con{K.p2.fst(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), Nil{}}, e), K.p2.snd(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.fst(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), Nat.add(e, K.p2.snd(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x))))),
    ~(x => e => u => Ev.Term.subst(Term.bound(u, K.p2.snd(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.fst(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), 1n+Nat.add(e, K.p2.snd(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)))), Con{Term.bound(K.p2.fst(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.snd(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.fst(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.snd(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x))), Nil{}}, e)),
    ~(x => e => i => Term.bound(Ev.Term.lift(Con{K.p2.fst(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), Nil{}}, e, i), K.p2.snd(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.fst(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), Nat.add(e, K.p2.snd(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x))))),
    ~(x => e => i => Ev.Term.lift(Con{Term.bound(K.p2.fst(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.snd(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.fst(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.snd(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x))), Nil{}}, e, Ev.Term.shift.at(Nat.is_lt(i, 1n+Nat.add(e, K.p2.snd(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)))), i, K.p2.fst(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x))))),
    ~(x => e => a => Ref.bound(Index(a, K.p2.snd(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.fst(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x))), a, Nat.add(e, K.p2.snd(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x))))),
    ~(x => e => a => Ev.Term.subst(Ref.bound(Index(a, K.p2.snd(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.fst(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x))), a, 1n+Nat.add(e, K.p2.snd(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)))), Con{Term.bound(K.p2.fst(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.snd(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.fst(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.snd(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x))), Nil{}}, e)),
    ~(x => e => i => bound_inst.var(i, e, K.p2.fst(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.snd(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.fst(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.snd(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), MS.Tri.of(i, e))),
    ~(x => e => a => bound_inst.ref(Index(a, K.p2.snd(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.fst(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x))), a, e, K.p2.snd(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), Term.bound(K.p2.fst(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.snd(Bk.Term, Nat, K.p2.fst(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.fst(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x)), K.p2.snd(Nat, Nat, K.p2.snd(K.P2(Bk.Term, Nat), K.P2(Nat, Nat), x))))),
    t, ((v, lo), (n, c)), k, {==}, {==})

# an instance is one of the two bound terms (MS.shift_inst)
def bound_inst(+f: Bk.Term, +v: Bk.Term, +lo: Nat, +n: Nat, +d: Nat) -> {Term.bound(Ev.Term.inst(f, v), lo, n, d) == Ev.Term.inst(Term.bound(f, lo, n, 1n+d), Term.bound(v, lo, n, d)) : Bk.Term}:
  bound_inst.at(f, v, lo, n, 0n, d)

# Terms without these variables
# -----------------------------

def bound_none.ref(m: Maybe<Nat>, e: {None{} == m : Maybe<Nat>}, -k: Mg.Name, -d: Nat) -> {Bk.Term.Ref{k} == Ref.bound(m, k, d) : Bk.Term}:
  (%e : {Bk.Term.Ref{k} == Ref.bound(_, k, d) : Bk.Term}; {==})

# no level: the term stays
def bound_none(+t: Bk.Term, +lo: Nat, +d: Nat) -> {t == Term.bound(t, lo, 0n, d) : Bk.Term}:
  Vt.term.hom_eq(
    ~Nat, ~Nat, ~Nat.add,
    ~(_ => _ => u => u),
    ~(lo0 => e => u => Term.bound(u, lo0, 0n, e)),
    ~(_ => _ => i => Bk.Term.Var{i}),
    ~(_ => e => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, e), i, 0n)}),
    ~(_ => _ => a => Bk.Term.Ref{a}),
    ~(lo0 => e => a => Ref.bound(Index(a, lo0, 0n), a, e)),
    ~(_ => e => i => S.shift_zero.at(Nat.is_lt(i, e), i)),
    ~(lo0 => e => a => bound_none.ref(Index(a, lo0, 0n), index_none(a, lo0), a, e)),
    t, lo, d, {==}, {==})

def bound_same.var(-i: Nat, -d: Nat, -n: Nat, h: {Nat.is_lt(i, d) == True{} : Bool}) -> {Bk.Term.Var{i} == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, d), i, n)} : Bk.Term}:
  (%is_t_of(Nat.is_lt(i, d), h) : {Bk.Term.Var{i} == Bk.Term.Var{Ev.Term.shift.at(_, i, n)} : Bk.Term}; {==})

def bound_same.index(+x: K.P2(Nat, Nat), +e: Nat, +i: Nat,
  +h: {Nat.is_lt(i, e) == True{} : Bool}, +u: {True{} == True{} : Bool}) -> {Bk.Term.Var{i} == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, e), i, K.p2.snd(Nat, Nat, x))} : Bk.Term}:
  bound_same.var(i, e, K.p2.snd(Nat, Nat, x), h)

# a term with no other index and no variable of these levels or above stays
def bound_same(+t: Bk.Term, +lo: Nat, +n: Nat, +d: Nat, +hc: {Th.Term.is_closed(t, d) == True{} : Bool}, +hb: {Mg.Term.below(t, lo) == True{} : Bool}) -> {t == Term.bound(t, lo, n, d) : Bk.Term}:
  Vt.term.hom_eq_g2(
    ~K.P2(Nat, Nat), ~Nat, ~Nat.add,
    ~(_ => _ => u => u),
    ~(x => e => u => Term.bound(u, K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x), e)),
    ~(_ => _ => i => Bk.Term.Var{i}),
    ~(x => e => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, e), i, K.p2.snd(Nat, Nat, x))}),
    ~(_ => _ => a => Bk.Term.Ref{a}),
    ~(x => e => a => Ref.bound(Index(a, K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x)), a, e)),
    ~(q => q), ~(q => q),
    ~False{}, ~(_ => e => u => Th.Term.is_closed(u, e)), ~(_ => e => i => Nat.is_lt(i, e)), ~(_ => _ => _ => True{}),
    ~True{}, ~(x => _ => u => Mg.Term.below(u, K.p2.fst(Nat, Nat, x))), ~(_ => _ => _ => True{}), ~(x => _ => a => Mg.Name.below(a, K.p2.fst(Nat, Nat, x))),
    ~bound_same.index,
    ~(x => e => a => _ => h2 => bound_none.ref(Index(a, K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x)), index_below(a, K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x), h2), a, e)),
    ~(_ => {==}),
    t, (lo, n), d, hc, hb, {==}, {==}, {==}, {==})

# One more binder
# ---------------

def bound_open.var(+i: Nat, +lo: Nat, +n: Nat, +k: Nat, w: MS.Tri<i, k>) -> {Term.bound(Ev.Term.lift(Con{Term.free(Nat.add(lo, n)), Nil{}}, k, i), lo, 1n+n, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, 1n+k), i, n)} : Bk.Term}:
  match w:
    case MS.Tri.lt{+h}: (%S.lift_lt(Con{Term.free(Nat.add(lo, n)), Nil{}}, k, i, h) : {Term.bound(_, lo, 1n+n, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, 1n+k), i, n)} : Bk.Term}; %h : {Bk.Term.Var{Ev.Term.shift.at(_, i, 1n+n)} == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, 1n+k), i, n)} : Bk.Term}; %MS.lt_succ(i, k, h) : {Bk.Term.Var{i} == Bk.Term.Var{Ev.Term.shift.at(_, i, n)} : Bk.Term}; {==})
    case MS.Tri.eq{e}: (%e : {Term.bound(Ev.Term.lift(Con{Term.free(Nat.add(lo, n)), Nil{}}, k, _), lo, 1n+n, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(_, 1n+k), _, n)} : Bk.Term}; %MS.lift_self(Term.free(Nat.add(lo, n)), Nil{}, k) : {Term.bound(_, lo, 1n+n, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(k, 1n+k), k, n)} : Bk.Term}; %index_free(lo, 1n+n, Nat.add(lo, n)) : {Ref.bound(_, Con{Word.zero(8n), Mg.Zeros(Nat.add(lo, n))}, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(k, 1n+k), k, n)} : Bk.Term}; %pass_last(lo, n) : {Ref.bound(_, Con{Word.zero(8n), Mg.Zeros(Nat.add(lo, n))}, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(k, 1n+k), k, n)} : Bk.Term}; %MS.lt_self(k) : {Bk.Term.Var{k} == Bk.Term.Var{Ev.Term.shift.at(_, k, n)} : Bk.Term}; {==})
    case MS.Tri.gt{+j, e, +h}: (%e : {Term.bound(Ev.Term.lift(Con{Term.free(Nat.add(lo, n)), Nil{}}, k, _), lo, 1n+n, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(_, 1n+k), _, n)} : Bk.Term}; %S.lift_gt(Term.free(Nat.add(lo, n)), k, j, h) : {Term.bound(_, lo, 1n+n, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(j, k), 1n+j, n)} : Bk.Term}; %h : {Bk.Term.Var{Ev.Term.shift.at(_, j, 1n+n)} == Bk.Term.Var{Ev.Term.shift.at(_, 1n+j, n)} : Bk.Term}; Equal.cong(Nat, Bk.Term, s => Bk.Term.Var{s}, Nat.add(j, 1n+n), 1n+Nat.add(j, n), K.add.succ(j, n)))

def bound_open.ref2(m: Maybe<Nat>, -a: Mg.Name, +k: Nat) -> {Ref.bound(Next(m), a, k) == Ref.bound(m, a, 1n+k) : Bk.Term}:
  match m:
    case None{}: {==}
    case Some{+i}: Equal.cong(Nat, Bk.Term, s => Bk.Term.Var{s}, 1n+Nat.add(i, k), Nat.add(i, 1n+k), Equal.sym(Nat, Nat.add(i, 1n+k), 1n+Nat.add(i, k), K.add.succ(i, k)))

def bound_open.ref(+a: Mg.Name, +lo: Nat, +n: Nat, +k: Nat, h: {Mg.Name.below(a, Nat.add(lo, n)) == True{} : Bool}) -> {Ref.bound(Index(a, lo, 1n+n), a, k) == Ref.bound(Index(a, lo, n), a, 1n+k) : Bk.Term}:
  (%index_next(a, lo, n, h) : {Ref.bound(_, a, k) == Ref.bound(Index(a, lo, n), a, 1n+k) : Bk.Term}; bound_open.ref2(Index(a, lo, n), a, k))

# the index k opened with the variable of the next level, which is in t nowhere else, and bound again, is the same index
def bound_open.at(+t: Bk.Term, +lo: Nat, +n: Nat, +k: Nat, +h: {Mg.Term.below(t, Nat.add(lo, n)) == True{} : Bool}) -> {Term.bound(Ev.Term.subst(t, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k) == Term.bound(t, lo, n, 1n+k) : Bk.Term}:
  Vt.term.hom_eq_g(
    ~K.P2(Nat, Nat), ~Nat, ~Nat.add,
    ~(x => e => u => Term.bound(Ev.Term.subst(u, Con{Term.free(Nat.add(K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x))), Nil{}}, e), K.p2.fst(Nat, Nat, x), 1n+K.p2.snd(Nat, Nat, x), e)),
    ~(x => e => u => Term.bound(u, K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x), 1n+e)),
    ~(x => e => i => Term.bound(Ev.Term.lift(Con{Term.free(Nat.add(K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x))), Nil{}}, e, i), K.p2.fst(Nat, Nat, x), 1n+K.p2.snd(Nat, Nat, x), e)),
    ~(x => e => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, 1n+e), i, K.p2.snd(Nat, Nat, x))}),
    ~(x => e => a => Ref.bound(Index(a, K.p2.fst(Nat, Nat, x), 1n+K.p2.snd(Nat, Nat, x)), a, e)),
    ~(x => e => a => Ref.bound(Index(a, K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x)), a, 1n+e)),
    ~True{}, ~(x => _ => u => Mg.Term.below(u, Nat.add(K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x)))), ~(_ => _ => _ => True{}), ~(x => _ => a => Mg.Name.below(a, Nat.add(K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x)))),
    ~(x => e => i => _ => bound_open.var(i, K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x), e, MS.Tri.of(i, e))),
    ~(x => e => a => h1 => bound_open.ref(a, K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x), e, h1)),
    t, (lo, n), k, h, {==}, {==}, {==})

# a body opened with the variable of the next level: the body, under its binder and the others
def bound_open(+f: Bk.Term, +lo: Nat, +n: Nat, +h: {Mg.Term.below(f, Nat.add(lo, n)) == True{} : Bool}) -> {Term.bound(Ev.Term.inst(f, Term.free(Nat.add(lo, n))), lo, 1n+n, 0n) == Term.bound(f, lo, n, 1n) : Bk.Term}:
  bound_open.at(f, lo, n, 0n, h)

# a body opened with a variable that it has not, which is then bound, is the body
def undo(+f: Bk.Term, +l: Nat, +h: {Mg.Term.below(f, l) == True{} : Bool}) -> {f == Term.bound(Ev.Term.inst(f, Term.free(l)), l, 1n, 0n) : Bk.Term}:
  (%K.add.zero(l) : {f == Term.bound(Ev.Term.inst(f, Term.free(_)), l, 1n, 0n) : Bk.Term}; %Equal.sym(Bk.Term, Term.bound(Ev.Term.inst(f, Term.free(Nat.add(l, 0n))), l, 1n, 0n), Term.bound(f, l, 0n, 1n), bound_open(f, l, 0n, (%Equal.sym(Nat, Nat.add(l, 0n), l, K.add.zero(l)) : {Mg.Term.below(f, _) == True{} : Bool}; h))) : {f == _ : Bk.Term}; bound_none(f, l, 1n))

# Levels and steps
# ----------------

def below_up.or(a: Bool, -b: Bool, -c: Bool, h: {Bool.or(a, b) == True{} : Bool}, g: @h: {b == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.or(a, c) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: g(h)

def below_up.name(k: Mg.Name, +l: Nat, +l2: Nat, +le: {Nat.is_le(l, l2) == True{} : Bool}, h: {Mg.Name.below(k, l) == True{} : Bool}) -> {Mg.Name.below(k, l2) == True{} : Bool}:
  match k:
    case Nil{}: {==}
    case Con{+b, +rest}: below_up.or(Bool.not(Nat.is_eq(Word.to_nat(8n, b), 0n)), Nat.is_lt(List.length(&2, Word(8n), rest), l), Nat.is_lt(List.length(&2, Word(8n), rest), l2), h, g => K.lt.le.lt(List.length(&2, Word(8n), rest), l, l2, g, le))

def below_up.ref(+x: K.P2(Nat, Nat),
  +w: {Nat.is_le(K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x)) == True{} : Bool},
  +e: Unit, +k: Mg.Name, +h: {Mg.Name.below(k, K.p2.fst(Nat, Nat, x)) == True{} : Bool}) -> {Mg.Name.below(k, K.p2.snd(Nat, Nat, x)) == Mg.Name.below(k, K.p2.fst(Nat, Nat, x)) : Bool}:
  %Equal.sym(Bool, Mg.Name.below(k, K.p2.fst(Nat, Nat, x)), True{}, h) : {Mg.Name.below(k, K.p2.snd(Nat, Nat, x)) == _ : Bool}
  below_up.name(k, K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x), w, h)

# a level more is no harm
def below_up(+t: Bk.Term, +l: Nat, +l2: Nat, +le: {Nat.is_le(l, l2) == True{} : Bool}, +h: {Mg.Term.below(t, l) == True{} : Bool}) -> {Mg.Term.below(t, l2) == True{} : Bool}:
  Vt.term.bool_imp(
    ~K.P2(Nat, Nat), ~(x => {Nat.is_le(K.p2.fst(Nat, Nat, x), K.p2.snd(Nat, Nat, x)) == True{} : Bool}), ~Unit, ~True{}, ~True{}, ~(_ => e => e),
    ~(x => _ => u => Mg.Term.below(u, K.p2.fst(Nat, Nat, x))),
    ~(x => _ => u => Mg.Term.below(u, K.p2.snd(Nat, Nat, x))),
    ~(_ => _ => _ => True{}), ~(_ => _ => _ => True{}),
    ~(x => _ => k => Mg.Name.below(k, K.p2.fst(Nat, Nat, x))),
    ~(x => _ => k => Mg.Name.below(k, K.p2.snd(Nat, Nat, x))),
    ~(_ => _ => _ => _ => _ => {==}),
    ~below_up.ref,
    t, (l, l2), le, Unit{}, h, {==}, {==})

def below_shift(+t: Bk.Term, +l: Nat, +d: Nat, +c: Nat, +h: {Mg.Term.below(t, l) == True{} : Bool}) -> {Mg.Term.below(Ev.Term.shift(t, d, c), l) == True{} : Bool}:
  Vt.term.bool_imp(
    ~K.P2(Nat, Nat), ~(_ => Unit), ~Nat, ~True{}, ~True{}, ~Nat.add,
    ~(x => _ => u => Mg.Term.below(u, K.p2.fst(Nat, Nat, x))),
    ~(x => e => u => Mg.Term.below(Ev.Term.shift(u, K.p2.snd(Nat, Nat, x), e), K.p2.fst(Nat, Nat, x))),
    ~(_ => _ => _ => True{}), ~(_ => _ => _ => True{}),
    ~(x => _ => k => Mg.Name.below(k, K.p2.fst(Nat, Nat, x))),
    ~(x => _ => k => Mg.Name.below(k, K.p2.fst(Nat, Nat, x))),
    ~(_ => _ => _ => _ => _ => {==}),
    ~(_ => _ => _ => _ => _ => {==}),
    t, (l, d), Unit{}, c, h, {==}, {==})

# each term of e has levels below l only
def Env.below(e: List<&2, Bk.Term>, +l: Nat) -> Bool:
  match e:
    case Nil{}: True{}
    case Con{x, rest}: Bool.and(Mg.Term.below(x, l), Env.below(rest, l))

def below_env(e: List<&2, Bk.Term>, +l: Nat, h: {Env.below(e, l) == True{} : Bool}, i: Nat) -> {Mg.Term.below(Ev.Env.sub(e, i), l) == True{} : Bool}:
  match e i:
    case Nil{} _: {==}
    case Con{x, rest} 0n: K.and.l(Mg.Term.below(x, l), Env.below(rest, l), h)
    case Con{x, rest} 1n+j: below_env(rest, l, K.and.r(Mg.Term.below(x, l), Env.below(rest, l), h), j)

def below_lift.at(lt: Bool, -i: Nat, -v: Bk.Term, -l: Nat, h: {Mg.Term.below(v, l) == True{} : Bool}) -> {Mg.Term.below(Ev.Term.lift.at(lt, i, v), l) == True{} : Bool}:
  match lt:
    case True{}: {==}
    case False{}: h

def below_lift(+e: List<&2, Bk.Term>, +l: Nat, +h: {Env.below(e, l) == True{} : Bool}, d: Nat, +i: Nat) -> {Mg.Term.below(Ev.Term.lift(e, d, i), l) == True{} : Bool}:
  match d:
    case 0n: below_env(e, l, h, i)
    case 1n++p: below_lift.at(Nat.is_lt(i, 1n+p), i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n), l, below_shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), l, 1n+p, 0n, below_env(e, l, h, Nat.sub(i, 1n+p))))

def below_subst(+t: Bk.Term, +e: List<&2, Bk.Term>, +l: Nat, +d: Nat, +h: {Mg.Term.below(t, l) == True{} : Bool}, +he: {Env.below(e, l) == True{} : Bool}) -> {Mg.Term.below(Ev.Term.subst(t, e, d), l) == True{} : Bool}:
  Vt.term.bool_imp(
    ~K.P2(List<&2, Bk.Term>, Nat), ~(x => {Env.below(K.p2.fst(List<&2, Bk.Term>, Nat, x), K.p2.snd(List<&2, Bk.Term>, Nat, x)) == True{} : Bool}), ~Nat, ~True{}, ~True{}, ~Nat.add,
    ~(x => _ => u => Mg.Term.below(u, K.p2.snd(List<&2, Bk.Term>, Nat, x))),
    ~(x => d0 => u => Mg.Term.below(Ev.Term.subst(u, K.p2.fst(List<&2, Bk.Term>, Nat, x), d0), K.p2.snd(List<&2, Bk.Term>, Nat, x))),
    ~(_ => _ => _ => True{}),
    ~(x => d0 => i => Mg.Term.below(Ev.Term.lift(K.p2.fst(List<&2, Bk.Term>, Nat, x), d0, i), K.p2.snd(List<&2, Bk.Term>, Nat, x))),
    ~(x => _ => k => Mg.Name.below(k, K.p2.snd(List<&2, Bk.Term>, Nat, x))),
    ~(x => _ => k => Mg.Name.below(k, K.p2.snd(List<&2, Bk.Term>, Nat, x))),
    ~(x => w => d0 => i => _ => below_lift(K.p2.fst(List<&2, Bk.Term>, Nat, x), K.p2.snd(List<&2, Bk.Term>, Nat, x), w, d0, i)),
    ~(_ => _ => _ => _ => _ => {==}),
    t, (e, l), he, d, h, {==}, {==})

def below_inst(+f: Bk.Term, +v: Bk.Term, +l: Nat, +hf: {Mg.Term.below(f, l) == True{} : Bool}, +hv: {Mg.Term.below(v, l) == True{} : Bool}) -> {Mg.Term.below(Ev.Term.inst(f, v), l) == True{} : Bool}:
  below_subst(f, Con{v, Nil{}}, l, 0n, hf, K.and.i(Mg.Term.below(v, l), True{}, hv, {==}))

# the variable of the level l is below 1 + l
def below_free(+l: Nat) -> {Mg.Term.below(Term.free(l), 1n+l) == True{} : Bool}:
  (%zeros_len(l) : {Nat.is_lt(_, 1n+l) == True{} : Bool}; Equal.sym(Bool, True{}, Nat.is_lt(l, 1n+l), MS.lt_self(l)))

# What needs no index
# -------------------

def most_l(a: Nat, b: Nat, d: Nat, h: {Nat.is_le(Mg.Most(a, b), d) == True{} : Bool}) -> {Nat.is_le(a, d) == True{} : Bool}:
  match a b d:
    case 0n _ d: K.le.of_zero(d)
    case 1n+_ 0n _: h
    case 1n+_ 1n+_ 0n: h
    case 1n+a 1n+b 1n+d: most_l(a, b, d, h)

def most_r(a: Nat, b: Nat, d: Nat, h: {Nat.is_le(Mg.Most(a, b), d) == True{} : Bool}) -> {Nat.is_le(b, d) == True{} : Bool}:
  match a b d:
    case 0n _ _: h
    case 1n+_ 0n d: K.le.of_zero(d)
    case 1n+_ 1n+_ 0n: h
    case 1n+a 1n+b 1n+d: most_r(a, b, d, h)

def under(k: Nat, a: Nat, +d: Nat, h: {Nat.is_le(Nat.sub(a, k), d) == True{} : Bool}) -> {Nat.is_le(a, Nat.add(k, d)) == True{} : Bool}:
  match k a:
    case 0n +a: (%K.sub.zero(a) : {Nat.is_le(_, d) == True{} : Bool}; h)
    case 1n+_ 0n: {==}
    case 1n+k 1n+a: under(k, a, d, h)

def lc2(+p0: Bk.Term, +p1: Bk.Term, +k: Nat, +d: Nat, +h: {Nat.is_le(Mg.Most(Mg.Term.loose(p0), Nat.sub(Mg.Term.loose(p1), k)), d) == True{} : Bool}, f0: {Nat.is_le(Mg.Term.loose(p0), d) == True{} : Bool} -> {Th.Term.is_closed(p0, d) == True{} : Bool}, f1: {Nat.is_le(Mg.Term.loose(p1), Nat.add(k, d)) == True{} : Bool} -> {Th.Term.is_closed(p1, Nat.add(k, d)) == True{} : Bool}) -> {Bool.and(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, Nat.add(k, d))) == True{} : Bool}:
  K.and.i(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, Nat.add(k, d)), f0(most_l(Mg.Term.loose(p0), Nat.sub(Mg.Term.loose(p1), k), d, h)), f1(under(k, Mg.Term.loose(p1), d, most_r(Mg.Term.loose(p0), Nat.sub(Mg.Term.loose(p1), k), d, h))))

def lc2_0(+p0: Bk.Term, +p1: Bk.Term, +d: Nat, +h: {Nat.is_le(Mg.Most(Mg.Term.loose(p0), Mg.Term.loose(p1)), d) == True{} : Bool}, f0: {Nat.is_le(Mg.Term.loose(p0), d) == True{} : Bool} -> {Th.Term.is_closed(p0, d) == True{} : Bool}, f1: {Nat.is_le(Mg.Term.loose(p1), d) == True{} : Bool} -> {Th.Term.is_closed(p1, d) == True{} : Bool}) -> {Bool.and(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, d)) == True{} : Bool}:
  K.and.i(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, d), f0(most_l(Mg.Term.loose(p0), Mg.Term.loose(p1), d, h)), f1(most_r(Mg.Term.loose(p0), Mg.Term.loose(p1), d, h)))

# a term that needs d indexes at most is closed under d binders
def loose_closed(+t: Bk.Term, +d: Nat, +h: {Nat.is_le(Mg.Term.loose(t), d) == True{} : Bool}) -> {Th.Term.is_closed(t, d) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+p0}: K.le.lt(p0, d, h)
    case Bk.Term.Ref{+_}: {==}
    case Bk.Term.Ann{+p0, +p1}: lc2_0(p0, p1, d, h, g => loose_closed(p0, d, g), g => loose_closed(p1, d, g))
    case Bk.Term.Let{+_, +p1, +p2}: lc2(p1, p2, 1n, d, h, g => loose_closed(p1, d, g), g => loose_closed(p2, 1n+d, g))
    case Bk.Term.Typ{+p0}: loose_closed(p0, d, h)
    case Bk.Term.Min{+p0, +p1}: lc2_0(p0, p1, d, h, g => loose_closed(p0, d, g), g => loose_closed(p1, d, g))
    case Bk.Term.All{+_, +p1, +p2}: lc2(p1, p2, 1n, d, h, g => loose_closed(p1, d, g), g => loose_closed(p2, 1n+d, g))
    case Bk.Term.Lam{+_, +p1}: loose_closed(p1, 1n+d, under(1n, Mg.Term.loose(p1), d, h))
    case Bk.Term.App{+_, +p1, +p2}: lc2_0(p1, p2, d, h, g => loose_closed(p1, d, g), g => loose_closed(p2, d, g))
    case Bk.Term.Sig{+_, +p1, +p2}: lc2(p1, p2, 1n, d, h, g => loose_closed(p1, d, g), g => loose_closed(p2, 1n+d, g))
    case Bk.Term.Tup{+_, +p1, +p2}: lc2_0(p1, p2, d, h, g => loose_closed(p1, d, g), g => loose_closed(p2, d, g))
    case Bk.Term.Prj{+p0}: loose_closed(p0, d, h)
    case Bk.Term.Enu{+_}: {==}
    case Bk.Term.Lab{+_}: {==}
    case Bk.Term.Mat{+_, +p1, +p2}: lc2_0(p1, p2, d, h, g => loose_closed(p1, d, g), g => loose_closed(p2, d, g))
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{+p0, +p1, +p2}: K.and.i(Bool.and(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, d)), Th.Term.is_closed(p2, d), lc2_0(p0, p1, d, most_l(Mg.Most(Mg.Term.loose(p0), Mg.Term.loose(p1)), Mg.Term.loose(p2), d, h), g => loose_closed(p0, d, g), g => loose_closed(p1, d, g)), loose_closed(p2, d, most_r(Mg.Most(Mg.Term.loose(p0), Mg.Term.loose(p1)), Mg.Term.loose(p2), d, h)))
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{+p0, +p1, +p2}: K.and.i(Bool.and(Th.Term.is_closed(p0, d), Th.Term.is_closed(p1, 2n+d)), Th.Term.is_closed(p2, d), lc2(p0, p1, 2n, d, most_l(Mg.Most(Mg.Term.loose(p0), Nat.sub(Mg.Term.loose(p1), 2n)), Mg.Term.loose(p2), d, h), g => loose_closed(p0, d, g), g => loose_closed(p1, 2n+d, g)), loose_closed(p2, d, most_r(Mg.Most(Mg.Term.loose(p0), Nat.sub(Mg.Term.loose(p1), 2n)), Mg.Term.loose(p2), d, h)))

# Two binders at once
# -------------------

# an index above the binders and the first term is one of the other terms
def lift_tail(+x: Bk.Term, +e: List<&2, Bk.Term>, +k: Nat, +j: Nat, +h: {False{} == Nat.is_lt(j, k) : Bool}) -> {Ev.Term.lift(Con{x, e}, k, 1n+j) == Ev.Term.lift(e, k, j) : Bk.Term}:
  (%MS.lift_eq(Con{x, e}, k, 1n+j) : {_ == Ev.Term.lift(e, k, j) : Bk.Term}; %MS.lift_eq(e, k, j) : {Ev.Term.lift.at(Nat.is_lt(1n+j, k), 1n+j, Ev.Term.shift(Ev.Env.sub(Con{x, e}, Nat.sub(1n+j, k)), k, 0n)) == _ : Bk.Term}; %S.ge_succ(j, k, h) : {Ev.Term.lift.at(_, 1n+j, Ev.Term.shift(Ev.Env.sub(Con{x, e}, Nat.sub(1n+j, k)), k, 0n)) == Ev.Term.lift.at(Nat.is_lt(j, k), j, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(j, k)), k, 0n)) : Bk.Term}; %h : {Ev.Term.shift(Ev.Env.sub(Con{x, e}, Nat.sub(1n+j, k)), k, 0n) == Ev.Term.lift.at(_, j, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(j, k)), k, 0n)) : Bk.Term}; %S.sub_succ(1n+j, k, h) : {Ev.Term.shift(Ev.Env.sub(Con{x, e}, _), k, 0n) == Ev.Term.shift(Ev.Env.sub(e, Nat.sub(j, k)), k, 0n) : Bk.Term}; {==})

def two_inst.high(+j: Nat, +k: Nat, +ka: Mg.Name, +kb: Mg.Name, +h: {False{} == Nat.is_lt(j, k) : Bool}, w: MS.Tri<j, k>) -> {Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, k, j) == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, 1n+j), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}:
  match w:
    case MS.Tri.lt{h2}: K.ft({Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, k, j) == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, 1n+j), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}, Equal.trans(Bool, True{}, Nat.is_lt(j, k), False{}, h2, Equal.sym(Bool, False{}, Nat.is_lt(j, k), h)))
    case MS.Tri.eq{e}: (%e : {Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, k, _) == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, 1n+_), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}; %MS.lift_self(Bk.Term.Ref{kb}, Nil{}, k) : {_ == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}; %MS.lift_self(Bk.Term.Ref{kb}, Nil{}, 1n+k) : {Bk.Term.Ref{kb} == Ev.Term.subst(_, Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}; {==})
    case MS.Tri.gt{+m, e, +h3}: (%e : {Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, k, _) == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, 1n+_), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}; %S.lift_gt(Bk.Term.Ref{kb}, k, m, h3) : {_ == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, 2n+m), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}; %S.lift_gt(Bk.Term.Ref{kb}, 1n+k, 1n+m, h3) : {Bk.Term.Var{m} == Ev.Term.subst(_, Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}; S.lift_gt(Bk.Term.Ref{ka}, k, m, h3))

def two_inst.var(+i: Nat, +k: Nat, +ka: Mg.Name, +kb: Mg.Name, w: MS.Tri<i, k>) -> {Ev.Term.subst(Bk.Term.Var{i}, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k) == Ev.Term.subst(Ev.Term.subst(Bk.Term.Var{i}, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}:
  match w:
    case MS.Tri.lt{+h}: (%S.lift_lt(Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k, i, h) : {_ == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, i), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}; %S.lift_lt(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, i, MS.lt_succ(i, k, h)) : {Bk.Term.Var{i} == Ev.Term.subst(_, Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}; S.lift_lt(Con{Bk.Term.Ref{ka}, Nil{}}, k, i, h))
    case MS.Tri.eq{e}: (%e : {Ev.Term.lift(Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k, _) == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, _), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}; %MS.lift_self(Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}, k) : {_ == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, k), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}; %S.lift_lt(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, k, MS.lt_self(k)) : {Bk.Term.Ref{ka} == Ev.Term.subst(_, Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}; MS.lift_self(Bk.Term.Ref{ka}, Nil{}, k))
    case MS.Tri.gt{+j, e, +h}: (%e : {Ev.Term.lift(Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k, _) == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, _), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}; %Equal.sym(Bk.Term, Ev.Term.lift(Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k, 1n+j), Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, k, j), lift_tail(Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}, k, j, h)) : {_ == Ev.Term.subst(Ev.Term.lift(Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k, 1n+j), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}; two_inst.high(j, k, ka, kb, h, MS.Tri.of(j, k)))

# two variables put in at once, or one after the other, the outer one first
def two_inst(+t: Bk.Term, +ka: Mg.Name, +kb: Mg.Name, +k: Nat) -> {Ev.Term.subst(t, Con{Bk.Term.Ref{ka}, Con{Bk.Term.Ref{kb}, Nil{}}}, k) == Ev.Term.subst(Ev.Term.subst(t, Con{Bk.Term.Ref{kb}, Nil{}}, 1n+k), Con{Bk.Term.Ref{ka}, Nil{}}, k) : Bk.Term}:
  Vt.term.hom_eq(
    ~K.P2(Mg.Name, Mg.Name), ~Nat, ~Nat.add,
    ~(x => e => u => Ev.Term.subst(u, Con{Bk.Term.Ref{K.p2.fst(Mg.Name, Mg.Name, x)}, Con{Bk.Term.Ref{K.p2.snd(Mg.Name, Mg.Name, x)}, Nil{}}}, e)),
    ~(x => e => u => Ev.Term.subst(Ev.Term.subst(u, Con{Bk.Term.Ref{K.p2.snd(Mg.Name, Mg.Name, x)}, Nil{}}, 1n+e), Con{Bk.Term.Ref{K.p2.fst(Mg.Name, Mg.Name, x)}, Nil{}}, e)),
    ~(x => e => i => Ev.Term.subst(Bk.Term.Var{i}, Con{Bk.Term.Ref{K.p2.fst(Mg.Name, Mg.Name, x)}, Con{Bk.Term.Ref{K.p2.snd(Mg.Name, Mg.Name, x)}, Nil{}}}, e)),
    ~(x => e => i => Ev.Term.subst(Ev.Term.subst(Bk.Term.Var{i}, Con{Bk.Term.Ref{K.p2.snd(Mg.Name, Mg.Name, x)}, Nil{}}, 1n+e), Con{Bk.Term.Ref{K.p2.fst(Mg.Name, Mg.Name, x)}, Nil{}}, e)),
    ~(_ => _ => a => Bk.Term.Ref{a}),
    ~(_ => _ => a => Bk.Term.Ref{a}),
    ~(x => e => i => two_inst.var(i, e, K.p2.fst(Mg.Name, Mg.Name, x), K.p2.snd(Mg.Name, Mg.Name, x), MS.Tri.of(i, e))),
    ~(_ => _ => _ => {==}),
    t, (ka, kb), k, {==}, {==})

# the same as bound_open and undo, for a term under two binders, the inner one with the higher level
def bound_open2(+f: Bk.Term, +lo: Nat, +n: Nat, +h: {Mg.Term.below(f, Nat.add(lo, n)) == True{} : Bool}) -> {Term.bound(Ev.Term.subst(f, Con{Term.free(1n+Nat.add(lo, n)), Con{Term.free(Nat.add(lo, n)), Nil{}}}, 0n), lo, 2n+n, 0n) == Term.bound(f, lo, n, 2n) : Bk.Term}:
  +hq = below_subst(f, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n+Nat.add(lo, n), 1n, below_up(f, Nat.add(lo, n), 1n+Nat.add(lo, n), K.le.succ(Nat.add(lo, n), Nat.add(lo, n), K.le.refl(Nat.add(lo, n))), h), K.and.i(Mg.Term.below(Term.free(Nat.add(lo, n)), 1n+Nat.add(lo, n)), True{}, below_free(Nat.add(lo, n)), {==}))
  (%Equal.sym(Bk.Term, Ev.Term.subst(f, Con{Term.free(1n+Nat.add(lo, n)), Con{Term.free(Nat.add(lo, n)), Nil{}}}, 0n), Ev.Term.subst(Ev.Term.subst(f, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n), Con{Term.free(1n+Nat.add(lo, n)), Nil{}}, 0n), two_inst(f, Con{Word.zero(8n), Mg.Zeros(1n+Nat.add(lo, n))}, Con{Word.zero(8n), Mg.Zeros(Nat.add(lo, n))}, 0n)) : {Term.bound(_, lo, 2n+n, 0n) == Term.bound(f, lo, n, 2n) : Bk.Term}; %K.add.succ(lo, n) : {Term.bound(Ev.Term.subst(Ev.Term.subst(f, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n), Con{Term.free(_), Nil{}}, 0n), lo, 2n+n, 0n) == Term.bound(f, lo, n, 2n) : Bk.Term}; %Equal.sym(Bk.Term, Term.bound(Ev.Term.subst(Ev.Term.subst(f, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n), Con{Term.free(Nat.add(lo, 1n+n)), Nil{}}, 0n), lo, 2n+n, 0n), Term.bound(Ev.Term.subst(f, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n), lo, 1n+n, 1n), bound_open.at(Ev.Term.subst(f, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n), lo, 1n+n, 0n, (%Equal.sym(Nat, Nat.add(lo, 1n+n), 1n+Nat.add(lo, n), K.add.succ(lo, n)) : {Mg.Term.below(Ev.Term.subst(f, Con{Term.free(Nat.add(lo, n)), Nil{}}, 1n), _) == True{} : Bool}; hq))) : {_ == Term.bound(f, lo, n, 2n) : Bk.Term}; bound_open.at(f, lo, n, 1n, h))

def undo2(+f: Bk.Term, +l: Nat, +h: {Mg.Term.below(f, l) == True{} : Bool}) -> {f == Term.bound(Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), l, 2n, 0n) : Bk.Term}:
  (%K.add.zero(l) : {f == Term.bound(Ev.Term.subst(f, Con{Term.free(1n+_), Con{Term.free(_), Nil{}}}, 0n), l, 2n, 0n) : Bk.Term}; %Equal.sym(Bk.Term, Term.bound(Ev.Term.subst(f, Con{Term.free(1n+Nat.add(l, 0n)), Con{Term.free(Nat.add(l, 0n)), Nil{}}}, 0n), l, 2n, 0n), Term.bound(f, l, 0n, 2n), bound_open2(f, l, 0n, (%Equal.sym(Nat, Nat.add(l, 0n), l, K.add.zero(l)) : {Mg.Term.below(f, _) == True{} : Bool}; h))) : {f == _ : Bk.Term}; bound_none(f, l, 2n))

def closed_add.var(+d: Nat, +w: Unit, +e: Nat, +i: Nat, +h: {Nat.is_lt(i, e) == True{} : Bool}) -> {Nat.is_lt(i, Nat.add(e, d)) == Nat.is_lt(i, e) : Bool}:
  +lt = is_t_of(Nat.is_lt(i, e), h)
  %lt : {Nat.is_lt(i, Nat.add(e, d)) == _ : Bool}
  Equal.sym(Bool, True{}, Nat.is_lt(i, Nat.add(e, d)), S.lt_add(i, e, d, lt))

# more binders around a term are no harm
def closed_add(+t: Bk.Term, +a: Nat, +d: Nat, +h: {Th.Term.is_closed(t, a) == True{} : Bool}) -> {Th.Term.is_closed(t, Nat.add(a, d)) == True{} : Bool}:
  Vt.term.bool_imp(
    ~Nat, ~(_ => Unit), ~Nat, ~False{}, ~False{}, ~Nat.add,
    ~(_ => e => u => Th.Term.is_closed(u, e)),
    ~(d0 => e => u => Th.Term.is_closed(u, Nat.add(e, d0))),
    ~(_ => e => i => Nat.is_lt(i, e)),
    ~(d0 => e => i => Nat.is_lt(i, Nat.add(e, d0))),
    ~(_ => _ => _ => True{}), ~(_ => _ => _ => True{}),
    ~closed_add.var,
    ~(_ => _ => _ => _ => _ => {==}),
    t, d, Unit{}, a, h, {==}, {==})

def closed_more(+t: Bk.Term, +d: Nat, +h: {Th.Term.is_closed(t, 0n) == True{} : Bool}) -> {Th.Term.is_closed(t, d) == True{} : Bool}:
  closed_add(t, 0n, d, h)

# Steps
# -----

type Solids<-k: Mg.Name, -v: Bk.Term> is Data:
  Solids{hk: {Mg.Name.below(k, 0n) == True{} : Bool}, hv: {Mg.Term.below(v, 0n) == True{} : Bool}}

def Solids.k(-k: Mg.Name, -v: Bk.Term, s: Solids<k, v>) -> {Mg.Name.below(k, 0n) == True{} : Bool}:
  match s:
    case Solids{hk, _}: hk

def Solids.v(-k: Mg.Name, -v: Bk.Term, s: Solids<k, v>) -> {Mg.Term.below(v, 0n) == True{} : Bool}:
  match s:
    case Solids{_, hv}: hv

def solid_get.if(b: Bool, -ds: List<&2, Bk.Def>, +k: Mg.Name, +n: Mg.Name, -T: Bk.Term, -v: Bk.Term, -o: Bool, -r: Maybe<Bk.Def>, eb: {Sd.Name.is_eq(n, k) == b : Bool}, hn: {Mg.Name.below(n, 0n) == True{} : Bool}, hv: {Mg.Term.below(v, 0n) == True{} : Bool}, -n0: Mg.Name, -T0: Bk.Term, -u: Bk.Term, -o0: Bool, +e: {Ev.Book.get.if(b, Bk.Def{n, T, v, o}, r) == Some{Bk.Def{n0, T0, u, o0}} : Maybe<Bk.Def>}, f: @e2: {r == Some{Bk.Def{n0, T0, u, o0}} : Maybe<Bk.Def>} -> Solids<k, u>) -> Solids<k, u>:
  match b:
    case True{}: Solids{(%Pk.name.eq(n, k, eb) : {Mg.Name.below(_, 0n) == True{} : Bool}; hn), (%Equal.cong(Maybe<Bk.Def>, Bk.Term, x => MP.Got.body(x), Some{Bk.Def{n, T, v, o}}, Some{Bk.Def{n0, T0, u, o0}}, e) : {Mg.Term.below(_, 0n) == True{} : Bool}; hv)}
    case False{}: f(e)

# a def that a solid book has: its name and its body have no free variable
def solid_get(ds: List<&2, Bk.Def>, +so: Solid(ds), +k: Mg.Name, -n0: Mg.Name, -T0: Bk.Term, -u: Bk.Term, -o0: Bool, e: {Ev.Book.get(ds, k) == Some{Bk.Def{n0, T0, u, o0}} : Maybe<Bk.Def>}) -> Solids<k, u>:
  match ds:
    case Nil{}: Empty.absurd(Solids<k, u>, (%e : MP.Got.none(_); Unit{} : Empty))
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}: (+h2 = K.and.r(Mg.Name.below(n, 0n), Bool.and(Mg.Term.below(v, 0n), Book.solid(rest)), so); solid_get.if(Sd.Name.is_eq(n, k), rest, k, n, T, v, o, Ev.Book.get(rest, k), {==}, K.and.l(Mg.Name.below(n, 0n), Bool.and(Mg.Term.below(v, 0n), Book.solid(rest)), so), K.and.l(Mg.Term.below(v, 0n), Book.solid(rest), h2), n0, T0, u, o0, e, e2 => solid_get(rest, K.and.r(Mg.Term.below(v, 0n), Book.solid(rest), h2), k, n0, T0, u, o0, e2)))

def solid_name(+ds: List<&2, Bk.Def>, +k: Mg.Name, -n: Mg.Name, -T: Bk.Term, -u: Bk.Term, -o: Bool, +so: Solid(ds), e: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, u, o}} : Maybe<Bk.Def>}) -> {Mg.Name.below(k, 0n) == True{} : Bool}:
  Solids.k(k, u, solid_get(ds, so, k, n, T, u, o, e))

def solid_body(+ds: List<&2, Bk.Def>, +k: Mg.Name, -n: Mg.Name, -T: Bk.Term, -u: Bk.Term, -o: Bool, +so: Solid(ds), e: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, u, o}} : Maybe<Bk.Def>}) -> {Mg.Term.below(u, 0n) == True{} : Bool}:
  Solids.v(k, u, solid_get(ds, so, k, n, T, u, o, e))

def got_same(-u: Bk.Term, g: MP.Got<u>, +lo: Nat, +n: Nat, +d: Nat, ec: {Th.Term.is_closed(u, 0n) == True{} : Bool}, eb: {Mg.Term.below(u, 0n) == True{} : Bool}) -> {u == Term.bound(u, lo, n, d) : Bk.Term}:
  match g:
    case MP.Got{+v, +e}: (%e : {_ == Term.bound(_, lo, n, d) : Bk.Term}; bound_same(v, lo, n, d, closed_more(v, d, (%Equal.sym(Bk.Term, v, u, e) : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ec)), below_up(v, 0n, lo, K.le.of_zero(lo), (%Equal.sym(Bk.Term, v, u, e) : {Mg.Term.below(_, 0n) == True{} : Bool}; eb))))

def par_bound.delta(+ds: List<&2, Bk.Def>, +lo: Nat, +n: Nat, +so: Solid(ds), +c: Nat, +k: List<&2, Word(8n)>, +n0: List<&2, Word(8n)>, +T: Bk.Term, -u: Bk.Term, +o: Bool, +eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n0, T, u, o}} : Maybe<Bk.Def>}, +ec: {Th.Term.is_closed(u, 0n) == True{} : Bool}) -> Th.Par<ds, Term.bound(Bk.Term.Ref{k}, lo, n, c), Term.bound(u, lo, n, c)>:
  (%got_same(u, MP.Got.of(u, Ev.Book.get(ds, k), n0, T, o, eg), lo, n, c, ec, solid_body(ds, k, n0, T, u, o, so, eg)) : Th.Par<ds, Term.bound(Bk.Term.Ref{k}, lo, n, c), _>; %index_below(k, lo, n, below_up.name(k, 0n, lo, K.le.of_zero(lo), solid_name(ds, k, n0, T, u, o, so, eg))) : Th.Par<ds, Ref.bound(_, k, c), u>; Th.Par.delta{k, n0, T, o, eg, ec, {==}})

# a step stays a step (MP.par_shift)
def par_bound(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>, +so: Solid(ds), +lo: Nat, +n: Nat, +c: Nat) -> Th.Par<ds, Term.bound(t, lo, n, c), Term.bound(u, lo, n, c)>:
  MP.par_map(~K.P2(Nat, Nat), ~(ds0 => _ => Solid(ds0)),
    ~(p0 => d0 => s => Term.bound(s, K.p2.fst(Nat, Nat, p0), K.p2.snd(Nat, Nat, p0), d0)),
    ~(p0 => d0 => s => Term.bound(s, K.p2.fst(Nat, Nat, p0), K.p2.snd(Nat, Nat, p0), d0)),
    ~(p0 => d0 => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, d0), i, K.p2.snd(Nat, Nat, p0))}),
    ~(p0 => d0 => k => Ref.bound(Index(k, K.p2.fst(Nat, Nat, p0), K.p2.snd(Nat, Nat, p0)), k, d0)),
    ~(p0 => d0 => i => Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(i, d0), i, K.p2.snd(Nat, Nat, p0))}),
    ~(p0 => d0 => k => Ref.bound(Index(k, K.p2.fst(Nat, Nat, p0), K.p2.snd(Nat, Nat, p0)), k, d0)),
    ~(_ => p0 => _ => d0 => i => Th.Par.var{Ev.Term.shift.at(Nat.is_lt(i, d0), i, K.p2.snd(Nat, Nat, p0)), {==}, {==}}),
    ~(ds0 => p0 => _ => d0 => k => P.refl(ds0, Term.bound(Bk.Term.Ref{k}, K.p2.fst(Nat, Nat, p0), K.p2.snd(Nat, Nat, p0), d0))),
    ~(ds0 => p0 => w0 => d0 => k => n0 => T => u0 => o => eg => ec => par_bound.delta(ds0, K.p2.fst(Nat, Nat, p0), K.p2.snd(Nat, Nat, p0), w0, d0, k, n0, T, u0, o, eg, ec)),
    ~(p0 => d0 => f2 => v2 => bound_inst(f2, v2, K.p2.fst(Nat, Nat, p0), K.p2.snd(Nat, Nat, p0), d0)),
    ds, t, u, p, (lo, n), so, c, {==}, {==})

# What is kept
# ------------

def pars_bound(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, ps: Th.Pars<ds, t, u>, +so: Solid(ds), +lo: Nat, +n: Nat, +c: Nat) -> Th.Pars<ds, Term.bound(t, lo, n, c), Term.bound(u, lo, n, c)>:
  match ps:
    case Th.Pars.refl{e}: Th.Pars.refl{Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), t, u, e)}
    case Th.Pars.step{+m, p, rest}: Th.Pars.step{Term.bound(m, lo, n, c), par_bound(ds, t, m, p, so, lo, n, c), pars_bound(ds, m, u, rest, so, lo, n, c)}

def run_bound(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +so: Solid(ds), +lo: Nat, +n: Nat, +c: Nat) -> MF.Run<ds, Term.bound(t, lo, n, c), Term.bound(u, lo, n, c)>:
  MF.Run.of(ds, Term.bound(t, lo, n, c), Term.bound(u, lo, n, c), pars_bound(ds, t, u, MF.Run.pars(ds, t, u, r), so, lo, n, c))

def conv_bound(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, c0: TD.ConvD<ds, a, b>, +so: Solid(ds), +lo: Nat, +n: Nat, +c: Nat) -> TD.ConvD<ds, Term.bound(a, lo, n, c), Term.bound(b, lo, n, c)>:
  match c0:
    case TD.ConvD{+m, pa, pb}: TD.ConvD{Term.bound(m, lo, n, c), run_bound(ds, a, m, pa, so, lo, n, c), run_bound(ds, b, m, pb, so, lo, n, c)}

def above_bound(+ds: List<&2, Bk.Def>, -g: Bk.Term, -h: Bk.Term, p: TD.AboveD<ds, g, h>, +so: Solid(ds), +lo: Nat, +n: Nat, +c: Nat) -> TD.AboveD<ds, Term.bound(g, lo, n, c), Term.bound(h, lo, n, c)>:
  match p:
    case TD.AboveD.conv{c1}: TD.AboveD.conv{conv_bound(ds, g, h, c1, so, lo, n, c)}
    case TD.AboveD.q2{eg}: TD.AboveD.q2{Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), g, Th.Term.quan(Bk.Quan.Q2{}), eg)}
    case TD.AboveD.low{+q, lw, eh}: TD.AboveD.low{q, lw, Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), h, Th.Term.quan(q), eh)}
    case TD.AboveD.min{+a, +b, pa, pb, eg}: TD.AboveD.min{Term.bound(a, lo, n, c), Term.bound(b, lo, n, c), above_bound(ds, a, h, pa, so, lo, n, c), above_bound(ds, b, h, pb, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), g, Bk.Term.Min{a, b}, eg)}
    case TD.AboveD.min_a{+a, +b, pa, eh}: TD.AboveD.min_a{Term.bound(a, lo, n, c), Term.bound(b, lo, n, c), above_bound(ds, g, a, pa, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), h, Bk.Term.Min{a, b}, eh)}
    case TD.AboveD.min_b{+a, +b, pb, eh}: TD.AboveD.min_b{Term.bound(a, lo, n, c), Term.bound(b, lo, n, c), above_bound(ds, g, b, pb, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), h, Bk.Term.Min{a, b}, eh)}
    case TD.AboveD.pre{+g2, +h2, rg, rh, q}: TD.AboveD.pre{Term.bound(g2, lo, n, c), Term.bound(h2, lo, n, c), run_bound(ds, g, g2, rg, so, lo, n, c), run_bound(ds, h, h2, rh, so, lo, n, c), above_bound(ds, g2, h2, q, so, lo, n, c)}

def fits_bound(+ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term, p: TD.FitsD<ds, U, T>, +so: Solid(ds), +lo: Nat, +n: Nat, +c: Nat) -> TD.FitsD<ds, Term.bound(U, lo, n, c), Term.bound(T, lo, n, c)>:
  match p:
    case TD.FitsD.conv{c1}: TD.FitsD.conv{conv_bound(ds, U, T, c1, so, lo, n, c)}
    case TD.FitsD.typ{+g, +h, f, eU, eT}: TD.FitsD.typ{Term.bound(g, lo, n, c), Term.bound(h, lo, n, c), above_bound(ds, g, h, f, so, lo, n, c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), U, Bk.Term.Typ{g}, eU), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), T, Bk.Term.Typ{h}, eT)}
    case TD.FitsD.enu{+ks, +js, es, eU, eT}: TD.FitsD.enu{ks, js, es, Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), U, Bk.Term.Enu{ks}, eU), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), T, Bk.Term.Enu{js}, eT)}
    case TD.FitsD.all{+q, +A, +B, +C, +D, pA, pB, eU, eT}: TD.FitsD.all{q, Term.bound(A, lo, n, c), Term.bound(B, lo, n, 1n+c), Term.bound(C, lo, n, c), Term.bound(D, lo, n, 1n+c), fits_bound(ds, C, A, pA, so, lo, n, c), fits_bound(ds, B, D, pB, so, lo, n, 1n+c), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), U, Bk.Term.All{q, A, B}, eU), Equal.cong(Bk.Term, Bk.Term, s => Term.bound(s, lo, n, c), T, Bk.Term.All{q, C, D}, eT)}
    case TD.FitsD.trans{+M, p1, p2}: TD.FitsD.trans{Term.bound(M, lo, n, c), fits_bound(ds, U, M, p1, so, lo, n, c), fits_bound(ds, M, T, p2, so, lo, n, c)}

def below_is(-t: Bk.Term, -t2: Bk.Term, -l: Nat, e: {t == t2 : Bk.Term}, h: {Mg.Term.below(t, l) == True{} : Bool}) -> {Mg.Term.below(t2, l) == True{} : Bool}:
  (%e : {Mg.Term.below(_, l) == True{} : Bool}; h)

def below_body(-u: Bk.Term, g: MP.Got<u>, +l: Nat, h: {Mg.Term.below(u, 0n) == True{} : Bool}) -> {Mg.Term.below(u, l) == True{} : Bool}:
  match g:
    case MP.Got{+v, +e}: (%e : {Mg.Term.below(_, l) == True{} : Bool}; below_up(v, 0n, l, K.le.of_zero(l), (%Equal.sym(Bk.Term, v, u, e) : {Mg.Term.below(_, 0n) == True{} : Bool}; h)))

def below_qmin(+a: Bk.Term, +b: Bk.Term, +l: Nat, ha: {Mg.Term.below(a, l) == True{} : Bool}, hb: {Mg.Term.below(b, l) == True{} : Bool}, v: MP.QV<a, b>) -> {Mg.Term.below(Th.Term.qmin(a, b), l) == True{} : Bool}:
  match v:
    case MP.QV.l2{ea}: (%ea : {Mg.Term.below(Th.Term.qmin(_, b), l) == True{} : Bool}; hb)
    case MP.QV.r2{eb}: (%eb : {Mg.Term.below(Th.Term.qmin(a, _), l) == True{} : Bool}; %MP.qmin_r2(a) : {Mg.Term.below(_, l) == True{} : Bool}; ha)
    case MP.QV.l0{ea}: (%ea : {Mg.Term.below(Th.Term.qmin(_, b), l) == True{} : Bool}; %MP.qmin_l0(b) : {Mg.Term.below(_, l) == True{} : Bool}; {==})
    case MP.QV.r0{eb}: (%eb : {Mg.Term.below(Th.Term.qmin(a, _), l) == True{} : Bool}; %MP.qmin_r0(a) : {Mg.Term.below(_, l) == True{} : Bool}; {==})
    case MP.QV.b1{ea, eb}: (%ea : {Mg.Term.below(Th.Term.qmin(_, b), l) == True{} : Bool}; %eb : {Mg.Term.below(Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _), l) == True{} : Bool}; {==})
    case MP.QV.min{e}: (%e : {Mg.Term.below(_, l) == True{} : Bool}; K.and.i(Mg.Term.below(a, l), Mg.Term.below(b, l), ha, hb))

def pb2(+a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +l: Nat, +h: {Bool.and(Mg.Term.below(a, l), Mg.Term.below(b, l)) == True{} : Bool}, fa: {Mg.Term.below(a, l) == True{} : Bool} -> {Mg.Term.below(a2, l) == True{} : Bool}, fb: {Mg.Term.below(b, l) == True{} : Bool} -> {Mg.Term.below(b2, l) == True{} : Bool}) -> {Bool.and(Mg.Term.below(a2, l), Mg.Term.below(b2, l)) == True{} : Bool}:
  K.and.i(Mg.Term.below(a2, l), Mg.Term.below(b2, l), fa(K.and.l(Mg.Term.below(a, l), Mg.Term.below(b, l), h)), fb(K.and.r(Mg.Term.below(a, l), Mg.Term.below(b, l), h)))

def pb3(+a: Bk.Term, +b: Bk.Term, +c: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +c2: Bk.Term, +l: Nat, +h: {Bool.and(Mg.Term.below(a, l), Bool.and(Mg.Term.below(b, l), Mg.Term.below(c, l))) == True{} : Bool}, fa: {Mg.Term.below(a, l) == True{} : Bool} -> {Mg.Term.below(a2, l) == True{} : Bool}, fb: {Mg.Term.below(b, l) == True{} : Bool} -> {Mg.Term.below(b2, l) == True{} : Bool}, fc: {Mg.Term.below(c, l) == True{} : Bool} -> {Mg.Term.below(c2, l) == True{} : Bool}) -> {Bool.and(Mg.Term.below(a2, l), Bool.and(Mg.Term.below(b2, l), Mg.Term.below(c2, l))) == True{} : Bool}:
  K.and.i(Mg.Term.below(a2, l), Bool.and(Mg.Term.below(b2, l), Mg.Term.below(c2, l)), fa(K.and.l(Mg.Term.below(a, l), Bool.and(Mg.Term.below(b, l), Mg.Term.below(c, l)), h)), pb2(b, c, b2, c2, l, K.and.r(Mg.Term.below(a, l), Bool.and(Mg.Term.below(b, l), Mg.Term.below(c, l)), h), fb, fc))

# a step puts in no variable of a new level
def par_below(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>, +so: Solid(ds), +l: Nat, +hh: {Mg.Term.below(t, l) == True{} : Bool}) -> {Mg.Term.below(u, l) == True{} : Bool}:
  match p:
    case Th.Par.var{+i, +_, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Var{i}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; {==})
    case Th.Par.ref{+k, +et, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Ref{k}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; (%et : {Mg.Term.below(_, l) == True{} : Bool}; hh))
    case Th.Par.ann{+x, +x2, +T, +T2, px, pT, +et, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Ann{x2, T2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; pb2(x, T, x2, T2, l, below_is(t, Bk.Term.Ann{x, T}, l, et, hh), g => par_below(ds, x, x2, px, so, l, g), g => par_below(ds, T, T2, pT, so, l, g)))
    case Th.Par.lett{+q, +v, +v2, +f, +f2, pv, pf, +et, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Let{q, v2, f2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; pb2(v, f, v2, f2, l, below_is(t, Bk.Term.Let{q, v, f}, l, et, hh), g => par_below(ds, v, v2, pv, so, l, g), g => par_below(ds, f, f2, pf, so, l, g)))
    case Th.Par.typ{+q, +q2, pq, +et, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Typ{q2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; par_below(ds, q, q2, pq, so, l, below_is(t, Bk.Term.Typ{q}, l, et, hh)))
    case Th.Par.min{+a, +a2, +b, +b2, pa, pb, +et, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Min{a2, b2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; pb2(a, b, a2, b2, l, below_is(t, Bk.Term.Min{a, b}, l, et, hh), g => par_below(ds, a, a2, pa, so, l, g), g => par_below(ds, b, b2, pb, so, l, g)))
    case Th.Par.all{+q, +A, +A2, +B, +B2, pA, pB, +et, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.All{q, A2, B2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; pb2(A, B, A2, B2, l, below_is(t, Bk.Term.All{q, A, B}, l, et, hh), g => par_below(ds, A, A2, pA, so, l, g), g => par_below(ds, B, B2, pB, so, l, g)))
    case Th.Par.lam{+q, +p, +f, +f2, pf, +_, +et, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Lam{p, f2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; par_below(ds, f, f2, pf, so, l, below_is(t, Bk.Term.Lam{q, f}, l, et, hh)))
    case Th.Par.app{+q, +f, +f2, +x, +x2, pf, px, +et, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.App{q, f2, x2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; pb2(f, x, f2, x2, l, below_is(t, Bk.Term.App{q, f, x}, l, et, hh), g => par_below(ds, f, f2, pf, so, l, g), g => par_below(ds, x, x2, px, so, l, g)))
    case Th.Par.sig{+q, +A, +A2, +B, +B2, pA, pB, +et, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Sig{q, A2, B2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; pb2(A, B, A2, B2, l, below_is(t, Bk.Term.Sig{q, A, B}, l, et, hh), g => par_below(ds, A, A2, pA, so, l, g), g => par_below(ds, B, B2, pB, so, l, g)))
    case Th.Par.tup{+q, +a, +a2, +b, +b2, pa, pb, +et, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Tup{q, a2, b2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; pb2(a, b, a2, b2, l, below_is(t, Bk.Term.Tup{q, a, b}, l, et, hh), g => par_below(ds, a, a2, pa, so, l, g), g => par_below(ds, b, b2, pb, so, l, g)))
    case Th.Par.prj{+h, +h2, ph, +et, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Prj{h2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; par_below(ds, h, h2, ph, so, l, below_is(t, Bk.Term.Prj{h}, l, et, hh)))
    case Th.Par.enu{+ks, +_, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Enu{ks}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; {==})
    case Th.Par.lab{+k, +_, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Lab{k}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; {==})
    case Th.Par.mat{+k, +h, +h2, +m, +m2, ph, pm, +et, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Mat{k, h2, m2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; pb2(h, m, h2, m2, l, below_is(t, Bk.Term.Mat{k, h, m}, l, et, hh), g => par_below(ds, h, h2, ph, so, l, g), g => par_below(ds, m, m2, pm, so, l, g)))
    case Th.Par.efq{+_, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Efq{}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; {==})
    case Th.Par.eql{+a, +a2, +b, +b2, +T, +T2, pa, pb, pT, +et, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Eql{a2, b2, T2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; pb3(a, b, T, a2, b2, T2, l, below_is(t, Bk.Term.Eql{a, b, T}, l, et, hh), g => par_below(ds, a, a2, pa, so, l, g), g => par_below(ds, b, b2, pb, so, l, g), g => par_below(ds, T, T2, pT, so, l, g)))
    case Th.Par.rfl{+_, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Rfl{}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; {==})
    case Th.Par.rwt{+e, +e2, +P, +P2, +f, +f2, pe, pP, pf, +et, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.Rwt{e2, P2, f2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; pb3(e, P, f, e2, P2, f2, l, below_is(t, Bk.Term.Rwt{e, P, f}, l, et, hh), g => par_below(ds, e, e2, pe, so, l, g), g => par_below(ds, P, P2, pP, so, l, g), g => par_below(ds, f, f2, pf, so, l, g)))
    case Th.Par.delta{+k, +n0, +T, +o, +eg, +_, +_}: below_body(u, MP.Got.of(u, Ev.Book.get(ds, k), n0, T, o, eg), l, solid_body(ds, k, n0, T, u, o, so, eg))
    case Th.Par.unann{+x, +T, px, +et}: par_below(ds, x, u, px, so, l, K.and.l(Mg.Term.below(x, l), Mg.Term.below(T, l), below_is(t, Bk.Term.Ann{x, T}, l, et, hh)))
    case Th.Par.unlet{+q, +v, +v2, +f, +f2, pv, pf, +et, +eu}: (+h1 = below_is(t, Bk.Term.Let{q, v, f}, l, et, hh); %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, v2), eu) : {Mg.Term.below(_, l) == True{} : Bool}; below_inst(f2, v2, l, par_below(ds, f, f2, pf, so, l, K.and.r(Mg.Term.below(v, l), Mg.Term.below(f, l), h1)), par_below(ds, v, v2, pv, so, l, K.and.l(Mg.Term.below(v, l), Mg.Term.below(f, l), h1))))
    case Th.Par.beta{+q, +p, +f, +f2, +x, +x2, pf, px, +et, +eu}: (+h1 = below_is(t, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, l, et, hh); %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, x2), eu) : {Mg.Term.below(_, l) == True{} : Bool}; below_inst(f2, x2, l, par_below(ds, f, f2, pf, so, l, K.and.l(Mg.Term.below(f, l), Mg.Term.below(x, l), h1)), par_below(ds, x, x2, px, so, l, K.and.r(Mg.Term.below(f, l), Mg.Term.below(x, l), h1))))
    case Th.Par.split{+q, +r, +h, +h2, +a, +a2, +b, +b2, ph, pa, pb, +et, +eu}: (+h1 = below_is(t, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, l, et, hh); %Equal.sym(Bk.Term, u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; K.and.i(Bool.and(Mg.Term.below(h2, l), Mg.Term.below(a2, l)), Mg.Term.below(b2, l), K.and.i(Mg.Term.below(h2, l), Mg.Term.below(a2, l), par_below(ds, h, h2, ph, so, l, K.and.l(Mg.Term.below(h, l), Bool.and(Mg.Term.below(a, l), Mg.Term.below(b, l)), h1)), par_below(ds, a, a2, pa, so, l, K.and.l(Mg.Term.below(a, l), Mg.Term.below(b, l), K.and.r(Mg.Term.below(h, l), Bool.and(Mg.Term.below(a, l), Mg.Term.below(b, l)), h1)))), par_below(ds, b, b2, pb, so, l, K.and.r(Mg.Term.below(a, l), Mg.Term.below(b, l), K.and.r(Mg.Term.below(h, l), Bool.and(Mg.Term.below(a, l), Mg.Term.below(b, l)), h1)))))
    case Th.Par.hit{+q, +k, +h, +m, ph, +et}: par_below(ds, h, u, ph, so, l, K.and.l(Mg.Term.below(h, l), Mg.Term.below(m, l), K.and.l(Bool.and(Mg.Term.below(h, l), Mg.Term.below(m, l)), True{}, below_is(t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, l, et, hh))))
    case Th.Par.miss{+q, +j, +k, +h, +m, +m2, pm, +_, +et, +eu}: (%Equal.sym(Bk.Term, u, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, eu) : {Mg.Term.below(_, l) == True{} : Bool}; K.and.i(Mg.Term.below(m2, l), True{}, par_below(ds, m, m2, pm, so, l, K.and.r(Mg.Term.below(h, l), Mg.Term.below(m, l), K.and.l(Bool.and(Mg.Term.below(h, l), Mg.Term.below(m, l)), True{}, below_is(t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, l, et, hh)))), {==}))
    case Th.Par.cast{+P, +f, pf, +et}: par_below(ds, f, u, pf, so, l, K.and.r(Mg.Term.below(P, l), Mg.Term.below(f, l), K.and.r(True{}, Bool.and(Mg.Term.below(P, l), Mg.Term.below(f, l)), below_is(t, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, l, et, hh))))
    case Th.Par.meet{+a, +a2, +b, +b2, pa, pb, +et, +eu}: (+h1 = below_is(t, Bk.Term.Min{a, b}, l, et, hh); %Equal.sym(Bk.Term, u, Th.Term.qmin(a2, b2), eu) : {Mg.Term.below(_, l) == True{} : Bool}; below_qmin(a2, b2, l, par_below(ds, a, a2, pa, so, l, K.and.l(Mg.Term.below(a, l), Mg.Term.below(b, l), h1)), par_below(ds, b, b2, pb, so, l, K.and.r(Mg.Term.below(a, l), Mg.Term.below(b, l), h1)), MP.QV.of(a2, b2)))

def run_below(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +so: Solid(ds), +l: Nat, +h: {Mg.Term.below(t, l) == True{} : Bool}) -> {Mg.Term.below(u, l) == True{} : Bool}:
  match r:
    case MF.Run.refl{e}: (%e : {Mg.Term.below(_, l) == True{} : Bool}; h)
    case MF.Run.step{+m, p, rest}: run_below(ds, m, u, rest, so, l, par_below(ds, t, m, MP.Step.par(ds, t, m, p), so, l, h))

# Under a binder
# --------------
#
# What holds of two bodies opened with a variable that they have not holds of the bodies.

def conv_body(+ds: List<&2, Bk.Def>, +so: Solid(ds), +f: Bk.Term, +g: Bk.Term, +l: Nat, hf: {Mg.Term.below(f, l) == True{} : Bool}, hg: {Mg.Term.below(g, l) == True{} : Bool}, c: TD.ConvD<ds, Ev.Term.inst(f, Term.free(l)), Ev.Term.inst(g, Term.free(l))>) -> TD.ConvD<ds, f, g>:
  (%Equal.sym(Bk.Term, f, Term.bound(Ev.Term.inst(f, Term.free(l)), l, 1n, 0n), undo(f, l, hf)) : TD.ConvD<ds, _, g>; %Equal.sym(Bk.Term, g, Term.bound(Ev.Term.inst(g, Term.free(l)), l, 1n, 0n), undo(g, l, hg)) : TD.ConvD<ds, Term.bound(Ev.Term.inst(f, Term.free(l)), l, 1n, 0n), _>; conv_bound(ds, Ev.Term.inst(f, Term.free(l)), Ev.Term.inst(g, Term.free(l)), c, so, l, 1n, 0n))

def conv_body2(+ds: List<&2, Bk.Def>, +so: Solid(ds), +f: Bk.Term, +g: Bk.Term, +l: Nat, hf: {Mg.Term.below(f, l) == True{} : Bool}, hg: {Mg.Term.below(g, l) == True{} : Bool}, c: TD.ConvD<ds, Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), Ev.Term.subst(g, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n)>) -> TD.ConvD<ds, f, g>:
  (%Equal.sym(Bk.Term, f, Term.bound(Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), l, 2n, 0n), undo2(f, l, hf)) : TD.ConvD<ds, _, g>; %Equal.sym(Bk.Term, g, Term.bound(Ev.Term.subst(g, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), l, 2n, 0n), undo2(g, l, hg)) : TD.ConvD<ds, Term.bound(Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), l, 2n, 0n), _>; conv_bound(ds, Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), Ev.Term.subst(g, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), c, so, l, 2n, 0n))

def fits_body(+ds: List<&2, Bk.Def>, +so: Solid(ds), +f: Bk.Term, +g: Bk.Term, +l: Nat, hf: {Mg.Term.below(f, l) == True{} : Bool}, hg: {Mg.Term.below(g, l) == True{} : Bool}, c: TD.FitsD<ds, Ev.Term.inst(f, Term.free(l)), Ev.Term.inst(g, Term.free(l))>) -> TD.FitsD<ds, f, g>:
  (%Equal.sym(Bk.Term, f, Term.bound(Ev.Term.inst(f, Term.free(l)), l, 1n, 0n), undo(f, l, hf)) : TD.FitsD<ds, _, g>; %Equal.sym(Bk.Term, g, Term.bound(Ev.Term.inst(g, Term.free(l)), l, 1n, 0n), undo(g, l, hg)) : TD.FitsD<ds, Term.bound(Ev.Term.inst(f, Term.free(l)), l, 1n, 0n), _>; fits_bound(ds, Ev.Term.inst(f, Term.free(l)), Ev.Term.inst(g, Term.free(l)), c, so, l, 1n, 0n))

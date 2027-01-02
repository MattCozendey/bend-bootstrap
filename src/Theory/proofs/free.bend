import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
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
import ../../Shared/proofs/split.bend as By
import ../../Solver/Core/proofs/refs.bend as Rf
import ./act.bend as At
import ./par_keep.bend as PK
import ../../Shared/proofs/arith.bend as A1

# Free variables that are Refs
# ============================
#
# The solver opens a binder with a Ref whose name no def has: Mg.Free.name(l), for the level l. Shifts and
# substitutions leave it alone. At.Term.bound puts the indexes back: the variables of the n levels from lo on become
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

# no def has the name of a free variable, or one in its body
def Book.solid(ds: List<&2, Bk.Def>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{k, _, v, _}, rest}:
      Bool.and(Mg.Name.below(k, 0n), Bool.and(Mg.Term.below(v, 0n), Book.solid(rest)))

def and.solid(v: Bk.Term, rest: List<&2, Bk.Def>) -> Bool:
  Bool.and(Mg.Term.below(v, 0n), Book.solid(rest))


def Solid(-ds: List<&2, Bk.Def>) -> Data:
  K.Yes(Book.solid(ds))

# Levels
# ------

# a level below lo has no index
def pass_below(lo: Nat, +n: Nat, j: Nat, h: K.Yes(Nat.is_lt(j, lo))) -> {None{} == At.Pass(lo, n, j) : Maybe<Nat>}:
  match lo j:
    case 0n j:
      K.lt.zero({None{} == At.Pass(0n, n, j) : Maybe<Nat>}, j, h)
    case 1n+l 0n:
      {==}
    case 1n+l 1n+i:
      pass_below(l, n, i, h)

def pass_none(lo: Nat, j: Nat) -> {None{} == At.Pass(lo, 0n, j) : Maybe<Nat>}:
  match lo j:
    case 0n j:
      {==}
    case 1n+l 0n:
      {==}
    case 1n+l 1n+i:
      pass_none(l, i)

# the last level has the index 0
def pass_last(lo: Nat, +n: Nat) -> {Some{0n} == At.Pass(lo, 1n+n, Nat.add(lo, n)) : Maybe<Nat>}:
  match lo:
    case 0n:
      %Equal.sym(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n)) : {Some{0n} == At.Top.if(_, At.Top(n, n)) : Maybe<Nat>}
      {==}
    case 1n+l:
      pass_last(l, n)

# a level before the last one goes up by one when one more is added
def pass_next(lo: Nat, +n: Nat, +j: Nat, h: K.Yes(Nat.is_lt(j, Nat.add(lo, n)))) -> {At.Next(At.Pass(lo, n, j)) == At.Pass(lo, 1n+n, j) : Maybe<Nat>}:
  match lo j:
    case 0n +j:
      %Equal.sym(Bool, Nat.is_eq(j, n), False{}, K.lt.ne(j, n, h)) : {At.Next(At.Top(n, j)) == At.Top.if(_, At.Top(n, j)) : Maybe<Nat>}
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
      %zeros_len(p) : {1n+p == 1n+_ : Nat}
      {==}

def index_free(+lo: Nat, +n: Nat, +j: Nat) -> {At.Pass(lo, n, j) == At.Index(Con{Word.zero(8n), Mg.Zeros(j)}, lo, n) : Maybe<Nat>}:
  %zeros_len(j) : {At.Pass(lo, n, j) == At.Pass(lo, n, _) : Maybe<Nat>}
  {==}

# a name below lo has no index
def index_below(k: Mg.Name, +lo: Nat, +n: Nat, h: K.Yes(Mg.Name.below(k, lo))) -> {None{} == At.Index(k, lo, n) : Maybe<Nat>}:
  match k:
    case Nil{}:
      {==}
    case Con{b, +rest}:
      By.bool(Nat.is_eq(Word.to_nat(8n, b), 0n), free => @h2: K.Yes(Bool.or(Bool.not(free), Nat.is_lt(List.length(&2, Word(8n), rest), lo))) -> {None{} == At.Index.if(free, lo, n, List.length(&2, Word(8n), rest)) : Maybe<Nat>}, h2 => pass_below(lo, n, List.length(&2, Word(8n), rest), h2), h2 => {==})(h)

# Terms without these variables
# -----------------------------

def bound_none.ref(m: Maybe<Nat>, e: {None{} == m : Maybe<Nat>}, -k: Mg.Name, -d: Nat) -> {Bk.Term.Ref{k} == At.Ref.bound(m, k, d) : Bk.Term}:
  %e : {Bk.Term.Ref{k} == At.Ref.bound(_, k, d) : Bk.Term}
  {==}

# no level: the term stays
def bound_none.law(g: At.G) -> At.Law:
  match g:
    case At.G{lo, _, _, _, _, _, _}:
      At.Law{Nil{}, Con{At.Act.bound{lo, 0n, Nil{}}, Nil{}}, Nil{}}

def bound_none.leaf(+g: At.G, +d: Nat, +l: At.Leaf, -_h: At.Of(bound_none.law(g), d, At.Leaf.tm(l))) -> At.Is(bound_none.law(g), d, At.Leaf.tm(l)):
  match g l:
    case At.G{+lo, _, _, _, _, _, _} At.Leaf.var{+p0}:
      S.shift_zero.at(Nat.is_lt(p0, d), p0)
    case At.G{+lo, _, _, _, _, _, _} At.Leaf.ref{+p0}:
      bound_none.ref(At.Index(p0, lo, 0n), {\{Nil: {==}; \{Con: b => +rest => By.bool(Nat.is_eq(Word.to_nat(8n, b), 0n), free => {None{} == At.Index.if(free, lo, 0n, List.length(&2, Word(8n), rest)) : Maybe<Nat>}, pass_none(lo, List.length(&2, Word(8n), rest)), {==}); \{}}} : @k2: Mg.Name -> {None{} == At.Index(k2, lo, 0n) : Maybe<Nat>}}(p0), p0, d)

def bound_none(+t: Bk.Term, +lo: Nat, +d: Nat) -> {t == At.Term.bound(t, lo, 0n, d) : Bk.Term}:
  At.same(~bound_none.law, ~bound_none.leaf, t, At.G{lo, 0n, 0n, 0n, Nil{}, Bk.Term.Efq{}, Bk.Term.Efq{}}, d, {==})

# a term with no other index and no variable of these levels or above stays
def bound_same.law(g: At.G) -> At.Law:
  match g:
    case At.G{+lo, n, _, _, _, _, _}:
      At.Law{Nil{}, Con{At.Act.bound{lo, n, Nil{}}, Nil{}}, Con{At.Cond.closed{Nil{}}, Con{At.Cond.below{lo}, Nil{}}}}

def bound_same.leaf(+g: At.G, +d: Nat, +l: At.Leaf, +hh: At.Of(bound_same.law(g), d, At.Leaf.tm(l))) -> At.Is(bound_same.law(g), d, At.Leaf.tm(l)):
  match g l:
    case At.G{+lo, +n, _, _, _, _, _} At.Leaf.var{+p0}:
      +hc = {K.and.l(Th.Term.is_closed(Bk.Term.Var{p0}, d), Bool.and(Mg.Term.below(Bk.Term.Var{p0}, lo), True{}), hh) : K.Yes(Th.Term.is_closed(Bk.Term.Var{p0}, d))}
      %Equal.sym(Bool, Nat.is_lt(p0, d), True{}, hc) : {Bk.Term.Var{p0} == Bk.Term.Var{Ev.Term.shift.at(_, p0, n)} : Bk.Term}
      {==}
    case At.G{+lo, +n, _, _, _, _, _} At.Leaf.ref{+p0}:
      +t1 = Mg.Term.below(Bk.Term.Ref{p0}, lo)
      +hb = {K.and.l(t1, True{}, K.and.r(Th.Term.is_closed(Bk.Term.Ref{p0}, d), Bool.and(t1, True{}), hh)) : K.Yes(t1)}
      bound_none.ref(At.Index(p0, lo, n), index_below(p0, lo, n, hb), p0, d)

def bound_same(+t: Bk.Term, +lo: Nat, +n: Nat, +d: Nat, +hc: K.Yes(Th.Term.is_closed(t, d)), +hb: K.Yes(Mg.Term.below(t, lo))) -> {t == At.Term.bound(t, lo, n, d) : Bk.Term}:
  At.same(~bound_same.law, ~bound_same.leaf, t, At.G{lo, n, 0n, 0n, Nil{}, Bk.Term.Efq{}, Bk.Term.Efq{}}, d, K.and.i(Th.Term.is_closed(t, d), Bool.and(Mg.Term.below(t, lo), True{}), hc, K.and.i(Mg.Term.below(t, lo), True{}, hb, {==})))

# the index k opened with the variable of the next level, which is in t nowhere else, and bound again, is the same index
def bound_open.at.law(g: At.G) -> At.Law:
  match g:
    case At.G{+lo, +n, _, _, _, _, _}:
      At.Law{Con{At.Act.subst{Con{Term.free(Nat.add(lo, n)), Nil{}}, Nil{}}, Con{At.Act.bound{lo, 1n+n, Nil{}}, Nil{}}}, Con{At.Act.bound{lo, n, Con{At.Off.up{}, Nil{}}}, Nil{}}, Con{At.Cond.below{Nat.add(lo, n)}, Nil{}}}

def bound_open.at.leaf(+g: At.G, +k: Nat, +l: At.Leaf, +hh: At.Of(bound_open.at.law(g), k, At.Leaf.tm(l))) -> At.Is(bound_open.at.law(g), k, At.Leaf.tm(l)):
  match g l:
    case At.G{+lo, +n, _, _, _, _, _} At.Leaf.var{+p0}:
      -t3: Bk.Term = Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(k, 1n+k), k, n)}
      -t2: Bk.Term = Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(p0, 1n+k), p0, n)}
      +t1 = Term.free(Nat.add(lo, n))
      {\{MS.Tri.lt: +h2 => (%S.lift_lt(Con{t1, Nil{}}, k, p0, h2) : {At.Term.bound(_, lo, 1n+n, k) == t2 : Bk.Term}; %h2 : {Bk.Term.Var{Ev.Term.shift.at(_, p0, 1n+n)} == t2 : Bk.Term}; %MS.lt_succ(p0, k, h2) : {Bk.Term.Var{p0} == Bk.Term.Var{Ev.Term.shift.at(_, p0, n)} : Bk.Term}; {==}); \{MS.Tri.eq: e => (%e : {At.Term.bound(Ev.Term.lift(Con{t1, Nil{}}, k, _), lo, 1n+n, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(_, 1n+k), _, n)} : Bk.Term}; %MS.lift_self(t1, Nil{}, k) : {At.Term.bound(_, lo, 1n+n, k) == t3 : Bk.Term}; %index_free(lo, 1n+n, Nat.add(lo, n)) : {At.Ref.bound(_, Con{Word.zero(8n), Mg.Zeros(Nat.add(lo, n))}, k) == t3 : Bk.Term}; %pass_last(lo, n) : {At.Ref.bound(_, Con{Word.zero(8n), Mg.Zeros(Nat.add(lo, n))}, k) == t3 : Bk.Term}; %Equal.sym(Bool, Cmp.is_lt(Nat.cmp(k, 1n+k)), True{}, A1.lt.next(k)) : {Bk.Term.Var{k} == Bk.Term.Var{Ev.Term.shift.at(_, k, n)} : Bk.Term}; {==}); \{MS.Tri.gt: +j => e => +h2 => (%e : {At.Term.bound(Ev.Term.lift(Con{t1, Nil{}}, k, _), lo, 1n+n, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(_, 1n+k), _, n)} : Bk.Term}; %S.lift_gt(t1, k, j, h2) : {At.Term.bound(_, lo, 1n+n, k) == Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(j, k), 1n+j, n)} : Bk.Term}; %h2 : {Bk.Term.Var{Ev.Term.shift.at(_, j, 1n+n)} == Bk.Term.Var{Ev.Term.shift.at(_, 1n+j, n)} : Bk.Term}; (%K.add.succ(j, n) : {Bk.Term.Var{Nat.add(j, 1n+n)} == Bk.Term.Var{_} : Bk.Term}; {==})); \{}}}} : @w2: MS.Tri<p0, k> -> {At.Term.bound(Ev.Term.lift(Con{t1, Nil{}}, k, p0), lo, 1n+n, k) == t2 : Bk.Term}}(MS.Tri.of(p0, k))
    case At.G{+lo, +n, _, _, _, _, _} At.Leaf.ref{+p0}:
      +t4 = Mg.Term.below(Bk.Term.Ref{p0}, Nat.add(lo, n))
      +h = {K.and.l(t4, True{}, hh) : K.Yes(t4)}
      %{\{Nil: h3 => {==}; \{Con: b => +rest => h3 => By.bool(Nat.is_eq(Word.to_nat(8n, b), 0n), free => @h22: K.Yes(Bool.or(Bool.not(free), Nat.is_lt(List.length(&2, Word(8n), rest), Nat.add(lo, n)))) -> {At.Next(At.Index.if(free, lo, n, List.length(&2, Word(8n), rest))) == At.Index.if(free, lo, 1n+n, List.length(&2, Word(8n), rest)) : Maybe<Nat>}, h22 => pass_next(lo, n, List.length(&2, Word(8n), rest), h22), h22 => {==})(h3); \{}}} : @k2: Mg.Name -> @h3: K.Yes(Mg.Name.below(k2, Nat.add(lo, n))) -> {At.Next(At.Index(k2, lo, n)) == At.Index(k2, lo, 1n+n) : Maybe<Nat>}}(p0, h) : {At.Ref.bound(_, p0, k) == At.Ref.bound(At.Index(p0, lo, n), p0, 1n+k) : Bk.Term}
      {\{None: {==}; \{Some: +i => (%Equal.sym(Nat, Nat.add(i, 1n+k), 1n+Nat.add(i, k), K.add.succ(i, k)) : {Bk.Term.Var{1n+Nat.add(i, k)} == Bk.Term.Var{_} : Bk.Term}; {==}); \{}}} : @m2: Maybe<Nat> -> {At.Ref.bound(At.Next(m2), p0, k) == At.Ref.bound(m2, p0, 1n+k) : Bk.Term}}(At.Index(p0, lo, n))

def bound_open.at(+t: Bk.Term, +lo: Nat, +n: Nat, +k: Nat, +h: K.Yes(Mg.Term.below(t, Nat.add(lo, n)))) -> {At.Term.bound(Ev.Term.subst(t, Con{Term.free(Nat.add(lo, n)), Nil{}}, k), lo, 1n+n, k) == At.Term.bound(t, lo, n, 1n+k) : Bk.Term}:
  At.same(~bound_open.at.law, ~bound_open.at.leaf, t, At.G{lo, n, 0n, 0n, Nil{}, Bk.Term.Efq{}, Bk.Term.Efq{}}, k, K.and.i(Mg.Term.below(t, Nat.add(lo, n)), True{}, h, {==}))

# a body opened with the variable of the next level: the body, under its binder and the others
def bound_open(+f: Bk.Term, +lo: Nat, +n: Nat, +h: K.Yes(Mg.Term.below(f, Nat.add(lo, n)))) -> {At.Term.bound(Ev.Term.inst(f, Term.free(Nat.add(lo, n))), lo, 1n+n, 0n) == At.Term.bound(f, lo, n, 1n) : Bk.Term}:
  bound_open.at(f, lo, n, 0n, h)

# a body opened with a variable that it has not, which is then bound, is the body
def undo(+f: Bk.Term, +l: Nat, +h: K.Yes(Mg.Term.below(f, l))) -> {f == At.Term.bound(Ev.Term.inst(f, Term.free(l)), l, 1n, 0n) : Bk.Term}:
  %K.add.zero(l) : {f == At.Term.bound(Ev.Term.inst(f, Term.free(_)), l, 1n, 0n) : Bk.Term}
  %Equal.sym(Bk.Term, At.Term.bound(Ev.Term.inst(f, Term.free(Nat.add(l, 0n))), l, 1n, 0n), At.Term.bound(f, l, 0n, 1n), bound_open(f, l, 0n, (%Equal.sym(Nat, Nat.add(l, 0n), l, K.add.zero(l)) : K.Yes(Mg.Term.below(f, _)); h))) : {f == _ : Bk.Term}
  bound_none(f, l, 1n)

# Levels and steps
# ----------------

def below_up.or(a: Bool, -b: Bool, -c: Bool, h: K.Yes(Bool.or(a, b)), g: @h: K.Yes(b) -> K.Yes(c)) -> K.Yes(Bool.or(a, c)):
  match a:
    case True{}:
      {==}
    case False{}:
      g(h)

def below_up.name(k: Mg.Name, +l: Nat, +l2: Nat, +le: K.Yes(Nat.is_le(l, l2)), h: K.Yes(Mg.Name.below(k, l))) -> K.Yes(Mg.Name.below(k, l2)):
  match k:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      below_up.or(Bool.not(Nat.is_eq(Word.to_nat(8n, b), 0n)), Nat.is_lt(List.length(&2, Word(8n), rest), l), Nat.is_lt(List.length(&2, Word(8n), rest), l2), h, g => K.lt.le.lt(List.length(&2, Word(8n), rest), l, l2, g, le))

# a level more is no harm
def below_up(+t: Bk.Term, +l: Nat, +l2: Nat, +le: K.Yes(Nat.is_le(l, l2)), +h: K.Yes(Mg.Term.below(t, l))) -> K.Yes(Mg.Term.below(t, l2)):
  Rf.every(t, Rf.Test.below{l2}, +k => o => below_up.name(k, l, l2, le, Rf.has(t, Rf.Test.below{l}, h, k, o)))

def below_shift(+t: Bk.Term, +l: Nat, +d: Nat, +c: Nat, +h: K.Yes(Mg.Term.below(t, l))) -> K.Yes(Mg.Term.below(Ev.Term.shift(t, d, c), l)):
  Rf.shift_ok(t, d, c, Rf.Test.below{l}, h)

# each term of e has levels below l only
def Env.below(e: List<&2, Bk.Term>, +l: Nat) -> Bool:
  Rf.Test.terms(Rf.Test.below{l}, e)
def below_subst(+t: Bk.Term, +e: List<&2, Bk.Term>, +l: Nat, +d: Nat, +h: K.Yes(Mg.Term.below(t, l)), +he: K.Yes(Env.below(e, l))) -> K.Yes(Mg.Term.below(Ev.Term.subst(t, e, d), l)):
  Rf.subst_ok(t, e, d, Rf.Test.below{l}, h, he)

def below_inst(+f: Bk.Term, +v: Bk.Term, +l: Nat, +hf: K.Yes(Mg.Term.below(f, l)), +hv: K.Yes(Mg.Term.below(v, l))) -> K.Yes(Mg.Term.below(Ev.Term.inst(f, v), l)):
  Rf.inst_ok(f, v, Rf.Test.below{l}, hf, hv)

# the variable of the level l is below 1 + l
def below_free(+l: Nat) -> K.Yes(Mg.Term.below(Term.free(l), 1n+l)):
  %zeros_len(l) : K.Yes(Nat.is_lt(_, 1n+l))
  Equal.sym(Bool, True{}, Nat.is_lt(l, 1n+l), Equal.sym(Bool, Cmp.is_lt(Nat.cmp(l, 1n+l)), True{}, A1.lt.next(l)))

# Two binders at once
# -------------------

# an index above the binders and the first term is one of the other terms
def lift_tail(+x: Bk.Term, +e: List<&2, Bk.Term>, +k: Nat, +j: Nat, +h: {False{} == Nat.is_lt(j, k) : Bool}) -> {Ev.Term.lift(Con{x, e}, k, 1n+j) == Ev.Term.lift(e, k, j) : Bk.Term}:
  -t2 = Ev.Term.shift(Ev.Env.sub(e, Nat.sub(j, k)), k, 0n)
  -t1 = Ev.Term.shift(Ev.Env.sub(Con{x, e}, Nat.sub(1n+j, k)), k, 0n)
  %MS.lift_eq(Con{x, e}, k, 1n+j) : {_ == Ev.Term.lift(e, k, j) : Bk.Term}
  %MS.lift_eq(e, k, j) : {Ev.Term.lift.at(Nat.is_lt(1n+j, k), 1n+j, t1) == _ : Bk.Term}
  %S.ge_succ(j, k, h) : {Ev.Term.lift.at(_, 1n+j, t1) == Ev.Term.lift.at(Nat.is_lt(j, k), j, t2) : Bk.Term}
  %h : {t1 == Ev.Term.lift.at(_, j, t2) : Bk.Term}
  %S.sub_succ(1n+j, k, h) : {Ev.Term.shift(Ev.Env.sub(Con{x, e}, _), k, 0n) == t2 : Bk.Term}
  {==}

# the same as bound_open and undo, for a term under two binders, the inner one with the higher level
def bound_open2(+f: Bk.Term, +lo: Nat, +n: Nat, +h: K.Yes(Mg.Term.below(f, Nat.add(lo, n)))) -> {At.Term.bound(Ev.Term.subst(f, Con{Term.free(1n+Nat.add(lo, n)), Con{Term.free(Nat.add(lo, n)), Nil{}}}, 0n), lo, 2n+n, 0n) == At.Term.bound(f, lo, n, 2n) : Bk.Term}:
  -t3 = At.Term.bound(f, lo, n, 2n)
  +t2 = Term.free(Nat.add(lo, n))
  +t1 = Ev.Term.subst(f, Con{t2, Nil{}}, 1n)
  +hq = below_subst(f, Con{t2, Nil{}}, 1n+Nat.add(lo, n), 1n, below_up(f, Nat.add(lo, n), 1n+Nat.add(lo, n), K.le.succ(Nat.add(lo, n), Nat.add(lo, n), K.le.refl(Nat.add(lo, n))), h), K.and.i(Mg.Term.below(t2, 1n+Nat.add(lo, n)), True{}, below_free(Nat.add(lo, n)), {==}))
  %Equal.sym(Bk.Term, Ev.Term.subst(f, Con{Term.free(1n+Nat.add(lo, n)), Con{t2, Nil{}}}, 0n), Ev.Term.subst(t1, Con{Term.free(1n+Nat.add(lo, n)), Nil{}}, 0n), S.subst_inst.at(f, Con{Bk.Term.Ref{Con{Word.zero(8n), Mg.Zeros(Nat.add(lo, n))}}, Nil{}}, Bk.Term.Ref{Con{Word.zero(8n), Mg.Zeros(1n+Nat.add(lo, n))}}, 0n)) : {At.Term.bound(_, lo, 2n+n, 0n) == t3 : Bk.Term}
  %K.add.succ(lo, n) : {At.Term.bound(Ev.Term.subst(t1, Con{Term.free(_), Nil{}}, 0n), lo, 2n+n, 0n) == t3 : Bk.Term}
  %Equal.sym(Bk.Term, At.Term.bound(Ev.Term.subst(t1, Con{Term.free(Nat.add(lo, 1n+n)), Nil{}}, 0n), lo, 2n+n, 0n), At.Term.bound(t1, lo, 1n+n, 1n), bound_open.at(t1, lo, 1n+n, 0n, (%Equal.sym(Nat, Nat.add(lo, 1n+n), 1n+Nat.add(lo, n), K.add.succ(lo, n)) : K.Yes(Mg.Term.below(t1, _)); hq))) : {_ == t3 : Bk.Term}
  bound_open.at(f, lo, n, 1n, h)

def undo2(+f: Bk.Term, +l: Nat, +h: K.Yes(Mg.Term.below(f, l))) -> {f == At.Term.bound(Ev.Term.subst(f, Con{Term.free(1n+l), Con{Term.free(l), Nil{}}}, 0n), l, 2n, 0n) : Bk.Term}:
  %K.add.zero(l) : {f == At.Term.bound(Ev.Term.subst(f, Con{Term.free(1n+_), Con{Term.free(_), Nil{}}}, 0n), l, 2n, 0n) : Bk.Term}
  %Equal.sym(Bk.Term, At.Term.bound(Ev.Term.subst(f, Con{Term.free(1n+Nat.add(l, 0n)), Con{Term.free(Nat.add(l, 0n)), Nil{}}}, 0n), l, 2n, 0n), At.Term.bound(f, l, 0n, 2n), bound_open2(f, l, 0n, (%Equal.sym(Nat, Nat.add(l, 0n), l, K.add.zero(l)) : K.Yes(Mg.Term.below(f, _)); h))) : {f == _ : Bk.Term}
  bound_none(f, l, 2n)

# Steps
# -----

type Solids<-k: Mg.Name, -v: Bk.Term> is Data:
  Solids{hk: K.Yes(Mg.Name.below(k, 0n)), hv: K.Yes(Mg.Term.below(v, 0n))}

# a def that a solid book has: its name and its body have no free variable
def solid_get(ds: List<&2, Bk.Def>, +so: Solid(ds), +k: Mg.Name, -n0: Mg.Name, -T0: Bk.Term, -u: Bk.Term, -o0: Bool, e: {Ev.Book.get(ds, k) == Some{Bk.Def{n0, T0, u, o0}} : Maybe<Bk.Def>}) -> Solids<k, u>:
  match ds:
    case Nil{}:
      Empty.absurd(Solids<k, u>, (%e : MP.Got.none(_); Unit{} : Empty))
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      +h2 = K.and.r(Mg.Name.below(n, 0n), and.solid(v, rest), so)
      By.bool.of(Sd.Name.is_eq(n, k), b => @+e3: {Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(rest, k)) == Some{Bk.Def{n0, T0, u, o0}} : Maybe<Bk.Def>} -> Solids<k, u>, eb => +e3 => Solids{(%Pk.name.eq(n, k, eb) : K.Yes(Mg.Name.below(_, 0n)); K.and.l(Mg.Name.below(n, 0n), and.solid(v, rest), so)), (%e3 : K.Yes(Mg.Term.below(MP.Got.body(_), 0n)); K.and.l(Mg.Term.below(v, 0n), Book.solid(rest), h2))}, eb => e3 => solid_get(rest, K.and.r(Mg.Term.below(v, 0n), Book.solid(rest), h2), k, n0, T0, u, o0, e3))(e)

def solid_name(+ds: List<&2, Bk.Def>, +k: Mg.Name, -n: Mg.Name, -T: Bk.Term, -u: Bk.Term, -o: Bool, +so: Solid(ds), e: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, u, o}} : Maybe<Bk.Def>}) -> K.Yes(Mg.Name.below(k, 0n)):
  {\{Solids: hk => _ => hk; \{}} : @s2: Solids<k, u> -> K.Yes(Mg.Name.below(k, 0n))}(solid_get(ds, so, k, n, T, u, o, e))

def solid_body(+ds: List<&2, Bk.Def>, +k: Mg.Name, -n: Mg.Name, -T: Bk.Term, -u: Bk.Term, -o: Bool, +so: Solid(ds), e: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, u, o}} : Maybe<Bk.Def>}) -> K.Yes(Mg.Term.below(u, 0n)):
  {\{Solids: _ => hv => hv; \{}} : @s2: Solids<k, u> -> K.Yes(Mg.Term.below(u, 0n))}(solid_get(ds, so, k, n, T, u, o, e))

# the levels that get an index, of a solid book
type Free<-ds: List<&2, Bk.Def>> is Data:
  Free{lo: Nat, n: Nat, so: Solid(ds)}

def Frees(ds: List<&2, Bk.Def>) -> Data:
  Free<ds>

def Frees.act(-ds: List<&2, Bk.Def>, x: Frees(ds)) -> At.Act:
  match x:
    case Free{lo, n, _}:
      At.Act.bound{lo, n, Nil{}}

def Frees.leaf(+ds: List<&2, Bk.Def>, +x: Frees(ds), +w: At.Leaf, +c: Nat) -> MP.Step<ds, At.go(Frees.act(ds, x), At.Leaf.tm(w), c), At.go(Frees.act(ds, x), At.Leaf.tm(w), c)>:
  +t = At.go(Frees.act(ds, x), At.Leaf.tm(w), c)
  MP.Step.of(ds, t, t, P.refl(ds, t))

def Frees.body(+ds: List<&2, Bk.Def>, +x: Frees(ds), -u: Bk.Term, s: MP.Body<ds, u>, +c: Nat) -> MP.Step<ds, At.go(Frees.act(ds, x), MP.Body.ref(ds, u, s), c), At.go(Frees.act(ds, x), u, c)>:
  match x s:
    case Free{+lo, +n, +so} MP.Body{+k, +n0, +T, +o, +eg, +ec}:
      %MP.Body.closed(ds, u, MP.Body{k, n0, T, o, eg, ec}, v => @h: K.Yes(Mg.Term.below(v, 0n)) -> {v == At.Term.bound(v, lo, n, c) : Bk.Term}, +v => hv => h => bound_same(v, lo, n, c, MS.closed_more(v, c, hv), below_up(v, 0n, lo, K.le.of_zero(lo), h)))(solid_body(ds, k, n0, T, u, o, so, eg)) : MP.Step<ds, At.Ref.bound(At.Index(k, lo, n), k, c), _>
      %index_below(k, lo, n, below_up.name(k, 0n, lo, K.le.of_zero(lo), solid_name(ds, k, n0, T, u, o, so, eg))) : MP.Step<ds, At.Ref.bound(_, k, c), u>
      MP.Step.delta{k, n0, T, o, eg, ec, {==}}

# What is kept
# ------------

def run_bound(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +so: Solid(ds), +lo: Nat, +n: Nat, +c: Nat) -> MF.Run<ds, At.Term.bound(t, lo, n, c), At.Term.bound(u, lo, n, c)>:
  match r:
    case MF.Run.refl{e}:
      MF.Run.refl{Equal.cong(Bk.Term, Bk.Term, s => At.Term.bound(s, lo, n, c), t, u, e)}
    case MF.Run.step{+m, p, rest}:
      MF.Run.step{At.Term.bound(m, lo, n, c), MP.step_go(~Frees, ~Frees.act, ~Frees.act, ~Frees.leaf, ~Frees.body, ds, t, m, p, Free{lo, n, so}, c), run_bound(ds, m, u, rest, so, lo, n, c)}

def conv_bound(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, c0: TD.ConvD<ds, a, b>, +so: Solid(ds), +lo: Nat, +n: Nat, +c: Nat) -> TD.ConvD<ds, At.Term.bound(a, lo, n, c), At.Term.bound(b, lo, n, c)>:
  match c0:
    case TD.ConvD{+m, pa, pb}:
      TD.ConvD{At.Term.bound(m, lo, n, c), run_bound(ds, a, m, pa, so, lo, n, c), run_bound(ds, b, m, pb, so, lo, n, c)}

def above_bound(+ds: List<&2, Bk.Def>, -g: Bk.Term, -h: Bk.Term, p: TD.AboveD<ds, g, h>, +so: Solid(ds), +lo: Nat, +n: Nat, +c: Nat) -> TD.AboveD<ds, At.Term.bound(g, lo, n, c), At.Term.bound(h, lo, n, c)>:
  match p:
    case TD.AboveD.conv{c1}:
      TD.AboveD.conv{conv_bound(ds, g, h, c1, so, lo, n, c)}
    case TD.AboveD.q2{eg}:
      TD.AboveD.q2{Equal.cong(Bk.Term, Bk.Term, s => At.Term.bound(s, lo, n, c), g, Th.Term.quan(Bk.Quan.Q2{}), eg)}
    case TD.AboveD.low{+q, lw, eh}:
      TD.AboveD.low{q, lw, (%eh : {At.Term.bound(h, lo, n, c) == At.Term.bound(_, lo, n, c) : Bk.Term}; {==})}
    case TD.AboveD.min{+a, +b, pa, pb, eg}:
      TD.AboveD.min{At.Term.bound(a, lo, n, c), At.Term.bound(b, lo, n, c), above_bound(ds, a, h, pa, so, lo, n, c), above_bound(ds, b, h, pb, so, lo, n, c), (%eg : {At.Term.bound(g, lo, n, c) == At.Term.bound(_, lo, n, c) : Bk.Term}; {==})}
    case TD.AboveD.min_a{+a, +b, pa, eh}:
      TD.AboveD.min_a{At.Term.bound(a, lo, n, c), At.Term.bound(b, lo, n, c), above_bound(ds, g, a, pa, so, lo, n, c), (%eh : {At.Term.bound(h, lo, n, c) == At.Term.bound(_, lo, n, c) : Bk.Term}; {==})}
    case TD.AboveD.min_b{+a, +b, pb, eh}:
      TD.AboveD.min_b{At.Term.bound(a, lo, n, c), At.Term.bound(b, lo, n, c), above_bound(ds, g, b, pb, so, lo, n, c), (%eh : {At.Term.bound(h, lo, n, c) == At.Term.bound(_, lo, n, c) : Bk.Term}; {==})}
    case TD.AboveD.pre{+g2, +h2, rg, rh, q}:
      TD.AboveD.pre{At.Term.bound(g2, lo, n, c), At.Term.bound(h2, lo, n, c), run_bound(ds, g, g2, rg, so, lo, n, c), run_bound(ds, h, h2, rh, so, lo, n, c), above_bound(ds, g2, h2, q, so, lo, n, c)}

def fits_bound(+ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term, p: TD.FitsD<ds, U, T>, +so: Solid(ds), +lo: Nat, +n: Nat, +c: Nat) -> TD.FitsD<ds, At.Term.bound(U, lo, n, c), At.Term.bound(T, lo, n, c)>:
  match p:
    case TD.FitsD.conv{c1}:
      TD.FitsD.conv{conv_bound(ds, U, T, c1, so, lo, n, c)}
    case TD.FitsD.typ{+g, +h, f, eU, eT}:
      TD.FitsD.typ{At.Term.bound(g, lo, n, c), At.Term.bound(h, lo, n, c), above_bound(ds, g, h, f, so, lo, n, c), (%eU : {At.Term.bound(U, lo, n, c) == At.Term.bound(_, lo, n, c) : Bk.Term}; {==}), (%eT : {At.Term.bound(T, lo, n, c) == At.Term.bound(_, lo, n, c) : Bk.Term}; {==})}
    case TD.FitsD.enu{+ks, +js, es, eU, eT}:
      TD.FitsD.enu{ks, js, es, (%eU : {At.Term.bound(U, lo, n, c) == At.Term.bound(_, lo, n, c) : Bk.Term}; {==}), (%eT : {At.Term.bound(T, lo, n, c) == At.Term.bound(_, lo, n, c) : Bk.Term}; {==})}
    case TD.FitsD.all{+q, +A, +B, +C, +D, pA, pB, eU, eT}:
      TD.FitsD.all{q, At.Term.bound(A, lo, n, c), At.Term.bound(B, lo, n, 1n+c), At.Term.bound(C, lo, n, c), At.Term.bound(D, lo, n, 1n+c), fits_bound(ds, C, A, pA, so, lo, n, c), fits_bound(ds, B, D, pB, so, lo, n, 1n+c), (%eU : {At.Term.bound(U, lo, n, c) == At.Term.bound(_, lo, n, c) : Bk.Term}; {==}), (%eT : {At.Term.bound(T, lo, n, c) == At.Term.bound(_, lo, n, c) : Bk.Term}; {==})}
    case TD.FitsD.trans{+M, p1, p2}:
      TD.FitsD.trans{At.Term.bound(M, lo, n, c), fits_bound(ds, U, M, p1, so, lo, n, c), fits_bound(ds, M, T, p2, so, lo, n, c)}

# a step puts in no variable of a new level
type Under<-ds: List<&2, Bk.Def>> is Data:
  Under{l: Nat, so: Solid(ds)}

def Unders(ds: List<&2, Bk.Def>) -> Data:
  Under<ds>

def Unders.k(-ds: List<&2, Bk.Def>, x: Unders(ds)) -> PK.Kept:
  match x:
    case Under{l, _}:
      PK.Kept.names{Rf.Test.below{l}}

def Unders.body(+ds: List<&2, Bk.Def>, +x: Unders(ds), -u: Bk.Term, +s: MP.Body<ds, u>, +d: Nat, _h: PK.Ok(Unders.k(ds, x), MP.Body.ref(ds, u, s), d)) -> PK.Ok(Unders.k(ds, x), u, d):
  match x s:
    case Under{+l, +so} MP.Body{+k, +n, +T, +o, +eg, +ec}:
      MP.Body.closed(ds, u, MP.Body{k, n, T, o, eg, ec}, v => @h: K.Yes(Mg.Term.below(v, 0n)) -> K.Yes(Mg.Term.below(v, l)), v => _ => h => below_up(v, 0n, l, K.le.of_zero(l), h))(solid_body(ds, k, n, T, u, o, so, eg))

def run_below(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +so: Solid(ds), +l: Nat, +h: K.Yes(Mg.Term.below(t, l))) -> K.Yes(Mg.Term.below(u, l)):
  match r:
    case MF.Run.refl{e}:
      %e : K.Yes(Mg.Term.below(_, l))
      h
    case MF.Run.step{+m, p, rest}:
      run_below(ds, m, u, rest, so, l, PK.keep(~Unders, ~Unders.k, ~Unders.body, ds, t, m, p, Under{l, so}, 0n, h))

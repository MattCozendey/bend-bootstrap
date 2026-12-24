# Writes src/Theory/proofs/meta_bind.bend: the whole file is generated here.
PATH = "/home/user/bend-bootstrap/src/Theory/proofs/meta_bind.bend"
# a term form: name, then its fields: "p" a parameter, or the number of binders over a term
FORMS = [("Ann", [0, 0]), ("Let", ["p", 0, 1]), ("Typ", [0]), ("Min", [0, 0]), ("All", ["p", 0, 1]),
         ("Lam", ["p", 1]), ("App", ["p", 0, 0]), ("Sig", ["p", 0, 1]), ("Tup", ["p", 0, 0]), ("Prj", [0]),
         ("Mat", ["p", 0, 0]), ("Eql", [0, 0, 0]), ("Rwt", [0, 2, 0])]
LEAVES = ["Ref{+p0}", "Enu{+p0}", "Lab{+p0}", "Efq{}", "Rfl{}"]
ORDER = ["Var", "Ref{+p0}", "Ann", "Let", "Typ", "Min", "All", "Lam", "App", "Sig", "Tup", "Prj", "Enu{+p0}", "Lab{+p0}", "Mat", "Efq{}", "Eql", "Rfl{}", "Rwt"]
def dep(n, d): return d if n == 0 else f"{n}n+{d}"
def closed(i, n): return f"Th.Term.is_closed(p{i}, {dep(n, 'Nat.add(d, Env.len(es))')})"
def split(ts):
    # the proof that the j-th term of ts is closed, from h
    if len(ts) == 1: return ["h"]
    if len(ts) == 2:
        a, b = ts
        return [f"K.and.l({a}, {b}, h)", f"K.and.r({a}, {b}, h)"]
    a, b, c = ts
    ab = f"K.and.l(Bool.and({a}, {b}), {c}, h)"
    return [f"K.and.l({a}, {b}, {ab})", f"K.and.r({a}, {b}, {ab})", f"K.and.r(Bool.and({a}, {b}), {c}, h)"]
def case(name, fs):
    pat = ", ".join(f"+p{i}" for i in range(len(fs)))
    terms = [(i, n) for i, n in enumerate(fs) if n != "p"]
    hs = split([closed(i, n) for i, n in terms])
    args = [f"p{i}" for i, n in enumerate(fs) if n == "p"]
    for i, n in terms:
        D = dep(n, "d")
        args += [f"Ev.Term.shift(Ev.Term.subst(p{i}, es, {D}), k, {D})", f"Ev.Term.subst(p{i}, Env.shift(es, k, 0n), {D})"]
    args += [f"shift_subst(p{i}, es, {dep(n, 'd')}, k, {h})" for (i, n), h in zip(terms, hs)]
    return f"    case Bk.Term.{name}{{{pat}}}:\n      MS.Cg.{name}({', '.join(args)})"
cases = []
for o in ORDER:
    if o == "Var":
        cases.append("""    case Bk.Term.Var{+p0}:
      %MS.lift_eq(es, d, p0) :
        {Ev.Term.shift(_, k, d) == Ev.Term.lift(Env.shift(es, k, 0n), d, p0) : Bk.Term}
      %MS.lift_eq(Env.shift(es, k, 0n), d, p0) :
        {Ev.Term.shift(Ev.Term.lift.at(Nat.is_lt(p0, d), p0, Ev.Term.shift(Ev.Env.sub(es, Nat.sub(p0, d)), d, 0n)), k, d) == _ : Bk.Term}
      shift_subst.var(Nat.is_lt(p0, d), es, d, p0, k, {==}, Equal.sym(Bool, Nat.is_lt(p0, Nat.add(d, Env.len(es))), True{}, h))""")
    elif o in LEAVES:
        cases.append(f"    case Bk.Term.{o}:\n      {{==}}")
    else:
        cases.append(case(o, dict(FORMS)[o]))
HEAD = """import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ./subst.bend as S
import ./meta_subst.bend as MS

# The kernel's substitution: a list of terms under one more binder
# ================================================================
#
# What a substitution of terms that were moved up is (shift_subst), and so what a body under
# a binder is when the binder's own variable is put in for itself (subst_var). The cases of
# the term forms are made by a script from a table of the forms.

# Lists of terms
# --------------

def Env.len(es: List<&2, Bk.Term>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Env.len(rest)

# each term of es with each variable from c on moved up by k
def Env.shift(es: List<&2, Bk.Term>, +k: Nat, +c: Nat) -> List<&2, Bk.Term>:
  match es:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Ev.Term.shift(x, k, c), Env.shift(rest, k, c)}

# moved terms are as many
def len_shift(es: List<&2, Bk.Term>, +k: Nat, +c: Nat) -> {Env.len(es) == Env.len(Env.shift(es, k, c)) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Env.len(rest), Env.len(Env.shift(rest, k, c)), len_shift(rest, k, c))

# Variables
# ---------

# i is below d + n and not below d: what is left of i without d is below n
def sub_lt(i: Nat, d: Nat, -n: Nat, h: {False{} == Nat.is_lt(i, d) : Bool}, g: {True{} == Nat.is_lt(i, Nat.add(d, n)) : Bool}) -> {True{} == Nat.is_lt(Nat.sub(i, d), n) : Bool}:
  match i d:
    case 0n 0n:
      g
    case 0n 1n+dp:
      K.ff({True{} == Nat.is_lt(Nat.sub(0n, 1n+dp), n) : Bool}, h)
    case 1n+ip 0n:
      g
    case 1n+ip 1n+dp:
      sub_lt(ip, dp, n, h, g)

# the term of a variable that es has a term for, in the terms moved up
def sub_shift(es: List<&2, Bk.Term>, j: Nat, +k: Nat, +c: Nat, h: {True{} == Nat.is_lt(j, Env.len(es)) : Bool}) -> {Ev.Term.shift(Ev.Env.sub(es, j), k, c) == Ev.Env.sub(Env.shift(es, k, c), j) : Bk.Term}:
  match es j:
    case Nil{} 0n:
      K.ft({Ev.Term.shift(Ev.Env.sub(Nil{}, 0n), k, c) == Ev.Env.sub(Env.shift(Nil{}, k, c), 0n) : Bk.Term}, h)
    case Nil{} 1n+p:
      K.ft({Ev.Term.shift(Ev.Env.sub(Nil{}, 1n+p), k, c) == Ev.Env.sub(Env.shift(Nil{}, k, c), 1n+p) : Bk.Term}, h)
    case Con{x, rest} 0n:
      {==}
    case Con{x, rest} 1n+p:
      sub_shift(rest, p, k, c, h)

def shift_subst.var(lt: Bool, +es: List<&2, Bk.Term>, +d: Nat, +i: Nat, +k: Nat, +hl: {lt == Nat.is_lt(i, d) : Bool}, hc: {True{} == Nat.is_lt(i, Nat.add(d, Env.len(es))) : Bool}) -> {Ev.Term.shift(Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(es, Nat.sub(i, d)), d, 0n)), k, d) == Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(Env.shift(es, k, 0n), Nat.sub(i, d)), d, 0n)) : Bk.Term}:
  match lt:
    case True{}:
      %hl :
        {Bk.Term.Var{Ev.Term.shift.at(_, i, k)} == Bk.Term.Var{i} : Bk.Term}
      {==}
    case False{}:
      %sub_shift(es, Nat.sub(i, d), k, 0n, sub_lt(i, d, Env.len(es), hl, hc)) :
        {Ev.Term.shift(Ev.Term.shift(Ev.Env.sub(es, Nat.sub(i, d)), d, 0n), k, d) == Ev.Term.shift(_, d, 0n) : Bk.Term}
      MS.shift_shift(Ev.Env.sub(es, Nat.sub(i, d)), d, 0n, k, 0n)

# Laws
# ----

# the shift, from under its d binders on, of a substitution that leaves no variable of the
# term free is the substitution of the shifted terms (Lean: ren_sub, for a closed term)
def shift_subst(+t: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat, +k: Nat, +h: {Th.Term.is_closed(t, Nat.add(d, Env.len(es))) == True{} : Bool}) -> {Ev.Term.shift(Ev.Term.subst(t, es, d), k, d) == Ev.Term.subst(t, Env.shift(es, k, 0n), d) : Bk.Term}:
  match t:
"""
TAIL = """
# a term with the terms es put in under 1 + d binders is the term with the variable 0 put in
# for itself, and es moved up by one, under d binders: for a term that es leaves no variable
# of free
def subst_var(+t: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat, +h: {Th.Term.is_closed(t, Nat.add(1n+d, Env.len(es))) == True{} : Bool}) -> {Ev.Term.subst(t, es, 1n+d) == Ev.Term.subst(t, Con{Bk.Term.Var{0n}, Env.shift(es, 1n, 0n)}, d) : Bk.Term}:
  %Equal.sym(Bk.Term, Ev.Term.subst(t, Con{Bk.Term.Var{0n}, Env.shift(es, 1n, 0n)}, d), Ev.Term.subst(Ev.Term.subst(t, Env.shift(es, 1n, 0n), 1n+d), Con{Bk.Term.Var{0n}, Nil{}}, d), S.subst_inst.at(t, Env.shift(es, 1n, 0n), Bk.Term.Var{0n}, d)) :
    {Ev.Term.subst(t, es, 1n+d) == _ : Bk.Term}
  %shift_subst(t, es, 1n+d, 1n, h) :
    {Ev.Term.subst(t, es, 1n+d) == Ev.Term.subst(_, Con{Bk.Term.Var{0n}, Nil{}}, d) : Bk.Term}
  MS.pick_inst.at(Ev.Term.subst(t, es, 1n+d), d)
"""
open(PATH, "w").write(HEAD + "\n".join(cases) + "\n" + TAIL)

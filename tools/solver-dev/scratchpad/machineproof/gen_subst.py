#!/usr/bin/env python3
# Makes src/Theory/proofs/subst.bend: the Nat lemmas and the Var cases are written by hand
# (HEAD), and each induction on a term comes from the table of the constructors (CTORS).
import sys

# name, fields: None = no term (a quantity, a name), else how many binders the field is under
CTORS = [
    ("Ref", [None]),
    ("Ann", [0, 0]),
    ("Let", [None, 0, 1]),
    ("Typ", [0]),
    ("Min", [0, 0]),
    ("All", [None, 0, 1]),
    ("Lam", [None, 1]),
    ("App", [None, 0, 0]),
    ("Sig", [None, 0, 1]),
    ("Tup", [None, 0, 0]),
    ("Prj", [0]),
    ("Enu", [None]),
    ("Lab", [None]),
    ("Mat", [None, 0, 0]),
    ("Efq", []),
    ("Eql", [0, 0, 0]),
    ("Rfl", []),
    ("Rwt", [0, 2, 0]),
]

def up(n, d):
    return d if n == 0 else f"{n}n+{d}"

# an induction on the term t for a lemma {left(t) == right(t)}: left computes to the
# constructor of the lefts of the fields, and each rewrite turns one right into a left.
# call(p, n): the lemma on the field p under n more binders; whole: the left side of the goal
def induct(name, sig, var_case, left, right, call, whole):
    out = [f"def {name}({sig}:", "  match t:", "    case Bk.Term.Var{p1}:", f"      {var_case}"]
    for c, fields in CTORS:
        ps = [f"p{i + 1}" for i in range(len(fields))]
        pat = "Bk.Term." + c + "{" + ", ".join(ps) + "}"
        out.append(f"    case {pat}:")
        done = list(ps)
        for i, n in enumerate(fields):
            if n is None:
                continue
            rest = [done[j] if j < i or fields[j] is None else right(ps[j], fields[j]) for j in range(len(ps))]
            rest[i] = "_"
            goal = "Bk.Term." + c + "{" + ", ".join(rest) + "}"
            out.append(f"      %{call(ps[i], n)} : {{{whole(pat)} == {goal} : Bk.Term}}")
            done[i] = left(ps[i], n)
        out.append("      {==}")
    return "\n".join(out)

HEAD = open(sys.argv[1]).read()

shift_zero = induct(
    "shift_zero",
    "+t: Bk.Term, +c: Nat) -> {t == Ev.Term.shift(t, 0n, c) : Bk.Term}",
    "shift_zero.at(Nat.is_lt(p1, c), p1)",
    lambda p, n: p,
    lambda p, n: f"Ev.Term.shift({p}, 0n, {up(n, 'c')})",
    lambda p, n: f"shift_zero({p}, {up(n, 'c')})",
    lambda pat: pat,
)

subst_nil = induct(
    "subst_nil",
    "+t: Bk.Term, +d: Nat) -> {t == Ev.Term.subst(t, Nil{}, d) : Bk.Term}",
    "lift_nil(d, p1)",
    lambda p, n: p,
    lambda p, n: f"Ev.Term.subst({p}, Nil{{}}, {up(n, 'd')})",
    lambda p, n: f"subst_nil({p}, {up(n, 'd')})",
    lambda pat: pat,
)

unshift = induct(
    "unshift",
    "+t: Bk.Term, +x: Bk.Term, +d: Nat, +c: Nat) -> {Ev.Term.shift(t, d, c) == Ev.Term.subst(Ev.Term.shift(t, 1n+d, c), Con{x, Nil{}}, Nat.add(c, d)) : Bk.Term}",
    "unshift.var(Nat.is_lt(p1, c), p1, x, d, c, {==})",
    lambda p, n: f"Ev.Term.shift({p}, d, {up(n, 'c')})",
    lambda p, n: f"Ev.Term.subst(Ev.Term.shift({p}, 1n+d, {up(n, 'c')}), Con{{x, Nil{{}}}}, Nat.add({up(n, 'c')}, d))",
    lambda p, n: f"unshift({p}, x, d, {up(n, 'c')})",
    lambda pat: f"Ev.Term.shift({pat}, d, c)",
)

subst_inst_at = induct(
    "subst_inst.at",
    "+t: Bk.Term, +e: List<&2, Bk.Term>, +x: Bk.Term, +d: Nat) -> {Ev.Term.subst(t, Con{x, e}, d) == Ev.Term.subst(Ev.Term.subst(t, e, 1n+d), Con{x, Nil{}}, d) : Bk.Term}",
    "subst_inst.var(Nat.is_lt(p1, 1n+d), d, p1, e, x, {==})",
    lambda p, n: f"Ev.Term.subst({p}, Con{{x, e}}, {up(n, 'd')})",
    lambda p, n: f"Ev.Term.subst(Ev.Term.subst({p}, e, 1n+{up(n, 'd')}), Con{{x, Nil{{}}}}, {up(n, 'd')})",
    lambda p, n: f"subst_inst.at({p}, e, x, {up(n, 'd')})",
    lambda pat: f"Ev.Term.subst({pat}, Con{{x, e}}, d)",
)

parts = HEAD.split("#@@ ")
text = parts[0]
for part in parts[1:]:
    key, body = part.split("\n", 1)
    text += {"shift_zero": shift_zero, "subst_nil": subst_nil, "unshift": unshift, "subst_inst_at": subst_inst_at}[key] + "\n" + body
sys.stdout.write(text)

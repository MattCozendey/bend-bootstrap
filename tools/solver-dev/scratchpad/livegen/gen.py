#!/usr/bin/env python3
# Generates src/Solver/Terms/proofs/live.bend. Usage: gen.py OUT [open defs, comma separated]
import sys

OUT = sys.argv[1]
out = []


def emit(s=""):
    out.append(s)


# the constructors of T.Tm: name, fields
CONS = [
    ("Var", ["vi"]), ("Ref", ["d"]), ("Out", ["k"]), ("Ann", ["x", "A"]), ("Let", ["q", "v", "f"]),
    ("Typ", ["q"]), ("Min", ["a", "b"]), ("All", ["q", "A", "B"]), ("Lam", ["q", "f"]),
    ("App", ["q", "f", "x"]), ("Sig", ["q", "A", "B"]), ("Tup", ["q", "a", "b"]), ("Prj", ["h"]),
    ("Enu", ["es"]), ("Lab", ["k"]), ("Mat", ["k", "h", "m"]), ("Efq", []), ("Eql", ["a", "b", "A"]),
    ("Rfl", []), ("Rwt", ["e", "P", "f"]),
]
# the fields that the live check reads as terms
READ = {
    "Ann": ["x"], "Let": ["v", "f"], "Min": ["a", "b"], "Lam": ["f"], "App": ["f", "x"],
    "Tup": ["a", "b"], "Prj": ["h"], "Mat": ["h", "m"], "Rwt": ["e", "f"],
}


def con(name, fields=None, suffix=""):
    fs = dict(CONS)[name] if fields is None else fields
    return "T.Tm.%s{%s}" % (name, ", ".join(f + suffix for f in fs))


def bcon(name):
    """the meaning of a constructor on its fields"""
    fs = dict(CONS)[name]
    m = {"Ref": "Bk.Term.Ref{Sh.Names.def(ns, d)}", "Out": "Bk.Term.Ref{k}",
         "Enu": "Bk.Term.Enu{Mn.Labels.back(ns, es)}", "Lab": "Bk.Term.Lab{Mn.Label.back(ns, k)}",
         "Var": "Bk.Term.Var{vi}"}
    if name in m:
        return m[name]
    parts = []
    for f in fs:
        if f == "q" and name != "Typ":
            parts.append("q")
        elif f == "k":
            parts.append("Mn.Label.back(ns, k)")
        else:
            parts.append("Mn.Tm.back(ns, %s)" % f)
    return "Bk.Term.%s{%s}" % (name, ", ".join(parts))


def p2(xs):
    if not xs:
        return "Unit"
    if len(xs) == 1:
        return xs[0]
    return "K.P2(%s, %s)" % (xs[0], p2(xs[1:]))


def rw(ind, lhs, typ, rhs, steps, final="{==}"):
    """rewrites of the right side: each step is (proof, old, new); (None, None, new) restates it"""
    cur = rhs
    for proof, old, new in steps:
        if proof is None:
            cur = new
            continue
        assert old in cur, "\nNOT FOUND: %s\nIN: %s" % (old, cur)
        emit("%s%%%s : {%s == %s : %s}" % (ind, proof, lhs, cur.replace(old, "_"), typ))
        cur = cur.replace(old, new)
    emit(ind + final)


PRE = "+ns: Sh.Names, +ds: List<&2, Bk.Def>, +ks: List<&2, T.Label>, +i: Nat"
ARG = "ns, ds, ks, i"
AG = lambda t: "Tm.Agrees(ns, ds, ks, i, %s)" % t
B = lambda t: "Mn.Tm.back(ns, %s)" % t
BL = lambda k: "Mn.Label.back(ns, %s)" % k
G = "Guard.back(ns, ds, g)"
PATH = "List<&2, Bool>"
TAGS = "List<&2, Maybe<&2, L.Piece>>"

exec(open(sys.argv[0].replace("gen.py", "parts.py")).read())

open(OUT, "w").write("\n".join(out) + "\n")

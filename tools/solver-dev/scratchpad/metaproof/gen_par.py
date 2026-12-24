import sys
from rules import *
def up(n, b): return n if b == 0 else f"{b}n+{n}"
out = [open(sys.argv[1]).read()]
# a copy of Th.Par that is Data
out.append("# a parallel step that can be used more than once: Th.Par, rule for rule, as Data\ntype Step<-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term> is Data:")
for r in RULES:
    out.append(f"  Step.{r[0]}{{" + ", ".join(f"{n}: {ty}" for n, ty in fields(r, "Step")) + "}")
out.append("\n# a step, kept\ndef Step.of(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>) -> Step<ds, t, u>:\n  match p:")
for r in RULES:
    args = [(f"Step.of(ds, {k.split(':')[1]}, {k.split(':')[2]}, {n})" if k.startswith("P:") else n) for n, k in r[1]] + ["et"] + (["eu"] if r[3] else [])
    out.append(f"    case Th.Par.{r[0]}{{{pat(r, False)}}}:\n      Step.{r[0]}{{{', '.join(args)}}}")
out.append("\n# a kept step, as a step\ndef Step.par(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, s: Step<ds, t, u>) -> Th.Par<ds, t, u>:\n  match s:")
for r in RULES:
    args = [(f"Step.par(ds, {k.split(':')[1]}, {k.split(':')[2]}, {n})" if k.startswith("P:") else n) for n, k in r[1]] + ["et"] + (["eu"] if r[3] else [])
    out.append(f"    case Step.{r[0]}{{{pat(r, False)}}}:\n      Th.Par.{r[0]}{{{', '.join(args)}}}")
out.append("\n" + open(sys.argv[2]).read())
L2 = "Th.Term.quan(Bk.Quan.Q2{})"; L0 = "Th.Term.quan(Bk.Quan.Q0{})"
def meet(name, sig, G):
    q = lambda a, b: f"Th.Term.qmin({a}, {b})"
    par = lambda eu: f"Th.Par.meet{{A, {G('a2')}, B, {G('b2')}, pa, pb, {{==}}, {eu}}}"
    goal = lambda a, b, l, ra, rb: f"{{{G(l)} == {q(ra, rb)} : Bk.Term}}"
    return f"""def meet.{name}(-ds: List<&2, Bk.Def>, +A: Bk.Term, +B: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, {sig}, pa: Th.Par<ds, A, {G('a2')}>, pb: Th.Par<ds, B, {G('b2')}>, v: QV<a2, b2>) -> Th.Par<ds, Bk.Term.Min{{A, B}}, {G(q('a2','b2'))}>:
  match v:
    case QV.l2{{ea}}:
      {par(f"(%ea : {{{G(q('_','b2'))} == {q(G('_'), G('b2'))} : Bk.Term}}; {{==}})")}
    case QV.r2{{eb}}:
      {par(f"(%eb : {{{G(q('a2','_'))} == {q(G('a2'), G('_'))} : Bk.Term}}; %qmin_r2(a2) : {{{G('_')} == {q(G('a2'), L2)} : Bk.Term}}; qmin_r2({G('a2')}))")}
    case QV.l0{{ea}}:
      {par(f"(%ea : {{{G(q('_','b2'))} == {q(G('_'), G('b2'))} : Bk.Term}}; %qmin_l0(b2) : {{{G('_')} == {q(L0, G('b2'))} : Bk.Term}}; qmin_l0({G('b2')}))")}
    case QV.r0{{eb}}:
      {par(f"(%eb : {{{G(q('a2','_'))} == {q(G('a2'), G('_'))} : Bk.Term}}; %qmin_r0(a2) : {{{G('_')} == {q(G('a2'), L0)} : Bk.Term}}; qmin_r0({G('a2')}))")}
    case QV.b1{{ea, eb}}:
      {par(f"(%ea : {{{G(q('_','b2'))} == {q(G('_'), G('b2'))} : Bk.Term}}; %eb : {{{G(q('Th.Term.quan(Bk.Quan.Q1{})','_'))} == {q('Th.Term.quan(Bk.Quan.Q1{})', G('_'))} : Bk.Term}}; {{==}})")}
    case QV.min{{e}}:
      %e : Th.Par<ds, Bk.Term.Min{{A, B}}, {G('_')}>
      Th.Par.min{{A, {G('a2')}, B, {G('b2')}, pa, pb, {{==}}, {{==}}}}
"""
# a map of both ends of a step: F on the source, G on the target, under b binders
def par_map(name, comment, sig, rest, F, G, fix, special):
    rec = lambda a, b, p, d: f"{name}(ds, {a}, {b}, {p}, {rest(d)})"
    o = [f"# {comment}", f"def {name}(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>, {sig}) -> Th.Par<ds, {F('t',0)}, {G('u',0)}>:", "  match p:"]
    for r in RULES:
        nm, fs, src, tgt = r
        o.append(f"    case Th.Par.{nm}{{{pat(r)}}}:")
        if nm in special: o.append(special[nm](rec)); continue
        args = []
        for n, k in fs:
            if k.startswith("P:"):
                _, a, b, d = k.split(":"); args.append(rec(a, b, n, int(d)))
            elif k[0] == "s" and k[1:].isdigit(): args.append(F(n, int(k[1:])))
            elif k[0] == "t" and k[1:].isdigit(): args.append(G(n, int(k[1:])))
            else: args.append(n)
        args.append(f"Equal.cong(Bk.Term, Bk.Term, s => {F('s',0)}, t, {src}, et)")
        if tgt:
            c = f"Equal.cong(Bk.Term, Bk.Term, s => {G('s',0)}, u, {tgt}, eu)"
            if nm in ("unlet", "beta"):
                f2, v2 = ("f2", "v2") if nm == "unlet" else ("f2", "x2")
                c = f"Equal.trans(Bk.Term, {G('u',0)}, {G(tgt,0)}, Ev.Term.inst({G(f2,1)}, {G(v2,0)}), {c}, {fix(f2, v2)})"
            args.append(c)
        o.append(f"      Th.Par.{nm}{{{', '.join(args)}}}")
    return "\n".join(o) + "\n"
SH = lambda t, b: f"Ev.Term.shift({t}, d, {up('c', b)})"
def delta(F, G, eq):
    return lambda rec: f"      %{eq} : Th.Par<ds, {F('t',0)}, _>\n      Th.Par.delta{{k, n, T, o, eg, ec, Equal.cong(Bk.Term, Bk.Term, s => {F('s',0)}, t, Bk.Term.Ref{{k}}, et)}}"
def meetc(F, G, name, params):
    return lambda rec: (f"      %Equal.sym(Bk.Term, t, Bk.Term.Min{{a, b}}, et) : Th.Par<ds, {F('_',0)}, {G('u',0)}>\n"
        f"      %Equal.sym(Bk.Term, u, Th.Term.qmin(a2, b2), eu) : Th.Par<ds, {F('Bk.Term.Min{a, b}',0)}, {G('_',0)}>\n"
        f"      meet.{name}(ds, {F('a',0)}, {F('b',0)}, a2, b2, {params}, {rec('a','a2','pa',0)}, {rec('b','b2','pb',0)}, QV.of(a2, b2))")
out.append(meet("shift", "+d: Nat, +c: Nat", lambda t: f"Ev.Term.shift({t}, d, c)"))
out.append(par_map("par_shift", "a step of two terms is a step of their shifts (Lean: par_ren)", "+d: Nat, +c: Nat", lambda b: f"d, {up('c', b)}", SH, SH,
    lambda f, v: f"MS.shift_inst({f}, {v}, d, c)",
    {"var": lambda rec: "      Th.Par.var{Ev.Term.shift.at(Nat.is_lt(i, c), i, d), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), t, Bk.Term.Var{i}, et), Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), u, Bk.Term.Var{i}, eu)}",
     "delta": delta(SH, SH, "Got.shift(u, Got.of(u, Ev.Book.get(ds, k), n, T, o, eg), d, c, ec)"),
     "meet": meetc(SH, SH, "shift", "d, c")}))
out.append(open(sys.argv[3]).read())
SU = lambda t, b: f"Ev.Term.subst({t}, en, {up('d', b)})"
SU2 = lambda t, b: f"Ev.Term.subst({t}, en2, {up('d', b)})"
out.append(meet("subst", "+en2: List<&2, Bk.Term>, +d: Nat", lambda t: f"Ev.Term.subst({t}, en2, d)"))
out.append(par_map("par_subst", "a step of two terms, and a step from each term of e to its term of e2, is a step of the substitutions (Lean: par_sub)",
    "+en: List<&2, Bk.Term>, +en2: List<&2, Bk.Term>, +pn: Steps<ds, en, en2>, +d: Nat", lambda b: f"en, en2, pn, {up('d', b)}", SU, SU2,
    lambda f, v: f"MS.inst_subst({f}, {v}, en2, d)",
    {"var": lambda rec: "      %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : Th.Par<ds, Ev.Term.subst(_, en, d), Ev.Term.subst(u, en2, d)>\n      %Equal.sym(Bk.Term, u, Bk.Term.Var{i}, eu) : Th.Par<ds, Ev.Term.lift(en, d, i), Ev.Term.subst(_, en2, d)>\n      Steps.lift(ds, en, en2, pn, d, i)",
     "delta": delta(SU, SU2, "Got.subst(u, Got.of(u, Ev.Book.get(ds, k), n, T, o, eg), en2, d, ec)"),
     "meet": meetc(SU, SU2, "subst", "en2, d")}))
out.append(open(sys.argv[4]).read())
open(sys.argv[5], "w").write("\n".join(out).rstrip("\n") + "\n")

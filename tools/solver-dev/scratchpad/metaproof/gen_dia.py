import sys, re
from rules import *
NAMES = sorted({n for r in RULES for n, _ in r[1]}, key=len, reverse=True)
def ren(s, pre): return re.sub(r"(?<![\w.])(%s)(?![\w{(])" % "|".join(NAMES + ["et", "eu"]), lambda m: pre + m.group(1), s)
def rpat(r, pre, rel): return ", ".join(("" if ty.startswith("Th.Par<") else "+") + pre + nm for nm, ty in fields(r, rel))
def head(r): return re.match(r"Bk\.Term\.(\w+)", r[2]).group(1)
T = "Bk.Term"; DS = "List<&2, Bk.Def>"
def cong(proj, ty, mine, theirs): return f"Equal.cong({T}, {ty}, s => {proj}(s), {theirs}, {mine}, Equal.sym({T}, {mine}, {theirs}, y_et))"
out = [open(sys.argv[1]).read()]
# inversions of a step from a known form
def inv(name, sig, mine, ret, rule, body):
    o = [f"def Inv.{name}(-ds: {DS}, {sig}, -u: {T}, p: Th.Par<ds, {mine}, u>) -> {ret}:", "  match p:"]
    for r in RULES:
        o.append(f"    case Th.Par.{r[0]}{{{rpat(r, 'y_', 'Th.Par')}}}:")
        o.append("      " + (body(ren(r[2], "y_")) if r[0] == rule else f"Empty.absurd({ret}, (%y_et : Is.{name}(_); Unit{{}} : Empty))"))
    return "\n".join(o) + "\n"
out.append(inv("lam", f"-q0: Bk.Quan, -g: {T}", "Bk.Term.Lam{q0, g}", "InvLam<ds, g, u>", "lam",
    lambda th: f"InvLam{{y_p, y_f2, (%{cong('Un.lam', T, 'Bk.Term.Lam{q0, g}', th)} : Th.Par<ds, _, y_f2>; y_pf), y_eu}}"))
out.append(inv("prj", f"-h: {T}", "Bk.Term.Prj{h}", "InvPrj<ds, h, u>", "prj",
    lambda th: f"InvPrj{{y_h2, (%{cong('Un.prj', T, 'Bk.Term.Prj{h}', th)} : Th.Par<ds, _, y_h2>; y_ph), y_eu}}"))
mt = "Bk.Term.Tup{r, a, b}"
out.append(inv("tup", f"-r: Bk.Quan, -a: {T}, -b: {T}", mt, "InvTup<ds, r, a, b, u>", "tup",
    lambda th: f"InvTup{{y_a2, y_b2, (%{cong('Un.tup.a', T, mt, th)} : Th.Par<ds, _, y_a2>; y_pa), (%{cong('Un.tup.b', T, mt, th)} : Th.Par<ds, _, y_b2>; y_pb), (%{cong('Un.tup.q', 'Bk.Quan', mt, th)} : {{u == Bk.Term.Tup{{_, y_a2, y_b2}} : {T}}}; y_eu)}}"))
mm = "Bk.Term.Mat{k, h, m}"
out.append(inv("mat", f"-k: {NAME}, -h: {T}, -m: {T}", mm, "InvMat<ds, k, h, m, u>", "mat",
    lambda th: f"InvMat{{y_h2, y_m2, (%{cong('Un.mat.h', T, mm, th)} : Th.Par<ds, _, y_h2>; y_ph), (%{cong('Un.mat.m', T, mm, th)} : Th.Par<ds, _, y_m2>; y_pm), (%{cong('Un.mat.k', NAME, mm, th)} : {{u == Bk.Term.Mat{{_, y_h2, y_m2}} : {T}}}; y_eu)}}"))
out.append(inv("lab", f"-k: {NAME}", "Bk.Term.Lab{k}", "{u == Bk.Term.Lab{k} : Bk.Term}", "lab",
    lambda th: f"(%{cong('Un.lab', NAME, 'Bk.Term.Lab{k}', th)} : {{u == Bk.Term.Lab{{_}} : {T}}}; y_eu)"))
out.append(open(sys.argv[2]).read())
# the cases of an application, and of a rewrite, by the rule of the step of one part
def bystep(sig, scrut, pre, var, goal, generic, special):
    o = [sig, f"  match {scrut}:"]
    for r in RULES:
        o.append(f"    case Step.{r[0]}{{{rpat(r, pre, 'Step')}}}:")
        src = ren(r[2], pre)
        if r[0] in special: o.append(special[r[0]](src, ren(r[3], pre) if r[3] else None)); continue
        o.append(f"      %Equal.sym({T}, {var}, {src}, {pre}et) : {goal('_')}\n      {generic}")
    return "\n".join(o) + "\n"
APP = lambda f2, DF: f"Th.Par.app{{q, {f2}, {DF}, x2, DX, ihf, ihx, {{==}}, {{==}}}}"
com = f"+ds: {DS}, +q: Bk.Quan"
G1 = lambda f2, d: f"Th.Par<ds, Bk.Term.App{{q, {f2}, x2}}, {d}>"
out.append(bystep(f"def Tri.prj({com}, +h2: {T}, -x: {T}, +x2: {T}, +DF: {T}, +DX: {T}, px: Step<ds, x, x2>, ihf: Th.Par<ds, Bk.Term.Prj{{h2}}, DF>, ihx: Th.Par<ds, x2, DX>) -> {G1('Bk.Term.Prj{h2}', 'Dev.prjx(q, DF, x, DX)')}:",
    "px", "z_", "x", lambda h: G1("Bk.Term.Prj{h2}", f"Dev.prjx(q, DF, {h}, DX)"), APP("Bk.Term.Prj{h2}", "DF"),
    {"tup": lambda s, t: f"      %Equal.sym({T}, x, {s}, z_et) : {G1('Bk.Term.Prj{h2}', 'Dev.prjx(q, DF, _, DX)')}\n      %Equal.sym({T}, x2, {t}, z_eu) : Th.Par<ds, Bk.Term.App{{q, Bk.Term.Prj{{h2}}, _}}, Dev.prj(q, DF, DX)>\n      Tri.split(ds, q, z_q, h2, z_a2, z_b2, DF, DX, Inv.prj(ds, h2, DF, ihf), Inv.tup(ds, z_q, z_a2, z_b2, DX, (%z_eu : Th.Par<ds, _, DX>; ihx)))"}))
out.append(bystep(f"def Tri.mat({com}, +k: {NAME}, +h2: {T}, +m2: {T}, -x: {T}, +x2: {T}, +DF: {T}, +DX: {T}, px: Step<ds, x, x2>, ihf: Th.Par<ds, Bk.Term.Mat{{k, h2, m2}}, DF>, ihx: Th.Par<ds, x2, DX>) -> {G1('Bk.Term.Mat{k, h2, m2}', 'Dev.mat(q, DF, x, DX)')}:",
    "px", "z_", "x", lambda h: G1("Bk.Term.Mat{k, h2, m2}", f"Dev.mat(q, DF, {h}, DX)"), APP("Bk.Term.Mat{k, h2, m2}", "DF"),
    {"lab": lambda s, t: f"      %Equal.sym({T}, x, {s}, z_et) : {G1('Bk.Term.Mat{k, h2, m2}', 'Dev.mat(q, DF, _, DX)')}\n      %Equal.sym({T}, x2, {t}, z_eu) : Th.Par<ds, Bk.Term.App{{q, Bk.Term.Mat{{k, h2, m2}}, _}}, Dev.case(q, z_k, DF)>\n      Tri.case(ds, q, z_k, k, h2, m2, DF, Inv.mat(ds, k, h2, m2, DF, ihf))"}))
def sub(kind, call):
    return lambda s, t: f"      %Equal.sym({T}, f, {s}, y_et) : {G1('f2', 'Dev.app(q, _, x, DF, DX)')}\n      %Equal.sym({T}, f2, {t}, y_eu) : Th.Par<ds, Bk.Term.App{{q, _, x2}}, {kind}>\n      {call(t)}"
out.append(bystep(f"def Tri.app({com}, -f: {T}, +f2: {T}, -x: {T}, +x2: {T}, +DF: {T}, +DX: {T}, pf: Step<ds, f, f2>, px: Step<ds, x, x2>, ihf: Th.Par<ds, f2, DF>, ihx: Th.Par<ds, x2, DX>) -> {G1('f2', 'Dev.app(q, f, x, DF, DX)')}:",
    "pf", "y_", "f", lambda h: G1("f2", f"Dev.app(q, {h}, x, DF, DX)"), APP("f2", "DF"),
    {"lam": sub("Dev.beta(q, DF, DX)", lambda t: f"Tri.beta(ds, q, y_p, y_f2, x2, DF, DX, Inv.lam(ds, y_p, y_f2, DF, (%y_eu : Th.Par<ds, _, DF>; ihf)), ihx)"),
     "prj": sub("Dev.prjx(q, DF, x, DX)", lambda t: f"Tri.prj(ds, q, y_h2, x, x2, DF, DX, px, (%y_eu : Th.Par<ds, _, DF>; ihf), ihx)"),
     "mat": sub("Dev.mat(q, DF, x, DX)", lambda t: f"Tri.mat(ds, q, y_k, y_h2, y_m2, x, x2, DF, DX, px, (%y_eu : Th.Par<ds, _, DF>; ihf), ihx)")}))
G2 = lambda e2, d: f"Th.Par<ds, Bk.Term.Rwt{{{e2}, P2, f2}}, {d}>"
out.append(bystep(f"def Tri.rwt(+ds: {DS}, -e: {T}, +e2: {T}, +P2: {T}, +f2: {T}, +De: {T}, +DP: {T}, +Df: {T}, pe: Step<ds, e, e2>, ihe: Th.Par<ds, e2, De>, ihP: Th.Par<ds, P2, DP>, ihf: Th.Par<ds, f2, Df>) -> {G2('e2', 'Dev.rwt(e, De, DP, Df)')}:",
    "pe", "y_", "e", lambda h: G2("e2", f"Dev.rwt({h}, De, DP, Df)"), "Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}",
    {"rfl": lambda s, t: f"      %Equal.sym({T}, e, {s}, y_et) : {G2('e2', 'Dev.rwt(_, De, DP, Df)')}\n      %Equal.sym({T}, e2, {t}, y_eu) : Th.Par<ds, Bk.Term.Rwt{{_, P2, f2}}, Df>\n      Th.Par.cast{{P2, f2, ihf, {{==}}}}"}))
# the triangle
D = lambda x: f"dev(ds, {x})"
def ih(r, a):
    for n, k in r[1]:
        if k.startswith("P:") and k.split(":")[1] == a: return f"tri(ds, {a}, {k.split(':')[2]}, {n})"
def simple(c, parts, q=""):  # a congruence rule: the same rule on the developed parts
    return lambda r: f"Th.Par.{c}{{{q}" + ", ".join(f"{p}2, {D(p)}" for p in parts) + ", " + ", ".join(ih(r, p) for p in parts) + ", {==}, {==}}"
LAB = "Bk.Term.Lab{%s}"
BODY = {
 "var": lambda r: "Th.Par.var{i, {==}, {==}}",
 "ref": lambda r: "Tri.ref(ds, Ev.Book.get(ds, k), k, {==})",
 "ann": lambda r: f"Th.Par.unann{{x2, T2, {ih(r,'x')}, {{==}}}}",
 "lett": lambda r: f"Th.Par.unlet{{q, v2, {D('v')}, f2, {D('f')}, {ih(r,'v')}, {ih(r,'f')}, {{==}}, {{==}}}}",
 "typ": simple("typ", ["q"]), "min": lambda r: f"Th.Par.meet{{a2, {D('a')}, b2, {D('b')}, {ih(r,'a')}, {ih(r,'b')}, {{==}}, {{==}}}}",
 "all": simple("all", ["A","B"], "q, "), "sig": simple("sig", ["A","B"], "q, "), "tup": simple("tup", ["a","b"], "q, "),
 "prj": simple("prj", ["h"]), "mat": simple("mat", ["h","m"], "k, "), "eql": simple("eql", ["a","b","T"]),
 "lam": lambda r: f"Th.Par.lam{{p, Th.Quan.lin(q), f2, {D('f')}, {ih(r,'f')}, Tri.lams(p, q, ep), {{==}}, {{==}}}}",
 "app": lambda r: f"Tri.app(ds, q, f, f2, x, x2, {D('f')}, {D('x')}, pf, px, {ih(r,'f')}, {ih(r,'x')})",
 "enu": lambda r: "Th.Par.enu{ks, {==}, {==}}", "lab": lambda r: "Th.Par.lab{k, {==}, {==}}",
 "efq": lambda r: "Th.Par.efq{{==}, {==}}", "rfl": lambda r: "Th.Par.rfl{{==}, {==}}",
 "rwt": lambda r: f"Tri.rwt(ds, e, e2, P2, f2, {D('e')}, {D('P')}, {D('f')}, pe, {ih(r,'e')}, {ih(r,'P')}, {ih(r,'f')})",
 "delta": lambda r: f"%Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, k), Some{{Bk.Def{{n, T, u, o}}}}, eg) : Th.Par<ds, u, Dev.ref(_, k)>\n      %Equal.sym(Bool, Th.Term.is_closed(u, 0n), True{{}}, ec) : Th.Par<ds, u, Dev.if(_, u, Bk.Term.Ref{{k}})>\n      Tri.same(ds, u, MP.Got.of(u, Ev.Book.get(ds, k), n, T, o, eg))",
 "unann": lambda r: ih(r, "x"),
 "unlet": lambda r: f"MP.par_inst(ds, f2, {D('f')}, v2, {D('v')}, {ih(r,'f')}, {ih(r,'v')})",
 "beta": lambda r: f"MP.par_inst(ds, f2, {D('f')}, x2, {D('x')}, {ih(r,'f')}, {ih(r,'x')})",
 "split": lambda r: f"Th.Par.app{{q, Bk.Term.App{{Ev.Quan.fld(r, q), h2, a2}}, Bk.Term.App{{Ev.Quan.fld(r, q), {D('h')}, {D('a')}}}, b2, {D('b')}, Th.Par.app{{Ev.Quan.fld(r, q), h2, {D('h')}, a2, {D('a')}, {ih(r,'h')}, {ih(r,'a')}, {{==}}, {{==}}}}, {ih(r,'b')}, {{==}}, {{==}}}}",
 "hit": lambda r: f"%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{{}}, Pk.name.refl(k)) : Th.Par<ds, u, Dev.if(_, {D('h')}, Bk.Term.App{{q, {D('m')}, Bk.Term.Lab{{k}}}})>\n      {ih(r,'h')}",
 "miss": lambda r: f"%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{{}}, ne) : Th.Par<ds, Bk.Term.App{{q, m2, Bk.Term.Lab{{j}}}}, Dev.if(_, {D('h')}, Bk.Term.App{{q, {D('m')}, Bk.Term.Lab{{j}}}})>\n      Th.Par.app{{q, m2, {D('m')}, Bk.Term.Lab{{j}}, Bk.Term.Lab{{j}}, {ih(r,'m')}, Th.Par.lab{{j, {{==}}, {{==}}}}, {{==}}, {{==}}}}",
 "cast": lambda r: ih(r, "f"),
 "meet": lambda r: f"qmin_par(ds, a2, {D('a')}, b2, {D('b')}, {ih(r,'a')}, {ih(r,'b')}, MP.QV.of(a2, b2))",
}
o = ["# Takahashi: the development of t is a step from each term that t steps to (Lean: triangle)",
     f"def tri(+ds: {DS}, -t: {T}, -u: {T}, s: Step<ds, t, u>) -> Th.Par<ds, u, dev(ds, t)>:", "  match s:"]
for r in RULES:
    o.append(f"    case Step.{r[0]}{{{rpat(r, '', 'Step')}}}:")
    o.append(f"      %Equal.sym({T}, t, {r[2]}, et) : Th.Par<ds, u, dev(ds, _)>")
    if r[3]: o.append(f"      %Equal.sym({T}, u, {r[3]}, eu) : Th.Par<ds, _, dev(ds, {r[2]})>")
    o.append("      " + BODY[r[0]](r))
out.append("\n".join(o).replace("Step<", "MP.Step<").replace("Step.", "MP.Step.") + "\n")
out.append(open(sys.argv[3]).read())
s = "\n".join(out)
s = re.sub(r"(?<![\w.])Step([<.])", r"MP.Step\1", s)
open(sys.argv[4], "w").write(s.rstrip("\n") + "\n")

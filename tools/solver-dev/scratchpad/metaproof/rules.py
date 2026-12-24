# the rules of Th.Par as a table: (name, fields, source form, target form or None)
# field kinds: n nat, k name, ks names, q quan, b bool, sN source-side term under N binders,
# tN target-side term, P:a:b:N a step from a to b under N binders, E:<type> another equation
import re
NAME = "List<&2, Word(8n)>"
TY = {"n":"Nat","k":NAME,"ks":f"List<&2, {NAME}>","q":"Bk.Quan","b":"Bool"}
FORMS = ["Var","Ref","Ann","Let","Typ","Min","All","Lam","App","Sig","Tup","Prj","Enu","Lab","Mat","Efq","Eql","Rfl","Rwt"]
def tx(s):
    s = re.sub(r"\b(%s)\{" % "|".join(FORMS), r"Bk.Term.\1{", s)
    return s.replace("inst(", "Ev.Term.inst(").replace("qmin(", "Th.Term.qmin(").replace("fld(", "Ev.Quan.fld(")
def R(name, fields, src, tgt):
    fs = []
    for f in fields.split(";"):
        f = f.strip()
        if not f: continue
        nm, kind = f.split("=", 1)
        fs.append((nm.strip(), kind.strip()))
    return (name, fs, tx(src), tx(tgt) if tgt else None)
def two(c, x, y, extra="", b=0, q=""):  # a congruence rule of two parts, the second under b binders
    return R(c[0], f"{q}{x}=s0; {x}2=t0; {y}=s{b}; {y}2=t{b}; p{x}=P:{x}:{x}2:0; p{y}=P:{y}:{y}2:{b}" + extra, c[1], c[2])
RULES = [
 R("var", "i=n", "Var{i}", "Var{i}"),
 R("ref", "k=k", "Ref{k}", "Ref{k}"),
 two(("ann","Ann{x, T}","Ann{x2, T2}"), "x", "T"),
 two(("lett","Let{q, v, f}","Let{q, v2, f2}"), "v", "f", b=1, q="q=q; "),
 R("typ", "q=s0; q2=t0; pq=P:q:q2:0", "Typ{q}", "Typ{q2}"),
 two(("min","Min{a, b}","Min{a2, b2}"), "a", "b"),
 two(("all","All{q, A, B}","All{q, A2, B2}"), "A", "B", b=1, q="q=q; "),
 R("lam", "q=q; p=q; f=s1; f2=t1; pf=P:f:f2:1; ep=E:{Th.Quan.lams_as(p, q) == True{} : Bool}", "Lam{q, f}", "Lam{p, f2}"),
 two(("app","App{q, f, x}","App{q, f2, x2}"), "f", "x", q="q=q; "),
 two(("sig","Sig{q, A, B}","Sig{q, A2, B2}"), "A", "B", b=1, q="q=q; "),
 two(("tup","Tup{q, a, b}","Tup{q, a2, b2}"), "a", "b", q="q=q; "),
 R("prj", "h=s0; h2=t0; ph=P:h:h2:0", "Prj{h}", "Prj{h2}"),
 R("enu", "ks=ks", "Enu{ks}", "Enu{ks}"),
 R("lab", "k=k", "Lab{k}", "Lab{k}"),
 two(("mat","Mat{k, h, m}","Mat{k, h2, m2}"), "h", "m", q="k=k; "),
 R("efq", "", "Efq{}", "Efq{}"),
 R("eql", "a=s0; a2=t0; b=s0; b2=t0; T=s0; T2=t0; pa=P:a:a2:0; pb=P:b:b2:0; pT=P:T:T2:0", "Eql{a, b, T}", "Eql{a2, b2, T2}"),
 R("rfl", "", "Rfl{}", "Rfl{}"),
 R("rwt", "e=s0; e2=t0; P=s2; P2=t2; f=s0; f2=t0; pe=P:e:e2:0; pP=P:P:P2:2; pf=P:f:f2:0", "Rwt{e, P, f}", "Rwt{e2, P2, f2}"),
 R("delta", "k=k; n=k; T=s0; o=b; eg=E:{Ev.Book.get(ds, k) == Some{Bk.Def{n, T, u, o}} : Maybe<Bk.Def>}; ec=E:{Th.Term.is_closed(u, 0n) == True{} : Bool}", "Ref{k}", None),
 R("unann", "x=s0; T=s0; px=P:x:u:0", "Ann{x, T}", None),
 R("unlet", "q=q; v=s0; v2=t0; f=s1; f2=t1; pv=P:v:v2:0; pf=P:f:f2:1", "Let{q, v, f}", "inst(f2, v2)"),
 R("beta", "q=q; p=q; f=s1; f2=t1; x=s0; x2=t0; pf=P:f:f2:1; px=P:x:x2:0", "App{q, Lam{p, f}, x}", "inst(f2, x2)"),
 R("split", "q=q; r=q; h=s0; h2=t0; a=s0; a2=t0; b=s0; b2=t0; ph=P:h:h2:0; pa=P:a:a2:0; pb=P:b:b2:0", "App{q, Prj{h}, Tup{r, a, b}}", "App{q, App{fld(r, q), h2, a2}, b2}"),
 R("hit", "q=q; k=k; h=s0; m=s0; ph=P:h:u:0", "App{q, Mat{k, h, m}, Lab{k}}", None),
 R("miss", "q=q; j=k; k=k; h=s0; m=s0; m2=t0; pm=P:m:m2:0; ne=E:{Sd.Name.is_eq(j, k) == False{} : Bool}", "App{q, Mat{k, h, m}, Lab{j}}", "App{q, m2, Lab{j}}"),
 R("cast", "P=s2; f=s0; pf=P:f:u:0", "Rwt{Rfl{}, P, f}", None),
 R("meet", "a=s0; a2=t0; b=s0; b2=t0; pa=P:a:a2:0; pb=P:b:b2:0", "Min{a, b}", "qmin(a2, b2)"),
]
def fty(kind, rel):
    if kind in TY: return TY[kind]
    if kind[0] in "st" and kind[1:].isdigit(): return "Bk.Term"
    if kind.startswith("P:"):
        _, a, b, _ = kind.split(":"); return f"{rel}<ds, {a}, {b}>"
    return kind[2:]
def fields(r, rel):  # each field with its type, and the equations of the two ends
    name, fs, src, tgt = r
    out = [(nm, fty(k, rel)) for nm, k in fs] + [("et", f"{{t == {src} : Bk.Term}}")]
    if tgt: out.append(("eu", f"{{u == {tgt} : Bk.Term}}"))
    return out
def pat(r, plus=True):
    return ", ".join(("+" if plus and not ty.startswith("Th.Par<") else "") + nm for nm, ty in fields(r, "Th.Par"))

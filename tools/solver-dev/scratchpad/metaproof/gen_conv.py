import sys
NAME = "List<&2, Word(8n)>"
# form, fields in order: (name, kind) with kind q quan, k name, t term part
F = [("Ann","x:t T:t"),("Let","q:q v:t f:t"),("Typ","q:t"),("Min","a:t b:t"),("All","q:q A:t B:t"),("Lam","q:q f:t"),("App","q:q f:t x:t"),
     ("Sig","q:q A:t B:t"),("Tup","q:q a:t b:t"),("Prj","h:t"),("Mat","k:k h:t m:t"),("Eql","a:t b:t T:t"),("Rwt","e:t P:t f:t")]
TY = {"q":"Bk.Quan","k":NAME}
out = [open(sys.argv[1]).read()]
for form, fs in F:
    fs = [f.split(":") for f in fs.split()]
    parts = [n for n,k in fs if k=="t"]
    nt = [(n,k) for n,k in fs if k!="t"]
    lo = form.lower()
    nm = lambda p: ("q0" if p=="q" and form=="Typ" else p)
    def mk(vals): return f"Bk.Term.{form}{{" + ", ".join(vals[n] if k=="t" else n for n,k in fs) + "}"
    sig = ["-ds: List<&2, Bk.Def>"] + [f"+{n}: {TY[k]}" for n,k in nt] + [f"+{p}1: Bk.Term" for p in parts] + [f"+{p}2: Bk.Term" for p in parts] + [f"c{p}: Th.Conv<ds, {p}1, {p}2>" for p in parts]
    def chain(side, run):
        cur = {p: f"{p}{side}" for p in parts}; acc = None
        for p in parts:
            others = [cur[n] if k=="t" else n for n,k in fs if n != p]
            before = mk(cur); cur2 = dict(cur); cur2[p] = f"m{p}"
            step = f"Ps.{lo}_{p}(ds, {', '.join(others + [cur[p], 'm'+p, run+p, cur[p]])}, {{==}})"
            acc = step if acc is None else f"P.trans(ds, {start}, {before}, {mk(cur2)}, {acc}, {step})"
            if p == parts[0]: start = before
            cur = cur2
        return acc
    out.append(f"def conv_{lo}({', '.join(sig)}) -> Th.Conv<ds, {mk({p: p+'1' for p in parts})}, {mk({p: p+'2' for p in parts})}>:")
    out.append(f"  match {' '.join('c'+p for p in parts)}:")
    out.append("    case " + " ".join(f"Th.Conv{{+m{p}, l{p}, r{p}}}" for p in parts) + ":")
    out.append(f"      Th.Conv{{{mk({p: 'm'+p for p in parts})}, {chain('1','l')}, {chain('2','r')}}}\n")
open(sys.argv[2], "w").write("\n".join(out).rstrip("\n") + "\n")

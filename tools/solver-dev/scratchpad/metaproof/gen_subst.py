# makes src/Theory/proofs/meta_subst.bend: the head, then each law with its cases by term form
import sys
FORMS = [  # name, fields: q quan, k name, ks names, n nat, t0/t1/t2 term under 0/1/2 binders
 ("Var","n"),("Ref","k"),("Ann","t0 t0"),("Let","q t0 t1"),("Typ","t0"),("Min","t0 t0"),("All","q t0 t1"),
 ("Lam","q t1"),("App","q t0 t0"),("Sig","q t0 t1"),("Tup","q t0 t0"),("Prj","t0"),("Enu","ks"),("Lab","k"),
 ("Mat","k t0 t0"),("Efq",""),("Eql","t0 t0 t0"),("Rfl",""),("Rwt","t0 t2 t0")]
FORMS = [(n, f.split()) for n, f in FORMS]
TY = {"q":"Bk.Quan","k":"List<&2, Word(8n)>","ks":"List<&2, List<&2, Word(8n)>>","n":"Nat"}
def up(n, b): return n if b == 0 else f"{b}n+{n}"
def SH(t,d,c): return f"Ev.Term.shift({t}, {d}, {c})"
def SU(t,e,d): return f"Ev.Term.subst({t}, {e}, {d})"
def ADD(a,b): return f"Nat.add({a}, {b})"
def one(x): return f"Con{{{x}, Nil{{}}}}"
def cong_defs():
    out = ["# Term forms\n# ----------\n"]
    for name, fs in FORMS:
        ts = [i for i,f in enumerate(fs) if f[0]=="t"]
        if not ts: continue
        ps = []; l=[]; r=[]
        for i,f in enumerate(fs):
            if f[0]=="t": ps += [f"-a{i}: Bk.Term", f"-b{i}: Bk.Term"]; l.append(f"a{i}"); r.append(f"b{i}")
            else: ps.append(f"-p{i}: {TY[f]}"); l.append(f"p{i}"); r.append(f"p{i}")
        ps += [f"e{i}: {{a{i} == b{i} : Bk.Term}}" for i in ts]
        L = f"Bk.Term.{name}{{{', '.join(l)}}}"
        out.append(f"def Cg.{name}({', '.join(ps)}) -> {{{L} == Bk.Term.{name}{{{', '.join(r)}}} : Bk.Term}}:")
        cur = list(r)
        for i in ts:
            m = list(cur); m[i] = "_"; cur[i] = f"a{i}"
            out.append(f"  %e{i} : {{{L} == Bk.Term.{name}{{{', '.join(m)}}} : Bk.Term}}")
        out.append("  {==}\n")
    return "\n".join(out)
# a law by induction on the term: params (name, type), bump: the param that goes up under a binder,
# lhs/rhs: (t, P) -> text, var: P -> body of the case of a variable p0, hyp: closedness hypothesis
def law(name, comment, params, bump, lhs, rhs, var, hyp=None):
    P0 = {p: p for p,_ in params}
    def at(b): 
        P = dict(P0); P[bump] = up(P0[bump], b); return P
    sig = ", ".join(["+t: Bk.Term"] + [f"+{p}: {ty}" for p,ty in params] + (["+h: {" + hyp("t", P0) + " == True{} : Bool}"] if hyp else []))
    out = [f"# {comment}", f"def {name}({sig}) -> {{{lhs('t', P0)} == {rhs('t', P0)} : Bk.Term}}:", "  match t:"]
    for fname, fs in FORMS:
        pat = ", ".join(f"+p{i}" for i in range(len(fs)))
        out.append(f"    case Bk.Term.{fname}{{{pat}}}:")
        ts = [i for i,f in enumerate(fs) if f[0]=="t"]
        if fname == "Var": out.append(var(P0)); continue
        if not ts: out.append("      {==}"); continue
        args = []; ihs = []
        cl = [hyp(f"p{i}", at(int(fs[i][1]))) for i in ts] if hyp else []
        for n_, i in enumerate(ts):
            P = at(int(fs[i][1]))
            args += [lhs(f"p{i}", P), rhs(f"p{i}", P)]
            call = [f"p{i}"] + [P[p] for p,_ in params]
            if hyp:
                if len(ts) == 1: hh = "h"
                elif len(ts) == 2: hh = f"K.and.{'lr'[n_]}({cl[0]}, {cl[1]}, h)"
                else:
                    ab = f"Bool.and({cl[0]}, {cl[1]})"
                    hh = f"K.and.r({ab}, {cl[2]}, h)" if n_ == 2 else f"K.and.{'lr'[n_]}({cl[0]}, {cl[1]}, K.and.l({ab}, {cl[2]}, h))"
                call.append(hh)
            ihs.append(f"{name}({', '.join(call)})")
        nt = [f"p{i}" for i,f in enumerate(fs) if f[0]!="t"]
        # the cong lemma takes the fields in order: a non-term field once, a term field twice
        ordered = []
        it = iter(range(len(ts)))
        for i,f in enumerate(fs):
            if f[0]=="t":
                n_ = next(it); ordered += [args[2*n_], args[2*n_+1]]
            else: ordered.append(f"p{i}")
        out.append(f"      Cg.{fname}({', '.join(ordered + ihs)})")
    return "\n".join(out) + "\n"
N="Nat"; E="List<&2, Bk.Term>"; T="Bk.Term"
CL = lambda t,P: f"Th.Term.is_closed({t}, {P['n']})"
laws = []
laws.append(law("closed_shift", "a term that is closed under n binders has no variable that a shift from n or above moves",
  [("n",N),("d",N),("c",N)], "n", lambda t,P: t, lambda t,P: SH(t,P['d'],ADD(P['n'],P['c'])),
  lambda P: "      %S.lt_add(p0, n, c, Equal.sym(Bool, Nat.is_lt(p0, n), True{}, h)) :\n        {Bk.Term.Var{p0} == Bk.Term.Var{Ev.Term.shift.at(_, p0, d)} : Bk.Term}\n      {==}", CL))
laws.append(law("closed_subst", "a term that is closed under n binders is its own substitution under n binders or more (Lean: Closed)",
  [("n",N),("e",E),("c",N)], "n", lambda t,P: t, lambda t,P: SU(t,P['e'],ADD(P['n'],P['c'])),
  lambda P: "      S.lift_lt(e, Nat.add(n, c), p0, S.lt_add(p0, n, c, Equal.sym(Bool, Nat.is_lt(p0, n), True{}, h)))", CL))
laws.append(law("shift_shift", "two shifts in the other order: the one from the higher place goes up by what the lower one adds (Lean: ren_ren)",
  [("k",N),("b",N),("d",N),("c",N)], "b",
  lambda t,P: SH(SH(t,P['k'],P['b']), P['d'], ADD(ADD(P['b'],P['c']),P['k'])),
  lambda t,P: SH(SH(t,P['d'],ADD(P['b'],P['c'])), P['k'], P['b']),
  lambda P: "      shift_shift.var(Nat.is_lt(p0, b), p0, k, b, d, c, {==})"))
laws.append(law("shift_merge", "a shift from a place inside what a shift from b has moved is one shift from b (Lean: ren_ren)",
  [("c",N),("d",N),("b",N),("k",N)], "b",
  lambda t,P: SH(SH(t,ADD(P['c'],P['d']),P['b']), P['k'], ADD(P['b'],P['c'])),
  lambda t,P: SH(t, ADD(ADD(P['c'],P['d']),P['k']), P['b']),
  lambda P: "      shift_merge.var(Nat.is_lt(p0, b), p0, b, c, d, k, {==})"))
laws.append(law("subst_shift", "a substitution under the binders that a shift has made room for is the shift of the substitution (Lean: sub_ren, ren_sub)",
  [("k",N),("c",N),("e",E),("d",N)], "c",
  lambda t,P: SU(SH(t,P['k'],P['c']), P['e'], ADD(ADD(P['c'],P['d']),P['k'])),
  lambda t,P: SH(SU(t,P['e'],ADD(P['c'],P['d'])), P['k'], P['c']),
  lambda P: "      subst_shift.var(Nat.is_lt(p0, c), p0, k, c, e, d, {==})"))
laws.append(law("unshift_at", "a term that went up by 1 + k + d from b on, with one term put in under b + k binders, is the term that went up by k + d",
  [("k",N),("d",N),("b",N),("x",T)], "b",
  lambda t,P: SH(t, ADD(P['k'],P['d']), P['b']),
  lambda t,P: SU(SH(t, "1n+"+ADD(P['k'],P['d']), P['b']), one(P['x']), ADD(P['b'],P['k'])),
  lambda P: "      unshift_at.var(Nat.is_lt(p0, b), p0, k, d, b, x, {==})"))
laws.append(law("shift_inst.at", "the shift of an instance, under k binders",
  [("v",T),("k",N),("d",N),("c",N)], "k",
  lambda t,P: SH(SU(t,one(P['v']),P['k']), P['d'], ADD(P['k'],P['c'])),
  lambda t,P: SU(SH(t,P['d'],"1n+"+ADD(P['k'],P['c'])), one(SH(P['v'],P['d'],P['c'])), P['k']),
  lambda P: "      shift_inst.var(p0, k, v, d, c, Tri.of(p0, k))"))
laws.append(law("inst_subst.at", "the substitution of an instance, under k binders",
  [("x",T),("k",N),("e",E),("d",N)], "k",
  lambda t,P: SU(SU(t,one(P['x']),P['k']), P['e'], ADD(P['k'],P['d'])),
  lambda t,P: SU(SU(t,P['e'],"1n+"+ADD(P['k'],P['d'])), one(SU(P['x'],P['e'],P['d'])), P['k']),
  lambda P: "      inst_subst.var(p0, k, x, e, d, Tri.of(p0, k))"))
laws.append(law("pick_inst.at", "a term with room made for a variable under b binders, and that variable put in",
  [("b",N)], "b", lambda t,P: t, lambda t,P: SU(SH(t,"1n","1n+"+P['b']), one("Bk.Term.Var{0n}"), P['b']),
  lambda P: "      pick_inst.var(p0, b, Tri.of(p0, b))"))
head = open(sys.argv[1]).read(); vars_ = open(sys.argv[2]).read()
parts = dict(zip(["closed_shift","closed_subst","shift_shift","shift_merge","subst_shift","unshift_at","shift_inst.at","inst_subst.at","pick_inst.at"], laws))
body = head + "\n" + cong_defs() + "\n# Laws\n# ----\n\n"
import re
chunks = re.split(r"^#@ (\S+)\n", vars_, flags=re.M)  # text before each law, by "#@ name"
body += chunks[0]
for i in range(1, len(chunks), 2):
    body += parts[chunks[i]] + "\n" + chunks[i+1].lstrip("\n")
open(sys.argv[3], "w").write(body.rstrip("\n") + "\n")

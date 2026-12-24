import re
# shared text for the generators of src/Solver/Terms/proofs/check.bend
SZ = "Ck.Scope.size(c)"
ENV = "Ck.Scope.env(c)"
G = "S.Scope.ctx(ns, c)"
def bk(t): return f"Mn.Tm.back(ns, {t})"
def vb(v): return f"V.Val.back(ns, {SZ}, {v})"
def lazy(t): return f"M.Val.Lazy{{{t}, {ENV}}}"
def post(job, r): return f"S.Job.Post(ds, ns, {job}, {r})"
def go(p, job, lg): return f"Ck.Check.go({p}, tt, tb, {job}, {lg})"
def ih(job): return f"IH(ds, ns, tt, tb, p, {job})"
def has(t, A): return f"S.Val.Has(ds, ns, c, {t}, {A})"
def clo(t, d=""): return f"Th.Term.is_closed({bk(t)}, {d}{SZ})"
def check(t, A): return f"Ck.Job.check{{c, {t}, {A}}}"
def infer(t): return f"Ck.Job.infer{{c, {t}}}"
def lemma(name, tparams, params, job, ihs, body, erased="-ds: List<&2, Bk.Def>, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, "):
    ihs = "".join(f", {n}: {t}" for n, t in ihs)
    return f"def {name}(~ns: Sh.Names{tparams}, {erased}+p: Nat, {params}, +log: List<&2, Nat>, pre: S.Job.Pre(ns, {job}){ihs}) -> {post(job, go('1n+p', job, 'log'))}:\n{body}\n"
def then(job, Q, r, postv, nxt, k):
    m = re.match(r"(\w+) => (\w+) => (.*)$", k, re.S)
    lg, pv, body = m.group(1), m.group(2), m.group(3)
    return f"Then(r => {post(job, 'r')}, {Q}, {r}, {postv}, {nxt}, Unit{{}}, Unit{{}}, {lg}0 => {pv} => (+{lg} = {lg}0; {body}))"
def lazy_back(t, cl): return f"lazy_back(ns, id, c, {t}, ok, {cl})"
def lazy_scoped(t, cl): return f"lazy_scoped(ns, c, {t}, ok, {cl})"
def to_lazy(tm, t, cl, p):  # p : tm has the type that t is as a value -> tm has the term of t
    return f"Typed.to(ds, {G}, {tm}, {vb(lazy(t))}, {bk(t)}, {lazy_back(t, cl)}, {p})"
def from_lazy(tm, t, cl, p):
    return f"Typed.to(ds, {G}, {tm}, {bk(t)}, {vb(lazy(t))}, Equal.sym(Bk.Term, {vb(lazy(t))}, {bk(t)}, {lazy_back(t, cl)}), {p})"
def splice(path, marker, text):
    s = open(path).read()
    i = s.find(marker)
    if i >= 0: s = s[:i]
    open(path, "w").write(s.rstrip("\n") + "\n\n" + marker + "\n" + text)

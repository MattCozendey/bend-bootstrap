import sys
sys.path.insert(0, "/tmp/claude-0/s/032191005486/scratchpad/checkproof")
from lib import *
hand = open("/tmp/claude-0/s/032191005486/scratchpad/checkproof/hand3.bend").read()
out = []
ARGS = ["Var{i0}", "Ref{i0}", "Out{n0}", "Ann{x0, A0}", "Let{q0, v0, f0}", "Typ{x0}", "Min{a0, b0}", "All{q0, A0, B0}", "Lam{q0, f0}", "App{q0, f0, x0}", "Sig{q0, A0, B0}", "Tup{q0, a0, b0}", "Prj{h0}", "Enu{ks0}", "Lab{k0}", "Mat{k0, h0, m0}", "Efq{}", "Eql{a0, b0, A0}", "Rfl{}", "Rwt{e0, P0, f0}"]
TY = {"i":"Nat","n0":"List<&2, Word(8n)>","k0":"T.Label","ks":"List<&2, T.Label>","q":"Bk.Quan","q0":"Bk.Quan","k":"T.Label","ks0":"List<&2, T.Label>","i0":"Nat"}
def fields(term):
    import re
    names = [m.group(1) for m in re.finditer(r"([A-Za-z_][A-Za-z0-9_]*)(?![A-Za-z0-9_.{])", term.replace("T.Tm.", ""))]
    seen = []
    for n in names:
        if n not in seen: seen.append(n)
    return ", ".join(f"+{n}: {TY.get(n, 'T.Tm')}" for n in seen)
cases = [("var", "T.Tm.Var{i}"), ("ref", "T.Tm.Ref{i}"), ("out", "T.Tm.Out{n0}"), ("ann", "T.Tm.Ann{x, B}"), ("typ", "T.Tm.Typ{x}"), ("min", "T.Tm.Min{a, b}"), ("all", "T.Tm.All{q, B, D}"), ("enu", "T.Tm.Enu{ks}"), ("eql", "T.Tm.Eql{a, b, B}")]
for a in ARGS:
    if a.startswith("Var"): continue
    cases.append(("app_" + a[:3].lower(), "T.Tm.App{q, f, T.Tm." + a + "}"))
for name, term in cases:
    job = check(term, "A")
    Q = f"U => Sigma<S.Val.In(ns, c, U), _ => {has(bk(term), 'U')}>"
    body = f"""  match pre:
    case (ok, (cl, sA)):
      With(r => {post(job, 'r')}, {Q}, {go('p', infer(term), 'log')}, ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, {SZ}, U, A, l1), Unit{{}}, Unit{{}}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, {G}, {bk(term)}, {SZ}, U, A, lg, su, sA, C.Val.suits({SZ}, U, A), {{==}})))"""
    f = fields(term)
    out.append(f"def check_by_{name}(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope{', ' + f if f else ''}, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, {job}), ih: {ih(infer(term))}) -> {post(job, go('1n+p', job, 'log'))}:\n{body}\n")
splice("/home/user/bend-bootstrap/src/Solver/Terms/proofs/check.bend", "# Check: by the type that infer gives\n# -----------------------------------", hand + "\n# written by scratchpad/checkproof/gen3.py: Th.Typed.conv, one lemma for each form of term\n# that Check.go has no case of check for\n\n" + "\n".join(out))

import sys
sys.path.insert(0, "/tmp/claude-0/s/032191005486/scratchpad/checkproof")
from lib import *
HEAD = "M.Ran.val(Ck.Val.head(tb, A, log))"; HLOG = "M.Ran.log(Ck.Val.head(tb, A, log))"
out = []
def at_head(name, params, term, tm, jobW, prew, split, rule):
    job = check(term, "A")
    jw = jobW("W"); jh = jobW(HEAD)
    body = f"""  match pre:
    case (+ok, ({split}, sA)):
      head_end(ds, ns, c, {tm}, A, {HEAD}, {go('p', jh, HLOG)}, hd({SZ}, A, log, sA), sW => ih({HEAD}, {HLOG}, (ok, {prew})))"""
    out.append(f"# a check of {rule}: at the weak head of the type\ndef {name}(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~hd: Heads(ds, ns, tb), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, {params}, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, {job}), ih: @W: M.Val -> {ih(jw)}) -> {post(job, go('1n+p', job, 'log'))}:\n{body}\n")
for name, params, term, rule in [("check_lam", "+q: Bk.Quan, +f: T.Tm", "T.Tm.Lam{q, f}", "a λ"), ("check_prj", "+h: T.Tm", "T.Tm.Prj{h}", "a pair match"), ("check_mat", "+k: T.Label, +h: T.Tm, +m: T.Tm", "T.Tm.Mat{k, h, m}", "a label match"), ("check_efq", "-u: Unit", "T.Tm.Efq{}", "the empty match")]:
    at_head(name, params, term, bk(term), lambda W, term=term: f"Ck.Job.fun{{c, {term}, {W}}}", "(cl, sW)", "cl", rule)
at_head("check_sig", "+q: Bk.Quan, +D: T.Tm, +B: T.Tm", "T.Tm.Sig{q, D, B}", f"Bk.Term.Sig{{q, {bk('D')}, {bk('B')}}}", lambda W: f"Ck.Job.sig{{c, q, D, B, {W}}}", f"(K.and.l({clo('D')}, {clo('B', '1n+')}, cl), (K.and.r({clo('D')}, {clo('B', '1n+')}, cl), sW))", "+cl", "a Σ")
at_head("check_tup", "+q: Bk.Quan, +a: T.Tm, +b: T.Tm", "T.Tm.Tup{q, a, b}", f"Bk.Term.Tup{{q, {bk('a')}, {bk('b')}}}", lambda W: f"Ck.Job.tup{{c, q, a, b, {W}}}", f"(K.and.l({clo('a')}, {clo('b')}, cl), (K.and.r({clo('a')}, {clo('b')}, cl), sW))", "+cl", "a pair")
ALL = "M.Val.All{q, D, P, env}"
jf = f"Ck.Job.fun{{c, t, {ALL}}}"; ja = "Ck.Job.all{c, t, q, D, Ck.Cod.at{P, env}}"
hand = f'''def gives_went(-Q: Type, -W: M.Val, went: S.Val.Went(W), r: Ck.Res, post: S.Res.Gives(r, Q)) -> S.Res.Gives(r, Sigma<S.Val.Went(W), _ => Q>):
  match r:
    case Ck.Res.ok{{lg}}:
      (went, post)
    case Ck.Res.ty{{B, lg}}:
      (went, post)
    case Ck.Res.no{{}}:
      Unit{{}}
    case Ck.Res.stop{{}}:
      Unit{{}}

# a λ or a λ-match at a ∀: the term of the ∀ is the ∀ of its codomain as Ck.Cod.at
{lemma("job_fun", "", "+c: Ck.Scope, +t: T.Tm, +q: Bk.Quan, +D: M.Val, +P: T.Tm, +env: List<&2, M.Val>", jf, [("ih", ih(ja))], f"""  match pre:
    case (ok, (cl, ((sD, (clP, senv)), _))):
      gives_went({has(bk('t'), ALL)}, {ALL}, {{==}}, {go('p', ja, 'log')}, ih(log, (ok, (cl, (sD, (clP, senv))))))""")}
'''
splice("/home/user/bend-bootstrap/src/Solver/Terms/proofs/check.bend", "# Check: at the weak head of the type\n# -----------------------------------", "# written by scratchpad/checkproof/gen4.py\n\n" + "\n".join(out) + "\n" + hand)

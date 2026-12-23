# writes the section "Labels, and matches at the weak head of the domain" of
# src/Solver/Terms/proofs/check.bend, between its marker and "Statements". Run after gen5.py
from lib import *
PATH = "/home/user/bend-bootstrap/src/Solver/Terms/proofs/check.bend"
MARK = "# Labels, and matches at the weak head of the domain\n# --------------------------------------------------\n# written by scratchpad/checkproof2/gen6.py"
END = "# Statements\n# ----------"
def gives(r, Q): return f"S.Res.Gives({r}, {Q})"
def went(W, Q): return f"Sigma<S.Val.Went({W}), _ => {Q}>"
def typed(t, T): return f"Th.Typed<ds, {G}, {t}, {T}>"
def ctype(D): return f"S.Cod.type(ns, {SZ}, q, {D}, cod)"
BODY = f"S.Cod.body(ns, {SZ}, cod)"
out = []
labk = "Bk.Term.Lab{Mn.Label.back(ns, k)}"
EN = "M.Val.Enu{ks}"
anyc = f"@c: Ck.Scope -> {has(labk, 'W')}"
jl = "Ck.Job.lab{k, %s}"
HV = "Ck.Val.head(tb, %s, log)"
def W(v): return f"M.Ran.val({HV % v})"
def LG(v): return f"M.Ran.log({HV % v})"
out.append(f'''def lab_res(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +k: T.Label, +ks: List<&2, T.Label>, -log: List<&2, Nat>, has: Bool, hh: {{has == C.Labels.has(ks, k) : Bool}}) -> {gives("Ck.Res.bool(has, log)", went(EN, anyc.replace("W", EN)))}:
  match has:
    case True{{}}:
      ({{==}}, c => Th.Typed.lab{{Mn.Label.back(ns, k), Mn.Labels.back(ns, ks), Ft.has_back(ns, ks, k, (%hh : {{_ == True{{}} : Bool}}; {{==}})), {{==}}, {{==}}}})
    case False{{}}:
      Unit{{}}

# Th.Typed.lab
def job_lab(-ds: List<&2, Bk.Def>, +ns: Sh.Names, -tt: M.Table<T.Tm>, -tb: M.Table<T.Tm>, -p: Nat, +k: T.Label, +ks: List<&2, T.Label>, -log: List<&2, Nat>) -> {post(jl % EN, go("1n+p", jl % EN, "log"))}:
  lab_res(ds, ns, k, ks, log, C.Labels.has(ks, k), {{==}})

def lab_at(-ds: List<&2, Bk.Def>, -ns: Sh.Names, c: Ck.Scope, -k: T.Label, -W: M.Val, pw: {went("W", anyc)}) -> {went("W", has(labk, "W"))}:
  match pw:
    case (w, f):
      (w, f(c))

# a check of a label: at the weak head of the type
def check_lab(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~hd: Heads(ds, ns, tb), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +k: T.Label, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, {check("T.Tm.Lab{k}", "A")}), ih: @W: M.Val -> {ih(jl % "W")}) -> {post(check("T.Tm.Lab{k}", "A"), go("1n+p", check("T.Tm.Lab{k}", "A"), "log"))}:
  match pre:
    case (ok, (cl, sA)):
      head_end(ds, ns, c, {labk}, A, {W("A")}, {go("p", jl % W("A"), LG("A"))}, hd({SZ}, A, log, sA), sW => gives_map({went(W("A"), anyc.replace("W", W("A")))}, {went(W("A"), has(labk, W("A")))}, {go("p", jl % W("A"), LG("A"))}, ih({W("A")}, {LG("A")}, Unit{{}}), pw => lab_at(ds, ns, c, k, {W("A")}, pw)))
''')
HP = "-ds: List<&2, Bk.Def>, +ns: Sh.Names, +c: Ck.Scope, -t: Bk.Term, +q: Bk.Quan, +D: M.Val, +W: M.Val, +cod: Ck.Cod"
PW = went("W", typed("t", ctype("W")))
out.append(f'''# Th.Typed.conv: the ∀ of the weak head of a domain converts with the ∀ of the domain
def all_conv({HP}, pr: Reach.if(C.Val.is_stop(W), ds, {vb("D")}, {vb("W")}), pw: {PW}) -> {typed("t", ctype("D"))}:
  match pw:
    case (went, p):
      Th.Typed.conv{{{ctype("W")}, p, Th.Fits.conv{{MC.conv_all(ds, q, {vb("W")}, {BODY}, {vb("D")}, {BODY}, Th.Conv{{{vb("W")}, Th.Pars.refl{{{{==}}}}, Went.pars(C.Val.is_stop(W), ds, {vb("D")}, {vb("W")}, went, pr)}}, P.conv_refl(ds, {BODY}))}}}}

# a λ-match at a ∀: what its job gives at the weak head W of the domain D, it gives at D
def all_head({HP}, r: Ck.Res, h: Head.Ok(ds, ns, {SZ}, D, W), post: V.Val.Scoped(ns, {SZ}, W) -> {gives("r", PW)}) -> {gives("r", typed("t", ctype("D")))}:
  match h:
    case (sW, pr):
      gives_map({PW}, {typed("t", ctype("D"))}, r, post(sW), pw => all_conv(ds, ns, c, t, q, D, W, cod, pr, pw))
''')
TP = "~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~hd: Heads(ds, ns, tb), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, "
TL = ", +q: Bk.Quan, +D: M.Val, +cod: Ck.Cod, +log: List<&2, Nat>"
def all_at(name, note, fields, tm, bktm, jw, pat, pre2, wrap=None):
    job = f"Ck.Job.all{{c, {tm}, q, D, cod}}"
    r = go("p", jw % W("D"), LG("D"))
    postv = f"ih({W('D')}, {LG('D')}, {pre2})"
    if wrap: postv = wrap(r, postv)
    return f'''# {note}
def {name}({TP}{fields}{TL}, pre: S.Job.Pre(ns, {job}), ih: @W: M.Val -> {ih(jw % "W")}) -> {post(job, go("1n+p", job, "log"))}:
  match pre:
    case {pat}:
      all_head(ds, ns, c, {bktm}, q, D, {W("D")}, cod, {r}, hd({SZ}, D, log, sD), sW => {postv})
'''
out.append(all_at("all_prj", "a pair match at a ∀: at the weak head of the domain", "+h: T.Tm", "T.Tm.Prj{h}", f"Bk.Term.Prj{{{bk('h')}}}", "Ck.Job.prj{c, h, q, %s, cod}", "(ok, (cl, (sD, scod)))", "(ok, (cl, (sW, scod)))"))
clh = f"K.and.l({clo('h')}, {clo('m')}, cl)"; clm = f"K.and.r({clo('h')}, {clo('m')}, cl)"
out.append(all_at("all_mat", "a label match at a ∀: at the weak head of the domain", "+k: T.Label, +h: T.Tm, +m: T.Tm", "T.Tm.Mat{k, h, m}", f"Bk.Term.Mat{{Mn.Label.back(ns, k), {bk('h')}, {bk('m')}}}", "Ck.Job.mat{c, k, h, m, q, %s, cod}", "(ok, (+cl, (sD, scod)))", f"(ok, ({clh}, ({clm}, (sW, scod))))"))
efqT = f"@c: Ck.Scope -> @P: Bk.Term -> Th.Typed<ds, {G}, Bk.Term.Efq{{}}, Bk.Term.All{{q, {vb('W')}, P}}>"
out.append(f'''def efq_at(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +c: Ck.Scope, -q: Bk.Quan, -W: M.Val, +cod: Ck.Cod, pw: {went("W", efqT)}) -> {went("W", typed("Bk.Term.Efq{}", ctype("W")))}:
  match pw:
    case (w, f):
      (w, f(c, {BODY}))
''')
def wrap(r, postv):
    Wd = W("D")
    return f"gives_map({went(Wd, efqT.replace(vb('W'), vb(Wd)))}, {went(Wd, typed('Bk.Term.Efq{}', ctype(Wd)))}, {r}, {postv}, pw => efq_at(ds, ns, c, q, {Wd}, cod, pw))"
out.append(all_at("all_efq", "the empty match at a ∀: at the weak head of the domain", "-u: Unit", "T.Tm.Efq{}", "Bk.Term.Efq{}", "Ck.Job.efq{q, %s}", "(ok, (cl, (sD, scod)))", "Unit{}", wrap))
s = open(PATH).read()
i, j = s.find(MARK), s.find(END)
assert j > 0
head = s[:i] if i >= 0 else s[:j]
open(PATH, "w").write(head.rstrip("\n") + "\n\n" + MARK + "\n\n" + "\n".join(out).rstrip("\n") + "\n\n" + s[j:])

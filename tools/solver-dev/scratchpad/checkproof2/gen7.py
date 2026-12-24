# writes the section "The label match" of src/Solver/Terms/proofs/check.bend, between its
# marker and "Statements". Run after gen5.py and gen6.py (each cuts what follows its marker)
from lib import *
PATH = "/home/user/bend-bootstrap/src/Solver/Terms/proofs/check.bend"
MARK = "# The label match\n# ---------------\n# written by scratchpad/checkproof2/gen7.py"
END = "# Statements\n# ----------"
def typed(t, T): return f"Th.Typed<ds, {G}, {t}, {T}>"
def went(W, Q): return f"Sigma<S.Val.Went({W}), _ => {Q}>"
BODY = f"S.Cod.body(ns, {SZ}, cod)"
def ctype(D): return f"S.Cod.type(ns, {SZ}, q, {D}, cod)"
LK = "Mn.Label.back(ns, k)"; LKS = "Mn.Labels.back(ns, ks)"
NT = "List<&2, List<&2, Word(8n)>>"
EN = "M.Val.Enu{ks}"; ER = "M.Val.Enu{Ck.Labels.erase(ks, k)}"
job = f"Ck.Job.mat{{c, k, h, m, q, {EN}, cod}}"
jh = "Ck.Cod.job(cod, M.Val.Lab{k}, c, h)"
jm = f"Ck.Job.all{{c, m, q, {ER}, cod}}"
tm = f"Bk.Term.Mat{{{LK}, {bk('h')}, {bk('m')}}}"
live, hask = "Ev.Quan.live(q)", "C.Labels.has(ks, k)"
nx = f"l1 => {go('p', jm, 'l1')}"
thn = f"Ck.Res.then({go('p', jh, 'log')}, {nx})"
TP = "~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tt: M.Table<T.Tm>, ~tb: M.Table<T.Tm>, ~ap: V.Names.Apart(ns), ~ca: Cod.At(ds, ns, tt, tb), +p: Nat, +c: Ck.Scope, +k: T.Label, +h: T.Tm, +m: T.Tm, +q: Bk.Quan, +ks: List<&2, T.Label>, +cod: Ck.Cod, +log: List<&2, Nat>"
IHS = f"ih1: {ih(jh)}, ih2: {ih(jm)}"
allT = "Bk.Term.All{q, Bk.Term.Enu{%s}, " + BODY + "}"
X, Y = "Mn.Labels.back(ns, Ck.Labels.erase(ks, k))", f"Th.Names.erase({LKS}, {LK})"
PM = f"Typed.to(ds, {G}, {bk('m')}, {allT % X}, {allT % Y}, Equal.cong({NT}, Bk.Term, x => {allT % 'x'}, {X}, {Y}, La.erase_back(ns, ap, ks, k)), pm)"
mat = f"Th.Typed.mat{{q, {LK}, {LKS}, {bk('h')}, {bk('m')}, {BODY}, K.and.l({live}, {hask}, e), Ft.has_back(ns, ks, k, K.and.r({live}, {hask}, e)), ph, {PM}, {{==}}, {{==}}}}"
Q1 = typed(bk("h"), f"Ev.Term.inst({BODY}, {vb('M.Val.Lab{k}')})")
fin = f"gives_map({typed(bk('m'), ctype(ER))}, {went(EN, typed(tm, ctype(EN)))}, {go('p', jm, 'lg1')}, ih2(lg1, (ok, (clm, ((Unit{{}}, Unit{{}}), scod)))), pm => ({{==}}, {mat}))"
body = then(job, Q1, go("p", jh, "log"), "ca(p, c, cod, M.Val.Lab{k}, h, log, ok, clh, (Unit{}, Unit{}), scod, ih1)", nx, f"lg1 => ph => {fin}")
out = f'''# what the job of t against a codomain at the value v gives: t has the instance of the
# codomain's body at the term of v. A hypothesis: see Open, Job.mat
def Cod.At(ds: List<&2, Bk.Def>, ns: Sh.Names, tt: M.Table<T.Tm>, tb: M.Table<T.Tm>) -> Type:
  @p: Nat -> @c: Ck.Scope -> @cod: Ck.Cod -> @v: M.Val -> @t: T.Tm -> @lg: List<&2, Nat> -> S.Scope.Ok(ns, c) -> S.Tm.In(ns, c, 0n, t) -> S.Val.In(ns, c, v) -> S.Cod.Scoped(ns, {SZ}, cod) -> IH(ds, ns, tt, tb, p, Ck.Cod.job(cod, v, c, t)) -> S.Res.Gives({go("p", "Ck.Cod.job(cod, v, c, t)", "lg")}, {typed(bk("t"), f"Ev.Term.inst({BODY}, {vb('v')})")})

def mat_then({TP}, +e: {{Bool.and({live}, {hask}) == True{{}} : Bool}}, +ok: S.Scope.Ok(ns, c), clh: S.Tm.In(ns, c, 0n, h), clm: S.Tm.In(ns, c, 0n, m), +scod: S.Cod.Scoped(ns, {SZ}, cod), {IHS}) -> {post(job, thn)}:
  {body}

def mat_if({TP}, pre: S.Job.Pre(ns, {job}), {IHS}, both: Bool, hb: {{both == Bool.and({live}, {hask}) : Bool}}) -> {post(job, f"Ck.Res.if(both, u => {thn})")}:
  match pre:
    case (ok, (clh, (clm, (sW, scod)))):
      match both:
        case True{{}}:
          mat_then(ds, ns, tt, tb, ap, ca, p, c, k, h, m, q, ks, cod, log, (%hb : {{_ == True{{}} : Bool}}; {{==}}), ok, clh, clm, scod, ih1, ih2)
        case False{{}}:
          Unit{{}}

# Th.Typed.mat: the arm at the codomain's instance at its label, the rest at the enum without it
def job_mat({TP}, pre: S.Job.Pre(ns, {job}), {IHS}) -> {post(job, go("1n+p", job, "log"))}:
  mat_if(ds, ns, tt, tb, ap, ca, p, c, k, h, m, q, ks, cod, log, pre, ih1, ih2, Bool.and({live}, {hask}), {{==}})
'''
s = open(PATH).read()
i, j = s.find(MARK), s.find(END)
assert j > 0
head = s[:i] if i >= 0 else s[:j]
open(PATH, "w").write(head.rstrip("\n") + "\n\n" + MARK + "\n\n" + out.rstrip("\n") + "\n\n" + s[j:])

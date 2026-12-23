# writes the section "Binders, calls and pairs" of src/Solver/Terms/proofs/check.bend, between
# its marker and the section "Statements". Run: python3 gen5.py
import sys
from lib import *
PATH = "/home/user/bend-bootstrap/src/Solver/Terms/proofs/check.bend"
MARK = "# Binders, calls and pairs\n# -------------------------\n# written by scratchpad/checkproof2/gen5.py"
END = "# Statements\n# ----------"
DS = "-ds: List<&2, Bk.Def>"
TT = "+tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat"
CONS = [("Var", "i"), ("Ref", "d"), ("Out", "n0"), ("Ann", "x0, A0"), ("Let", "q0, v0, f0"), ("Typ", "x0"), ("Min", "a0, b0"), ("All", "q0, A0, B0"), ("Lam", "q0, f0"), ("App", "q0, f0, x0"), ("Sig", "q0, A0, B0"), ("Tup", "q0, a0, b0"), ("Prj", "h0"), ("Enu", "ks0"), ("Lab", "k0"), ("Mat", "k0, h0, m0"), ("Efq", ""), ("Eql", "a0, b0, A0"), ("Rfl", ""), ("Rwt", "e0, P0, f0")]
def gives(r, Q): return f"S.Res.Gives({r}, {Q})"
def went(W, Q): return f"Sigma<S.Val.Went({W}), _ => {Q}>"
def close1(B): return f"V.Tm.close(ns, {SZ}, {B}, env, 1n)"
def bind(A): return f"Ck.Scope.bind(c, {A})"
def of(x): return f"Ck.Val.of({x}, {ENV})"
def cl2(a, b, d=""): return f"{clo(a)}, {clo(b, d)}, cl"
def L(a, b, d=""): return f"K.and.l({cl2(a, b, d)})"
def R(a, b, d=""): return f"K.and.r({cl2(a, b, d)})"
out = []
# helpers
out.append(f'''def bind_ok(-ns: Sh.Names, c: Ck.Scope, -A: M.Val, ok: S.Scope.Ok(ns, c), sA: S.Val.In(ns, c, A)) -> S.Scope.Ok(ns, {bind("A")}):
  match c:
    case Ck.Scope{{l, types, env}}:
      match ok:
        case (tk, vs):
          ((sA, tk), ({{==}}, vs))

def bind_in(-ns: Sh.Names, c: Ck.Scope, -A: M.Val, -t: T.Tm, cl: V.Tm.Closed(ns, t, 1n+{SZ})) -> S.Tm.In(ns, {bind("A")}, 0n, t):
  match c:
    case Ck.Scope{{l, types, env}}:
      cl

def bind_val(-ns: Sh.Names, c: Ck.Scope, -A: M.Val, -W: M.Val, s: V.Val.Scoped(ns, 1n+{SZ}, W)) -> S.Val.In(ns, {bind("A")}, W):
  match c:
    case Ck.Scope{{l, types, env}}:
      s

# a typing in the scope with one more variable: the context has the term of its type first
def bind_has(-ds: List<&2, Bk.Def>, -ns: Sh.Names, c: Ck.Scope, -A: M.Val, -t: Bk.Term, -W: M.Val, p: S.Val.Has(ds, ns, {bind("A")}, t, W)) -> Th.Typed<ds, Con{{{vb("A")}, {G}}}, t, V.Val.back(ns, 1n+{SZ}, W)>:
  match c:
    case Ck.Scope{{l, types, env}}:
      p

# a typing under a type that is the same term
def Typed.in(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -X: Bk.Term, -Y: Bk.Term, -t: Bk.Term, -A: Bk.Term, e: {{X == Y : Bk.Term}}, p: Th.Typed<ds, Con{{X, G}}, t, A>) -> Th.Typed<ds, Con{{Y, G}}, t, A>:
  %e : Th.Typed<ds, Con{{_, G}}, t, A>
  p

def kind_back(-ns: Sh.Names, -l: Nat, q: Bk.Quan, -g: M.Val) -> {{V.Val.back(ns, l, Ck.Val.kindof(q, M.Val.Typ{{g}})) == Th.Term.kindof(q, Bk.Term.Typ{{V.Val.back(ns, l, g)}}) : Bk.Term}}:
  match q:
    case Bk.Quan.Q0{{}}:
      {{==}}
    case Bk.Quan.Q1{{}}:
      {{==}}
    case Bk.Quan.Q2{{}}:
      {{==}}

def kind_in(-ns: Sh.Names, -l: Nat, q: Bk.Quan, -K0: M.Val, sK: V.Val.Scoped(ns, l, K0)) -> V.Val.Scoped(ns, l, Ck.Val.kindof(q, K0)):
  match q:
    case Bk.Quan.Q0{{}}:
      t1_in(ns, l)
    case Bk.Quan.Q1{{}}:
      sK
    case Bk.Quan.Q2{{}}:
      t2_in(ns, l)

def gives_map(-P: Type, -Q: Type, r: Ck.Res, post: S.Res.Gives(r, P), f: P -> Q) -> S.Res.Gives(r, Q):
  match r:
    case Ck.Res.ok{{lg}}:
      f(post)
    case Ck.Res.ty{{B, lg}}:
      f(post)
    case Ck.Res.no{{}}:
      Unit{{}}
    case Ck.Res.stop{{}}:
      Unit{{}}
''')
# the value of a term with no step
ofv = f"V.Val.back(ns, {SZ}, M.Env.at({ENV}, i))"
out.append(f'''# the value of a variable of the scope is that variable
def of_var(~ns: Sh.Names, ~id: Ident(ns), c: Ck.Scope, +i: Nat, ok: S.Scope.Ok(ns, c), +cl: S.Tm.In(ns, c, 0n, T.Tm.Var{{i}})) -> {{{ofv} == Bk.Term.Var{{i}} : Bk.Term}}:
  match c:
    case Ck.Scope{{+l, types, +env}}:
      match ok:
        case (_, +vs):
          %Mp.at_back(ns, l, env, i, (%Equal.sym(Nat, V.Env.len(env), l, vars_len(l, env, vs)) : {{Nat.is_lt(i, _) == True{{}} : Bool}}; cl)) : {{_ == Bk.Term.Var{{i}} : Bk.Term}}
          id(l, T.Tm.Var{{i}}, env, cl, vs)

def of_var_scoped(-ns: Sh.Names, c: Ck.Scope, i: Nat, ok: S.Scope.Ok(ns, c)) -> S.Val.In(ns, c, M.Env.at({ENV}, i)):
  match c:
    case Ck.Scope{{l, types, +env}}:
      match ok:
        case (_, vs):
          Ss.at_scoped(ns, l, env, i, vars_scoped(ns, l, env, vs))
''')
b = f"# what Ck.Val.of gives for a term of the scope means that term\ndef of_back(~ns: Sh.Names, ~id: Ident(ns), +c: Ck.Scope, x: T.Tm, ok: S.Scope.Ok(ns, c), cl: S.Tm.In(ns, c, 0n, x)) -> {{{vb(of('x'))} == {bk('x')} : Bk.Term}}:\n  match x:\n"
s = f"def of_scoped(-ns: Sh.Names, +c: Ck.Scope, x: T.Tm, ok: S.Scope.Ok(ns, c), cl: S.Tm.In(ns, c, 0n, x)) -> S.Val.In(ns, c, {of('x')}):\n  match x:\n"
for n, fs in CONS:
    t = f"T.Tm.{n}{{{fs}}}"
    b += f"    case {t}:\n      " + {"Var": "of_var(ns, id, c, i, ok, cl)", "Lab": "{==}"}.get(n, f"lazy_back(ns, id, c, {t}, ok, cl)") + "\n"
    s += f"    case {t}:\n      " + {"Var": "of_var_scoped(ns, c, i, ok)", "Lab": "(Unit{}, Unit{})"}.get(n, f"lazy_scoped(ns, c, {t}, ok, cl)") + "\n"
out.append(b); out.append(s)
lz = "M.Val.Lazy{B, Con{%s, env}}"
out.append(f'''# the body of a ∀ or of a Σ at the value of a term: the instance of its term at that term
def at_eq(~ns: Sh.Names, ~id: Ident(ns), +c: Ck.Scope, +x: T.Tm, +B: T.Tm, +env: List<&2, M.Val>, ok: S.Scope.Ok(ns, c), cl: S.Tm.In(ns, c, 0n, x)) -> {{Ev.Term.inst({close1("B")}, {bk("x")}) == {vb(lz % of("x"))} : Bk.Term}}:
  %of_back(ns, id, c, x, ok, cl) : {{Ev.Term.inst({close1("B")}, _) == {vb(lz % of("x"))} : Bk.Term}}
  Mp.close_con(ns, {SZ}, B, env, {of("x")})

def at_scoped(-ns: Sh.Names, +c: Ck.Scope, +x: T.Tm, -B: T.Tm, +env: List<&2, M.Val>, ok: S.Scope.Ok(ns, c), cl: S.Tm.In(ns, c, 0n, x), clB: V.Tm.Closed(ns, B, 1n+V.Env.len(env)), senv: V.Env.Scoped(ns, {SZ}, env)) -> S.Val.In(ns, c, {lz % of("x")}):
  ((clB, Ss.con_scoped(ns, {SZ}, {of("x")}, env, of_scoped(ns, c, x, ok, cl), senv)), Unit{{}})
''')
# infer All
job = infer("T.Tm.All{q, A, B}")
j1 = check("A", "Ck.Val.kindof(q, Ck.Val.t1())")
cB = bind(lazy("A"))
j2 = f"Ck.Job.check{{{cB}, B, Ck.Val.t1()}}"
clA, clB = L("A", "B", "1n+"), R("A", "B", "1n+")
pB = f"Typed.in(ds, {G}, {vb(lazy('A'))}, {bk('A')}, {bk('B')}, Th.Term.T1(), {lazy_back('A', clA)}, bind_has(ds, ns, c, {lazy('A')}, {bk('B')}, Ck.Val.t1(), pB))"
pA = f"Typed.to(ds, {G}, {bk('A')}, {vb('Ck.Val.kindof(q, Ck.Val.t1())')}, Th.Term.kindof(q, Th.Term.T1()), kind_back(ns, {SZ}, q, Ck.Val.quan(Bk.Quan.Q1{{}})), pA)"
fin = f"(t1_in(ns, {SZ}), Th.Typed.all{{q, {bk('A')}, {bk('B')}, {pA}, {pB}, {{==}}, {{==}}}})"
pre2 = f"(bind_ok(ns, c, {lazy('A')}, ok, {lazy_scoped('A', clA)}), (bind_in(ns, c, {lazy('A')}, B, {clB}), bind_val(ns, c, {lazy('A')}, Ck.Val.t1(), t1_in(ns, 1n+{SZ}))))"
n2 = "l2 => Ck.Res.ty{Ck.Val.t1(), l2}"
inner = then(job, f"S.Val.Has(ds, ns, {cB}, {bk('B')}, Ck.Val.t1())", go("p", j2, "lg1"), f"ih2(lg1, {pre2})", n2, f"lg2 => pB => {fin}")
body = then(job, has(bk("A"), "Ck.Val.kindof(q, Ck.Val.t1())"), go("p", j1, "log"), f"ih1(log, (ok, ({clA}, kind_in(ns, {SZ}, q, Ck.Val.t1(), t1_in(ns, {SZ})))))", f"l1 => Ck.Res.then({go('p', j2, 'l1')}, {n2})", f"lg1 => pA => {inner}")
out.append("# Th.Typed.all\n" + lemma("infer_all", ", ~id: Ident(ns)", "+c: Ck.Scope, +q: Bk.Quan, +A: T.Tm, +B: T.Tm", job, [("ih1", ih(j1)), ("ih2", f"IH(ds, ns, tt, tb, p, {j2})")], f"  match pre:\n    case (+ok, +cl):\n      {body}"))
# Job.app
def japp(r): return f"Ck.Job.app{{c, q, x, M.Val.All{{{r}, A, B, env}}}}"
jx = check("x", "A")
T1 = lz % of("x")
nx = f"l1 => Ck.Res.ty{{{T1}, l1}}"
thn = f"Ck.Res.then({go('p', jx, 'log')}, {nx})"
PRM = "+c: Ck.Scope, +q: Bk.Quan, +x: T.Tm, %s+A: M.Val, +B: T.Tm, +env: List<&2, M.Val>, +log: List<&2, Nat>"
app = f"Th.Typed.app{{q, g, {bk('x')}, {vb('A')}, {close1('B')}, pg, px, {{==}}, {{==}}}}"
fin = f"({{==}}, (at_scoped(ns, c, x, B, env, ok, clx, clB, senv), g => pg => Typed.to(ds, {G}, Bk.Term.App{{q, g, {bk('x')}}}, Ev.Term.inst({close1('B')}, {bk('x')}), {vb(T1)}, at_eq(ns, id, c, x, B, env, ok, clx), {app})))"
body = then(japp("q"), has(bk("x"), "A"), go("p", jx, "log"), "ih(log, (ok, (clx, sA)))", nx, f"lg1 => px => {fin}")
out.append(f'''def app_then(~ns: Sh.Names, ~id: Ident(ns), {DS}, {TT}, {PRM % ""}, pre: S.Job.Pre(ns, {japp("q")}), ih: {ih(jx)}) -> {post(japp("q"), thn)}:
  match pre:
    case (+ok, (+clx, ((sA, (clB, senv)), _))):
      {body}

def app_if(~ns: Sh.Names, ~id: Ident(ns), {DS}, {TT}, {PRM % "+r: Bk.Quan, "}, pre: S.Job.Pre(ns, {japp("r")}), ih: {ih(jx)}, same: Bool, hs: {{same == Th.Quan.is_eq(r, q) : Bool}}) -> {post(japp("r"), f"Ck.Res.if(same, u => {thn})")}:
  match same:
    case True{{}}:
      %Equal.sym(Bk.Quan, r, q, Sp.quan_same(r, q, (%hs : {{_ == True{{}} : Bool}}; {{==}}))) : {post(japp("_"), thn)}
      app_then(ns, id, ds, tt, tb, p, c, q, x, A, B, env, log, pre, ih)
    case False{{}}:
      Unit{{}}

# Th.Typed.app: the type is the body of the ∀ at the value of the argument
def job_app(~ns: Sh.Names, ~id: Ident(ns), {DS}, {TT}, {PRM % "+r: Bk.Quan, "}, pre: S.Job.Pre(ns, {japp("r")}), ih: {ih(jx)}) -> {post(japp("r"), go("1n+p", japp("r"), "log"))}:
  app_if(ns, id, ds, tt, tb, p, c, q, x, r, A, B, env, log, pre, ih, Th.Quan.is_eq(r, q), {{==}})
''')
# infer App
job = infer("T.Tm.App{q, f, x}")
def tys(r, Q): return f"S.Res.Types({r}, B => {Q})"
appP = f"Sigma<S.Val.Went(W), _ => Sigma<S.Val.In(ns, c, B), _ => @g: Bk.Term -> {has('g', 'W')} -> {has('Bk.Term.App{q, g, x}', 'B')}>>"
resP = f"Sigma<S.Val.In(ns, c, B), _ => {has('Bk.Term.App{q, f, x}', 'B')}>"
HP = f"-ds: List<&2, Bk.Def>, +ns: Sh.Names, +c: Ck.Scope, -q: Bk.Quan, f: Bk.Term, -x: Bk.Term, +F: M.Val, +W: M.Val, r: Ck.Res"
hok = f"Head.Ok(ds, ns, {SZ}, F, W)"
out.append(f'''def app_types({HP}, pf: {has("f", "F")}, pr: Reach.if(C.Val.is_stop(W), ds, {vb("F")}, {vb("W")}), post: {tys("r", appP)}) -> {tys("r", resP)}:
  match r:
    case Ck.Res.ty{{B, lg}}:
      match post:
        case (went, (sB, k)):
          (sB, k(f, head_down(ds, {G}, f, {vb("F")}, {vb("W")}, Went.pars(C.Val.is_stop(W), ds, {vb("F")}, {vb("W")}, went, pr), pf)))
    case Ck.Res.ok{{lg}}:
      Unit{{}}
    case Ck.Res.no{{}}:
      Unit{{}}
    case Ck.Res.stop{{}}:
      Unit{{}}

def app_head({HP}, pf: {has("f", "F")}, h: {hok}, post: V.Val.Scoped(ns, {SZ}, W) -> {tys("r", appP)}) -> {tys("r", resP)}:
  match h:
    case (sW, pr):
      app_types(ds, ns, c, q, f, x, F, W, r, pf, pr, post(sW))

# a call: the function at the weak head of its type
def app_end({HP}, su: Sigma<S.Val.In(ns, c, F), _ => {has("f", "F")}>, hd: V.Val.Scoped(ns, {SZ}, F) -> {hok}, post: V.Val.Scoped(ns, {SZ}, W) -> {tys("r", appP)}) -> {tys("r", resP)}:
  match su:
    case (sF, pf):
      app_head(ds, ns, c, q, f, x, F, W, r, pf, hd(sF), post)
''')
hv = "Ck.Val.head(tb, %s, %s)"
def japp(W): return f"Ck.Job.app{{c, q, x, {W}}}"
W = f"M.Ran.val({hv % ('F', 'lg')})"; LG = f"M.Ran.log({hv % ('F', 'lg')})"
clf, clx = L("f", "x"), R("f", "x")
k = f"app_end(ds, ns, c, q, {bk('f')}, {bk('x')}, F, {W}, {go('p', japp(W), LG)}, su, sF => hd({SZ}, F, lg, sF), sW => ih2({W}, {LG}, (ok, ({clx}, sW))))"
nxt = f"F => l1 => {go('p', japp('M.Ran.val(' + hv % ('F', 'l1') + ')'), 'M.Ran.log(' + hv % ('F', 'l1') + ')')}"
body = f"With(r => {post(job, 'r')}, F => Sigma<S.Val.In(ns, c, F), _ => {has(bk('f'), 'F')}>, {go('p', infer('f'), 'log')}, ih1(log, (ok, {clf})), {nxt}, Unit{{}}, Unit{{}}, F0 => lg0 => su => (+F = F0; +lg = lg0; {k}))"
out.append(f'''# infer of a call: Job.app at the weak head of the function's type
def infer_app(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~hd: Heads(ds, ns, tb), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +x: T.Tm, +log: List<&2, Nat>, pre: S.Job.Pre(ns, {job}), ih1: {ih(infer("f"))}, ih2: @W: M.Val -> {ih(japp("W"))}) -> {post(job, go("1n+p", job, "log"))}:
  match pre:
    case (+ok, +cl):
      {body}
''')
# Job.tup
def jtup(r): return f"Ck.Job.tup{{c, q, a, b, M.Val.Sig{{{r}, A, B, env}}}}"
ja = check("a", "A"); Tb = lz % of("a"); jb = check("b", Tb)
nx = f"l1 => {go('p', jb, 'l1')}"
thn = f"Ck.Res.then({go('p', ja, 'log')}, {nx})"
PRM = "+c: Ck.Scope, +q: Bk.Quan, +a: T.Tm, +b: T.Tm, %s+A: M.Val, +B: T.Tm, +env: List<&2, M.Val>, +log: List<&2, Nat>"
tm = f"Bk.Term.Tup{{q, {bk('a')}, {bk('b')}}}"
inst = f"Ev.Term.inst({close1('B')}, {bk('a')})"
tup = f"Th.Typed.tup{{q, {bk('a')}, {bk('b')}, {vb('A')}, {close1('B')}, pa, Typed.to(ds, {G}, {bk('b')}, {vb(Tb)}, {inst}, Equal.sym(Bk.Term, {inst}, {vb(Tb)}, at_eq(ns, id, c, a, B, env, ok, cla)), pb), {{==}}, {{==}}}}"
Wq = "M.Val.Sig{q, A, B, env}"
fin = f"gives_map({has(bk('b'), Tb)}, {went(Wq, has(tm, Wq))}, {go('p', jb, 'lg1')}, ih2(lg1, (ok, (clb, at_scoped(ns, c, a, B, env, ok, cla, clB, senv)))), pb => ({{==}}, {tup}))"
body = then(jtup("q"), has(bk("a"), "A"), go("p", ja, "log"), "ih1(log, (ok, (cla, sA)))", nx, f"lg1 => pa => {fin}")
IHS = f"ih1: {ih(ja)}, ih2: {ih(jb)}"
out.append(f'''def tup_then(~ns: Sh.Names, ~id: Ident(ns), {DS}, {TT}, {PRM % ""}, pre: S.Job.Pre(ns, {jtup("q")}), {IHS}) -> {post(jtup("q"), thn)}:
  match pre:
    case (+ok, (+cla, (clb, ((sA, (clB, senv)), _)))):
      {body}

def tup_if(~ns: Sh.Names, ~id: Ident(ns), {DS}, {TT}, {PRM % "+r: Bk.Quan, "}, pre: S.Job.Pre(ns, {jtup("r")}), {IHS}, same: Bool, hs: {{same == Th.Quan.is_eq(r, q) : Bool}}) -> {post(jtup("r"), f"Ck.Res.if(same, u => {thn})")}:
  match same:
    case True{{}}:
      %Equal.sym(Bk.Quan, r, q, Sp.quan_same(r, q, (%hs : {{_ == True{{}} : Bool}}; {{==}}))) : {post(jtup("_"), thn)}
      tup_then(ns, id, ds, tt, tb, p, c, q, a, b, A, B, env, log, pre, ih1, ih2)
    case False{{}}:
      Unit{{}}

# Th.Typed.tup: the second part at the body of the Σ at the value of the first
def job_tup(~ns: Sh.Names, ~id: Ident(ns), {DS}, {TT}, {PRM % "+r: Bk.Quan, "}, pre: S.Job.Pre(ns, {jtup("r")}), {IHS}) -> {post(jtup("r"), go("1n+p", jtup("r"), "log"))}:
  tup_if(ns, id, ds, tt, tb, p, c, q, a, b, r, A, B, env, log, pre, ih1, ih2, Th.Quan.is_eq(r, q), {{==}})
''')
# Job.sig
Wg = "M.Val.Typ{g}"
job = f"Ck.Job.sig{{c, q, D, B, {Wg}}}"
j1 = check("D", f"Ck.Val.kindof(q, {Wg})")
cB = bind(lazy("D"))
j2 = f"Ck.Job.check{{{cB}, B, {Wg}}}"
tm = f"Bk.Term.Sig{{q, {bk('D')}, {bk('B')}}}"
up = f"Bk.Term.Typ{{Th.Term.up({vb('g')})}}"
pB = f"Typed.to(ds, Con{{{bk('D')}, {G}}}, {bk('B')}, V.Val.back(ns, 1n+{SZ}, {Wg}), {up}, up1(ns, b1, {SZ}, {Wg}, (sg, Unit{{}})), Typed.in(ds, {G}, {vb(lazy('D'))}, {bk('D')}, {bk('B')}, V.Val.back(ns, 1n+{SZ}, {Wg}), {lazy_back('D', 'clD')}, bind_has(ds, ns, c, {lazy('D')}, {bk('B')}, {Wg}, pB)))"
pD = f"Typed.to(ds, {G}, {bk('D')}, {vb('Ck.Val.kindof(q, ' + Wg + ')')}, Th.Term.kindof(q, Bk.Term.Typ{{{vb('g')}}}), kind_back(ns, {SZ}, q, g), pD)"
sig = f"Th.Typed.sig{{q, {bk('D')}, {bk('B')}, {vb('g')}, {pD}, {pB}, {{==}}, {{==}}}}"
pre2 = f"(bind_ok(ns, c, {lazy('D')}, ok, {lazy_scoped('D', 'clD')}), (bind_in(ns, c, {lazy('D')}, B, clB), bind_val(ns, c, {lazy('D')}, {Wg}, Sd.up_env(ns, {SZ}, Con{{{Wg}, Nil{{}}}}, (sg, Unit{{}})))))"
fin = f"gives_map(S.Val.Has(ds, ns, {cB}, {bk('B')}, {Wg}), {went(Wg, has(tm, Wg))}, {go('p', j2, 'lg1')}, ih2(lg1, {pre2}), pB => ({{==}}, {sig}))"
body = then(job, has(bk("D"), f"Ck.Val.kindof(q, {Wg})"), go("p", j1, "log"), f"ih1(log, (ok, (clD, kind_in(ns, {SZ}, q, {Wg}, (sg, Unit{{}})))))", f"l1 => {go('p', j2, 'l1')}", f"lg1 => pD => {fin}")
out.append("# Th.Typed.sig: the kind under the binder is the kind, moved up\n" + lemma("job_sig", ", ~id: Ident(ns), ~b1: Sd.Bind1(ns)", "+c: Ck.Scope, +q: Bk.Quan, +D: T.Tm, +B: T.Tm, +g: M.Val", job, [("ih1", ih(j1)), ("ih2", f"IH(ds, ns, tt, tb, p, {j2})")], f"  match pre:\n    case (+ok, (+clD, (clB, (+sg, _)))):\n      {body}"))
s = open(PATH).read()
i, j = s.find(MARK), s.find(END)
assert j > 0
head = s[:i] if i >= 0 else s[:j]
open(PATH, "w").write(head.rstrip("\n") + "\n\n" + MARK + "\n\n" + "\n".join(out).rstrip("\n") + "\n\n" + s[j:])

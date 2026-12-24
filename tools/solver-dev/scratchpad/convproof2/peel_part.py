# The part of gen_sound.py for C.Val.peel: peel_ok with one case for each constructor.
import re
from gen_scoped import VAL, TM, pat, exp, IC, AL, AR, two, three, tmf
def part(emit, B, VS, SC, U):
    UU = f"({U}, {U})"
    N = "ns, l"
    def C(t, env, d): return f"V.Tm.close(ns, l, {t}, {env}, {d}n)"
    def AB(sp): return f"V.Args.back(ns, l, {sp})"
    def SPN(sp, t): return f"Ev.Term.spine({AB(sp)}, {t})"
    def PEEL(v, sp): return f"C.Val.peel(p, {v}, {sp})"
    def OK(v, sp, src): return f"Peel.Ok(C.Val.is_stop({PEEL(v, sp)}), ds, ns, l, {src}, {PEEL(v, sp)})"
    def IH(v, sp, sv, ssp="ssp"): return f"peel_ok(p, ds, ns, l, {v}, {sp}, {sv}, {ssp})"
    def LZ(c): return f"(({c}, se), {U})"
    def STEP(v, sp, s, s2, run, ih): return f"pk_step(ds, ns, l, C.Val.is_stop({PEEL(v, sp)}), {SPN(sp, s)}, {SPN(sp, s2)}, {PEEL(v, sp)}, Mp.spine_pars(ds, {AB(sp)}, {s}, {s2}, {run}), {ih})"
    emit(f"""
# Peeling
# -------

# what C.Val.peel gives, when it is w, for the term s: nothing when the fuel ended (stop)
def Peel.Ok(stop: Bool, ds: List<&2, Bk.Def>, ns: Sh.Names, +l: Nat, s: Bk.Term, +w: M.Val) -> Type:
  match stop:
    case True{{}}:
      Unit
    case False{{}}:
      Sigma<Th.Pars<ds, s, {B('w')}>, _ => {VS('w')}>

def pk_step(-ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, stop: Bool, -s: Bk.Term, -s2: Bk.Term, -w: M.Val, run: Th.Pars<ds, s, s2>, x: Peel.Ok(stop, ds, ns, l, s2, w)) -> Peel.Ok(stop, ds, ns, l, s, w):
  match stop:
    case True{{}}:
      {U}
    case False{{}}:
      match x:
        case (r, sw):
          (P.trans(ds, s, s2, {B('w')}, run, r), sw)

# a well scoped call on one more well scoped argument
def rigid_scoped(-ns: Sh.Names, -l: Nat, g: M.Head, -q: Bk.Quan, -x: M.Val, -xs: List<&2, M.Arg>, sx: {VS('x')}, sg: {VS('M.Val.Rigid{g, xs}')}) -> {VS('M.Val.Rigid{g, Con{M.Arg{q, x}, xs}}')}:
  match g:
    case M.Head.Var{{i}}:
      ((sx, sg), {U})
    case M.Head.Def{{d}}:
      ((sx, sg), {U})
    case M.Head.Out{{k}}:
      ((sx, sg), {U})
    case M.Head.Cut{{f}}:
      ((sx, sg), {U})
    case M.Head.Rwt{{e, P, f, env}}:
      ((sx, sg), {U})

# the term of a well scoped value on well scoped arguments reduces to the term of what
# C.Val.peel gives for them, and that is well scoped
def peel_ok(n: Nat, -ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, v: M.Val, sp: List<&2, M.Arg>, sv: {VS('v')}, ssp: V.Args.Scoped(ns, l, sp)) -> Peel.Ok(C.Val.is_stop(C.Val.peel(n, v, sp)), ds, ns, l, {SPN('sp', B('v'))}, C.Val.peel(n, v, sp)):
  match n v sp:
    case 0n _ _:
      {U}
    case 1n++p M.Val.Stop{{}} Nil{{}}:
      {U}
    case 1n++p M.Val.Stop{{}} Con{{y, yt}}:
      {U}""")
    def row(v, sp, body): emit(f"    case 1n++p {v} {sp}:\n      {body}")
    def MS(p, body): return f"match sv:\n        case {p}:\n          {body}"
    EP = "((+c, +se), _)"
    E = "V.Env.back(ns, l, env)"
    def lz(t): return f"M.Val.Lazy{{{t}, env}}"
    def t_let():
        cv, cf = two("tv", "tf", 0, 1)
        nv = "M.Val.Lazy{tf, Con{M.Val.Lazy{tv, env}, env}}"
        return STEP(nv, "sp", f"Bk.Term.Let{{tq, {C('tv', 'env', 0)}, {C('tf', 'env', 1)}}}", C("tf", "Con{M.Val.Lazy{tv, env}, env}", 0), f"Mp.unlet_pars(ds, ns, l, tq, tf, env, {lz('tv')})", IH(nv, "sp", f"(({cf}, (({cv}, se), se)), {U})"))
    def t_ann():
        cx, cA = C("tx", "env", 0), C("tA", "env", 0)
        return STEP(lz("tx"), "sp", f"Bk.Term.Ann{{{cx}, {cA}}}", cx, f"P.one(ds, Bk.Term.Ann{{{cx}, {cA}}}, {cx}, Th.Par.unann{{{cx}, {cA}, P.refl(ds, {cx}), {{==}}}})", IH(lz("tx"), "sp", f"(({two('tx', 'tA')[0]}, se), {U})"))
    def t_eql():
        a, b, c = three("ta", "tb2", "tA")
        return IH(f"M.Val.Eql{{{lz('ta')}, {lz('tb2')}, {lz('tA')}}}", "sp", f"(({LZ(a)}, ({LZ(b)}, {LZ(c)})), {U})")
    def t_rwt():
        a, b, c = three("te", "tP", "tf", 2)
        return IH(f"M.Val.Rigid{{M.Head.Rwt{{{lz('te')}, tP, tf, env}}, Nil{{}}}}", "sp", f"(({LZ(a)}, ({b}, ({c}, se))), {U})")
    def t_bin(k):
        cA, cB = two("tA", "tB", 0, 1)
        return IH(f"M.Val.{k}{{tq, {lz('tA')}, tB, env}}", "sp", f"(({LZ(cA)}, ({cB}, se)), {U})")
    def t_two(k, q=""):
        ca, cb = two("ta", "tb2")
        return IH(f"M.Val.{k}{{{q}{lz('ta')}, {lz('tb2')}}}", "sp", f"(({LZ(ca)}, {LZ(cb)}), {U})")
    AT = "M.Env.at(env, ti)"
    T = {
        "Var": lambda: f"%Equal.sym(Bk.Term, Ev.Env.sub({E}, ti), {B(AT)}, Mp.at_back(ns, l, env, ti, c)) : {OK(AT, 'sp', SPN('sp', '_'))}\n          " + IH(AT, "sp", f"Ss.at_scoped({N}, env, ti, se)"),
        "Ref": lambda: IH("M.Val.Rigid{M.Head.Def{td}, Nil{}}", "sp", UU),
        "Out": lambda: IH("M.Val.Rigid{M.Head.Out{tj}, Nil{}}", "sp", UU),
        "Ann": t_ann, "Let": t_let,
        "Typ": lambda: IH(f"M.Val.Typ{{{lz('tq')}}}", "sp", f"({LZ('c')}, {U})"),
        "Min": lambda: t_two("Min"), "All": lambda: t_bin("All"), "Sig": lambda: t_bin("Sig"),
        "App": lambda: IH(lz("tf"), f"Con{{M.Arg{{tq, {lz('tx')}}}, sp}}", f"(({two('tf', 'tx')[0]}, se), {U})", f"({LZ(two('tf', 'tx')[1])}, ssp)"),
        "Tup": lambda: t_two("Tup", "tq, "),
        "Prj": lambda: IH("M.Val.Prj{th, env}", "sp", f"((c, se), {U})"),
        "Enu": lambda: IH("M.Val.Enu{tks}", "sp", UU), "Lab": lambda: IH("M.Val.Lab{tj}", "sp", UU),
        "Mat": lambda: IH("M.Val.Mat{tj, th, tm, env}", "sp", f"(({two('th', 'tm')[0]}, ({two('th', 'tm')[1]}, se)), {U})"),
        "Efq": lambda: IH("M.Val.Efq{}", "sp", UU), "Eql": t_eql, "Rfl": lambda: IH("M.Val.Rfl{}", "sp", UU), "Rwt": t_rwt,
    }
    def beta(q, f):
        nv = f"M.Val.Lazy{{{f}, Con{{x, env}}}}"
        return f"match ssp:\n            case (sx, sr):\n              " + STEP(nv, "rest", f"Bk.Term.App{{xq, Bk.Term.Lam{{{q}, {C(f, 'env', 1)}}}, {B('x')}}}", C(f, "Con{x, env}", 0), f"Mp.beta_pars(ds, ns, l, xq, {q}, {f}, env, x)", IH(nv, "rest", f"((c, Ss.con_scoped({N}, x, env, sx, se)), {U})", "sr"))
    CON = "Con{M.Arg{+xq, +x}, +rest}"
    for name, fields in TM:
        tp = "M.Val.Lazy{" + pat("T.Tm.", name, tmf(fields), "t") + ", +env}"
        if name == "Lam":
            row(tp, "Nil{}", MS(EP, IH("M.Val.Lam{tq, tf, env}", "Nil{}", f"((c, se), {U})")))
            row(tp, CON, MS(EP, beta("tq", "tf")))
        else:
            body = MS(EP, T[name]())
            row(tp, "Nil{}", re.sub(r"\bsp\b", "Nil{}", body))
            row(tp, "Con{M.Arg{+yq, +y}, +yt}", re.sub(r"\bsp\b", "Con{M.Arg{yq, y}, yt}", body))
    for name, fields in VAL:
        if name in ("Stop", "Lazy"): continue
        vp, ve = pat("M.Val.", name, fields, "a"), exp("M.Val.", name, fields, "a")
        row(vp, "Nil{}", f"(P.one(ds, {B(ve)}, {B(ve)}, P.refl(ds, {B(ve)})), sv)")
        if name == "Lam":
            emit(f"    case 1n++p M.Val.Lam{{+tq, +tf, +env}} {CON}:\n      " + MS(EP, beta("tq", "tf")))
        elif name == "Rigid":
            nv = "M.Val.Rigid{ah, Con{M.Arg{xq, x}, asp}}"
            row(vp, CON, f"match ssp:\n        case (sx, sr):\n          %Cv.back_app(ns, l, ah, xq, x, asp) : {OK(nv, 'rest', SPN('rest', '_'))}\n          " + IH(nv, "rest", "rigid_scoped(ns, l, ah, xq, x, asp, sx, sv)", "sr"))
        else:
            row(vp, CON, f"match ssp:\n        case (sx, sr):\n          " + IH(f"M.Val.Rigid{{M.Head.Cut{{{ve}}}, Con{{M.Arg{{xq, x}}, Nil{{}}}}}}", "rest", f"((sx, (sv, {U})), {U})", "sr"))
    W = "C.Val.peel(1000n, v, Nil{})"
    emit(f"""
def peel_fin(-ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, -v: M.Val, stop: Bool, -w: M.Val, x: Peel.Ok(stop, ds, ns, l, {B('v')}, w)) -> Cv.Forced.if({SC}, stop, ds, ns, l, v, w):
  match stop:
    case True{{}}:
      {U}
    case False{{}}:
      x

# PEELS: C.Val.peel reaches its result by steps of the theory, and keeps values well scoped
def peels(~ds: List<&2, Bk.Def>, ~ns: Sh.Names) -> Cv.Peels({SC}, ds, ns):
  l0 => v0 => sv => (+l = l0; +v = v0; peel_fin(ds, ns, l, v, C.Val.is_stop({W}), {W}, peel_ok(1000n, ds, ns, l, v, Nil{{}}, sv, {U})))

# when C.Val.alike says yes for two values that are well scoped under l binders, their terms
# convert in the theory of the book ds, with no table of bodies
def alike_sound(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~b1: Bind1(ns), ~b2: Bind2(ns), +l: Nat, +a: M.Val, +b: M.Val, sa: {VS('a')}, sb: {VS('b')}, e: {{C.Val.alike(l, a, b) == True{{}} : Bool}}) -> Th.Conv<ds, {B('a')}, {B('b')}>:
  Cv.alike_conv(ds, {SC}, ns, peels(ds, ns), parts(ds, ns, b1, b2), l, a, b, sa, sb, e)
""")

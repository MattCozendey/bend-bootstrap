# Writes src/Solver/Terms/proofs/scoped.bend whole: the lemmas of the invariant, and run_scoped
# with one case for each constructor (the rows of ../machineproof/gen_machine.py).
import re
PATH = "/home/user/bend-bootstrap/src/Solver/Terms/proofs/scoped.bend"
VAL = [("Rigid", ["h", "sp"]), ("Lam", ["q", "f", "env"]), ("Prj", ["h", "env"]), ("Mat", ["j", "h", "m", "env"]),
    ("Efq", []), ("Typ", ["q"]), ("Min", ["a", "b"]), ("All", ["q", "A", "B", "env"]), ("Sig", ["q", "A", "B", "env"]),
    ("Tup", ["q", "a", "b"]), ("Enu", ["ks"]), ("Lab", ["j"]), ("Eql", ["a", "b", "A"]), ("Rfl", []),
    ("Lazy", ["t", "env"]), ("Stop", [])]
TM = [("Var", ["i"]), ("Ref", ["d"]), ("Out", ["j"]), ("Ann", ["x", "A"]), ("Let", ["q", "v", "f"]), ("Typ", ["q"]),
    ("Min", ["a", "b"]), ("All", ["q", "A", "B"]), ("Lam", ["q", "f"]), ("App", ["q", "f", "x"]), ("Sig", ["q", "A", "B"]),
    ("Tup", ["q", "a", "b"]), ("Prj", ["h"]), ("Enu", ["ks"]), ("Lab", ["j"]), ("Mat", ["j", "h", "m"]), ("Efq", []),
    ("Eql", ["a", "b", "A"]), ("Rfl", []), ("Rwt", ["e", "P", "f"])]
HEAD = [("Var", ["i"]), ("Def", ["d"]), ("Out", ["j"]), ("Cut", ["f"]), ("Rwt", ["e", "P", "f", "env"])]
FRAME = [("arg", ["q", "x", "env"]), ("app", ["q", "x"]), ("fun", ["q", "f"]), ("let", ["f", "env"]), ("rwt", ["P", "f", "env"]),
    ("min_a", ["b", "env"]), ("min_b", ["a"]), ("tup_a", ["q", "b", "env"]), ("tup_b", ["q", "a"]),
    ("walk", ["d", "sp", "tree", "env", "q", "args"])]
# the patterns of V.Env.Scoped, for a match on a value
VPAT = ["M.Val.Rigid{M.Head.Var{i}, Nil{}}", "M.Val.Rigid{M.Head.Def{d}, Nil{}}", "M.Val.Rigid{M.Head.Out{k}, Nil{}}",
    "M.Val.Rigid{M.Head.Cut{f}, Nil{}}", "M.Val.Rigid{M.Head.Rwt{e, P, f, env}, Nil{}}", "M.Val.Rigid{h, Con{M.Arg{q, x}, sp}}",
    "M.Val.Lam{q, f, env}", "M.Val.Prj{h, env}", "M.Val.Mat{k, h, m, env}", "M.Val.Efq{}", "M.Val.Typ{q}", "M.Val.Min{a, b}",
    "M.Val.All{q, A, B, env}", "M.Val.Sig{q, A, B, env}", "M.Val.Tup{q, a, b}", "M.Val.Enu{ks}", "M.Val.Lab{k}",
    "M.Val.Eql{a, b, A}", "M.Val.Rfl{}", "M.Val.Lazy{t, env}", "M.Val.Stop{}"]
def pat(prefix, name, fields, tag): return prefix + name + "{" + ", ".join("+" + tag + f for f in fields) + "}"
def exp(prefix, name, fields, tag): return prefix + name + "{" + ", ".join(tag + f for f in fields) + "}"
out = []
def emit(s): out.append(s.rstrip("\n") + "\n")
U = "Unit{}"
UU = "(Unit{}, Unit{})"
N = "ns, l"
def VS(v): return f"V.Val.Scoped(ns, l, {v})"
def ES(v): return f"V.Env.Scoped(ns, l, {v})"
def FS(k): return f"V.Frames.Scoped(ns, l, {k})"
def AS(k): return f"V.Args.Scoped(ns, l, {k})"
def SS(m, k): return f"V.State.Scoped(ns, l, {m}, {k})"
def IC(t, n=0, env="env"): return f"Th.Term.is_closed(Mn.Tm.back(ns, {t}), {str(n) + 'n+' if n else ''}V.Env.len({env}))"
def AL(a, b, h): return f"K.and.l({a}, {b}, {h})"
def AR(a, b, h): return f"K.and.r({a}, {b}, {h})"
def AND(a, b): return f"Bool.and({a}, {b})"
def WALK(d, sp, tree, env, args): return f"M.Mode.walk{{{d}, {sp}, {tree}, {env}, {args}}}"
CALLV = lambda d, sp: f"M.Val.Rigid{{M.Head.Def{{{d}}}, {sp}}}"
PN = "-ns: Sh.Names, -l: Nat"
PP = "+ns: Sh.Names, +l: Nat"

emit(f"""import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as T
import ../live.bend as L
import ../show.bend as Sh
import ../meaning.bend as Mn
import ../machine.bend as M
import ../values.bend as V
import ./machine.bend as Mp

# The machine: a run keeps its values well scoped
# ===============================================
#
# V.Val.Scoped (../values.bend) is an invariant of M.Machine.run: run_scoped. The table gives
# only closed bodies (V.Table.Agrees). A run that stops for fuel gives M.Val.Stop{{}}, which is
# well scoped.

# Lists of values
# ---------------

# a well scoped value in front of well scoped values
def con_scoped({PN}, v: M.Val, -rest: List<&2, M.Val>, sv: {VS('v')}, sr: {ES('rest')}) -> {ES('Con{v, rest}')}:
  match v:""")
for p in VPAT: emit(f"    case {p}:\n      match sv:\n        case (x, _):\n          (x, sr)")
emit(f"""
def head_scoped({PN}, v: M.Val, -rest: List<&2, M.Val>, s: {ES('Con{v, rest}')}) -> {VS('v')}:
  match v:""")
for p in VPAT: emit(f"    case {p}:\n      match s:\n        case (x, _):\n          (x, {U})")
emit(f"""
def tail_scoped({PN}, v: M.Val, -rest: List<&2, M.Val>, s: {ES('Con{v, rest}')}) -> {ES('rest')}:
  match v:""")
for p in VPAT: emit(f"    case {p}:\n      match s:\n        case (_, r):\n          r")
emit(f"""
# the value of a variable is well scoped: a variable of no value gives M.Val.Stop{{}}
def at_scoped({PN}, env: List<&2, M.Val>, i: Nat, se: {ES('env')}) -> {VS('M.Env.at(env, i)')}:
  match env i:
    case Nil{{}} _:
      {UU}
    case Con{{v, rest}} 0n:
      head_scoped({N}, v, rest, se)
    case Con{{v, rest}} 1n+j:
      at_scoped({N}, rest, j, tail_scoped({N}, v, rest, se))

# the arguments of a well scoped call, the first one first
def args_of({PN}, sp: List<&2, M.Arg>, -acc: List<&2, M.Arg>, -d: Nat, s: {VS(CALLV('d', 'sp'))}, sa: {AS('acc')}) -> {AS('M.Args.of(sp, acc)')}:
  match sp:
    case Nil{{}}:
      sa
    case Con{{M.Arg{{q, x}}, rest}}:
      match s:
        case ((sx, sr), _):
          args_of({N}, rest, Con{{M.Arg{{q, x}}, acc}}, d, sr, (sx, sa))

def frames_on({PN}, args: List<&2, M.Arg>, -k: List<&2, M.Frame>, sa: {AS('args')}, sk: {FS('k')}) -> {FS('Mp.Frames.on(args, k)')}:
  match args:
    case Nil{{}}:
      sk
    case Con{{M.Arg{{q, x}}, rest}}:
      match sa:
        case (sx, sr):
          (sx, frames_on({N}, rest, k, sr, sk))

def on_scoped({PP}, args: List<&2, M.Arg>, -mode: M.Mode, -k: List<&2, M.Frame>, st: {SS('mode', 'Mp.Frames.on(args, k)')}) -> {SS('M.Mode.on(args, mode)', 'k')}:
  match args:
    case Nil{{}}:
      st
    case Con{{M.Arg{{q, x}}, rest}}:
      on_scoped({N}, rest, M.Mode.push{{M.Frame.app{{q, x}}, mode}}, k, st)

# Steps
# -----

def sc_def(-ds: List<&2, Bk.Def>, {PP}, body: Maybe<&2, T.Tm>, +d: Nat, +sp: List<&2, M.Arg>, -k: List<&2, M.Frame>, ea: V.Entry.Agrees(ds, ns, d, body), +s: {VS(CALLV('d', 'sp'))}, sk: {FS('k')}) -> {SS('M.Mode.of_def(body, d, sp)', 'k')}:
  match body:
    case None{{}}:
      (s, sk)
    case Some{{v}}:
      match ea:
        case (n, (A, (o, (eg, ec)))):
          ((s, (ec, ({U}, args_of({N}, sp, Nil{{}}, d, s, {U})))), sk)

def sc_bind({PP}, live: Bool, -v: T.Tm, -env: List<&2, M.Val>, -frame: M.Frame, -dead: M.Mode, -k: List<&2, M.Frame>, a: {SS('M.Mode.eval{v, env}', 'Con{frame, k}')}, b: {SS('dead', 'k')}) -> {SS('M.Mode.bind(live, v, env, frame, dead)', 'k')}:
  match live:
    case True{{}}:
      a
    case False{{}}:
      b

def sc_mat({PP}, same: Bool, -q: Bk.Quan, -j: T.Label, -h: T.Tm, -m: T.Tm, -env: List<&2, M.Val>, -k: List<&2, M.Frame>, a: {SS('M.Mode.eval{h, env}', 'k')}, b: {SS('M.Mode.eval{m, env}', 'Con{M.Frame.app{q, M.Val.Lab{j}}, k}')}) -> {SS('M.Mode.mat(same, q, j, h, m, env)', 'k')}:
  match same:
    case True{{}}:
      a
    case False{{}}:
      b

def sc_walk_mat({PP}, same: Bool, -d: Nat, -sp: List<&2, M.Arg>, -q: Bk.Quan, -j: T.Label, -h: T.Tm, -m: T.Tm, -env: List<&2, M.Val>, -args: List<&2, M.Arg>, -k: List<&2, M.Frame>, a: {SS(WALK('d', 'sp', 'h', 'env', 'args'), 'k')}, b: {SS(WALK('d', 'sp', 'm', 'env', 'Con{M.Arg{q, M.Val.Lab{j}}, args}'), 'k')}) -> {SS('M.Mode.walk_mat(same, d, sp, q, j, h, m, env, args)', 'k')}:
  match same:
    case True{{}}:
      a
    case False{{}}:
      b

def sc_walk_app({PP}, node: Bool, -d: Nat, -sp: List<&2, M.Arg>, -q: Bk.Quan, -f: T.Tm, -v: Nat, -env: List<&2, M.Val>, -args: List<&2, M.Arg>, -k: List<&2, M.Frame>, a: {SS(WALK('d', 'sp', 'f', 'env', 'Con{M.Arg{q, M.Env.at(env, v)}, args}'), 'k')}, b: {SS('M.Mode.on(args, M.Mode.eval{T.Tm.App{q, f, T.Tm.Var{v}}, env})', 'k')}) -> {SS('M.Mode.walk_app(node, d, sp, q, f, v, env, args)', 'k')}:
  match node:
    case True{{}}:
      a
    case False{{}}:
      b

# the meet of two well scoped values, as the machine picks it
def sc_pick({PN}, a2: Bool, b2: Bool, a0: Bool, b0: Bool, both1: Bool, -a: M.Val, -b: M.Val, sa: {VS('a')}, sb: {VS('b')}) -> {VS('M.Val.qmin.pick(a2, b2, a0, b0, both1, a, b)')}:
  match a2:
    case True{{}}:
      sb
    case False{{}}:
      match b2:
        case True{{}}:
          sa
        case False{{}}:
          match a0:
            case True{{}}:
              {UU}
            case False{{}}:
              match b0:
                case True{{}}:
                  {UU}
                case False{{}}:
                  match both1:
                    case True{{}}:
                      {UU}
                    case False{{}}:
                      ((sa, sb), {U})

# The run
# -------

# a run from a well scoped state gives a well scoped value. It takes the hypothesis on the
# table once for each unit of fuel: a function is used once
def run_scoped(n: Nat, -ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +tb: M.Table<T.Tm>, ag: V.Many(n, V.Table.Agrees(ds, ns, tb)), mode: M.Mode, k: List<&2, M.Frame>, -log: List<&2, Nat>, inv: {SS('mode', 'k')}) -> {VS('M.Ran.val(M.Machine.run(n, tb, mode, k, log))')}:
  match n ag mode k:
    case 0n _ _ _:
      {UU}
""")
def row(mode, k, body): emit(f"    case 1n+p Tuple{{ag1, ags}} {mode} {k}:\n      {body}")
def RUN(mode, k, pf, log="log"): return f"run_scoped(p, ds, ns, l, tb, ags, {mode}, {k}, {log}, {pf})"
def MI(p, body): return f"match inv:\n        case {p}:\n          {body}"
def V_(name, fields, tag): return exp("M.Val.", name, fields, tag)
def T_(name, fields, tag): return exp("T.Tm.", name, fields, tag)
LOGD = lambda d: f"M.Log.put(log, M.Log.body({d}))"
GET = lambda d: f"M.Table.get(T.Tm, tb, {d})"
row("M.Mode.push{frame, then}", "k", RUN("then", "Con{frame, k}", "inv"))

# a term
EP = "((+c, +se), +sk)"
def LZ(c): return f"(({c}, se), {U})"
def two(x, y, nx=0, ny=0): return AL(IC(x, nx), IC(y, ny), "c"), AR(IC(x, nx), IC(y, ny), "c")
def three(x, y, z, ny=0):
    r = AND(IC(x), IC(y, ny))
    c12 = AL(r, IC(z), "c")
    return AL(IC(x), IC(y, ny), c12), AR(IC(x), IC(y, ny), c12), AR(r, IC(z), "c")
def BIND(v, frame, dead, a, b): return f"sc_bind({N}, Ev.Quan.live(tq), {v}, env, {frame}, {dead}, k, {a}, {b})"
def e_let():
    cv, cf = two("tv", "tf", 0, 1)
    fr, dead = "M.Frame.let{tf, env}", "M.Mode.eval{tf, Con{M.Val.Lazy{tv, env}, env}}"
    return RUN(f"M.Mode.bind(Ev.Quan.live(tq), tv, env, {fr}, {dead})", "k", BIND("tv", fr, dead, f"(({cv}, se), (({cf}, se), sk))", f"(({cf}, (({cv}, se), se)), sk)"))
def e_tup():
    ca, cb = two("ta", "tb2")
    fr, dead = "M.Frame.tup_a{tq, tb2, env}", "M.Mode.push{M.Frame.tup_b{tq, M.Val.Lazy{ta, env}}, M.Mode.eval{tb2, env}}"
    return RUN(f"M.Mode.bind(Ev.Quan.live(tq), ta, env, {fr}, {dead})", "k", BIND("ta", fr, dead, f"(({ca}, se), (({cb}, se), sk))", f"(({cb}, se), ({LZ(ca)}, sk))"))
def e_bin(ctor):
    cA, cB = two("tA", "tB", 0, 1)
    return RUN(f"M.Mode.ret{{M.Val.{ctor}{{tq, M.Val.Lazy{{tA, env}}, tB, env}}}}", "k", f"((({LZ(cA)}, ({cB}, se)), {U}), sk)")
def e_eql():
    a, b, c = three("ta", "tb2", "tA")
    return RUN("M.Mode.ret{M.Val.Eql{M.Val.Lazy{ta, env}, M.Val.Lazy{tb2, env}, M.Val.Lazy{tA, env}}}", "k", f"((({LZ(a)}, ({LZ(b)}, {LZ(c)})), {U}), sk)")
def e_rwt():
    a, b, c = three("te", "tP", "tf", 2)
    return RUN("M.Mode.eval{te, env}", "Con{M.Frame.rwt{tP, tf, env}, k}", f"(({a}, se), (({b}, ({c}, se)), sk))")
def RETU(v): return RUN(f"M.Mode.ret{{{v}}}", "k", f"({UU}, sk)")
EVAL = {
    "Var": lambda: RUN("M.Mode.ret{M.Env.at(env, ti)}", "k", f"(at_scoped({N}, env, ti, se), sk)"),
    "Ref": lambda: RUN(f"M.Mode.of_def({GET('td')}, td, Nil{{}})", "k", f"sc_def(ds, {N}, {GET('td')}, td, Nil{{}}, k, ag1(td), {UU}, sk)", LOGD("td")),
    "Out": lambda: RETU("M.Val.Rigid{M.Head.Out{tj}, Nil{}}"),
    "Ann": lambda: RUN("M.Mode.eval{tx, env}", "k", f"(({two('tx', 'tA')[0]}, se), sk)"),
    "Let": e_let,
    "Typ": lambda: RUN("M.Mode.ret{M.Val.Typ{M.Val.Lazy{tq, env}}}", "k", f"(({LZ('c')}, {U}), sk)"),
    "Min": lambda: RUN("M.Mode.eval{ta, env}", "Con{M.Frame.min_a{tb2, env}, k}", f"(({two('ta', 'tb2')[0]}, se), (({two('ta', 'tb2')[1]}, se), sk))"),
    "All": lambda: e_bin("All"),
    "Lam": lambda: RUN("M.Mode.ret{M.Val.Lam{tq, tf, env}}", "k", f"({LZ('c')}, sk)"),
    "App": lambda: RUN("M.Mode.eval{tf, env}", "Con{M.Frame.arg{tq, tx, env}, k}", f"(({two('tf', 'tx')[0]}, se), (({two('tf', 'tx')[1]}, se), sk))"),
    "Sig": lambda: e_bin("Sig"),
    "Tup": e_tup,
    "Prj": lambda: RUN("M.Mode.ret{M.Val.Prj{th, env}}", "k", f"({LZ('c')}, sk)"),
    "Enu": lambda: RETU("M.Val.Enu{tks}"),
    "Lab": lambda: RETU("M.Val.Lab{tj}"),
    "Mat": lambda: RUN("M.Mode.ret{M.Val.Mat{tj, th, tm, env}}", "k", f"((({two('th', 'tm')[0]}, ({two('th', 'tm')[1]}, se)), {U}), sk)"),
    "Efq": lambda: RETU("M.Val.Efq{}"),
    "Eql": e_eql,
    "Rfl": lambda: RETU("M.Val.Rfl{}"),
    "Rwt": e_rwt,
}
def tmf(fields): return ["b2" if f == "b" else f for f in fields]
for name, fields in TM:
    row("M.Mode.eval{" + pat("T.Tm.", name, tmf(fields), "t") + ", +env}", "+k", MI(EP, EVAL[name]()))

# a value comes back
LP = "(((c, se), _), sk)"
row("M.Mode.ret{M.Val.Stop{}}", "Nil{}", UU)
row("M.Mode.ret{M.Val.Lazy{at, aenv}}", "Nil{}", MI(LP, RUN("M.Mode.eval{at, aenv}", "Nil{}", "((c, se), sk)")))
for fname, ff in FRAME:
    fp, fe = pat("M.Frame.", fname, ff, "f"), exp("M.Frame.", fname, ff, "f")
    row("M.Mode.ret{M.Val.Stop{}}", "Con{" + fp + ", k}", UU)
    row("M.Mode.ret{M.Val.Lazy{at, aenv}}", "Con{" + fp + ", k}", MI(LP, RUN("M.Mode.eval{at, aenv}", "Con{" + fe + ", k}", "((c, se), sk)")))
def r_arg(v):
    fr, dead = f"M.Frame.fun{{fq, {v}}}", f"M.Mode.call{{{v}, fq, M.Val.Lazy{{fx, fenv}}}}"
    return "(+c, +se)", RUN(f"M.Mode.bind(Ev.Quan.live(fq), fx, fenv, {fr}, {dead})", "k", f"sc_bind({N}, Ev.Quan.live(fq), fx, fenv, {fr}, {dead}, k, ((c, se), (sv, sk)), ((sv, ((c, se), {U})), sk))")
RET = {
    "arg": r_arg,
    "app": lambda v: ("sx", RUN(f"M.Mode.call{{{v}, fq, fx}}", "k", "((sv, sx), sk)")),
    "fun": lambda v: ("sf", RUN(f"M.Mode.call{{ff, fq, {v}}}", "k", "((sf, sv), sk)")),
    "let": lambda v: ("(c, se)", RUN(f"M.Mode.eval{{ff, Con{{{v}, fenv}}}}", "k", f"((c, con_scoped({N}, {v}, fenv, sv, se)), sk)")),
    "rwt": lambda v: ("(cP, (cf, se))", RUN(f"M.Mode.ret{{M.Val.Rigid{{M.Head.Rwt{{{v}, fP, ff, fenv}}, Nil{{}}}}}}", "k", f"(((sv, (cP, (cf, se))), {U}), sk)")),
    "min_a": lambda v: ("(c, se)", RUN("M.Mode.eval{fb, fenv}", f"Con{{M.Frame.min_b{{{v}}}, k}}", "((c, se), (sv, sk))")),
    "min_b": lambda v: ("sa", RUN(f"M.Mode.ret{{M.Val.qmin(fa, {v})}}", "k", f"(sc_pick({N}, M.Val.is_quan(fa, Bk.Quan.Q2{{}}), M.Val.is_quan({v}, Bk.Quan.Q2{{}}), M.Val.is_quan(fa, Bk.Quan.Q0{{}}), M.Val.is_quan({v}, Bk.Quan.Q0{{}}), M.Val.is_quan(fa, Bk.Quan.Q1{{}}) && M.Val.is_quan({v}, Bk.Quan.Q1{{}}), fa, {v}, sa, sv), sk)")),
    "tup_a": lambda v: ("(c, se)", RUN("M.Mode.eval{fb, fenv}", f"Con{{M.Frame.tup_b{{fq, {v}}}, k}}", "((c, se), (sv, sk))")),
    "tup_b": lambda v: ("sa", RUN(f"M.Mode.ret{{M.Val.Tup{{fq, fa, {v}}}}}", "k", f"(((sa, sv), {U}), sk)")),
    "walk": lambda v: ("(ssp, (ct, (se, sargs)))", RUN(f"M.Mode.walk{{fd, fsp, ftree, fenv, Con{{M.Arg{{fq, {v}}}, fargs}}}}", "k", "((ssp, (ct, (se, (sv, sargs)))), sk)")),
}
for name, fields in VAL:
    if name in ("Stop", "Lazy"): continue
    vp, ve = pat("M.Val.", name, fields, "a"), V_(name, fields, "a")
    row("M.Mode.ret{" + vp + "}", "Nil{}", MI("(sv, _)", "sv"))
    for fname, ff in FRAME:
        fpat, body = RET[fname](ve)
        if name == "Rfl" and fname == "rwt":
            body = RUN("M.Mode.eval{ff, fenv}", "k", "((cf, se), sk)")
        row("M.Mode.ret{" + vp + "}", "Con{" + pat("M.Frame.", fname, ff, "f") + ", +k}", MI(f"(+sv, ({fpat}, +sk))", body))

# a function takes an argument
def CUT(f, x): return RUN(f"M.Mode.ret{{M.Val.Rigid{{M.Head.Cut{{{f}}}, Con{{M.Arg{{q, {x}}}, Nil{{}}}}}}}}", "k", f"(((sx, (sf, {U})), {U}), sk)")
CP = "((sf, sx), sk)"
for name, fields in VAL:
    fp, fe = pat("M.Val.", name, fields, "a"), V_(name, fields, "a")
    def crow(x, body, fp=fp): row("M.Mode.call{" + fp + ", +q, " + x + "}", "+k", body)
    if name == "Stop":
        row("M.Mode.call{M.Val.Stop{}, q, x}", "k", UU)
    elif name == "Lazy":
        crow("+x", MI("((((c, se), _), sx), sk)", RUN("M.Mode.eval{at, aenv}", "Con{M.Frame.app{q, x}, k}", "((c, se), (sx, sk))")))
    elif name == "Lam":
        crow("+x", MI("((((c, se), _), sx), sk)", RUN("M.Mode.eval{af, Con{x, aenv}}", "k", f"((c, con_scoped({N}, x, aenv, sx, se)), sk)")))
    elif name in ("Prj", "Mat"):
        for xname, xf in VAL:
            xp, xe = pat("M.Val.", xname, xf, "b"), V_(xname, xf, "b")
            if xname == "Lazy":
                crow(xp, MI("((sf, ((c, se), _)), sk)", RUN("M.Mode.eval{bt, benv}", f"Con{{M.Frame.fun{{q, {fe}}}, k}}", "((c, se), (sf, sk))")))
            elif name == "Prj" and xname == "Tup":
                crow(xp, MI("((((c, se), _), ((sa, sb), _)), sk)", RUN("M.Mode.eval{ah, aenv}", "Con{M.Frame.app{Ev.Quan.fld(bq, q), ba}, Con{M.Frame.app{q, bb}, k}}", "((c, se), (sa, (sb, sk)))")))
            elif name == "Mat" and xname == "Lab":
                crow(xp, MI("((((ch, (cm, +se)), _), _), +sk)", RUN("M.Mode.mat(T.Label.is_eq(bj, aj), q, bj, ah, am, aenv)", "k", f"sc_mat({N}, T.Label.is_eq(bj, aj), q, bj, ah, am, aenv, k, ((ch, se), sk), ((cm, se), ({UU}, sk)))")))
            else:
                crow(xp, MI(CP, CUT(fe, xe)))
    elif name == "Rigid":
        for hname, hf in HEAD:
            hp, he = pat("M.Head.", hname, hf, "h"), exp("M.Head.", hname, hf, "h")
            mp = "M.Mode.call{M.Val.Rigid{" + hp + ", +sp}, +q, +x}"
            if hname == "Def":
                row(mp, "+k", MI(CP, RUN(f"M.Mode.of_def({GET('hd')}, hd, Con{{M.Arg{{q, x}}, sp}})", "k", f"sc_def(ds, {N}, {GET('hd')}, hd, Con{{M.Arg{{q, x}}, sp}}, k, ag1(hd), ((sx, sf), {U}), sk)", LOGD("hd"))))
            else:
                row(mp, "+k", MI(CP, RUN(f"M.Mode.ret{{M.Val.Rigid{{{he}, Con{{M.Arg{{q, x}}, sp}}}}}}", "k", f"(((sx, sf), {U}), sk)")))
    else:
        crow("+x", MI(CP, CUT(fe, "x")))

# the case tree of a def
WP = "((+ssp, (+ct, (+se, +sargs))), +sk)"
def wrow(tree, args, body, wp=WP): row("M.Mode.walk{+d, +sp, " + tree + ", +env, " + args + "}", "+k", MI(wp, body))
def stay(tree, args): return RUN("M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}", "k", "(ssp, sk)")
def ON(tree, args): return f"on_scoped({N}, {args}, M.Mode.eval{{{tree}, env}}, k, ((ct, se), frames_on({N}, {args}, k, sargs, sk)))"
def leaf(tree, args): return RUN(f"M.Mode.on({args}, M.Mode.eval{{{tree}, env}})", "k", ON(tree, args))
WA = "((+ssp, (+ct, (+se, ({}, +sr)))), +sk)"
for name, fields in TM:
    tp, te = pat("T.Tm.", name, tmf(fields), "t"), T_(name, tmf(fields), "t")
    if name == "Lam":
        wrow(tp, "Nil{}", stay(te, "Nil{}"))
        wrow(tp, "Con{M.Arg{+q, +x}, +rest}", RUN("M.Mode.walk{d, sp, tf, Con{x, env}, rest}", "k", f"((ssp, (ct, (con_scoped({N}, x, env, sx, se), sr))), sk)"), WA.format("sx"))
    elif name in ("Prj", "Mat"):
        wrow(tp, "Nil{}", stay(te, "Nil{}"))
        for xname, xf in VAL:
            xp, xe = pat("M.Val.", xname, xf, "b"), V_(xname, xf, "b")
            ap_, ae = "Con{M.Arg{+q, " + xp + "}, +rest}", "Con{M.Arg{q, " + xe + "}, rest}"
            if xname == "Lazy":
                wrow(tp, ap_, RUN("M.Mode.eval{bt, benv}", f"Con{{M.Frame.walk{{d, sp, {te}, env, q, rest}}, k}}", "((c, sbe), ((ssp, (ct, (se, sr))), sk))"), WA.format("((c, sbe), _)"))
            elif name == "Prj" and xname == "Tup":
                wrow(tp, ap_, RUN("M.Mode.walk{d, sp, th, env, Con{M.Arg{Ev.Quan.fld(bq, q), ba}, Con{M.Arg{q, bb}, rest}}}", "k", "((ssp, (ct, (se, (sa, (sb, sr))))), sk)"), WA.format("((sa, sb), _)"))
            elif name == "Mat" and xname == "Lab":
                ch, cm = AL(IC("th"), IC("tm"), "ct"), AR(IC("th"), IC("tm"), "ct")
                wrow(tp, ap_, RUN("M.Mode.walk_mat(T.Label.is_eq(bj, tj), d, sp, q, bj, th, tm, env, rest)", "k", f"sc_walk_mat({N}, T.Label.is_eq(bj, tj), d, sp, q, bj, th, tm, env, rest, k, ((ssp, ({ch}, (se, sr))), sk), ((ssp, ({cm}, (se, ({UU}, sr)))), sk))"), WA.format("_"))
            else:
                wrow(tp, ap_, stay(te, ae))
    elif name == "Efq":
        wrow(tp, "+args", stay(te, "args"))
    elif name == "App":
        for xname, xf in TM:
            xp, xe = pat("T.Tm.", xname, tmf(xf), "x"), T_(xname, tmf(xf), "x")
            tp2, te2 = "T.Tm.App{+tq, +tf, " + xp + "}", "T.Tm.App{tq, tf, " + xe + "}"
            if xname == "Var":
                cf = AL(IC("tf"), IC("T.Tm.Var{xi}"), "ct")
                wrow(tp2, "+args", RUN("M.Mode.walk_app(L.Term.takes(L.Term.head(tf)), d, sp, tq, tf, xi, env, args)", "k", f"sc_walk_app({N}, L.Term.takes(L.Term.head(tf)), d, sp, tq, tf, xi, env, args, k, ((ssp, ({cf}, (se, (at_scoped({N}, env, xi, se), sargs)))), sk), {ON(te2, 'args')})"))
            else:
                wrow(tp2, "+args", leaf(te2, "args"))
    else:
        wrow(tp, "+args", leaf(te, "args"))

emit(f"""
# the weak head of a well scoped value is well scoped
def force_scoped(n: Nat, -ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +tb: M.Table<T.Tm>, ag: V.Many(n, V.Table.Agrees(ds, ns, tb)), v: M.Val, -log: List<&2, Nat>, sv: {VS('v')}) -> {VS('M.Ran.val(M.Val.force(n, tb, v, log))')}:
  run_scoped(n, ds, ns, l, tb, ag, M.Mode.ret{{v}}, Nil{{}}, log, (sv, {U}))
""")
if __name__ == "__main__": open(PATH, "w").write(re.sub(r"\n{3,}", "\n\n", "\n".join(out)).rstrip("\n") + "\n")

# Writes src/Solver/Terms/proofs/reads_conv.bend whole: the comparisons read only what they log.
import re
PATH = "/home/user/bend-bootstrap/src/Solver/Terms/proofs/reads_conv.bend"
VAL = [("Rigid", ["h", "sp"]), ("Lam", ["q", "f", "env"]), ("Prj", ["h", "env"]), ("Mat", ["j", "h", "m", "env"]),
    ("Efq", []), ("Typ", ["q"]), ("Min", ["a", "b"]), ("All", ["q", "A", "B", "env"]), ("Sig", ["q", "A", "B", "env"]),
    ("Tup", ["q", "a", "b"]), ("Enu", ["ks"]), ("Lab", ["j"]), ("Eql", ["a", "b", "A"]), ("Rfl", []),
    ("Lazy", ["t", "env"]), ("Stop", [])]
def pat(prefix, name, fields, tag): return prefix + name + "{" + ", ".join("+" + tag + f for f in fields) + "}"
def exp(prefix, name, fields, tag): return prefix + name + "{" + ", ".join(tag + f for f in fields) + "}"
TB = "M.Table<T.Tm>"
LG = "List<&2, Nat>"
BIG = "4000000000n"
def FORCE(t, v, log): return f"M.Val.force(m, {t}, {v}, {log})"
def VALOF(x): return f"M.Ran.val({x})"
def LOG(x): return f"M.Ran.log({x})"
def GLOG(g): return f"Got.log({g})"
def CONV(t, n, todo, log): return f"C.Conv.all({n}, m, {t}, {todo}, {log})"
def QGE(t, n, g, h, log): return f"C.Val.qge({n}, m, {t}, l, {g}, {h}, {log})"
def FITS(t, n, todo, log): return f"C.Fits.all({n}, m, {t}, {todo}, {log})"
def AG(log, t="tb", u="ub"): return f"Rd.Log.Agrees(True{{}}, {t}, {u}, {log})"
def RUNS(a, b): return f"Rd.Log.Runs({a}, {b})"
def TRANS(a, b, c, p, q): return f"Rd.runs_trans({a}, {b}, {c}, {p}, {q})"
def BACK(frm, to, runs, h): return f"Rd.runs_agrees(True{{}}, tb, ub, {frm}, {to}, {runs}, {h})"
def FG(v, log): return f"Rd.force_grows(m, tb, {v}, {log})"
def FS(v, log, h): return f"Rd.force_same(m, tb, ub, {v}, {log}, {h})"
def EQ(a, b): return f"{{{a} == {b} : C.Got}}"
out = []
def emit(s): out.append(s.rstrip("\n") + "\n")

emit(f"""import Base
import ../../../Book/impl.bend as Bk
import ../impl.bend as T
import ../machine.bend as M
import ../conv.bend as C
import ./reads.bend as Rd

# Reads of the comparisons
# ========================
#
# The comparisons read only what they log (./reads.bend has the predicate and the machine).
# same_same and fits_same: C.Val.same and C.Val.fits give the same answer, with the same log,
# under each table of bodies that agrees with their own on the log that they GAVE. same_grows
# and fits_grows: that log is the start log with reads of bodies put in front. The entries that
# compare two values as they stand (C.Val.peel, C.Val.alike, C.Val.suits, C.Val.tops) take no
# table, so their result is the same in every book: there is nothing to prove of them.

def Got.log(g: C.Got) -> {LG}:
  match g:
    case C.Got{{_, log}}:
      log

# Answers in turn
# ---------------

def and_grows(-from: {LG}, g: C.Got, -next: {LG} -> C.Got, a: {RUNS('from', 'Got.log(g)')}, b: {RUNS('Got.log(g)', 'Got.log(next(Got.log(g)))')}) -> {RUNS('from', 'Got.log(C.Got.and(g, next))')}:
  match g:
    case C.Got{{C.Ans.yes{{}}, log}}:
      {TRANS('from', 'log', 'Got.log(next(log))', 'a', 'b')}
    case C.Got{{C.Ans.no{{}}, log}}:
      a
    case C.Got{{C.Ans.stop{{}}, log}}:
      a

def and_ext(g: C.Got, -next: {LG} -> C.Got, b: {RUNS('Got.log(g)', 'Got.log(next(Got.log(g)))')}) -> {RUNS('Got.log(g)', 'Got.log(C.Got.and(g, next))')}:
  match g:
    case C.Got{{C.Ans.yes{{}}, log}}:
      b
    case C.Got{{C.Ans.no{{}}, log}}:
      Rd.runs_refl(log)
    case C.Got{{C.Ans.stop{{}}, log}}:
      Rd.runs_refl(log)

def and_same(-tb: {TB}, -ub: {TB}, g: C.Got, -n1: {LG} -> C.Got, -n2: {LG} -> C.Got, h: {AG('Got.log(C.Got.and(g, n1))')}, rec: {AG('Got.log(n1(Got.log(g)))')} -> {EQ('n1(Got.log(g))', 'n2(Got.log(g))')}) -> {EQ('C.Got.and(g, n1)', 'C.Got.and(g, n2)')}:
  match g:
    case C.Got{{C.Ans.yes{{}}, log}}:
      rec(h)
    case C.Got{{C.Ans.no{{}}, log}}:
      {{==}}
    case C.Got{{C.Ans.stop{{}}, log}}:
      {{==}}

def or_grows(-from: {LG}, g: C.Got, -next: {LG} -> C.Got, a: {RUNS('from', 'Got.log(g)')}, b: {RUNS('Got.log(g)', 'Got.log(next(Got.log(g)))')}) -> {RUNS('from', 'Got.log(C.Got.or(g, next))')}:
  match g:
    case C.Got{{C.Ans.yes{{}}, log}}:
      a
    case C.Got{{C.Ans.no{{}}, log}}:
      {TRANS('from', 'log', 'Got.log(next(log))', 'a', 'b')}
    case C.Got{{C.Ans.stop{{}}, log}}:
      {TRANS('from', 'log', 'Got.log(next(log))', 'a', 'b')}

def or_ext(g: C.Got, -next: {LG} -> C.Got, b: {RUNS('Got.log(g)', 'Got.log(next(Got.log(g)))')}) -> {RUNS('Got.log(g)', 'Got.log(C.Got.or(g, next))')}:
  match g:
    case C.Got{{C.Ans.yes{{}}, log}}:
      Rd.runs_refl(log)
    case C.Got{{C.Ans.no{{}}, log}}:
      b
    case C.Got{{C.Ans.stop{{}}, log}}:
      b

def or_same(-tb: {TB}, -ub: {TB}, g: C.Got, -n1: {LG} -> C.Got, -n2: {LG} -> C.Got, h: {AG('Got.log(C.Got.or(g, n1))')}, rec: {AG('Got.log(n1(Got.log(g)))')} -> {EQ('n1(Got.log(g))', 'n2(Got.log(g))')}) -> {EQ('C.Got.or(g, n1)', 'C.Got.or(g, n2)')}:
  match g:
    case C.Got{{C.Ans.yes{{}}, log}}:
      {{==}}
    case C.Got{{C.Ans.no{{}}, log}}:
      rec(h)
    case C.Got{{C.Ans.stop{{}}, log}}:
      rec(h)
""")

# Conversion
# ----------
X = FORCE("tb", "a", "log"); LX = LOG(X); Y = FORCE("tb", "b", LX); LY = LOG(Y)
def NEXT(x, y): return f"C.Conv.next(l, {VALOF(x)}, {VALOF(y)}, rest)"
FIN = GLOG(CONV("tb", "p", NEXT(X, Y), LY))
def uconv(x, y, ly): return CONV("ub", "p", NEXT(x, y), ly)
emit(f"""# Conversion
# ----------

# the log of a conversion is its start log with reads of bodies put in front
def conv_grows(n: Nat, +m: Nat, +tb: {TB}, todo: List<&2, C.Todo>, +log: {LG}) -> {RUNS('log', GLOG(CONV('tb', 'n', 'todo', 'log')))}:
  match n todo:
    case 0n Nil{{}}:
      Rd.runs_refl(log)
    case 0n Con{{C.Todo.fail{{}}, rest}}:
      Rd.runs_refl(log)
    case 0n Con{{C.Todo.stop{{}}, rest}}:
      Rd.runs_refl(log)
    case 0n Con{{C.Todo.pair{{l, a, b}}, rest}}:
      Rd.runs_refl(log)
    case 1n+p Nil{{}}:
      Rd.runs_refl(log)
    case 1n+p Con{{C.Todo.fail{{}}, rest}}:
      Rd.runs_refl(log)
    case 1n+p Con{{C.Todo.stop{{}}, rest}}:
      Rd.runs_refl(log)
    case 1n+p Con{{C.Todo.pair{{+l, +a, +b}}, +rest}}:
      {TRANS('log', LX, FIN, FG('a', 'log'), TRANS(LX, LY, FIN, FG('b', LX), f"conv_grows(p, m, tb, {NEXT(X, Y)}, {LY})"))}

# a conversion reads only what it logs: under a table ub that agrees with tb on the log that
# the conversion with tb gave, it gives the same answer and the same log
def conv_same(n: Nat, +m: Nat, +tb: {TB}, +ub: {TB}, todo: List<&2, C.Todo>, +log: {LG}, +h: {AG(GLOG(CONV('tb', 'n', 'todo', 'log')))}) -> {EQ(CONV('tb', 'n', 'todo', 'log'), CONV('ub', 'n', 'todo', 'log'))}:
  match n todo:
    case 0n Nil{{}}:
      {{==}}
    case 0n Con{{C.Todo.fail{{}}, rest}}:
      {{==}}
    case 0n Con{{C.Todo.stop{{}}, rest}}:
      {{==}}
    case 0n Con{{C.Todo.pair{{l, a, b}}, rest}}:
      {{==}}
    case 1n+p Nil{{}}:
      {{==}}
    case 1n+p Con{{C.Todo.fail{{}}, rest}}:
      {{==}}
    case 1n+p Con{{C.Todo.stop{{}}, rest}}:
      {{==}}
    case 1n++p Con{{C.Todo.pair{{+l, +a, +b}}, +rest}}:
      +hy = {BACK(LY, FIN, f"conv_grows(p, m, tb, {NEXT(X, Y)}, {LY})", 'h')}
      %{FS('a', 'log', BACK(LX, LY, FG('b', LX), 'hy'))} : {EQ(CONV('tb', 'p', NEXT(X, Y), LY), uconv('_', FORCE('ub', 'b', LOG('_')), LOG(FORCE('ub', 'b', LOG('_')))))}
      %{FS('b', LX, 'hy')} : {EQ(CONV('tb', 'p', NEXT(X, Y), LY), uconv(X, '_', LOG('_')))}
      conv_same(p, m, tb, ub, {NEXT(X, Y)}, {LY}, h)

# the log of C.Val.same is its start log with reads of bodies put in front
def same_grows(+m: Nat, +tb: {TB}, l: Nat, a: M.Val, b: M.Val, +log: {LG}) -> {RUNS('log', GLOG('C.Val.same(m, tb, l, a, b, log)'))}:
  conv_grows({BIG}, m, tb, Con{{C.Todo.pair{{l, a, b}}, Nil{{}}}}, log)

# C.Val.same reads only what it logs: under a table ub that agrees with tb on the log that it
# gave with tb, it gives the same answer and the same log
def same_same(+m: Nat, +tb: {TB}, +ub: {TB}, l: Nat, a: M.Val, b: M.Val, +log: {LG}, +h: {AG(GLOG('C.Val.same(m, tb, l, a, b, log)'))}) -> {EQ('C.Val.same(m, tb, l, a, b, log)', 'C.Val.same(m, ub, l, a, b, log)')}:
  conv_same({BIG}, m, tb, ub, Con{{C.Todo.pair{{l, a, b}}, Nil{{}}}}, log, h)
""")

# The order of quantities
# -----------------------
def TOP(j, k): return f"M.Val.is_quan({j}, Bk.Quan.Q2{{}}) || M.Val.is_quan({k}, Bk.Quan.Q0{{}}) || M.Val.is_quan({k}, Bk.Quan.Q1{{}})"
def LEAFK(t, j="j", k="k"): return f"lg => C.Conv.all({BIG}, m, {t}, Con{{C.Todo.pair{{l, {j}, {k}}}, Nil{{}}}}, lg)"
def LEAF(t, j="j", k="k", top=None): return f"C.Val.qge.leaf({top or TOP(j, k)}, log, {LEAFK(t, j, k)})"
# a meet on the left: both sides; on the right: either
def NL(t): return f"lg => C.Val.qge(p, m, {t}, l, M.Ran.val(M.Val.force(m, {t}, b, lg)), k, M.Ran.log(M.Val.force(m, {t}, b, lg)))"
def NR(t): return f"lg => C.Val.qge(p, m, {t}, l, k, M.Ran.val(M.Val.force(m, {t}, b, lg)), M.Ran.log(M.Val.force(m, {t}, b, lg)))"
def side(left):
    Q = (lambda t, v, log: QGE(t, "p", v, "k", log)) if left else (lambda t, v, log: QGE(t, "p", "k", v, log))
    QG = (lambda v, log: f"qge_grows(p, m, tb, l, {v}, k, {log})") if left else (lambda v, log: f"qge_grows(p, m, tb, l, k, {v}, {log})")
    QS = (lambda v, log, h: f"qge_same(p, m, tb, ub, l, {v}, k, {log}, {h})") if left else (lambda v, log, h: f"qge_same(p, m, tb, ub, l, k, {v}, {log}, {h})")
    NX, op = (NL, "and") if left else (NR, "or")
    G = Q("tb", VALOF(X), LX); LGG = GLOG(G)
    YG = FORCE("tb", "b", LGG); LYG = LOG(YG); GY = Q("tb", VALOF(YG), LYG)
    a = TRANS("log", LX, LGG, FG("a", "log"), QG(VALOF(X), LX))
    b = TRANS(LGG, LYG, GLOG(GY), FG("b", LGG), QG(VALOF(YG), LYG))
    grows = f"{op}_grows(log, {G}, {NX('tb')}, {a}, {b})"
    whole = f"C.Got.{op}({G}, {NX('tb')})"
    NXT, NXU, QU = NX("tb"), NX("ub"), Q("ub", VALOF("_"), LOG("_"))
    ext = f"{op}_ext({G}, {NXT}, {b})"
    m1, m2 = f"C.Got.{op}({QU}, {NXU})", f"C.Got.{op}(_, {NXU})"
    same = (f"+hg = {BACK(LGG, GLOG(whole), ext, 'h')}\n"
            f"      %{FS('a', 'log', BACK(LX, LGG, QG(VALOF(X), LX), 'hg'))} : {EQ(whole, m1)}\n"
            f"      %{QS(VALOF(X), LX, 'hg')} : {EQ(whole, m2)}\n"
            f"      {op}_same(tb, ub, {G}, {NX('tb')}, {NX('ub')}, h, hz => (\n"
            f"        +h2 = hz\n"
            f"        %{FS('b', LGG, BACK(LYG, GLOG(GY), QG(VALOF(YG), LYG), 'h2'))} : {EQ(GY, Q('ub', VALOF('_'), LOG('_')))}\n"
            f"        {QS(VALOF(YG), LYG, 'h2')}\n"
            f"      ))")
    return grows, same
GL, SL = side(True)
GR, SR = side(False)
LEAFG = f"leaf_grows({TOP('j', 'k')}, m, tb, l, j, k, log)"
emit(f"""# The order of quantities
# -----------------------

def leaf_grows(top: Bool, +m: Nat, +tb: {TB}, +l: Nat, +j: M.Val, +k: M.Val, +log: {LG}) -> {RUNS('log', GLOG(LEAF('tb', top='top')))}:
  match top:
    case True{{}}:
      Rd.runs_refl(log)
    case False{{}}:
      conv_grows({BIG}, m, tb, Con{{C.Todo.pair{{l, j, k}}, Nil{{}}}}, log)

def leaf_same(top: Bool, +m: Nat, +tb: {TB}, +ub: {TB}, +l: Nat, +j: M.Val, +k: M.Val, +log: {LG}, +h: {AG(GLOG(LEAF('tb', top='top')))}) -> {EQ(LEAF('tb', top='top'), LEAF('ub', top='top'))}:
  match top:
    case True{{}}:
      {{==}}
    case False{{}}:
      conv_same({BIG}, m, tb, ub, Con{{C.Todo.pair{{l, j, k}}, Nil{{}}}}, log, h)

# the log of the order of two quantities is its start log with reads of bodies put in front
def qge_grows(n: Nat, +m: Nat, +tb: {TB}, +l: Nat, g: M.Val, h: M.Val, +log: {LG}) -> {RUNS('log', GLOG(QGE('tb', 'n', 'g', 'h', 'log')))}:
  match n g h:
    case 0n _ _:
      Rd.runs_refl(log)""")
def qrows(left_body, right_body, leaf_body, P):
    for gname, gf in VAL:
        gp, ge = pat("M.Val.", gname, gf, "g"), exp("M.Val.", gname, gf, "g")
        for hname, hf in VAL:
            hp, he = pat("M.Val.", hname, hf, "h"), exp("M.Val.", hname, hf, "h")
            if gname == "Min":
                emit(f"    case 1n+{P} M.Val.Min{{+a, +b}} {hp}:\n      " + left_body.replace("@K", he))
            elif hname == "Min":
                emit(f"    case 1n+{P} {gp} M.Val.Min{{+a, +b}}:\n      " + right_body.replace("@K", ge))
            else:
                emit(f"    case 1n+{P} {gp} {hp}:\n      " + leaf_body.replace("@J", ge).replace("@K", he))
def atk(s): return re.sub(r"\bk\b", "@K", s)
qrows(atk(GL), atk(GR), f"leaf_grows({TOP('@J', '@K')}, m, tb, l, @J, @K, log)", "+p")
emit(f"""
# the order of two quantities reads only what it logs
def qge_same(n: Nat, +m: Nat, +tb: {TB}, +ub: {TB}, +l: Nat, g: M.Val, h0: M.Val, +log: {LG}, +h: {AG(GLOG(QGE('tb', 'n', 'g', 'h0', 'log')))}) -> {EQ(QGE('tb', 'n', 'g', 'h0', 'log'), QGE('ub', 'n', 'g', 'h0', 'log'))}:
  match n g h0:
    case 0n _ _:
      {{==}}""")
qrows(atk(SL), atk(SR), f"leaf_same({TOP('@J', '@K')}, m, tb, ub, l, @J, @K, log, h)", "+p")

# Fitting
# -------
def FNEXT(x, y): return f"C.Fit.parts(l, {VALOF(x)}, {VALOF(y)}, rest)"
FFIN = GLOG(FITS("tb", "p", FNEXT(X, Y), LY))
def RESTK(t): return f"lg => C.Fits.all(p, m, {t}, rest, lg)"
EQG = CONV("tb", BIG, "todo", "log")
XG = FORCE("tb", "g", "log"); LXG = LOG(XG); YH = FORCE("tb", "hv", LXG); LYH = LOG(YH)
QG_ = f"C.Val.qge({BIG}, m, tb, l, {VALOF(XG)}, {VALOF(YH)}, {LYH})"
def uq(x, y, ly): return f"C.Val.qge({BIG}, m, ub, l, {VALOF(x)}, {VALOF(y)}, {ly})"
def restb(g): return f"fits_all_grows(p, m, tb, rest, {GLOG(g)})"
ENDS = [("Nil{}", ""), ("Con{C.Fit.fail{}, rest}", ""), ("Con{C.Fit.stop{}, rest}", "")]
emit(f"""
# Fitting
# -------

# the log of a fitting is its start log with reads of bodies put in front
def fits_all_grows(n: Nat, +m: Nat, +tb: {TB}, todo: List<&2, C.Fit>, +log: {LG}) -> {RUNS('log', GLOG(FITS('tb', 'n', 'todo', 'log')))}:
  match n todo:
    case 0n Nil{{}}:
      Rd.runs_refl(log)
    case 0n Con{{C.Fit.fail{{}}, rest}}:
      Rd.runs_refl(log)
    case 0n Con{{C.Fit.stop{{}}, rest}}:
      Rd.runs_refl(log)
    case 0n Con{{C.Fit.le{{l, a, b}}, rest}}:
      Rd.runs_refl(log)
    case 0n Con{{C.Fit.eq{{todo}}, rest}}:
      Rd.runs_refl(log)
    case 0n Con{{C.Fit.qge{{l, g, h}}, rest}}:
      Rd.runs_refl(log)
    case 1n+p Nil{{}}:
      Rd.runs_refl(log)
    case 1n+p Con{{C.Fit.fail{{}}, rest}}:
      Rd.runs_refl(log)
    case 1n+p Con{{C.Fit.stop{{}}, rest}}:
      Rd.runs_refl(log)
    case 1n+p Con{{C.Fit.le{{+l, +a, +b}}, +rest}}:
      {TRANS('log', LX, FFIN, FG('a', 'log'), TRANS(LX, LY, FFIN, FG('b', LX), f"fits_all_grows(p, m, tb, {FNEXT(X, Y)}, {LY})"))}
    case 1n++p Con{{C.Fit.eq{{+todo}}, +rest}}:
      and_grows(log, {EQG}, {RESTK('tb')}, conv_grows({BIG}, m, tb, todo, log), {restb(EQG)})
    case 1n++p Con{{C.Fit.qge{{+l, +g, +hv}}, +rest}}:
      and_grows(log, {QG_}, {RESTK('tb')}, {TRANS('log', LXG, GLOG(QG_), FG('g', 'log'), TRANS(LXG, LYH, GLOG(QG_), FG('hv', LXG), f"qge_grows({BIG}, m, tb, l, {VALOF(XG)}, {VALOF(YH)}, {LYH})"))}, {restb(QG_)})

# a fitting reads only what it logs
def fits_all_same(n: Nat, +m: Nat, +tb: {TB}, +ub: {TB}, todo: List<&2, C.Fit>, +log: {LG}, +h: {AG(GLOG(FITS('tb', 'n', 'todo', 'log')))}) -> {EQ(FITS('tb', 'n', 'todo', 'log'), FITS('ub', 'n', 'todo', 'log'))}:
  match n todo:
    case 0n Nil{{}}:
      {{==}}
    case 0n Con{{C.Fit.fail{{}}, rest}}:
      {{==}}
    case 0n Con{{C.Fit.stop{{}}, rest}}:
      {{==}}
    case 0n Con{{C.Fit.le{{l, a, b}}, rest}}:
      {{==}}
    case 0n Con{{C.Fit.eq{{todo}}, rest}}:
      {{==}}
    case 0n Con{{C.Fit.qge{{l, g, h}}, rest}}:
      {{==}}
    case 1n+p Nil{{}}:
      {{==}}
    case 1n+p Con{{C.Fit.fail{{}}, rest}}:
      {{==}}
    case 1n+p Con{{C.Fit.stop{{}}, rest}}:
      {{==}}
    case 1n++p Con{{C.Fit.le{{+l, +a, +b}}, +rest}}:
      +hy = {BACK(LY, FFIN, f"fits_all_grows(p, m, tb, {FNEXT(X, Y)}, {LY})", 'h')}
      %{FS('a', 'log', BACK(LX, LY, FG('b', LX), 'hy'))} : {EQ(FITS('tb', 'p', FNEXT(X, Y), LY), FITS('ub', 'p', FNEXT('_', FORCE('ub', 'b', LOG('_'))), LOG(FORCE('ub', 'b', LOG('_')))))}
      %{FS('b', LX, 'hy')} : {EQ(FITS('tb', 'p', FNEXT(X, Y), LY), FITS('ub', 'p', FNEXT(X, '_'), LOG('_')))}
      fits_all_same(p, m, tb, ub, {FNEXT(X, Y)}, {LY}, h)
    case 1n++p Con{{C.Fit.eq{{+todo}}, +rest}}:
      %conv_same({BIG}, m, tb, ub, todo, log, {BACK(GLOG(EQG), GLOG(f"C.Got.and({EQG}, {RESTK('tb')})"), f"and_ext({EQG}, {RESTK('tb')}, {restb(EQG)})", 'h')}) : {EQ(f"C.Got.and({EQG}, {RESTK('tb')})", f"C.Got.and(_, {RESTK('ub')})")}
      and_same(tb, ub, {EQG}, {RESTK('tb')}, {RESTK('ub')}, h, hz => fits_all_same(p, m, tb, ub, rest, {GLOG(EQG)}, hz))
    case 1n++p Con{{C.Fit.qge{{+l, +g, +hv}}, +rest}}:
      +hq = {BACK(GLOG(QG_), GLOG(f"C.Got.and({QG_}, {RESTK('tb')})"), f"and_ext({QG_}, {RESTK('tb')}, {restb(QG_)})", 'h')}
      +hy = {BACK(LYH, GLOG(QG_), f"qge_grows({BIG}, m, tb, l, {VALOF(XG)}, {VALOF(YH)}, {LYH})", 'hq')}
      %{FS('g', 'log', BACK(LXG, LYH, FG('hv', LXG), 'hy'))} : {EQ(f"C.Got.and({QG_}, {RESTK('tb')})", f"C.Got.and({uq('_', FORCE('ub', 'hv', LOG('_')), LOG(FORCE('ub', 'hv', LOG('_'))))}, {RESTK('ub')})")}
      %{FS('hv', LXG, 'hy')} : {EQ(f"C.Got.and({QG_}, {RESTK('tb')})", f"C.Got.and({uq(XG, '_', LOG('_'))}, {RESTK('ub')})")}
      %qge_same({BIG}, m, tb, ub, l, {VALOF(XG)}, {VALOF(YH)}, {LYH}, hq) : {EQ(f"C.Got.and({QG_}, {RESTK('tb')})", f"C.Got.and(_, {RESTK('ub')})")}
      and_same(tb, ub, {QG_}, {RESTK('tb')}, {RESTK('ub')}, h, hz => fits_all_same(p, m, tb, ub, rest, {GLOG(QG_)}, hz))

# the log of C.Val.fits is its start log with reads of bodies put in front
def fits_grows(+m: Nat, +tb: {TB}, l: Nat, a: M.Val, b: M.Val, +log: {LG}) -> {RUNS('log', GLOG('C.Val.fits(m, tb, l, a, b, log)'))}:
  fits_all_grows({BIG}, m, tb, Con{{C.Fit.le{{l, a, b}}, Nil{{}}}}, log)

# C.Val.fits reads only what it logs: under a table ub that agrees with tb on the log that it
# gave with tb, it gives the same answer and the same log
def fits_same(+m: Nat, +tb: {TB}, +ub: {TB}, l: Nat, a: M.Val, b: M.Val, +log: {LG}, +h: {AG(GLOG('C.Val.fits(m, tb, l, a, b, log)'))}) -> {EQ('C.Val.fits(m, tb, l, a, b, log)', 'C.Val.fits(m, ub, l, a, b, log)')}:
  fits_all_same({BIG}, m, tb, ub, Con{{C.Fit.le{{l, a, b}}, Nil{{}}}}, log, h)
""")
if __name__ == "__main__": open(PATH, "w").write(re.sub(r"\n{3,}", "\n\n", "\n".join(out)).rstrip("\n") + "\n")

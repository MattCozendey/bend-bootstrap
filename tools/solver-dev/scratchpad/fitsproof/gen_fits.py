# Writes src/Solver/Terms/proofs/fits.bend: the whole file is generated here. The text is
# plain: @NAME@ stands for a term below, and the cases of the values come from VALS.
PATH = "/home/user/bend-bootstrap/src/Solver/Terms/proofs/fits.bend"
VALS = [("Rigid", 2), ("Lam", 3), ("Prj", 2), ("Mat", 4), ("Efq", 0), ("Typ", 1), ("Min", 2), ("All", 4), ("Sig", 4),
        ("Tup", 3), ("Enu", 1), ("Lab", 1), ("Eql", 3), ("Rfl", 0), ("Lazy", 2), ("Stop", 0)]
def pat(name, n, v): return f"M.Val.{name}{{" + ", ".join(f"+{v}{i}" for i in range(n)) + "}"
def val(name, n, v): return f"M.Val.{name}{{" + ", ".join(f"{v}{i}" for i in range(n)) + "}"
SUB = {}
def T(s):
    for _ in range(8):
        for k, v in SUB.items(): s = s.replace(f"@{k}@", v)
    return s
SUB["Q2"] = "Bk.Quan.Q2{}"; SUB["Q1"] = "Bk.Quan.Q1{}"; SUB["Q0"] = "Bk.Quan.Q0{}"
SUB["BG"] = "V.Val.back(ns, l, g)"; SUB["BH"] = "V.Val.back(ns, l, h)"
SUB["BX"] = "V.Val.back(ns, l, x)"; SUB["BY"] = "V.Val.back(ns, l, y)"
SUB["ABOVE"] = "MF.Above(ds, @BG@, @BH@)"
SUB["SC"] = "So.Sc(ns)"
SUB["FUEL"] = "4000000000n"
SUB["DS"] = "List<&2, Bk.Def>"; SUB["FITS"] = "List<&2, C.Fit>"; SUB["LOG"] = "List<&2, Nat>"
SUB["TOP"] = "M.Val.is_quan(x, @Q2@) || M.Val.is_quan(y, @Q0@) || M.Val.is_quan(y, @Q1@)"
SUB["PAIR"] = "Con{C.Todo.pair{l, x, y}, Nil{}}"
SUB["TPL"] = "~ds: @DS@, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~forces: Cv.Forces(@SC@, ds, ns, tb), ~parts: Cv.Parts(@SC@, ds, ns)"
SUB["TPA"] = "ds, ns, tb, forces, parts"
SUB["TPLA"] = "~ds: @DS@, ~ns: Sh.Names, ~peels: Cv.Peels(@SC@, ds, ns), ~parts: Cv.Parts(@SC@, ds, ns)"
# the forced values of a comparison of a and b, and the logs after each
SUB["FA"] = "M.Val.force(m, tb, a, log)"; SUB["XA"] = "M.Ran.val(@FA@)"; SUB["LA"] = "M.Ran.log(@FA@)"
SUB["FB"] = "M.Val.force(m, tb, b, @LA@)"; SUB["XB"] = "M.Ran.val(@FB@)"; SUB["LB"] = "M.Ran.log(@FB@)"
SUB["FG"] = "M.Val.force(m, tb, g, log)"; SUB["XG"] = "M.Ran.val(@FG@)"; SUB["LG"] = "M.Ran.log(@FG@)"
SUB["FH"] = "M.Val.force(m, tb, h, @LG@)"; SUB["XH"] = "M.Ran.val(@FH@)"; SUB["LH"] = "M.Ran.log(@FH@)"
SUB["PA"] = "C.Val.peel(1000n, a, Nil{})"; SUB["PB"] = "C.Val.peel(1000n, b, Nil{})"
SUB["PG"] = "C.Val.peel(1000n, g, Nil{})"; SUB["PH"] = "C.Val.peel(1000n, h, Nil{})"
SUB["LB1"] = "M.Val.Lazy{B1, Con{C.Val.var(l), env}}"; SUB["LB2"] = "M.Val.Lazy{B2, Con{C.Val.var(l), enw}}"
SUB["ALL1"] = "M.Val.All{q, A1, B1, env}"; SUB["ALL2"] = "M.Val.All{p, A2, B2, enw}"
SUB["ALLTODO"] = "Con{C.Fit.le{l, A2, A1}, Con{C.Fit.le{1n+l, @LB1@, @LB2@}, rest}}"

# quan_pars and is_stop_val: one case for each value
quan_cases, stop_cases = [], []
for name, n in VALS:
    P, X = pat(name, n, "u").replace("+", ""), val(name, n, "u")
    if name == "Lab":
        quan_cases.append(T(f"""    case {P}:
      match fx:
        case (r, _):
          %quan_back(ns, q) : Th.Pars<ds, @BG@, Bk.Term.Lab{{_}}>
          %Sp.label_same(u0, T.Label.quan(q), h) : Th.Pars<ds, @BG@, Bk.Term.Lab{{Mn.Label.back(ns, _)}}>
          MF.Run.pars(ds, @BG@, V.Val.back(ns, l, {X}), r)"""))
    else:
        quan_cases.append(T(f"    case {P}:\n      K.ff(Th.Pars<ds, @BG@, Th.Term.quan(q)>, h)"))
    stop_cases.append(f"    case {P}:\n      " + ("{==}" if name == "Stop" else f"K.ff({{{X} == M.Val.Stop{{}} : M.Val}}, h)"))
SUB["QUAN_CASES"] = "\n".join(quan_cases); SUB["STOP_CASES"] = "\n".join(stop_cases)

# fit_parts: one case for each pair of values
fp = []
for xn, xk in VALS:
    for yn, yk in VALS:
        X, Y = val(xn, xk, "u"), val(yn, yk, "w")
        head = f"    case {pat(xn, xk, 'u')} {pat(yn, yk, 'w')}:\n      "
        if xn == "Stop" or yn == "Stop":
            fp.append(head + f"(Unit{{}}, c => Empty.absurd(Fit.Done(ds, ns, l, a, b, rest), c))")
            continue
        if (xn, yn) == ("Typ", "Typ"): k = "typ_step(ds, ns, l, u0, w0, rest, sx, sy, sr2)"
        elif (xn, yn) == ("Enu", "Enu"): k = "enu_step(ds, ns, l, u0, w0, rest, sr2)"
        elif (xn, yn) == ("All", "All"): k = "all_step(ds, ns, l, u0, u1, u2, u3, w0, w1, w2, w3, rest, sx, sy, sr2)"
        else: k = f"eq_step(ds, ns, l, {X}, {Y}, rest, sx, sy, sr2)"
        fp.append(head + f"le_step(ds, ns, l, a, b, {X}, {Y}, rest, C.Fit.parts(l, {X}, {Y}, rest), fx, fy, sr, sx => sy => sr2 => {k})")
SUB["FIT_PARTS"] = "\n".join(fp)

# qge_sound: a meet on the right of each value that is no meet, and the leaves
# a meet on the right of @XV@: its sides w0 and w1, forced in turn
SUB["YRA"] = "M.Ran.val(M.Val.force(m, tb, w0, log))"; SUB["LRA"] = "M.Ran.log(M.Val.force(m, tb, w0, log))"
SUB["QRA"] = "C.Val.qge(p, m, tb, l, @XV@, @YRA@, @LRA@)"
SUB["YRB"] = "M.Ran.val(M.Val.force(m, tb, w1, Got.log(@QRA@)))"; SUB["LRB"] = "M.Ran.log(M.Val.force(m, tb, w1, Got.log(@QRA@)))"
SUB["MINU"] = "Bk.Term.Min{V.Val.back(ns, l, u0), V.Val.back(ns, l, u1)}"
SUB["XLA"] = "M.Ran.val(M.Val.force(m, tb, u0, log))"; SUB["LLA"] = "M.Ran.log(M.Val.force(m, tb, u0, log))"
SUB["QLA"] = "C.Val.qge(p, m, tb, l, @XLA@, @YV@, @LLA@)"
SUB["XLB"] = "M.Ran.val(M.Val.force(m, tb, u1, Got.log(@QLA@)))"; SUB["LLB"] = "M.Ran.log(M.Val.force(m, tb, u1, Got.log(@QLA@)))"
SUB["QGH"] = "C.Val.qge(@FUEL@, m, tb, l, @XG@, @XH@, @LH@)"
SUB["MINW"] = "Bk.Term.Min{V.Val.back(ns, l, w0), V.Val.back(ns, l, w1)}"
MIN_R = """match fy:
        case (+rh, ((+sa, +sb), _)):
          or_case(@ABOVE@, @QRA@, lg => C.Val.qge(p, m, tb, l, @XV@, M.Ran.val(M.Val.force(m, tb, w1, lg)), M.Ran.log(M.Val.force(m, tb, w1, lg))), e, e1 => MF.above_pre(ds, @BG@, @BG@, @BH@, @MINW@, Th.Pars.refl{{==}}, MF.Run.pars(ds, @BH@, @MINW@, rh), MF.above_min_a(ds, @BG@, V.Val.back(ns, l, w0), V.Val.back(ns, l, w1), qge_sound(@TPA@, p, m, l, g, w0, @XV@, @YRA@, @LRA@, fx, kept(ds, ns, l, w0, @YRA@, C.Val.is_stop(@YRA@), forces(m, l, w0, log, sa)), e1))), e2 => MF.above_pre(ds, @BG@, @BG@, @BH@, @MINW@, Th.Pars.refl{{==}}, MF.Run.pars(ds, @BH@, @MINW@, rh), MF.above_min_b(ds, @BG@, V.Val.back(ns, l, w0), V.Val.back(ns, l, w1), qge_sound(@TPA@, p, m, l, g, w1, @XV@, @YRB@, @LRB@, fx, kept(ds, ns, l, w1, @YRB@, C.Val.is_stop(@YRB@), forces(m, l, w1, Got.log(@QRA@), sb)), e2))))"""
qg = []
for xn, xk in VALS:
    if xn == "Min": continue
    for yn, yk in VALS:
        X, Y = val(xn, xk, "u"), val(yn, yk, "w")
        head = f"    case 1n++p {pat(xn, xk, 'u')} {pat(yn, yk, 'w')}:\n      "
        if yn == "Min": qg.append(head + T(MIN_R).replace("@XV@", X))
        else: qg.append(head + T(f"leaf_sound(@TPA@, m, l, g, h, {X}, {Y}, log, fx, fy, e)"))
SUB["QGE_CASES"] = "\n".join(qg)
MIN_L = open("/tmp/claude-0/s/032191005486/scratchpad/fitsproof/min_l.bend").read()
SUB["MIN_L"] = "\n".join(T(MIN_L).replace("@YP@", pat(yn, yk, "w")).replace("@YV@", val(yn, yk, "w")) for yn, yk in VALS)
MAIN = open("/tmp/claude-0/s/032191005486/scratchpad/fitsproof/fits_main.bend").read()
out = T(MAIN)
import re
assert not re.search(r"@[A-Z0-9_]+@", out), re.findall(r"@[A-Z0-9_]+@", out)[:5]
open(PATH, "w").write(out)

GS = "L.Guard{self, cols, tags, hits}"
GSV = "Lv.Guard{ds, self, cols, Tags.back(tags), Hits.back(ns, hits)}"
LQ = "Ev.Quan.live(q)"
HD = "+hd: Labels.Distinct(ns, ks)"
emit("def arg_cmp_back(%s, g: L.Guard, +j: Nat, a: L.Arg, %s, hg: Guard.In(g, ks), ha: Arg.Agrees(ns, ds, ks, i, a)) -> {L.Arg.cmp(g, j, a) == Lv.Arg.cmp(%s, j, Arg.back(ns, a)) : Cmp}:" % (PRE, HD, G))
emit("  match g a:\n    case L.Guard{+self, +cols, +tags, +hits} L.Arg{+q, +x}:")
PL = "L.Guard.pat(%s, j)" % GS
CL = "L.Pat.cmp(%s, %s, j, Nil{}, x)" % (PL, GS)
rw("      ", "L.Arg.cmp(%s, j, L.Arg{q, x})" % GS, "Cmp",
   "Lv.Arg.cmp.of(Lv.Cols.at(cols, j), %s, u => Lv.Pat.cmp(Lv.Guard.pat(%s, j), %s, j, Nil{}, %s))" % (LQ, GSV, GSV, B("x")),
   [("guard_pat_back(ns, ds, %s, j)" % GS, "Lv.Guard.pat(%s, j)" % GSV, "Pat.back(%s)" % PL),
    ("pat_cmp_back(%s, %s, %s, j, Nil{}, x, hd, hg, ha)" % (ARG, PL, GS), "Lv.Pat.cmp(Pat.back(%s), %s, j, Nil{}, %s)" % (PL, GSV, B("x")), CL),
    ("cols_at_back(cols, j)", "Lv.Cols.at(cols, j)", "L.Cols.at(cols, j)")],
   "arg_cmp_of_back(L.Cols.at(cols, j), %s, %s)" % (LQ, CL))
emit()
emit("def descend_back(%s, xs: List<&2, L.Arg>, +g: L.Guard, +j: Nat, %s, +hg: Guard.In(g, ks), hxs: Args.Agree(ns, ds, ks, i, xs)) -> {L.Arg.descend(xs, g, j) == Lv.Arg.descend(Args.back(ns, xs), %s, j) : Cmp}:" % (PRE, HD, G))
emit("  match xs:\n    case Nil{}:\n      {==}\n    case Con{+y, +rest}:\n      (hy, hr) = hxs")
rw("      ", "L.Arg.descend(Con{y, rest}, g, j)", "Cmp",
   "Lv.Arg.descend.pick(Lv.Arg.cmp(%s, j, Arg.back(ns, y)), u => Lv.Arg.descend(Args.back(ns, rest), %s, 1n+j))" % (G, G),
   [("arg_cmp_back(%s, g, j, y, hd, hg, hy)" % ARG, "Lv.Arg.cmp(%s, j, Arg.back(ns, y))" % G, "L.Arg.cmp(g, j, y)"),
    ("descend_back(%s, rest, g, 1n+j, hd, hg, hr)" % ARG, "Lv.Arg.descend(Args.back(ns, rest), %s, 1n+j)" % G, "L.Arg.descend(rest, g, 1n+j)")],
   "descend_pick_back(L.Arg.cmp(g, j, y), L.Arg.descend(rest, g, 1n+j))")
emit()

emit("""# Calls
# -----
""")


def per_con(sig_name, sig, f):
    """a def with one case for each constructor: f gives the lines of a case"""
    emit("def %s%s:" % (sig_name, sig))
    emit("  match t:")
    for name, fs in CONS:
        emit("    case T.Tm.%s{%s}:" % (name, ", ".join("+" + x for x in fs)))
        for l in f(name, fs):
            emit("      " + l)
    emit()


per_con("takes_back", "(ns: Sh.Names, t: T.Tm) -> {L.Term.takes(t) == Ev.Term.takes(%s) : Bool}" % B("t"), lambda n, fs: ["{==}"])
per_con("head_back", "(+ns: Sh.Names, t: T.Tm) -> {%s == Ev.Term.head(%s) : Bk.Term}" % (B("L.Term.head(t)"), B("t")),
        lambda n, fs: ["head_back(ns, f)"] if n == "App" else ["{==}"])
per_con("args_back", "(+ns: Sh.Names, t: T.Tm, xs: List<&2, L.Arg>) -> {Args.back(ns, L.Term.args(t, xs)) == Ev.Term.args(%s, Args.back(ns, xs)) : List<&2, Ev.Arg>}" % B("t"),
        lambda n, fs: ["args_back(ns, f, Con{L.Arg{q, x}, xs})"] if n == "App" else ["{==}"])
per_con("head_agrees", "(%s, t: T.Tm, ht: %s) -> %s" % (PRE, AG("t"), AG("L.Term.head(t)")),
        lambda n, fs: ["(hf, hx) = ht", "head_agrees(%s, f, hf)" % ARG] if n == "App" else ["ht"])
per_con("args_agree", "(%s, t: T.Tm, xs: List<&2, L.Arg>, ht: %s, hxs: Args.Agree(%s, xs)) -> Args.Agree(%s, L.Term.args(t, xs))" % (PRE, AG("t"), ARG, ARG),
        lambda n, fs: ["(hf, hx) = ht", "args_agree(%s, f, Con{L.Arg{q, x}, xs}, hf, (hx, hxs))" % ARG] if n == "App" else ["hxs"])

emit("# a name that is no def of the book up to the def itself is no live call")
lemma("out_called", "(m: Maybe<&2, Nat>, +i: Nat, -c: Cmp, h: Index.After(m, i)) -> {False{} == Lv.Term.called.at(m, i, u => c) : Bool}", """
  match m:
    case None{}:
      {==}
    case Some{+j}:
      (lt, eq) = h
      %Equal.sym(Bool, Nat.is_lt(j, i), False{}, lt) : {False{} == Lv.Bool.or_else(_, u => Lv.Term.called.own(Nat.is_eq(j, i), u => c)) : Bool}
      %Equal.sym(Bool, Nat.is_eq(j, i), False{}, eq) : {False{} == Lv.Term.called.own(_, u => c) : Bool}
      {==}
""")

GG = "L.Guard{i, cols, tags, hits}"
GV = "Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}"
GP = "+cols: List<&2, Bool>, +tags: %s, +hits: List<&2, L.Hit>" % TAGS
HH = "+hh: Hits.In(hits, ks)"
DL = "L.Arg.descend(xs, %s, 0n)" % GG
DV = "Lv.Arg.descend(Args.back(ns, xs), %s, 0n)" % GV


def called_head_case(n, fs):
    if n == "Ref":
        OWN = "Term.called.own(Nat.is_eq(d, i), u => %s)" % DL
        save = out[:]
        del out[:]
        rw("", "L.Term.called.head(T.Tm.Ref{d}, xs, %s)" % GG, "Bool",
           "Lv.Term.called.at(Lv.Book.index(ds, Sh.Names.def(ns, d)), i, u => %s)" % DV,
           [("Equal.sym(Maybe<&2, Nat>, Lv.Book.index(ds, Sh.Names.def(ns, d)), Some{d}, ht)", "Lv.Book.index(ds, Sh.Names.def(ns, d))", "Some{d}"),
            ("descend_back(%s, xs, %s, 0n, hd, hh, hxs)" % (ARG, GG), DV, DL),
            (None, None, "Lv.Bool.or_else(Nat.is_lt(d, i), u => Lv.%s)" % OWN),
            ("called_own_back(Nat.is_eq(d, i), %s)" % DL, "Lv." + OWN, "L." + OWN)],
           "or_else_back(Nat.is_lt(d, i), L.%s)" % OWN)
        r = out[:]
        del out[:]
        out.extend(save)
        return r
    if n == "Out":
        return ["out_called(Lv.Book.index(ds, k), i, %s, ht)" % DV]
    return ["{==}"]


per_con("called_head_back", "(%s, t: T.Tm, +xs: List<&2, L.Arg>, %s, %s, %s, ht: %s, hxs: Args.Agree(%s, xs)) -> {L.Term.called.head(t, xs, %s) == Lv.Term.called.head(%s, Args.back(ns, xs), %s) : Bool}" % (PRE, GP, HD, HH, AG("t"), ARG, GG, B("t"), GV),
        called_head_case)

emit("def called_back(%s, +t: T.Tm, %s, %s, %s, +ht: %s) -> {L.Term.called(%s, t) == Lv.Term.called(%s, %s) : Bool}:" % (PRE, GP, HD, HH, AG("t"), GG, GV, B("t")))
rw("  ", "L.Term.called(%s, t)" % GG, "Bool",
   "Lv.Term.called.head(Ev.Term.head(%s), Ev.Term.args(%s, Nil{}), %s)" % (B("t"), B("t"), GV),
   [("head_back(ns, t)", "Ev.Term.head(%s)" % B("t"), B("L.Term.head(t)")),
    ("args_back(ns, t, Nil{})", "Ev.Term.args(%s, Nil{})" % B("t"), "Args.back(ns, L.Term.args(t, Nil{}))")],
   "called_head_back(%s, L.Term.head(t), L.Term.args(t, Nil{}), cols, tags, hits, hd, hh, head_agrees(%s, t, ht), args_agree(%s, t, Nil{}, ht, Unit{}))" % (ARG, ARG, ARG))
emit()

emit("def node_back(+ns: Sh.Names, t: T.Tm) -> {L.Term.node(t) == Lv.Term.node(%s) : Bool}:" % B("t"))
emit("  match t:")
for name, fs in CONS:
    if name == "App":
        for n2, fs2 in CONS:
            emit("    case T.Tm.App{q, +f, %s}:" % con(n2, suffix="2"))
            if n2 == "Var":
                rw("      ", "L.Term.node(T.Tm.App{q, f, T.Tm.Var{vi2}})", "Bool", "Ev.Term.takes(Ev.Term.head(%s))" % B("f"),
                   [("head_back(ns, f)", "Ev.Term.head(%s)" % B("f"), B("L.Term.head(f)"))], "takes_back(ns, L.Term.head(f))")
            else:
                emit("      {==}")
    else:
        emit("    case %s:\n      {==}" % con(name))
emit()

emit("""# Uses
# ----
""")
U = lambda t, n: "L.Term.uses(%s, %s)" % (t, n)
UV = lambda t, n: "Lv.Term.uses(%s, %s)" % (B(t), n)


def uses_step(t, n):
    return ("uses_back(ns, %s, %s)" % (t, n), UV(t, n), U(t, n))


def when_step(t, n):
    return ("when_back(%s, %s)" % (LQ, U(t, n)), "Lv.Nat.when(%s, u => %s)" % (LQ, U(t, n)), "L.Nat.when(%s, u => %s)" % (LQ, U(t, n)))


def capture(f):
    save = out[:]
    del out[:]
    f()
    r = out[:]
    del out[:]
    out.extend(save)
    return r


def uses_case(n, fs):
    lhs = U(con(n), "n")
    W = lambda t: "Lv.Nat.when(%s, u => %s)" % (LQ, UV(t, "n"))
    if n == "Var":
        return ["uses_var_back(Nat.is_eq(n, vi))"]
    if n in ("Ann", "Prj"):
        return ["uses_back(ns, %s, n)" % READ[n][0]]
    if n == "Lam":
        return ["uses_back(ns, f, 1n+n)"]
    if n == "Let":
        return capture(lambda: rw("", lhs, "Nat", "Nat.add(%s, %s)" % (W("v"), UV("f", "1n+n")),
                                  [uses_step("v", "n"), when_step("v", "n"), uses_step("f", "1n+n")]))
    if n == "App":
        return capture(lambda: rw("", lhs, "Nat", "Nat.add(%s, %s)" % (UV("f", "n"), W("x")),
                                  [uses_step("f", "n"), uses_step("x", "n"), when_step("x", "n")]))
    if n == "Tup":
        return capture(lambda: rw("", lhs, "Nat", "Nat.add(%s, %s)" % (W("a"), UV("b", "n")),
                                  [uses_step("a", "n"), when_step("a", "n"), uses_step("b", "n")]))
    if n in ("Mat", "Rwt", "Min"):
        x, y = READ[n]
        return capture(lambda: rw("", lhs, "Nat", "Nat.add(%s, %s)" % (UV(x, "n"), UV(y, "n")),
                                  [uses_step(x, "n"), uses_step(y, "n")]))
    return ["{==}"]


per_con("uses_back", "(+ns: Sh.Names, t: T.Tm, +n: Nat) -> {L.Term.uses(t, n) == Lv.Term.uses(%s, n) : Nat}" % B("t"), uses_case)

emit("""# The live check
# --------------
""")
LL = lambda t, tags, top: "L.Term.live(%s, L.Guard{i, cols, %s, hits}, %s)" % (t, tags, top)
LVV = lambda t, tags, top: "Lv.Term.live(%s, Lv.Guard{ds, i, cols, Tags.back(%s), Hits.back(ns, hits)}, %s)" % (B(t), tags, top)
BIND = "Con{None{}, tags}"


def live_step(t, tags, top, ht, ha):
    return ("term_live_back(%s, %s, cols, %s, hits, %s, hd, hh, %s, %s)" % (ARG, t, tags, top, ht, ha), LVV(t, tags, top), LL(t, tags, top))


def or_step(c, body):
    return ("or_else_back(%s, %s)" % (c, body), "Lv.Bool.or_else(%s, u => %s)" % (c, body), "L.Bool.or_else(%s, u => %s)" % (c, body))


def allows_steps(t):
    return [uses_step(t, "0n"), ("allows_back(q, %s)" % U(t, "0n"), "Lv.Quan.allows(q, %s)" % U(t, "0n"), "L.Quan.allows(q, %s)" % U(t, "0n"))]


def live_case(n, fs):
    c = con(n)
    lhs = "L.Term.live(%s, %s, top)" % (c, GG)
    T_ = "True{}"
    NQ = "Bool.not(%s)" % LQ
    if n == "App":
        CV = "Lv.Term.called(%s, %s)" % (GV, B(c))
        CL = "L.Term.called(%s, %s)" % (GG, c)
        return ["(t1, t2) = ht", "(p1, p2) = ha"] + capture(lambda: rw("", lhs, "Bool",
            "Lv.Bool.or_else(Bool.not(top), u => %s) && %s && Lv.Bool.or_else(%s, u => %s)" % (CV, LVV("f", "tags", "False{}"), NQ, LVV("x", "tags", T_)),
            [("called_back(%s, %s, cols, tags, hits, hd, hh, ht)" % (ARG, c), CV, CL), or_step("Bool.not(top)", CL),
             live_step("f", "tags", "False{}", "t1", "p1"), live_step("x", "tags", T_, "t2", "p2"), or_step(NQ, LL("x", "tags", T_))]))
    if n == "Ref":
        CV = "Lv.Term.called(%s, %s)" % (GV, B(c))
        CL = "L.Term.called(%s, %s)" % (GG, c)
        return capture(lambda: rw("", lhs, "Bool", "Lv.Bool.or_else(Bool.not(top), u => %s)" % CV,
            [("called_back(%s, %s, cols, tags, hits, hd, hh, ht)" % (ARG, c), CV, CL)], "or_else_back(Bool.not(top), %s)" % CL))
    if n == "Out":
        return ["%%Equal.sym(Bool, top, False{}, ha) : {%s == Lv.Bool.or_else(Bool.not(_), u => Lv.Term.called(%s, Bk.Term.Ref{k})) : Bool}" % (lhs, GV), "{==}"]
    if n in ("Ann", "Prj"):
        return ["term_live_back(%s, %s, cols, tags, hits, True{}, hd, hh, ht, ha)" % (ARG, READ[n][0])]
    if n == "Let":
        return ["(t1, t2) = ht", "(p1, p2) = ha"] + capture(lambda: rw("", lhs, "Bool",
            "Lv.Quan.allows(q, %s) && Lv.Bool.or_else(%s, u => %s) && %s" % (UV("f", "0n"), NQ, LVV("v", "tags", T_), LVV("f", BIND, T_)),
            allows_steps("f") + [live_step("v", "tags", T_, "t1", "p1"), or_step(NQ, LL("v", "tags", T_)), live_step("f", BIND, T_, "t2", "p2")]))
    if n == "Lam":
        return capture(lambda: rw("", lhs, "Bool", "Lv.Quan.allows(q, %s) && %s" % (UV("f", "0n"), LVV("f", BIND, T_)),
            allows_steps("f") + [live_step("f", BIND, T_, "ht", "ha")]))
    if n == "Tup":
        return ["(t1, t2) = ht", "(p1, p2) = ha"] + capture(lambda: rw("", lhs, "Bool",
            "Lv.Bool.or_else(%s, u => %s) && %s" % (NQ, LVV("a", "tags", T_), LVV("b", "tags", T_)),
            [live_step("a", "tags", T_, "t1", "p1"), or_step(NQ, LL("a", "tags", T_)), live_step("b", "tags", T_, "t2", "p2")]))
    if n in ("Mat", "Rwt", "Min"):
        x, y = READ[n]
        pre = ["(hk, (t1, t2)) = ht" if n == "Mat" else "(t1, t2) = ht", "(p1, p2) = ha"]
        return pre + capture(lambda: rw("", lhs, "Bool", "%s && %s" % (LVV(x, "tags", T_), LVV(y, "tags", T_)),
            [live_step(x, "tags", T_, "t1", "p1"), live_step(y, "tags", T_, "t2", "p2")]))
    return ["{==}"]


per_con("term_live_back", "(%s, t: T.Tm, %s, +top: Bool, %s, %s, +ht: %s, +ha: Tm.Applied(t, top)) -> {L.Term.live(t, %s, top) == Lv.Term.live(%s, %s, top) : Bool}" % (PRE, GP, HD, HH, AG("t"), GG, B("t"), GV),
        live_case)

per_con("applied_top", "(t: T.Tm, hp: Tm.Applied(t, False{}), e: {L.Term.takes(L.Term.head(t)) == True{} : Bool}) -> Tm.Applied(t, True{})",
        lambda n, fs: ["K.ff(Tm.Applied(T.Tm.Out{k}, True{}), e)"] if n == "Out" else ["hp"])

lemma("tree_app_cong", "(n: Bool, -a: Bool, -a2: Bool, -b: Bool, -b2: Bool, ea: {n == True{} : Bool} -> {a == a2 : Bool}, eb: {b == b2 : Bool}) -> {L.Term.tree.app(n, u => a, u => b) == Lv.Term.tree.app(n, u => a2, u => b2) : Bool}", """
  match n:
    case True{}:
      ea({==})
    case False{}:
      eb
""")

TL = lambda t, cols, tags, hits, ps: "L.Term.tree(%s, L.Guard{i, %s, %s, %s}, %s)" % (t, cols, tags, hits, ps)
TV = lambda t, cols, tags, hits, ps: "Lv.Term.tree(%s, Lv.Guard{ds, i, %s, Tags.back(%s), Hits.back(ns, %s)}, Tags.back(%s))" % (B(t), cols, tags, hits, ps)
LEN = "List.length(&2, Bool, cols)"


def tree_step(t, cols, tags, hits, ps, hh, ht, ha):
    return ("tree_back(%s, %s, %s, %s, %s, %s, hd, %s, %s, %s)" % (ARG, t, cols, tags, hits, ps, hh, ht, ha), TV(t, cols, tags, hits, ps), TL(t, cols, tags, hits, ps))


emit("def tree_back(%s, t: T.Tm, %s, +ps: %s, %s, %s, +ht: %s, +ha: Tm.Applied(t, True{})) -> {L.Term.tree(t, %s, ps) == Lv.Term.tree(%s, %s, Tags.back(ps)) : Bool}:" % (PRE, GP, TAGS, HD, HH, AG("t"), GG, B("t"), GV))
emit("  match t:")
for name, fs in CONS:
    c = con(name)
    pc = "T.Tm.%s{%s}" % (name, ", ".join("+" + x for x in fs))
    live = "term_live_back(%s, %s, cols, tags, hits, True{}, hd, hh, ht, ha)" % (ARG, "%s")
    if name == "Lam":
        emit("    case %s:\n      match ps:" % pc)
        CA = "L.Cols.add(cols, %s)" % LQ
        CAV = "Lv.Cols.add(cols, %s)" % LQ
        NEW = "Con{Some{L.Piece{%s, Nil{}}}, tags}" % LEN
        emit("        case Nil{}:")
        rw("          ", TL(c, "cols", "tags", "hits", "Nil{}"), "Bool",
           "Lv.Quan.allows(q, %s) && %s" % (UV("f", "0n"), TV("f", CAV, NEW, "hits", "Nil{}")),
           allows_steps("f") + [("cols_add_back(cols, %s)" % LQ, CAV, CA), tree_step("f", CA, NEW, "hits", "Nil{}", "hh", "ht", "ha")])
        emit("        case Con{+p, +rest}:")
        rw("          ", TL(c, "cols", "tags", "hits", "Con{p, rest}"), "Bool",
           "Lv.Quan.allows(q, %s) && %s" % (UV("f", "0n"), TV("f", "cols", "Con{p, tags}", "hits", "rest")),
           allows_steps("f") + [tree_step("f", "cols", "Con{p, tags}", "hits", "rest", "hh", "ht", "ha")])
    elif name == "Prj":
        emit("    case %s:\n      match ps:" % pc)
        CA = "L.Cols.add(cols, True{})"
        CAV = "Lv.Cols.add(cols, True{})"
        PS2 = "Con{Some{L.Piece{%s, Con{False{}, Nil{}}}}, Con{Some{L.Piece{%s, Con{True{}, Nil{}}}}, Nil{}}}" % (LEN, LEN)
        emit("        case Nil{}:")
        rw("          ", TL(c, "cols", "tags", "hits", "Nil{}"), "Bool", TV("h", CAV, "tags", "hits", PS2),
           [("cols_add_back(cols, True{})", CAV, CA)], tree_step("h", CA, "tags", "hits", PS2, "hh", "ht", "ha")[0])
        emit("        case Con{None{}, +rest}:")
        emit("          " + tree_step("h", "cols", "tags", "hits", "Con{None{}, Con{None{}, rest}}", "hh", "ht", "ha")[0])
        emit("        case Con{Some{L.Piece{+c, +at}}, +rest}:")
        emit("          " + tree_step("h", "cols", "tags", "hits", "Con{Some{L.Piece{c, Con{False{}, at}}}, Con{Some{L.Piece{c, Con{True{}, at}}}, rest}}", "hh", "ht", "ha")[0])
    elif name == "Mat":
        emit("    case %s:\n      match ps:" % pc)
        DES = "\n          (hk, (t1, t2)) = ht\n          (p1, p2) = ha"
        CA = "L.Cols.add(cols, True{})"
        CAV = "Lv.Cols.add(cols, True{})"
        HIT = "Con{L.Hit{%s, Nil{}, k}, hits}" % LEN
        PS1 = "Con{Some{L.Piece{%s, Nil{}}}, Nil{}}" % LEN
        emit("        case Nil{}:" + DES)
        rw("          ", TL(c, "cols", "tags", "hits", "Nil{}"), "Bool",
           "%s && %s" % (TV("h", CAV, "tags", HIT, "Nil{}"), TV("m", CAV, "tags", "hits", PS1)),
           [("cols_add_back(cols, True{})", CAV, CA), tree_step("h", CA, "tags", HIT, "Nil{}", "(hk, hh)", "t1", "p1"), tree_step("m", CA, "tags", "hits", PS1, "hh", "t2", "p2")])
        emit("        case Con{None{}, +rest}:" + DES)
        rw("          ", TL(c, "cols", "tags", "hits", "Con{None{}, rest}"), "Bool",
           "%s && %s" % (TV("h", "cols", "tags", "hits", "rest"), TV("m", "cols", "tags", "hits", "Con{None{}, rest}")),
           [tree_step("h", "cols", "tags", "hits", "rest", "hh", "t1", "p1"), tree_step("m", "cols", "tags", "hits", "Con{None{}, rest}", "hh", "t2", "p2")])
        emit("        case Con{Some{L.Piece{+c, +at}}, +rest}:" + DES)
        HIT = "Con{L.Hit{c, at, k}, hits}"
        PSM = "Con{Some{L.Piece{c, at}}, rest}"
        rw("          ", TL(c, "cols", "tags", "hits", PSM), "Bool",
           "%s && %s" % (TV("h", "cols", "tags", HIT, "rest"), TV("m", "cols", "tags", "hits", PSM)),
           [tree_step("h", "cols", "tags", HIT, "rest", "(hk, hh)", "t1", "p1"), tree_step("m", "cols", "tags", "hits", PSM, "hh", "t2", "p2")])
    elif name == "Efq":
        emit("    case %s:\n      {==}" % pc)
    elif name == "App":
        for n2, fs2 in CONS:
            if n2 == "Var":
                c2 = "T.Tm.App{q, f, T.Tm.Var{v}}"
                emit("    case T.Tm.App{+q, +f, T.Tm.Var{+v}}:\n      (t1, t2) = ht\n      (p1, p2) = ha")
                NODE = "L.Term.takes(L.Term.head(f))"
                PSL = "Con{L.Tags.at(tags, v), ps}"
                LA = "L.Term.live(%s, %s, True{})" % (c2, GG)
                LAV = "Lv.Term.live(%s, %s, True{})" % (B(c2), GV)
                rw("      ", TL(c2, "cols", "tags", "hits", "ps"), "Bool",
                   "Lv.Term.tree.app(Ev.Term.takes(Ev.Term.head(%s)), u => Lv.Term.tree(%s, %s, Con{Lv.Tags.at(Tags.back(tags), v), Tags.back(ps)}), u => %s)" % (B("f"), B("f"), GV, LAV),
                   [("head_back(ns, f)", "Ev.Term.head(%s)" % B("f"), B("L.Term.head(f)")),
                    ("takes_back(ns, L.Term.head(f))", "Ev.Term.takes(%s)" % B("L.Term.head(f)"), NODE),
                    ("tags_at_back(tags, v)", "Lv.Tags.at(Tags.back(tags), v)", "Tag.back(L.Tags.at(tags, v))")],
                   "tree_app_cong(%s, %s, %s, %s, %s, w => %s, %s)" % (
                       NODE, TL("f", "cols", "tags", "hits", PSL), TV("f", "cols", "tags", "hits", PSL), LA, LAV,
                       tree_step("f", "cols", "tags", "hits", PSL, "hh", "t1", "applied_top(f, p1, w)")[0], live % c2))
            else:
                emit("    case T.Tm.App{+q, +f, T.Tm.%s{%s}}:" % (n2, ", ".join("+" + x + "2" for x in fs2)))
                emit("      " + live % ("T.Tm.App{q, f, %s}" % con(n2, suffix="2")))
    else:
        emit("    case %s:\n      %s" % (pc, live % c))
emit()

emit("""# The theorem
# -----------

# where the two checks differ: on a body that is Out{k} alone, for a name k of no def of the
# book up to the def itself, the solver's check gives True and the theory's gives False""")
emit("def out_differs(ns: Sh.Names, +ds: List<&2, Bk.Def>, +i: Nat, +k: List<&2, Word(8n)>, h: Index.After(Lv.Book.index(ds, k), i)) -> K.P2({L.Def.is_live(i, T.Tm.Out{k}) == True{} : Bool}, {Lv.Def.is_live(ds, i, %s) == False{} : Bool}):" % B("T.Tm.Out{k}"))
emit("  ({==}, Equal.sym(Bool, False{}, Lv.Def.is_live(ds, i, Bk.Term.Ref{k}), out_called(Lv.Book.index(ds, k), i, Lv.Arg.descend(Nil{}, Lv.Guard{ds, i, Nil{}, Nil{}, Nil{}}, 0n), h)))")
emit()
emit("""# The solver's live check of the body v of the def at the index i gives what the theory's
# live check gives on the meaning of v in the book ds, when:
# - hd: the names of the labels ks are distinct (Labels.Distinct);
# - hv: v agrees with the names ns and the book ds (Tm.Agrees);
# - ha: no Out{k} of v is read as a whole term (Tm.Applied). Without ha the two checks
#   differ (out_differs)""")
emit("def live_back(%s, v: T.Tm, %s, +hv: %s, +ha: Tm.Applied(v, True{})) -> {L.Def.is_live(i, v) == Lv.Def.is_live(ds, i, %s) : Bool}:" % (PRE, HD, AG("v"), B("v")))
emit("  tree_back(%s, v, Nil{}, Nil{}, Nil{}, Nil{}, hd, Unit{}, hv, ha)" % ARG)

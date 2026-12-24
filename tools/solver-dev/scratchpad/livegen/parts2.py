emit("""# Patterns
# --------
""")
lemma("left_back", "(p: L.Pat) -> {Pat.back(L.Pat.left(p)) == Lv.Pat.left(Pat.back(p)) : Lv.Pat}", """
  match p:
    case L.Pat.hole{}:
      {==}
    case L.Pat.pair{a, b}:
      {==}
""")
lemma("right_back", "(p: L.Pat) -> {Pat.back(L.Pat.right(p)) == Lv.Pat.right(Pat.back(p)) : Lv.Pat}", """
  match p:
    case L.Pat.hole{}:
      {==}
    case L.Pat.pair{a, b}:
      {==}
""")
emit("def ins_back(path: %s, +p: L.Pat) -> {Pat.back(L.Pat.ins(path, p)) == Lv.Pat.ins(path, Pat.back(p)) : Lv.Pat}:" % PATH)
emit("  match path:\n    case Nil{}:\n      {==}\n    case Con{True{}, +rest}:")
rw("      ", "Pat.back(L.Pat.ins(Con{True{}, rest}, p))", "Lv.Pat",
   "Lv.Pat.pair{Lv.Pat.left(Pat.back(p)), Lv.Pat.ins(rest, Lv.Pat.right(Pat.back(p)))}",
   [("right_back(p)", "Lv.Pat.right(Pat.back(p))", "Pat.back(L.Pat.right(p))"),
    ("ins_back(rest, L.Pat.right(p))", "Lv.Pat.ins(rest, Pat.back(L.Pat.right(p)))", "Pat.back(L.Pat.ins(rest, L.Pat.right(p)))"),
    ("left_back(p)", "Lv.Pat.left(Pat.back(p))", "Pat.back(L.Pat.left(p))")])
emit("    case Con{False{}, +rest}:")
rw("      ", "Pat.back(L.Pat.ins(Con{False{}, rest}, p))", "Lv.Pat",
   "Lv.Pat.pair{Lv.Pat.ins(rest, Lv.Pat.left(Pat.back(p))), Lv.Pat.right(Pat.back(p))}",
   [("left_back(p)", "Lv.Pat.left(Pat.back(p))", "Pat.back(L.Pat.left(p))"),
    ("ins_back(rest, L.Pat.left(p))", "Lv.Pat.ins(rest, Pat.back(L.Pat.left(p)))", "Pat.back(L.Pat.ins(rest, L.Pat.left(p)))"),
    ("right_back(p)", "Lv.Pat.right(Pat.back(p))", "Pat.back(L.Pat.right(p))")])
emit()
emit("def ins_if_back(b: Bool, +path: %s, +p: L.Pat) -> {Pat.back(L.Pat.ins.if(b, path, p)) == Lv.Pat.ins.if(b, path, Pat.back(p)) : Lv.Pat}:" % PATH)
emit("  match b:\n    case True{}:")
rw("      ", "Pat.back(L.Pat.ins.if(True{}, path, p))", "Lv.Pat", "Lv.Pat.ins(Lv.Path.reverse(path, Nil{}), Pat.back(p))",
   [("reverse_back(path, Nil{})", "Lv.Path.reverse(path, Nil{})", "L.Path.reverse(path, Nil{})")],
   "ins_back(L.Path.reverse(path, Nil{}), p)")
emit("    case False{}:\n      {==}\n")
emit("def of_tags_back(tags: %s, +j: Nat, +p: L.Pat) -> {Pat.back(L.Pat.of_tags(tags, j, p)) == Lv.Pat.of_tags(Tags.back(tags), j, Pat.back(p)) : Lv.Pat}:" % TAGS)
emit("  match tags:\n    case Nil{}:\n      {==}\n    case Con{None{}, rest}:\n      of_tags_back(rest, j, p)\n    case Con{Some{L.Piece{+c, +path}}, +rest}:")
rw("      ", "Pat.back(L.Pat.of_tags(Con{Some{L.Piece{c, path}}, rest}, j, p))", "Lv.Pat",
   "Lv.Pat.of_tags(Tags.back(rest), j, Lv.Pat.ins.if(Nat.is_eq(c, j), path, Pat.back(p)))",
   [("ins_if_back(Nat.is_eq(c, j), path, p)", "Lv.Pat.ins.if(Nat.is_eq(c, j), path, Pat.back(p))", "Pat.back(L.Pat.ins.if(Nat.is_eq(c, j), path, p))")],
   "of_tags_back(rest, j, L.Pat.ins.if(Nat.is_eq(c, j), path, p))")
emit()
emit("def of_hits_back(+ns: Sh.Names, hits: List<&2, L.Hit>, +j: Nat, +p: L.Pat) -> {Pat.back(L.Pat.of_hits(hits, j, p)) == Lv.Pat.of_hits(Hits.back(ns, hits), j, Pat.back(p)) : Lv.Pat}:")
emit("  match hits:\n    case Nil{}:\n      {==}\n    case Con{L.Hit{+c, +path, +k}, +rest}:")
rw("      ", "Pat.back(L.Pat.of_hits(Con{L.Hit{c, path, k}, rest}, j, p))", "Lv.Pat",
   "Lv.Pat.of_hits(Hits.back(ns, rest), j, Lv.Pat.ins.if(Nat.is_eq(c, j), path, Pat.back(p)))",
   [("ins_if_back(Nat.is_eq(c, j), path, p)", "Lv.Pat.ins.if(Nat.is_eq(c, j), path, Pat.back(p))", "Pat.back(L.Pat.ins.if(Nat.is_eq(c, j), path, p))")],
   "of_hits_back(ns, rest, j, L.Pat.ins.if(Nat.is_eq(c, j), path, p))")
emit()
emit("def guard_pat_back(+ns: Sh.Names, +ds: List<&2, Bk.Def>, g: L.Guard, +j: Nat) -> {Pat.back(L.Guard.pat(g, j)) == Lv.Guard.pat(%s, j) : Lv.Pat}:" % G)
emit("  match g:\n    case L.Guard{+self, +cols, +tags, +hits}:")
rw("      ", "Pat.back(L.Guard.pat(L.Guard{self, cols, tags, hits}, j))", "Lv.Pat",
   "Lv.Pat.of_hits(Hits.back(ns, hits), j, Lv.Pat.of_tags(Tags.back(tags), j, Lv.Pat.hole{}))",
   [("of_tags_back(tags, j, L.Pat.hole{})", "Lv.Pat.of_tags(Tags.back(tags), j, Lv.Pat.hole{})", "Pat.back(L.Pat.of_tags(tags, j, L.Pat.hole{}))")],
   "of_hits_back(ns, hits, j, L.Pat.of_tags(tags, j, L.Pat.hole{}))")
emit()
lemma("tags_at_back", "(tags: %s, v: Nat) -> {Tag.back(L.Tags.at(tags, v)) == Lv.Tags.at(Tags.back(tags), v) : Maybe<&2, Lv.Piece>}" % TAGS, """
  match tags v:
    case Nil{} _:
      {==}
    case Con{p, rest} 0n:
      {==}
    case Con{p, rest} 1n+w:
      tags_at_back(rest, w)
""")
emit("def piece_is_back(m: Maybe<&2, L.Piece>, +j: Nat, +path: %s) -> {L.Piece.is(m, j, path) == Lv.Piece.is(Tag.back(m), j, path) : Bool}:" % PATH)
emit("  match m:\n    case None{}:\n      {==}\n    case Some{L.Piece{+c, +at}}:")
rw("      ", "L.Piece.is(Some{L.Piece{c, at}}, j, path)", "Bool", "Nat.is_eq(c, j) && Lv.Path.is_eq(at, path)",
   [("path_is_eq_back(at, path)", "Lv.Path.is_eq(at, path)", "L.Path.is_eq(at, path)")])
emit()
emit("def hits_has_back(+ns: Sh.Names, +ks: List<&2, T.Label>, hits: List<&2, L.Hit>, +j: Nat, +path: %s, +k: T.Label, +hd: Labels.Distinct(ns, ks), hh: Hits.In(hits, ks), +hk: Label.In(k, ks)) -> {L.Hits.has(hits, j, path, k) == Lv.Hits.has(Hits.back(ns, hits), j, path, %s) : Bool}:" % (PATH, BL("k")))
emit("  match hits:\n    case Nil{}:\n      {==}\n    case Con{L.Hit{+c, +at, +l}, +rest}:\n      (hl, hr) = hh")
rw("      ", "L.Hits.has(Con{L.Hit{c, at, l}, rest}, j, path, k)", "Bool",
   "(Nat.is_eq(c, j) && Lv.Path.is_eq(at, path) && Sd.Name.is_eq(%s, %s)) || Lv.Hits.has(Hits.back(ns, rest), j, path, %s)" % (BL("l"), BL("k"), BL("k")),
   [("hits_has_back(ns, ks, rest, j, path, k, hd, hr, hk)", "Lv.Hits.has(Hits.back(ns, rest), j, path, %s)" % BL("k"), "L.Hits.has(rest, j, path, k)"),
    ("labels_same(ns, ks, l, k, hl, hk, hd)", "Sd.Name.is_eq(%s, %s)" % (BL("l"), BL("k")), "T.Label.is_eq(l, k)"),
    ("path_is_eq_back(at, path)", "Lv.Path.is_eq(at, path)", "L.Path.is_eq(at, path)")])
emit()
emit("def guard_at_back(%s, g: L.Guard, +j: Nat, +path: %s, x: T.Tm, +hd: Labels.Distinct(ns, ks), hg: Guard.In(g, ks), hx: %s) -> {L.Guard.at(g, j, path, x) == Lv.Guard.at(%s, j, path, %s) : Bool}:" % (PRE, PATH, AG("x"), G, B("x")))
emit("  match g x:")
for name, fs in CONS:
    emit("    case L.Guard{self, cols, +tags, hits} %s:" % con(name).replace("Var{vi}", "Var{+v}"))
    if name == "Var":
        rw("      ", "L.Guard.at(L.Guard{self, cols, tags, hits}, j, path, T.Tm.Var{v})", "Bool",
           "Lv.Piece.is(Lv.Tags.at(Tags.back(tags), v), j, path)",
           [("tags_at_back(tags, v)", "Lv.Tags.at(Tags.back(tags), v)", "Tag.back(L.Tags.at(tags, v))")],
           "piece_is_back(L.Tags.at(tags, v), j, path)")
    elif name == "Lab":
        emit("      hits_has_back(ns, ks, hits, j, path, k, hd, hg, hx)")
    else:
        emit("      {==}")
emit()

emit("""# Descent
# -------
""")
lemma("walked_cmp_back", "(w: L.Walked) -> {L.Walked.cmp(w) == Lv.Walked.cmp(Walked.back(w)) : Cmp}", """
  match w:
    case L.Walked.cmp{o}:
      {==}
    case L.Walked.bad{p}:
      {==}
    case L.Walked.bool{b}:
      {==}
""")
lemma("visited_back", "(w: L.Walked) -> {Walked.back(L.Pat.walk.visited(w)) == Lv.Pat.walk.visited(Walked.back(w)) : Lv.Walked}", """
  match w:
    case L.Walked.cmp{o}:
      {==}
    case L.Walked.bad{p}:
      {==}
    case L.Walked.bool{True{}}:
      {==}
    case L.Walked.bool{False{}}:
      {==}
""")
lemma("walk_cmp_back", "(w: L.Walked, fa: %s -> L.Walked, -fb: %s -> Lv.Walked, h: @bad: %s -> {Walked.back(fa(bad)) == fb(bad) : Lv.Walked}) -> {Walked.back(L.Pat.walk.cmp(w, fa)) == Lv.Pat.walk.cmp(Walked.back(w), fb) : Lv.Walked}" % (PATH, PATH, PATH), """
  match w:
    case L.Walked.cmp{o}:
      {==}
    case L.Walked.bad{+bad}:
      %h(bad) : {Walked.back(L.Pat.walk.visited(fa(bad))) == Lv.Pat.walk.visited(_) : Lv.Walked}
      visited_back(fa(bad))
    case L.Walked.bool{b}:
      {==}
""")
lemma("first_back", "(live: Bool, -c: L.Walked, -a: Bool) -> {Walked.back(L.Pat.walk.first(live, v => c, v => a)) == Lv.Pat.walk.first(live, v => Walked.back(c), v => a) : Lv.Walked}", """
  match live:
    case True{}:
      {==}
    case False{}:
      {==}
""")
lemma("then_back", "(+o: Cmp, w: L.Walked) -> {Walked.back(L.Pat.walk.then(o, w)) == Lv.Pat.walk.then(o, Walked.back(w)) : Lv.Walked}", """
  match w:
    case L.Walked.cmp{+r}:
      %cmp_then_back(o, r) : {Walked.back(L.Pat.walk.then(o, L.Walked.cmp{r})) == Lv.Walked.cmp{_} : Lv.Walked}
      {==}
    case L.Walked.bad{p}:
      {==}
    case L.Walked.bool{b}:
      {==}
""")
lemma("pair_back", "(first: L.Walked, -path: %s, -fa: Cmp -> L.Walked, -fb: Cmp -> Lv.Walked, h: @o: Cmp -> {Walked.back(fa(o)) == fb(o) : Lv.Walked}) -> {Walked.back(L.Pat.walk.pair(first, path, fa)) == Lv.Pat.walk.pair(Walked.back(first), path, fb) : Lv.Walked}" % PATH, """
  match first:
    case L.Walked.cmp{LT{}}:
      h(LT{})
    case L.Walked.cmp{EQ{}}:
      h(EQ{})
    case L.Walked.cmp{GT{}}:
      {==}
    case L.Walked.bad{p}:
      {==}
    case L.Walked.bool{True{}}:
      h(EQ{})
    case L.Walked.bool{False{}}:
      {==}
""")
lemma("fields_back", "(at: Bool, -w: L.Walked) -> {Walked.back(L.Pat.walk.fields(at, u => w)) == Lv.Pat.walk.fields(at, u => Walked.back(w)) : Lv.Walked}", """
  match at:
    case True{}:
      {==}
    case False{}:
      {==}
""")
lemma("found_back", "(c: L.Walked, -r: L.Walked) -> {Walked.back(L.Pat.walk.found(c, u => r)) == Lv.Pat.walk.found(Walked.back(c), u => Walked.back(r)) : Lv.Walked}", """
  match c:
    case L.Walked.cmp{LT{}}:
      {==}
    case L.Walked.cmp{EQ{}}:
      {==}
    case L.Walked.cmp{GT{}}:
      {==}
    case L.Walked.bad{p}:
      {==}
    case L.Walked.bool{b}:
      {==}
""")
lemma("visit_back", "(is_bad: Bool, c: L.Walked, -r: L.Walked) -> {Walked.back(L.Pat.walk.visit(is_bad, u => c, u => r)) == Lv.Pat.walk.visit(is_bad, u => Walked.back(c), u => Walked.back(r)) : Lv.Walked}", """
  match is_bad:
    case True{}:
      {==}
    case False{}:
      found_back(c, r)
""")

# walk_back
HYP = "+hd: Labels.Distinct(ns, ks), +hg: Guard.In(g, ks)"
WL = lambda p, s, m, path, x: "L.Pat.walk(%s, %s, %s, g, j, %s, %s)" % (p, s, m, path, x)
WV = lambda p, s, m, path, x: "Lv.Pat.walk(%s, %s, %s, %s, j, %s, %s)" % (p, s, m, G, path, x)
WB = lambda p, s, m, path, x, h: "walk_back(%s, %s, %s, %s, g, j, %s, %s, hd, hg, %s)" % (ARG, p, s, m, path, x, h)
FP = "Con{False{}, path}"
TP = "Con{True{}, path}"
emit("def walk_back(%s, p: L.Pat, step: Nat, mode: L.Walk, +g: L.Guard, +j: Nat, +path: %s, +x: T.Tm, %s, +hx: %s) -> {Walked.back(L.Pat.walk(p, step, mode, g, j, path, x)) == Lv.Pat.walk(Pat.back(p), step, Walk.back(mode), %s, j, path, %s) : Lv.Walked}:" % (PRE, PATH, HYP, AG("x"), G, B("x")))
emit("  match p step mode x:")


def wcase(pat, lhs, rhs, steps, final, pre=None):
    emit("    case %s:" % pat)
    if pre:
        emit("      " + pre)
    rw("      ", "Walked.back(%s)" % lhs, "Lv.Walked", rhs, steps, final)


# cmp on a hole
wcase("L.Pat.hole{} 1n+(+z) L.Walk.cmp{} _",
      WL("L.Pat.hole{}", "1n+z", "L.Walk.cmp{}", "path", "x"),
      "Lv.Pat.walk.cmp(%s, bad => Lv.Walked.bool{False{}})" % WV("Lv.Pat.hole{}", "z", "Lv.Walk.fields{}", "path", B("x")),
      [(WB("L.Pat.hole{}", "z", "L.Walk.fields{}", "path", "x", "hx"),
        WV("Lv.Pat.hole{}", "z", "Lv.Walk.fields{}", "path", B("x")),
        "Walked.back(%s)" % WL("L.Pat.hole{}", "z", "L.Walk.fields{}", "path", "x"))],
      "walk_cmp_back(%s, bad => L.Walked.bool{False{}}, bad => Lv.Walked.bool{False{}}, bad => {==})" % WL("L.Pat.hole{}", "z", "L.Walk.fields{}", "path", "x"))
# cmp on a pair
PAIR = "L.Pat.pair{pa, pb}"
PAIRV = "Lv.Pat.pair{Pat.back(pa), Pat.back(pb)}"
wcase("L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.cmp{} _",
      WL(PAIR, "1n+z", "L.Walk.cmp{}", "path", "x"),
      "Lv.Pat.walk.cmp(%s, bad => %s)" % (WV(PAIRV, "z", "Lv.Walk.fields{}", "path", B("x")), WV("Pat.back(pb)", "0n", "Lv.Walk.visit{bad}", TP, B("x"))),
      [(WB(PAIR, "z", "L.Walk.fields{}", "path", "x", "hx"),
        WV(PAIRV, "z", "Lv.Walk.fields{}", "path", B("x")),
        "Walked.back(%s)" % WL(PAIR, "z", "L.Walk.fields{}", "path", "x"))],
      "walk_cmp_back(%s, bad => %s, bad => %s, bad => %s)" % (
          WL(PAIR, "z", "L.Walk.fields{}", "path", "x"),
          WL("pb", "0n", "L.Walk.visit{bad}", TP, "x"),
          WV("Pat.back(pb)", "0n", "Lv.Walk.visit{bad}", TP, B("x")),
          WB("pb", "0n", "L.Walk.visit{bad}", TP, "x", "hx")))
# cmp with no step
emit("    case L.Pat.hole{} 0n L.Walk.cmp{} _:\n      {==}")
emit("    case L.Pat.pair{pa, pb} 0n L.Walk.cmp{} _:\n      {==}")
# fields
for stp in ["0n", "1n+z"]:
    stpp = stp.replace("+z", "+(+z)")
    for name, fs in CONS:
        c = con(name)
        if name == "Tup":
            c = "T.Tm.Tup{q, xa, xb}"
            pc = "T.Tm.Tup{+q, +xa, +xb}"
            AT = "L.Guard.at(g, j, path, %s)" % c
            ATV = "Lv.Guard.at(%s, j, path, Bk.Term.Tup{q, %s, %s})" % (G, B("xa"), B("xb"))
            WA = WL("pa", "1n", "L.Walk.cmp{}", FP, "xa")
            WAV = WV("Pat.back(pa)", "1n", "Lv.Walk.cmp{}", FP, B("xa"))
            ATA = "L.Guard.at(g, j, %s, xa)" % FP
            ATAV = "Lv.Guard.at(%s, j, %s, %s)" % (G, FP, B("xa"))
            WBb = WL("pb", "0n", "L.Walk.fields{}", TP, "xb")
            WBV = WV("Pat.back(pb)", "0n", "Lv.Walk.fields{}", TP, B("xb"))
            LQ = "Ev.Quan.live(q)"
            FIRST = "L.Pat.walk.first(%s, v => %s, v => %s)" % (LQ, WA, ATA)
            PAIRW = "L.Pat.walk.pair(%s, %s, o => L.Pat.walk.then(o, %s))" % (FIRST, FP, WBb)
            rhs = "Lv.Pat.walk.fields(%s, u => Lv.Pat.walk.pair(Lv.Pat.walk.first(%s, v => %s, v => %s), %s, o => Lv.Pat.walk.then(o, %s)))" % (ATV, LQ, WAV, ATAV, FP, WBV)
            wcase("L.Pat.pair{+pa, +pb} %s L.Walk.fields{} %s" % (stpp, pc),
                  WL(PAIR, stp, "L.Walk.fields{}", "path", c), rhs,
                  [("guard_at_back(%s, g, j, path, %s, hd, hg, hx)" % (ARG, c), ATV, AT),
                   (WB("pa", "1n", "L.Walk.cmp{}", FP, "xa", "ha"), WAV, "Walked.back(%s)" % WA),
                   ("guard_at_back(%s, g, j, %s, xa, hd, hg, ha)" % (ARG, FP), ATAV, ATA),
                   (WB("pb", "0n", "L.Walk.fields{}", TP, "xb", "hb"), WBV, "Walked.back(%s)" % WBb),
                   ("first_back(%s, %s, %s)" % (LQ, WA, ATA),
                    "Lv.Pat.walk.first(%s, v => Walked.back(%s), v => %s)" % (LQ, WA, ATA), "Walked.back(%s)" % FIRST),
                   ("pair_back(%s, %s, o => L.Pat.walk.then(o, %s), o => Lv.Pat.walk.then(o, Walked.back(%s)), o => then_back(o, %s))" % (FIRST, FP, WBb, WBb, WBb),
                    "Lv.Pat.walk.pair(Walked.back(%s), %s, o => Lv.Pat.walk.then(o, Walked.back(%s)))" % (FIRST, FP, WBb),
                    "Walked.back(%s)" % PAIRW)],
                  "fields_back(%s, %s)" % (AT, PAIRW), pre="(ha, hb) = hx")
        else:
            pc = c
            AT = "L.Guard.at(g, j, path, %s)" % c
            ATV = "Lv.Guard.at(%s, j, path, %s)" % (G, bcon(name))
            wcase("L.Pat.pair{+pa, +pb} %s L.Walk.fields{} %s" % (stpp, pc),
                  WL(PAIR, stp, "L.Walk.fields{}", "path", c),
                  "Lv.Pat.walk.fields(%s, u => Lv.Walked.bad{path})" % ATV,
                  [("guard_at_back(%s, g, j, path, %s, hd, hg, hx)" % (ARG, c), ATV, AT)],
                  "fields_back(%s, L.Walked.bad{path})" % AT)
    wcase("L.Pat.hole{} %s L.Walk.fields{} _" % stpp,
          WL("L.Pat.hole{}", stp, "L.Walk.fields{}", "path", "x"),
          "Lv.Pat.walk.fields(Lv.Guard.at(%s, j, path, %s), u => Lv.Walked.bad{path})" % (G, B("x")),
          [("guard_at_back(%s, g, j, path, x, hd, hg, hx)" % ARG, "Lv.Guard.at(%s, j, path, %s)" % (G, B("x")), "L.Guard.at(g, j, path, x)")],
          "fields_back(L.Guard.at(g, j, path, x), L.Walked.bad{path})")
    # visit
    WC = WL("pa", "1n", "L.Walk.cmp{}", FP, "x")
    WCV = WV("Pat.back(pa)", "1n", "Lv.Walk.cmp{}", FP, B("x"))
    WR = WL("pb", "0n", "L.Walk.visit{bad}", TP, "x")
    WRV = WV("Pat.back(pb)", "0n", "Lv.Walk.visit{bad}", TP, B("x"))
    wcase("L.Pat.pair{+pa, +pb} %s L.Walk.visit{+bad} _" % stpp,
          WL(PAIR, stp, "L.Walk.visit{bad}", "path", "x"),
          "Lv.Pat.walk.visit(Lv.Path.is_eq(bad, %s), u => %s, u => %s)" % (FP, WCV, WRV),
          [("path_is_eq_back(bad, %s)" % FP, "Lv.Path.is_eq(bad, %s)" % FP, "L.Path.is_eq(bad, %s)" % FP),
           (WB("pa", "1n", "L.Walk.cmp{}", FP, "x", "hx"), WCV, "Walked.back(%s)" % WC),
           (WB("pb", "0n", "L.Walk.visit{bad}", TP, "x", "hx"), WRV, "Walked.back(%s)" % WR)],
          "visit_back(L.Path.is_eq(bad, %s), %s, %s)" % (FP, WC, WR))
    emit("    case L.Pat.hole{} %s L.Walk.visit{bad} _:\n      {==}" % stp)
emit()

emit("def pat_cmp_back(%s, +p: L.Pat, +g: L.Guard, +j: Nat, +path: %s, +x: T.Tm, %s, +hx: %s) -> {L.Pat.cmp(p, g, j, path, x) == Lv.Pat.cmp(Pat.back(p), %s, j, path, %s) : Cmp}:" % (PRE, PATH, HYP, AG("x"), G, B("x")))
rw("  ", "L.Pat.cmp(p, g, j, path, x)", "Cmp", "Lv.Walked.cmp(%s)" % WV("Pat.back(p)", "1n", "Lv.Walk.cmp{}", "path", B("x")),
   [(WB("p", "1n", "L.Walk.cmp{}", "path", "x", "hx"), WV("Pat.back(p)", "1n", "Lv.Walk.cmp{}", "path", B("x")), "Walked.back(%s)" % WL("p", "1n", "L.Walk.cmp{}", "path", "x"))],
   "walked_cmp_back(%s)" % WL("p", "1n", "L.Walk.cmp{}", "path", "x"))
emit()

exec(open(sys.argv[0].replace("gen.py", "parts3.py")).read())

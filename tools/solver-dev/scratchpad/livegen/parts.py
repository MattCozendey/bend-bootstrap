TODO = set(sys.argv[2].split(",")) if len(sys.argv) > 2 else set()


def lemma(name, sig, body):
    """a def: its body, or ?TODO when the name is asked to be open"""
    emit("def %s%s:" % (name, sig))
    if name in TODO:
        emit("  ?TODO")
    else:
        for l in body.strip("\n").split("\n"):
            emit(l)
    emit()


emit("""import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as T
import ../live.bend as L
import ../show.bend as Sh
import ../meaning.bend as Mn

# Live: what it means
# ===================
#
# The live check of ../live.bend gives what the live check of the theory
# (../../../Theory/live.bend) gives on the meaning (../meaning.bend) of the def's body:
# live_back, the last def here. Its hypotheses are the predicates of the first section.
# A def x_back says the same of the def x of the two files, with the solver's values in
# the theory's form (Pat.back, Guard.back, ...). The proofs are generated: one case for each
# constructor of T.Tm, and one rewrite for each call in the body of the def.

# What the names must give
# ------------------------

# the labels a and b are one number exactly when their names are one name
def Label.Same(ns: Sh.Names, a: T.Label, b: T.Label) -> Data:
  {T.Label.is_eq(a, b) == Sd.Name.is_eq(Mn.Label.back(ns, a), Mn.Label.back(ns, b)) : Bool}

# Label.Same of k and each label of ks, in the two orders
def Label.Apart(+ns: Sh.Names, +k: T.Label, ks: List<&2, T.Label>) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      K.P2(Label.Same(ns, k, x), K.P2(Label.Same(ns, x, k), Label.Apart(ns, k, rest)))

# the names of the labels ks are distinct: Label.Same of each two of them, and of each one
# and itself
def Labels.Distinct(+ns: Sh.Names, ks: List<&2, T.Label>) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{+k, +rest}:
      K.P2(Label.Same(ns, k, k), K.P2(Label.Apart(ns, k, rest), Labels.Distinct(ns, rest)))

# the label k is one of ks
def Label.In(+k: T.Label, ks: List<&2, T.Label>) -> Data:
  match ks:
    case Nil{}:
      Empty
    case Con{x, rest}:
      Either<&2, &2, {x == k : T.Label}, Label.In(k, rest)>

# m is no index, or an index after i
def Index.After(m: Maybe<&2, Nat>, +i: Nat) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+j}:
      K.P2({Nat.is_lt(j, i) == False{} : Bool}, {Nat.is_eq(j, i) == False{} : Bool})

# the term t, as the body of the def at the index i, agrees with the names ns and the book
# ds, in each part that the live check reads:
# - Ref{d}: the name that ns gives to the index d is the name of a def of ds, and the first
#   def of that name is at the index d;
# - Out{k}: k is the name of no def of ds, or the first def of that name is after i;
# - Lab{k} and Mat{k, _, _}: the label k is one of ks.
# The live check does not read a type (the T of Ann, the P of Rwt, Typ, All, Sig, Enu, Eql)""")
emit("def Tm.Agrees(%s, t: T.Tm) -> Data:" % PRE)
emit("  match t:")
for name, fs in CONS:
    if name == "Ref":
        body = "{Lv.Book.index(ds, Sh.Names.def(ns, d)) == Some{d} : Maybe<&2, Nat>}"
        pat = "T.Tm.Ref{+d}"
    elif name == "Out":
        body = "Index.After(Lv.Book.index(ds, k), i)"
        pat = "T.Tm.Out{k}"
    elif name == "Lab":
        body = "Label.In(k, ks)"
        pat = "T.Tm.Lab{k}"
    elif name == "Mat":
        body = p2(["Label.In(k, ks)", AG("h"), AG("m")])
        pat = "T.Tm.Mat{k, h, m}"
    elif name in READ:
        body = p2([AG(f) for f in READ[name]])
        pat = "T.Tm.%s{%s}" % (name, ", ".join(f if f in READ[name] else "_" for f in fs))
    else:
        continue
    emit("    case %s:" % pat)
    emit("      " + body)
emit("    case _:")
emit("      Unit")
emit()
emit("""# no Out{k} of t is read by the live check as a whole term: each one is the function of an
# App (top is False there). On an Out{k} that is not, L.Term.live gives True, and the
# theory's live check gives False (out_differs)""")
emit("def Tm.Applied(t: T.Tm, top: Bool) -> Data:")
emit("  match t:")
emit("    case T.Tm.Out{_}:")
emit("      {top == False{} : Bool}")
for name, fs in CONS:
    if name not in READ:
        continue
    body = p2(["Tm.Applied(%s, %s)" % (f, "False{}" if (name, f) == ("App", "f") else "True{}") for f in READ[name]])
    emit("    case T.Tm.%s{%s}:" % (name, ", ".join(f if f in READ[name] else "_" for f in fs)))
    emit("      " + body)
emit("    case _:")
emit("      Unit")
emit()

emit("""# The theory's form of what the solver's live check holds
# -------------------------------------------------------

def Pat.back(p: L.Pat) -> Lv.Pat:
  match p:
    case L.Pat.hole{}:
      Lv.Pat.hole{}
    case L.Pat.pair{a, b}:
      Lv.Pat.pair{Pat.back(a), Pat.back(b)}

def Tag.back(m: Maybe<&2, L.Piece>) -> Maybe<&2, Lv.Piece>:
  match m:
    case None{}:
      None{}
    case Some{L.Piece{j, path}}:
      Some{Lv.Piece{j, path}}

def Tags.back(tags: List<&2, Maybe<&2, L.Piece>>) -> List<&2, Maybe<&2, Lv.Piece>>:
  match tags:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      Con{Tag.back(t), Tags.back(rest)}

def Hits.back(+ns: Sh.Names, hits: List<&2, L.Hit>) -> List<&2, Lv.Hit>:
  match hits:
    case Nil{}:
      Nil{}
    case Con{L.Hit{j, path, k}, rest}:
      Con{Lv.Hit{j, path, Mn.Label.back(ns, k)}, Hits.back(ns, rest)}

def Guard.back(ns: Sh.Names, ds: List<&2, Bk.Def>, g: L.Guard) -> Lv.Guard:
  match g:
    case L.Guard{self, cols, tags, hits}:
      Lv.Guard{ds, self, cols, Tags.back(tags), Hits.back(ns, hits)}

def Walk.back(w: L.Walk) -> Lv.Walk:
  match w:
    case L.Walk.cmp{}:
      Lv.Walk.cmp{}
    case L.Walk.fields{}:
      Lv.Walk.fields{}
    case L.Walk.visit{bad}:
      Lv.Walk.visit{bad}

def Walked.back(w: L.Walked) -> Lv.Walked:
  match w:
    case L.Walked.cmp{o}:
      Lv.Walked.cmp{o}
    case L.Walked.bad{path}:
      Lv.Walked.bad{path}
    case L.Walked.bool{b}:
      Lv.Walked.bool{b}

def Arg.back(ns: Sh.Names, a: L.Arg) -> Ev.Arg:
  match a:
    case L.Arg{q, x}:
      Ev.Arg{q, Mn.Tm.back(ns, x)}

def Args.back(+ns: Sh.Names, xs: List<&2, L.Arg>) -> List<&2, Ev.Arg>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Arg.back(ns, x), Args.back(ns, rest)}

# each label that a match hit is one of ks
def Hits.In(hits: List<&2, L.Hit>, +ks: List<&2, T.Label>) -> Data:
  match hits:
    case Nil{}:
      Unit
    case Con{L.Hit{_, _, k}, rest}:
      K.P2(Label.In(k, ks), Hits.In(rest, ks))

def Guard.In(g: L.Guard, ks: List<&2, T.Label>) -> Data:
  match g:
    case L.Guard{_, _, _, hits}:
      Hits.In(hits, ks)
""")
emit("def Arg.Agrees(%s, a: L.Arg) -> Data:" % PRE.replace("+", ""))
emit("  match a:\n    case L.Arg{_, x}:\n      %s\n" % AG("x"))
emit("def Args.Agree(%s, xs: List<&2, L.Arg>) -> Data:" % PRE)
emit("  match xs:\n    case Nil{}:\n      Unit\n    case Con{x, rest}:\n      K.P2(Arg.Agrees(ns, ds, ks, i, x), Args.Agree(ns, ds, ks, i, rest))\n")

emit("""# Labels
# ------
""")
lemma("apart_at", "(+ns: Sh.Names, +k: T.Label, ks: List<&2, T.Label>, +b: T.Label, hb: Label.In(b, ks), ha: Label.Apart(ns, k, ks)) -> K.P2(Label.Same(ns, k, b), Label.Same(ns, b, k))", """
  match ks hb:
    case Nil{} e:
      Empty.absurd(K.P2(Label.Same(ns, k, b), Label.Same(ns, b, k)), e)
    case Con{x, rest} Inl{e}:
      (kx, (xk, more)) = ha
      %e : K.P2(Label.Same(ns, k, _), Label.Same(ns, _, k))
      (kx, xk)
    case Con{x, rest} Inr{m}:
      (kx, (xk, more)) = ha
      apart_at(ns, k, rest, b, m, more)
""")
emit("# two labels of ks are one number exactly when their names are one name")
lemma("labels_same", "(+ns: Sh.Names, ks: List<&2, T.Label>, +a: T.Label, +b: T.Label, ha: Label.In(a, ks), hb: Label.In(b, ks), hd: Labels.Distinct(ns, ks)) -> Label.Same(ns, a, b)", """
  match ks ha hb:
    case Nil{} e _:
      Empty.absurd(Label.Same(ns, a, b), e)
    case Con{+x, +rest} Inl{ea} Inl{eb}:
      (xx, (ap, more)) = hd
      %ea : Label.Same(ns, _, b)
      %eb : Label.Same(ns, x, _)
      xx
    case Con{+x, +rest} Inl{ea} Inr{mb}:
      (xx, (ap, more)) = hd
      %ea : Label.Same(ns, _, b)
      K.p2.fst(Label.Same(ns, x, b), Label.Same(ns, b, x), apart_at(ns, x, rest, b, mb, ap))
    case Con{+x, +rest} Inr{ma} Inl{eb}:
      (xx, (ap, more)) = hd
      %eb : Label.Same(ns, a, _)
      K.p2.snd(Label.Same(ns, x, a), Label.Same(ns, a, x), apart_at(ns, x, rest, a, ma, ap))
    case Con{+x, +rest} Inr{ma} Inr{mb}:
      (xx, (ap, more)) = hd
      labels_same(ns, rest, a, b, ma, mb, more)
""")

emit("""# The defs of the two files that are one def
# -------------------------------------------
""")
lemma("when_back", "(b: Bool, -n: Nat) -> {L.Nat.when(b, u => n) == Lv.Nat.when(b, u => n) : Nat}", """
  match b:
    case True{}:
      {==}
    case False{}:
      {==}
""")
lemma("or_else_back", "(a: Bool, -b: Bool) -> {L.Bool.or_else(a, u => b) == Lv.Bool.or_else(a, u => b) : Bool}", """
  match a:
    case True{}:
      {==}
    case False{}:
      {==}
""")
lemma("uses_var_back", "(b: Bool) -> {L.Term.uses.var(b) == Lv.Term.uses.var(b) : Nat}", """
  match b:
    case True{}:
      {==}
    case False{}:
      {==}
""")
lemma("allows_back", "(q: Bk.Quan, -n: Nat) -> {L.Quan.allows(q, n) == Lv.Quan.allows(q, n) : Bool}", """
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}
""")
lemma("path_is_eq_if_back", "(a: Bool, b: Bool, -r: Bool) -> {L.Path.is_eq.if(a, b, r) == Lv.Path.is_eq.if(a, b, r) : Bool}", """
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}
""")
emit("def path_is_eq_back(a: %s, b: %s) -> {L.Path.is_eq(a, b) == Lv.Path.is_eq(a, b) : Bool}:" % (PATH, PATH))
emit("""  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, ys}:
      {==}
    case Con{x, xs} Nil{}:
      {==}
    case Con{+x, +xs} Con{+y, +ys}:""")
rw("      ", "L.Path.is_eq(Con{x, xs}, Con{y, ys})", "Bool", "Lv.Path.is_eq.if(x, y, Lv.Path.is_eq(xs, ys))",
   [("path_is_eq_back(xs, ys)", "Lv.Path.is_eq(xs, ys)", "L.Path.is_eq(xs, ys)")],
   "path_is_eq_if_back(x, y, L.Path.is_eq(xs, ys))")
emit()
lemma("reverse_back", "(path: %s, acc: %s) -> {L.Path.reverse(path, acc) == Lv.Path.reverse(path, acc) : %s}" % (PATH, PATH, PATH), """
  match path:
    case Nil{}:
      {==}
    case Con{b, rest}:
      reverse_back(rest, Con{b, acc})
""")
lemma("cols_at_back", "(cols: List<&2, Bool>, j: Nat) -> {L.Cols.at(cols, j) == Lv.Cols.at(cols, j) : Maybe<&2, Bool>}", """
  match cols j:
    case Nil{} _:
      {==}
    case Con{l, rest} 0n:
      {==}
    case Con{l, rest} 1n+m:
      cols_at_back(rest, m)
""")
emit("def cols_add_back(cols: List<&2, Bool>, +l: Bool) -> {L.Cols.add(cols, l) == Lv.Cols.add(cols, l) : List<&2, Bool>}:")
emit("  match cols:\n    case Nil{}:\n      {==}\n    case Con{+c, +rest}:")
rw("      ", "L.Cols.add(Con{c, rest}, l)", "List<&2, Bool>", "Con{c, Lv.Cols.add(rest, l)}",
   [("cols_add_back(rest, l)", "Lv.Cols.add(rest, l)", "L.Cols.add(rest, l)")])
emit()
lemma("cmp_then_back", "(o: Cmp, -r: Cmp) -> {L.Cmp.then(o, r) == Lv.Cmp.then(o, r) : Cmp}", """
  match o:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}
""")
lemma("called_own_back", "(b: Bool, -c: Cmp) -> {L.Term.called.own(b, u => c) == Lv.Term.called.own(b, u => c) : Bool}", """
  match b:
    case True{}:
      {==}
    case False{}:
      {==}
""")
lemma("arg_cmp_of_back", "(col: Maybe<&2, Bool>, live: Bool, -c: Cmp) -> {L.Arg.cmp.of(col, live, u => c) == Lv.Arg.cmp.of(col, live, u => c) : Cmp}", """
  match col live:
    case None{} True{}:
      {==}
    case None{} False{}:
      {==}
    case Some{True{}} True{}:
      {==}
    case Some{True{}} False{}:
      {==}
    case Some{False{}} True{}:
      {==}
    case Some{False{}} False{}:
      {==}
""")
lemma("descend_pick_back", "(o: Cmp, -c: Cmp) -> {L.Arg.descend.pick(o, u => c) == Lv.Arg.descend.pick(o, u => c) : Cmp}", """
  match o:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}
""")

exec(open(sys.argv[0].replace("gen.py", "parts2.py")).read())

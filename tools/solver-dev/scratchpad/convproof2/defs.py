# Appends the section "Scoping" to src/Solver/Terms/values.bend (once).
import sys
PATH = "/home/user/bend-bootstrap/src/Solver/Terms/values.bend"
src = open(PATH).read()
MARK = "# Scoping\n# -------\n"
if MARK in src: src = src[:src.index(MARK)].rstrip("\n") + "\n"
E = lambda vs: f"Env.Scoped(ns, l, {vs})"
V = lambda v: E(f"Con{{{v}, Nil{{}}}}")
C = lambda t, n: f"Tm.Closed(ns, {t}, {n})"
L0, L1, L2 = "Env.len(env)", "1n+Env.len(env)", "2n+Env.len(env)"
def S(*xs):
    return xs[0] if len(xs) == 1 else f"Sigma<&2, &2, {xs[0]}, _ => {S(*xs[1:])}>"
VAL = [
 ("M.Val.Rigid{M.Head.Var{i}, Nil{}}", "{Nat.is_lt(i, l) == True{} : Bool}"),
 ("M.Val.Rigid{M.Head.Def{d}, Nil{}}", "Unit"),
 ("M.Val.Rigid{M.Head.Out{k}, Nil{}}", "Unit"),
 ("M.Val.Rigid{M.Head.Cut{f}, Nil{}}", V("f")),
 ("M.Val.Rigid{M.Head.Rwt{e, P, f, +env}, Nil{}}", S(V("e"), C("P", L2), C("f", L0), E("env"))),
 ("M.Val.Rigid{h, Con{M.Arg{q, x}, sp}}", S(V("x"), V("M.Val.Rigid{h, sp}"))),
 ("M.Val.Lam{q, f, +env}", S(C("f", L1), E("env"))),
 ("M.Val.Prj{h, +env}", S(C("h", L0), E("env"))),
 ("M.Val.Mat{k, h, m, +env}", S(C("h", L0), C("m", L0), E("env"))),
 ("M.Val.Efq{}", "Unit"),
 ("M.Val.Typ{q}", V("q")),
 ("M.Val.Min{a, b}", S(V("a"), V("b"))),
 ("M.Val.All{q, A, B, +env}", S(V("A"), C("B", L1), E("env"))),
 ("M.Val.Sig{q, A, B, +env}", S(V("A"), C("B", L1), E("env"))),
 ("M.Val.Tup{q, a, b}", S(V("a"), V("b"))),
 ("M.Val.Enu{ks}", "Unit"),
 ("M.Val.Lab{k}", "Unit"),
 ("M.Val.Eql{a, b, A}", S(V("a"), V("b"), V("A"))),
 ("M.Val.Rfl{}", "Unit"),
 ("M.Val.Lazy{t, +env}", S(C("t", L0), E("env"))),
 ("M.Val.Stop{}", "Unit"),
]
VS = lambda v: f"Val.Scoped(ns, l, {v})"
ES = lambda v: f"Env.Scoped(ns, l, {v})"
FRAME = [
 ("arg{q, x, +env}", S(C("x", L0), ES("env"))),
 ("app{q, x}", VS("x")),
 ("fun{q, f}", VS("f")),
 ("let{f, +env}", S(C("f", L1), ES("env"))),
 ("rwt{P, f, +env}", S(C("P", L2), C("f", L0), ES("env"))),
 ("min_a{b, +env}", S(C("b", L0), ES("env"))),
 ("min_b{a}", VS("a")),
 ("tup_a{q, b, +env}", S(C("b", L0), ES("env"))),
 ("tup_b{q, a}", VS("a")),
 ("walk{d, sp, tree, +env, q, args}", S(VS("M.Val.Rigid{M.Head.Def{d}, sp}"), C("tree", L0), ES("env"), "Args.Scoped(ns, l, args)")),
]
K = "Frames.Scoped(ns, l, k)"
MODE = [
 ("eval{t, +env}", S(S(C("t", L0), ES("env")), K)),
 ("ret{v}", S(VS("v"), K)),
 ("call{f, q, x}", S(S(VS("f"), VS("x")), K)),
 ("walk{d, sp, tree, +env, args}", S(S(VS("M.Val.Rigid{M.Head.Def{d}, sp}"), C("tree", L0), ES("env"), "Args.Scoped(ns, l, args)"), K)),
 ("push{frame, then}", "State.Scoped(ns, l, then, Con{frame, k})"),
]
o = [src, MARK.rstrip("\n"), """#
# What the conversion's proof (./proofs/sound.bend) asks of a value under l binders, and what
# a run keeps (./proofs/scoped.bend): each variable of the value is below l, and each term of
# the value has a value for each of its variables.

# the term t has no variable from n on
def Tm.Closed(ns: Sh.Names, t: T.Tm, n: Nat) -> Data:
  {Th.Term.is_closed(Mn.Tm.back(ns, t), n) == True{} : Bool}

# each value of vs is well scoped under l binders. It is on a list, as Env.back is
def Env.Scoped(+ns: Sh.Names, +l: Nat, vs: List<&2, M.Val>) -> Data:
  match vs:
    case Nil{}:
      Unit"""]
for p, x in VAL:
    o.append(f"    case Con{{{p}, rest}}:\n      Sigma<&2, &2, {x}, _ => Env.Scoped(ns, l, rest)>")
o.append("""
# the value v is well scoped under l binders
def Val.Scoped(ns: Sh.Names, l: Nat, v: M.Val) -> Data:
  Env.Scoped(ns, l, Con{v, Nil{}})

def Args.Scoped(+ns: Sh.Names, +l: Nat, xs: List<&2, M.Arg>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{M.Arg{q, x}, rest}:
      Sigma<&2, &2, Val.Scoped(ns, l, x), _ => Args.Scoped(ns, l, rest)>

def Frames.Scoped(+ns: Sh.Names, +l: Nat, k: List<&2, M.Frame>) -> Data:
  match k:
    case Nil{}:
      Unit""")
for p, x in FRAME:
    o.append(f"    case Con{{M.Frame.{p}, rest}}:\n      Sigma<&2, &2, {x}, _ => Frames.Scoped(ns, l, rest)>")
o.append("""
# the state of the machine is well scoped: the mode, and each frame of k
def State.Scoped(+ns: Sh.Names, +l: Nat, mode: M.Mode, k: List<&2, M.Frame>) -> Data:
  match mode:""")
for p, x in MODE:
    o.append(f"    case M.Mode.{p}:\n      {x}")
open(PATH, "w").write("\n".join(o) + "\n")

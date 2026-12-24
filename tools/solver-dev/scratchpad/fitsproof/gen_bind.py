# Writes src/Solver/Terms/proofs/bind.bend: the whole file is generated here.
PATH = "/home/user/bend-bootstrap/src/Solver/Terms/proofs/bind.bend"
def B(l, vs): return f"V.Env.back(ns, {l}, {vs})"
def h(v): return lambda l: f"Ev.Env.sub({B(l, 'Con{' + v + ', rest}')}, 0n)"
def cl(t, d): return lambda l: f"Ev.Term.subst(Mn.Tm.back(ns, {t}), {B(l, 'env')}, {d})"
def up(x, c): return f"Ev.Term.shift({x}, 1n, {c})"
def hu(v, sv): return f"head_up(ns, l, {v}, rest, back_up(ns, l, Con{{{v}, rest}}, Ss.con_scoped(ns, l, {v}, rest, {sv}, sr)))"
def cu(t, d, c): return f"close_up(ns, l, {t}, env, {d}, {c}, back_up(ns, l, env, senv))"
def cg(name, params, parts):
    # parts: (text at a level, the cutoff of its shift, its proof)
    args = list(params)
    for f, c, _ in parts: args += [up(f("l"), c), f("1n+l")]
    args += [p for _, _, p in parts]
    return f"MS.Cg.{name}({', '.join(args)})"
def form(name, params, parts):
    fs = ", ".join(list(params) + ["%s" for _ in parts])
    head = lambda l: f"Bk.Term.{name}{{" + ", ".join(list(params) + [f(l) for f, _, _ in parts]) + "}"
    return head, cg(name, params, parts)
def leaf(t): return (lambda l: t), "{==}"
R = "M.Val.Rigid"
CASES = [
 (R + "{M.Head.Var{+i}, Nil{}}", "(e, +sr)", (lambda l: f"Bk.Term.Var{{Nat.sub(Nat.sub({l}, 1n), i)}}", "var_up(l, i, e)")),
 (R + "{M.Head.Def{+d}, Nil{}}", "(_, +sr)", leaf("Bk.Term.Ref{Sh.Names.def(ns, d)}")),
 (R + "{M.Head.Out{+k}, Nil{}}", "(_, +sr)", leaf("Bk.Term.Ref{k}")),
 (R + "{M.Head.Cut{+f}, Nil{}}", "(sf, +sr)", (h("f"), hu("f", "sf"))),
 (R + "{M.Head.Rwt{+e, +P, +f, +env}, Nil{}}", "((se, (cP, (cf, +senv))), +sr)", form("Rwt", [], [(h("e"), "0n", hu("e", "se")), (cl("P", "2n"), "2n", cu("P", "2n", "cP")), (cl("f", "0n"), "0n", cu("f", "0n", "cf"))])),
 (R + "{+h, Con{M.Arg{+q, +x}, +sp}}", "((sx, ssp), +sr)", form("App", ["q"], [(h("M.Val.Rigid{h, sp}"), "0n", hu("M.Val.Rigid{h, sp}", "ssp")), (h("x"), "0n", hu("x", "sx"))])),
 ("M.Val.Lam{+q, +f, +env}", "((cf, +senv), +sr)", form("Lam", ["q"], [(cl("f", "1n"), "1n", cu("f", "1n", "cf"))])),
 ("M.Val.Prj{+h, +env}", "((ch, +senv), +sr)", form("Prj", [], [(cl("h", "0n"), "0n", cu("h", "0n", "ch"))])),
 ("M.Val.Mat{+k, +h, +m, +env}", "((ch, (cm, +senv)), +sr)", form("Mat", ["Mn.Label.back(ns, k)"], [(cl("h", "0n"), "0n", cu("h", "0n", "ch")), (cl("m", "0n"), "0n", cu("m", "0n", "cm"))])),
 ("M.Val.Efq{}", "(_, +sr)", leaf("Bk.Term.Efq{}")),
 ("M.Val.Typ{+q}", "(sq, +sr)", form("Typ", [], [(h("q"), "0n", hu("q", "sq"))])),
 ("M.Val.Min{+a, +b}", "((sa, sb), +sr)", form("Min", [], [(h("a"), "0n", hu("a", "sa")), (h("b"), "0n", hu("b", "sb"))])),
 ("M.Val.All{+q, +A, +B, +env}", "((sA, (cB, +senv)), +sr)", form("All", ["q"], [(h("A"), "0n", hu("A", "sA")), (cl("B", "1n"), "1n", cu("B", "1n", "cB"))])),
 ("M.Val.Sig{+q, +A, +B, +env}", "((sA, (cB, +senv)), +sr)", form("Sig", ["q"], [(h("A"), "0n", hu("A", "sA")), (cl("B", "1n"), "1n", cu("B", "1n", "cB"))])),
 ("M.Val.Tup{+q, +a, +b}", "((sa, sb), +sr)", form("Tup", ["q"], [(h("a"), "0n", hu("a", "sa")), (h("b"), "0n", hu("b", "sb"))])),
 ("M.Val.Enu{+ks}", "(_, +sr)", leaf("Bk.Term.Enu{Mn.Labels.back(ns, ks)}")),
 ("M.Val.Lab{+k}", "(_, +sr)", leaf("Bk.Term.Lab{Mn.Label.back(ns, k)}")),
 ("M.Val.Eql{+a, +b, +A}", "((sa, (sb, sA)), +sr)", form("Eql", [], [(h("a"), "0n", hu("a", "sa")), (h("b"), "0n", hu("b", "sb")), (h("A"), "0n", hu("A", "sA"))])),
 ("M.Val.Rfl{}", "(_, +sr)", leaf("Bk.Term.Rfl{}")),
 ("M.Val.Lazy{+t, +env}", "((ct, +senv), +sr)", (cl("t", "0n"), cu("t", "0n", "ct"))),
 ("M.Val.Stop{}", "(_, +sr)", leaf("Bk.Term.Efq{}")),
]
cases = []
for pat, sp, (head, proof) in CASES:
    cases.append(f"""    case Con{{{pat}, +rest}}:
      match s:
        case {sp}:
          cons_eq({up(head('l'), '0n')}, {head('1n+l')}, MB.Env.shift({B('l', 'rest')}, 1n, 0n), {B('1n+l', 'rest')}, {proof}, back_up(ns, l, rest, sr))""")
F = "Mn.Tm.back(ns, f)"
ES = "V.Env.back(ns, l, env)"
SH = lambda x: f"MB.Env.shift({x}, 1n, 0n)"
V0 = "Bk.Term.Var{0n}"
V1 = "Bk.Term.Var{1n}"
HEAD = """import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/subst.bend as S
import ../../../Theory/proofs/meta_subst.bend as MS
import ../../../Theory/proofs/meta_bind.bend as MB
import ../../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as T
import ../show.bend as Sh
import ../meaning.bend as Mn
import ../machine.bend as M
import ../values.bend as V
import ../conv.bend as C
import ./machine.bend as Mp
import ./scoped.bend as Ss
import ./sound.bend as So

# The body of a binder, on its new variable
# =========================================
#
# The two binder equations that the conversion's proof (./sound.bend) takes as hypotheses,
# So.Bind1 and So.Bind2, hold: bind1 and bind2. So conversion is sound with no hypothesis on
# the kernel's substitution: same_sound_all and alike_sound_all. The terms of well scoped
# values under one more binder are their terms moved up by one (back_up), and the rest is
# ../../../Theory/proofs/meta_bind.bend. The cases of the values are made by a script from a
# table of the values.

# Numbers
# -------

# one more is 1 added on the right
def add_one(x: Nat) -> {1n+x == Nat.add(x, 1n) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, y => 1n+y, 1n+p, Nat.add(p, 1n), add_one(p))

# i is at most l: one more than l, without i, is one more than l without i
def sub_succ(l: Nat, i: Nat, h: {Nat.is_lt(i, 1n+l) == True{} : Bool}) -> {Nat.sub(1n+l, i) == 1n+Nat.sub(l, i) : Nat}:
  match l i:
    case 0n 0n:
      {==}
    case 0n 1n+ip:
      K.lt.zero({Nat.sub(1n, 1n+ip) == 1n+Nat.sub(0n, 1n+ip) : Nat}, ip, h)
    case 1n+lp 0n:
      {==}
    case 1n+lp 1n+ip:
      sub_succ(lp, ip, h)

# one more than l, without l, is 1
def sub_one(l: Nat) -> {1n == Nat.sub(1n+l, l) : Nat}:
  match l:
    case 0n:
      {==}
    case 1n+p:
      sub_one(p)

# Values under one more binder
# ----------------------------

# the variable of a binder that the l binders have, under one more
def var_up(+l: Nat, +i: Nat, h: {Nat.is_lt(i, l) == True{} : Bool}) -> {Ev.Term.shift(Bk.Term.Var{Nat.sub(Nat.sub(l, 1n), i)}, 1n, 0n) == Bk.Term.Var{Nat.sub(Nat.sub(1n+l, 1n), i)} : Bk.Term}:
  match l:
    case 0n:
      K.lt.zero({Ev.Term.shift(Bk.Term.Var{Nat.sub(Nat.sub(0n, 1n), i)}, 1n, 0n) == Bk.Term.Var{Nat.sub(Nat.sub(1n, 1n), i)} : Bk.Term}, i, h)
    case 1n+lp:
      %Equal.sym(Nat, Nat.sub(lp, 0n), lp, K.sub.zero(lp)) :
        {Bk.Term.Var{Ev.Term.shift.at(Nat.is_lt(Nat.sub(_, i), 0n), Nat.sub(_, i), 1n)} == Bk.Term.Var{Nat.sub(1n+lp, i)} : Bk.Term}
      %S.not_lt_zero(Nat.sub(lp, i)) :
        {Bk.Term.Var{Ev.Term.shift.at(_, Nat.sub(lp, i), 1n)} == Bk.Term.Var{Nat.sub(1n+lp, i)} : Bk.Term}
      %add_one(Nat.sub(lp, i)) :
        {Bk.Term.Var{_} == Bk.Term.Var{Nat.sub(1n+lp, i)} : Bk.Term}
      Equal.sym(Bk.Term, Bk.Term.Var{Nat.sub(1n+lp, i)}, Bk.Term.Var{1n+Nat.sub(lp, i)}, Equal.cong(Nat, Bk.Term, x => Bk.Term.Var{x}, Nat.sub(1n+lp, i), 1n+Nat.sub(lp, i), sub_succ(lp, i, h)))

# the terms of values are as many as the values
def back_len(-ns: Sh.Names, -l: Nat, vs: List<&2, M.Val>) -> {V.Env.len(vs) == MB.Env.len(V.Env.back(ns, l, vs)) : Nat}:
  match vs:
    case Nil{}:
      {==}
    case Con{+v, rest}:
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{v, rest}), Con{V.Val.back(ns, l, v), V.Env.back(ns, l, rest)}, Mp.back_con(ns, l, v, rest)) :
        {1n+V.Env.len(rest) == MB.Env.len(_) : Nat}
      Equal.cong(Nat, Nat, n => 1n+n, V.Env.len(rest), MB.Env.len(V.Env.back(ns, l, rest)), back_len(ns, l, rest))

# two lists with one first term and one rest are one list
def cons_eq(-x: Bk.Term, -y: Bk.Term, -xs: List<&2, Bk.Term>, -ys: List<&2, Bk.Term>, e1: {x == y : Bk.Term}, e2: {xs == ys : List<&2, Bk.Term>}) -> {Con{x, xs} == Con{y, ys} : List<&2, Bk.Term>}:
  %e1 :
    {Con{x, xs} == Con{_, ys} : List<&2, Bk.Term>}
  %e2 :
    {Con{x, xs} == Con{x, _} : List<&2, Bk.Term>}
  {==}

# the term of the first value, when the terms of the values move up by one
def head_up(+ns: Sh.Names, +l: Nat, +v: M.Val, +rest: List<&2, M.Val>, e: {MB.Env.shift(V.Env.back(ns, l, Con{v, rest}), 1n, 0n) == V.Env.back(ns, 1n+l, Con{v, rest}) : List<&2, Bk.Term>}) -> {Ev.Term.shift(Ev.Env.sub(V.Env.back(ns, l, Con{v, rest}), 0n), 1n, 0n) == Ev.Env.sub(V.Env.back(ns, 1n+l, Con{v, rest}), 0n) : Bk.Term}:
  %e :
    {Ev.Term.shift(Ev.Env.sub(V.Env.back(ns, l, Con{v, rest}), 0n), 1n, 0n) == Ev.Env.sub(_, 0n) : Bk.Term}
  MB.sub_shift(V.Env.back(ns, l, Con{v, rest}), 0n, 1n, 0n, (%back_len(ns, l, Con{v, rest}) : {True{} == Nat.is_lt(0n, _) : Bool}; {==}))

# a term with the terms of its values put in under d binders, when those terms move up by one
def close_up(+ns: Sh.Names, +l: Nat, +t: T.Tm, +env: List<&2, M.Val>, +d: Nat, c: {Th.Term.is_closed(Mn.Tm.back(ns, t), Nat.add(d, V.Env.len(env))) == True{} : Bool}, e: {MB.Env.shift(V.Env.back(ns, l, env), 1n, 0n) == V.Env.back(ns, 1n+l, env) : List<&2, Bk.Term>}) -> {Ev.Term.shift(V.Tm.close(ns, l, t, env, d), 1n, d) == V.Tm.close(ns, 1n+l, t, env, d) : Bk.Term}:
  %e :
    {Ev.Term.shift(Ev.Term.subst(Mn.Tm.back(ns, t), V.Env.back(ns, l, env), d), 1n, d) == Ev.Term.subst(Mn.Tm.back(ns, t), _, d) : Bk.Term}
  MB.shift_subst(Mn.Tm.back(ns, t), V.Env.back(ns, l, env), d, 1n, (%back_len(ns, l, env) : {Th.Term.is_closed(Mn.Tm.back(ns, t), Nat.add(d, _)) == True{} : Bool}; c))

# the terms of well scoped values under one more binder are their terms, moved up by one
def back_up(+ns: Sh.Names, +l: Nat, vs: List<&2, M.Val>, s: V.Env.Scoped(ns, l, vs)) -> {MB.Env.shift(V.Env.back(ns, l, vs), 1n, 0n) == V.Env.back(ns, 1n+l, vs) : List<&2, Bk.Term>}:
  match vs:
    case Nil{}:
      {==}
"""
TAIL = f"""
# The binder equations
# --------------------

# the variable of the newest of 1 + l binders is the variable 0
def var_zero(l: Nat) -> {{Bk.Term.Var{{0n}} == Bk.Term.Var{{Nat.sub(Nat.sub(1n+l, 1n), l)}} : Bk.Term}}:
  match l:
    case 0n:
      {{==}}
    case 1n+p:
      Equal.cong(Nat, Bk.Term, x => Bk.Term.Var{{x}}, 0n, Nat.sub(p, p), MS.sub_self(p))

# So.Bind1 at a body f and its values env
def bind1_eq(+ns: Sh.Names, +l: Nat, +f: T.Tm, +env: List<&2, M.Val>, c: V.Tm.Closed(ns, f, 1n+V.Env.len(env)), s: V.Env.Scoped(ns, l, env)) -> {{V.Val.back(ns, 1n+l, M.Val.Lazy{{f, Con{{C.Val.var(l), env}}}}) == V.Tm.close(ns, l, f, env, 1n) : Bk.Term}}:
  %var_zero(l) :
    {{Ev.Term.subst({F}, Con{{_, V.Env.back(ns, 1n+l, env)}}, 0n) == Ev.Term.subst({F}, {ES}, 1n) : Bk.Term}}
  %back_up(ns, l, env, s) :
    {{Ev.Term.subst({F}, Con{{{V0}, _}}, 0n) == Ev.Term.subst({F}, {ES}, 1n) : Bk.Term}}
  Equal.sym(Bk.Term, Ev.Term.subst({F}, {ES}, 1n), Ev.Term.subst({F}, Con{{{V0}, {SH(ES)}}}, 0n), MB.subst_var({F}, {ES}, 0n, (%back_len(ns, l, env) : {{Th.Term.is_closed({F}, 1n+_) == True{{}} : Bool}}; c)))

# So.Bind2 at a motive f and its values env
def bind2_eq(+ns: Sh.Names, +l: Nat, +f: T.Tm, +env: List<&2, M.Val>, +c: V.Tm.Closed(ns, f, 2n+V.Env.len(env)), +s: V.Env.Scoped(ns, l, env)) -> {{V.Val.back(ns, 2n+l, M.Val.Lazy{{f, Con{{C.Val.var(1n+l), Con{{C.Val.var(l), env}}}}}}) == V.Tm.close(ns, l, f, env, 2n) : Bk.Term}}:
  %MS.sub_self(l) :
    {{Ev.Term.subst({F}, Con{{Bk.Term.Var{{_}}, Con{{Bk.Term.Var{{Nat.sub(1n+l, l)}}, V.Env.back(ns, 2n+l, env)}}}}, 0n) == Ev.Term.subst({F}, {ES}, 2n) : Bk.Term}}
  %sub_one(l) :
    {{Ev.Term.subst({F}, Con{{{V0}, Con{{Bk.Term.Var{{_}}, V.Env.back(ns, 2n+l, env)}}}}, 0n) == Ev.Term.subst({F}, {ES}, 2n) : Bk.Term}}
  %back_up(ns, 1n+l, env, So.up_env(ns, l, env, s)) :
    {{Ev.Term.subst({F}, Con{{{V0}, Con{{{V1}, _}}}}, 0n) == Ev.Term.subst({F}, {ES}, 2n) : Bk.Term}}
  %back_up(ns, l, env, s) :
    {{Ev.Term.subst({F}, Con{{{V0}, Con{{{V1}, MB.Env.shift(_, 1n, 0n)}}}}, 0n) == Ev.Term.subst({F}, {ES}, 2n) : Bk.Term}}
  %MB.subst_var({F}, Con{{{V0}, {SH(ES)}}}, 0n, (%MB.len_shift({ES}, 1n, 0n) : {{Th.Term.is_closed({F}, 2n+_) == True{{}} : Bool}}; %back_len(ns, l, env) : {{Th.Term.is_closed({F}, 2n+_) == True{{}} : Bool}}; c)) :
    {{_ == Ev.Term.subst({F}, {ES}, 2n) : Bk.Term}}
  Equal.sym(Bk.Term, Ev.Term.subst({F}, {ES}, 2n), Ev.Term.subst({F}, Con{{{V0}, {SH(ES)}}}, 1n), MB.subst_var({F}, {ES}, 1n, (%back_len(ns, l, env) : {{Th.Term.is_closed({F}, 2n+_) == True{{}} : Bool}}; c)))

# the body of a binder of a well scoped value, on the new variable and one level up, is the
# body as the term of the value has it
def bind1(+ns: Sh.Names) -> So.Bind1(ns):
  l => f => env => c => s => bind1_eq(ns, l, f, env, c, s)

# the same for the motive of a rewrite, on its two new variables
def bind2(+ns: Sh.Names) -> So.Bind2(ns):
  l => f => env => c => s => bind2_eq(ns, l, f, env, c, s)

# Conversion, with no hypothesis on the kernel's substitution
# ----------------------------------------------------------

# THE THEOREM. When C.Val.same says yes for two values that are well scoped under l binders,
# their terms convert in the theory of the book ds: for a table that agrees with the book and
# names that are apart
def same_sound_all(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~ag: V.Table.Agrees(ds, ns, tb), ~ap: V.Names.Apart(ns), +m: Nat, +l: Nat, +a: M.Val, +b: M.Val, +log: List<&2, Nat>, sa: V.Val.Scoped(ns, l, a), sb: V.Val.Scoped(ns, l, b), e: {{So.Cv.Got.yes(C.Val.same(m, tb, l, a, b, log)) == True{{}} : Bool}}) -> Th.Conv<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>:
  So.same_sound(ds, ns, tb, ag, ap, bind1(ns), bind2(ns), m, l, a, b, log, sa, sb, e)

# when C.Val.alike says yes for two values that are well scoped under l binders, their terms
# convert in the theory of the book ds, with no table of bodies
def alike_sound_all(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, +l: Nat, +a: M.Val, +b: M.Val, sa: V.Val.Scoped(ns, l, a), sb: V.Val.Scoped(ns, l, b), e: {{C.Val.alike(l, a, b) == True{{}} : Bool}}) -> Th.Conv<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>:
  So.alike_sound(ds, ns, bind1(ns), bind2(ns), l, a, b, sa, sb, e)
"""
src = HEAD + "\n".join(cases) + "\n" + TAIL
src = src.replace("So.Cv.Got.yes", "Cv.Got.yes").replace("import ./sound.bend as So\n", "import ./conv.bend as Cv\nimport ./sound.bend as So\n")
open(PATH, "w").write(src)

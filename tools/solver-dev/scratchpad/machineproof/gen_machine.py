#!/usr/bin/env python3
# Rewrites src/Solver/Terms/proofs/machine.bend from its first part (back_con ... step_miss,
# on_keeps: kept as they are in the file) and adds: the step lemmas with the kernel's
# substitution laws, the lemmas of the meet, of the walk and of the leaf, and run_pars with
# one case for each constructor (from the tables below).
import sys, re

ORIG, PATH = sys.argv[1], sys.argv[2]
src = open(ORIG).read()

# shorthands
PRE = "-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term"
A = "ds, ns, l, s"
def B(v): return f"V.Val.back(ns, l, {v})"
def C(t, env, d): return f"V.Tm.close(ns, l, {t}, {env}, {d}n)"
def Q(q): return f"Th.Term.quan(Bk.Quan.Q{q}{{}})"
def IQ(v, q): return f"M.Val.is_quan({v}, Bk.Quan.Q{q}{{}})"
def TQ(t, q): return f"Th.Term.is_quan({t}, Bk.Quan.Q{q}{{}})"
def CALL(d, sp): return B(f"M.Val.Rigid{{M.Head.Def{{{d}}}, {sp}}}")
def SYMCON(v, rest): return f"Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{{{v}, {rest}}}), Con{{{B(v)}, V.Env.back(ns, l, {rest})}}, back_con(ns, l, {v}, {rest}))"
def FROM(mode, k): return f"V.State.From(ds, ns, l, s, {mode}, {k})"
def REACH(k, h): return f"V.Reach(ds, ns, l, s, {k}, {h})"
def PARS(a, b): return f"Th.Pars<ds, {a}, {b}>"
def SPINE(xs, t): return f"Ev.Term.spine({xs}, {t})"
def ARGS(xs): return f"V.Args.back(ns, l, {xs})"
def WALK(d, sp, tree, env, args): return f"M.Mode.walk{{{d}, {sp}, {tree}, {env}, {args}}}"

# constructors: name, fields
VAL = [
    ("Rigid", ["h", "sp"]), ("Lam", ["q", "f", "env"]), ("Prj", ["h", "env"]), ("Mat", ["j", "h", "m", "env"]),
    ("Efq", []), ("Typ", ["q"]), ("Min", ["a", "b"]), ("All", ["q", "A", "B", "env"]), ("Sig", ["q", "A", "B", "env"]),
    ("Tup", ["q", "a", "b"]), ("Enu", ["ks"]), ("Lab", ["j"]), ("Eql", ["a", "b", "A"]), ("Rfl", []),
    ("Lazy", ["t", "env"]), ("Stop", []),
]
TM = [
    ("Var", ["i"]), ("Ref", ["d"]), ("Out", ["j"]), ("Ann", ["x", "A"]), ("Let", ["q", "v", "f"]), ("Typ", ["q"]),
    ("Min", ["a", "b"]), ("All", ["q", "A", "B"]), ("Lam", ["q", "f"]), ("App", ["q", "f", "x"]), ("Sig", ["q", "A", "B"]),
    ("Tup", ["q", "a", "b"]), ("Prj", ["h"]), ("Enu", ["ks"]), ("Lab", ["j"]), ("Mat", ["j", "h", "m"]), ("Efq", []),
    ("Eql", ["a", "b", "A"]), ("Rfl", []), ("Rwt", ["e", "P", "f"]),
]
BK = [
    ("Var", 1), ("Ref", 1), ("Ann", 2), ("Let", 3), ("Typ", 1), ("Min", 2), ("All", 3), ("Lam", 2), ("App", 3), ("Sig", 3),
    ("Tup", 3), ("Prj", 1), ("Enu", 1), ("Lab", 1), ("Mat", 3), ("Efq", 0), ("Eql", 3), ("Rfl", 0), ("Rwt", 3),
]
HEAD = [("Var", ["i"]), ("Def", ["d"]), ("Out", ["j"]), ("Cut", ["f"]), ("Rwt", ["e", "P", "f", "env"])]
FRAME = [
    ("arg", ["q", "x", "env"]), ("app", ["q", "x"]), ("fun", ["q", "f"]), ("let", ["f", "env"]), ("rwt", ["P", "f", "env"]),
    ("min_a", ["b", "env"]), ("min_b", ["a"]), ("tup_a", ["q", "b", "env"]), ("tup_b", ["q", "a"]),
    ("walk", ["d", "sp", "tree", "env", "q", "args"]),
]

def pat(prefix, name, fields, tag):
    return prefix + name + "{" + ", ".join("+" + tag + f for f in fields) + "}"
def exp(prefix, name, fields, tag):
    return prefix + name + "{" + ", ".join(tag + f for f in fields) + "}"

out = []
def emit(s): out.append(s.rstrip("\n") + "\n")

# ---------------------------------------------------------------------------------------
# Part 1: the file as it is, up to the section "Steps", then the lemmas
# ---------------------------------------------------------------------------------------

head_end = src.index("# Steps\n# -----\n")
head = src[:head_end]
if "Theory/proofs/subst.bend as Su" not in head:
    head = head.replace("import ../../../Theory/proofs/pars.bend as Ps\n", "import ../../../Theory/proofs/pars.bend as Ps\nimport ../../../Theory/proofs/subst.bend as Su\nimport ../../../Compiler/shared/wasm/kit.bend as K\nimport ../../../Compiler/Prims/proofs/kit.bend as Pk\n")
emit(head)

def keep(name):
    # a def of the file as it is, with its comment
    m = re.search(r"((?:#[^\n]*\n)*)def " + re.escape(name) + r"\(.*?\n(?=\n(?:#|def )|\Z)", src, re.S)
    return m.group(0)

emit(f"""
# Steps
# -----
#
# One lemma for each transition of M.Machine.run that is a step of the theory: the term that
# the state before comes from is a term that the state after comes from.
""")
for n in ["step_unann", "step_cast", "step_split", "step_hit", "step_miss"]:
    emit(keep(n)); emit("")

emit(f"""
# a λ-match on a label: its own case, or its other case on the label
def step_mat({PRE}, same: Bool, +j: T.Label, +h: T.Tm, +m: T.Tm, +env: List<&2, M.Val>, +q: Bk.Quan, +i: T.Label, k: List<&2, M.Frame>, ap: V.Names.Apart(ns), e: {{T.Label.is_eq(i, j) == same : Bool}}, r: {FROM("M.Mode.call{M.Val.Mat{j, h, m, env}, q, M.Val.Lab{i}}", "k")}) -> {FROM("M.Mode.mat(same, q, i, h, m, env)", "k")}:
  match same:
    case True{{}}:
      step_hit({A}, j, h, m, env, q, i, k, e, r)
    case False{{}}:
      step_miss({A}, j, h, m, env, q, i, k, ap, e, r)

# The kernel's terms of a call
# ----------------------------

# a run of steps of a term is one of the term on arguments
def spine_pars(-ds: List<&2, Bk.Def>, xs: List<&2, Ev.Arg>, +t: Bk.Term, -t2: Bk.Term, run: {PARS("t", "t2")}) -> {PARS(SPINE("xs", "t"), SPINE("xs", "t2"))}:
  match xs:
    case Nil{{}}:
      run
    case Con{{Ev.Arg{{+q, +x}}, rest}}:
      spine_pars(ds, rest, Bk.Term.App{{q, t, x}}, Bk.Term.App{{q, t2, x}}, Ps.app_f(ds, q, x, t, t2, run, t, {{==}}))

# the term of the call of the def d on the spine sp is the name of d on the arguments of sp,
# the first one first, as the kernel has them
def def_spine(+ns: Sh.Names, +l: Nat, +d: Nat, sp: List<&2, M.Arg>, acc: List<&2, M.Arg>) -> {{{SPINE(ARGS("M.Args.of(sp, acc)"), "Bk.Term.Ref{Sh.Names.def(ns, d)}")} == {SPINE(ARGS("acc"), CALL("d", "sp"))} : Bk.Term}}:
  match sp:
    case Nil{{}}:
      {{==}}
    case Con{{M.Arg{{q, x}}, rest}}:
      def_spine(ns, l, d, rest, Con{{M.Arg{{q, x}}, acc}})

# the value of a variable that env has a value for: its term is what the substitution has
def at_back(+ns: Sh.Names, +l: Nat, env: List<&2, M.Val>, i: Nat, h: {{Nat.is_lt(i, V.Env.len(env)) == True{{}} : Bool}}) -> {{Ev.Env.sub(V.Env.back(ns, l, env), i) == {B("M.Env.at(env, i)")} : Bk.Term}}:
  match env i:
    case Nil{{}} +j:
      K.lt.zero({{Ev.Env.sub(V.Env.back(ns, l, Nil{{}}), j) == {B("M.Env.at(Nil{}, j)")} : Bk.Term}}, j, h)
    case Con{{+v, +rest}} 0n:
      %{SYMCON("v", "rest")} : {{Ev.Env.sub(_, 0n) == {B("v")} : Bk.Term}}
      {{==}}
    case Con{{+v, +rest}} 1n++j:
      %{SYMCON("v", "rest")} : {{Ev.Env.sub(_, 1n+j) == {B("M.Env.at(rest, j)")} : Bk.Term}}
      at_back(ns, l, rest, j, h)

# a body with the values of env put in under its binder, and then the term of x for the
# binder, is the body with x and the values of env put in
def close_con(+ns: Sh.Names, +l: Nat, +f: T.Tm, +env: List<&2, M.Val>, +x: M.Val) -> {{Ev.Term.inst({C("f", "env", 1)}, {B("x")}) == {C("f", "Con{x, env}", 0)} : Bk.Term}}:
  %{SYMCON("x", "env")} : {{Ev.Term.inst({C("f", "env", 1)}, {B("x")}) == Ev.Term.subst(Mn.Tm.back(ns, f), _, 0n) : Bk.Term}}
  Su.subst_inst(Mn.Tm.back(ns, f), V.Env.back(ns, l, env), {B("x")})

# a λ on an argument reduces to its body with the argument
def beta_pars(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +p: Bk.Quan, +f: T.Tm, +env: List<&2, M.Val>, +x: M.Val) -> {PARS("Bk.Term.App{q, Bk.Term.Lam{p, " + C("f", "env", 1) + "}, " + B("x") + "}", C("f", "Con{x, env}", 0))}:
  %close_con(ns, l, f, env, x) : {PARS("Bk.Term.App{q, Bk.Term.Lam{p, " + C("f", "env", 1) + "}, " + B("x") + "}", "_")}
  P.one(ds, Bk.Term.App{{q, Bk.Term.Lam{{p, {C("f", "env", 1)}}}, {B("x")}}}, Ev.Term.inst({C("f", "env", 1)}, {B("x")}), Th.Par.beta{{q, p, {C("f", "env", 1)}, {C("f", "env", 1)}, {B("x")}, {B("x")}, P.refl(ds, {C("f", "env", 1)}), P.refl(ds, {B("x")}), {{==}}, {{==}}}})

# a def with a body in the table reduces to the body
def delta_pars(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +d: Nat, +v: T.Tm, n: List<&2, Word(8n)>, A: Bk.Term, o: Bool, eg: {{Ev.Book.get(ds, Sh.Names.def(ns, d)) == Some{{Bk.Def{{n, A, Mn.Tm.back(ns, v), o}}}} : Maybe<Bk.Def>}}, ec: {{Th.Term.is_closed(Mn.Tm.back(ns, v), 0n) == True{{}} : Bool}}) -> {PARS("Bk.Term.Ref{Sh.Names.def(ns, d)}", "Ev.Term.subst(Mn.Tm.back(ns, v), Nil{}, 0n)")}:
  %Su.subst_nil(Mn.Tm.back(ns, v), 0n) : {PARS("Bk.Term.Ref{Sh.Names.def(ns, d)}", "_")}
  P.one(ds, Bk.Term.Ref{{Sh.Names.def(ns, d)}}, Mn.Tm.back(ns, v), Th.Par.delta{{Sh.Names.def(ns, d), n, A, o, eg, ec, {{==}}}})

# a def that has a body in the table unfolds to it: the walk of the body starts right
def step_delta({PRE}, +d: Nat, +v: T.Tm, -env: List<&2, M.Val>, -k: List<&2, M.Frame>, ea: V.Body.Agrees(ds, ns, Sh.Names.def(ns, d), v), r: {FROM("M.Mode.eval{T.Tm.Ref{d}, env}", "k")}) -> {FROM("M.Mode.of_def(Some{v}, d, Nil{})", "k")}:
  match ea:
    case (n, (A, (o, (eg, +ec)))):
      ((delta_pars(ds, ns, d, v, n, A, o, eg, ec), ec), r)

""")
emit(keep("on_keeps")); emit("")
emit(f"""
# a λ takes its argument
def step_beta({PRE}, +p: Bk.Quan, +f: T.Tm, +env: List<&2, M.Val>, +q: Bk.Quan, +x: M.Val, k: List<&2, M.Frame>, r: {FROM("M.Mode.call{M.Val.Lam{p, f, env}, q, x}", "k")}) -> {FROM("M.Mode.eval{f, Con{x, env}}", "k")}:
  more({A}, k, Bk.Term.App{{q, Bk.Term.Lam{{p, {C("f", "env", 1)}}}, {B("x")}}}, {C("f", "Con{x, env}", 0)}, r, beta_pars(ds, ns, l, q, p, f, env, x))

# a let reduces to its body with its value
def unlet_pars(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +f: T.Tm, +env: List<&2, M.Val>, +v: M.Val) -> {PARS("Bk.Term.Let{q, " + B("v") + ", " + C("f", "env", 1) + "}", C("f", "Con{v, env}", 0))}:
  %close_con(ns, l, f, env, v) : {PARS("Bk.Term.Let{q, " + B("v") + ", " + C("f", "env", 1) + "}", "_")}
  P.one(ds, Bk.Term.Let{{q, {B("v")}, {C("f", "env", 1)}}}, Ev.Term.inst({C("f", "env", 1)}, {B("v")}), Th.Par.unlet{{q, {B("v")}, {B("v")}, {C("f", "env", 1)}, {C("f", "env", 1)}, P.refl(ds, {B("v")}), P.refl(ds, {C("f", "env", 1)}), {{==}}, {{==}}}})

# the value of a let comes back: the let gives its body with the value
def step_unlet({PRE}, +f: T.Tm, +env: List<&2, M.Val>, +v: M.Val, k: List<&2, M.Frame>, r: {REACH("Con{M.Frame.let{f, env}, k}", B("v"))}) -> {FROM("M.Mode.eval{f, Con{v, env}}", "k")}:
  match r:
    case (+q, r2):
      more({A}, k, Bk.Term.Let{{q, {B("v")}, {C("f", "env", 1)}}}, {C("f", "Con{v, env}", 0)}, r2, unlet_pars(ds, ns, l, q, f, env, v))

# a let: a live one reduces its value first, and a dead one gives its body with the value
# as it is
def step_let({PRE}, live: Bool, +q: Bk.Quan, +v: T.Tm, +f: T.Tm, +env: List<&2, M.Val>, k: List<&2, M.Frame>, r: {FROM("M.Mode.eval{T.Tm.Let{q, v, f}, env}", "k")}) -> {FROM("M.Mode.bind(live, v, env, M.Frame.let{f, env}, M.Mode.eval{f, Con{M.Val.Lazy{v, env}, env}})", "k")}:
  match live:
    case True{{}}:
      (q, r)
    case False{{}}:
      more({A}, k, Bk.Term.Let{{q, {C("v", "env", 0)}, {C("f", "env", 1)}}}, {C("f", "Con{M.Val.Lazy{v, env}, env}", 0)}, r, unlet_pars(ds, ns, l, q, f, env, M.Val.Lazy{{v, env}}))

# a pair: a live first field is reduced first
def step_tup({PRE}, live: Bool, -q: Bk.Quan, -a: T.Tm, -b: T.Tm, -env: List<&2, M.Val>, -k: List<&2, M.Frame>, r: {FROM("M.Mode.eval{T.Tm.Tup{q, a, b}, env}", "k")}) -> {FROM("M.Mode.bind(live, a, env, M.Frame.tup_a{q, b, env}, M.Mode.push{M.Frame.tup_b{q, M.Val.Lazy{a, env}}, M.Mode.eval{b, env}})", "k")}:
  match live:
    case True{{}}:
      r
    case False{{}}:
      r

# a function has its value: a live argument is reduced first
def step_arg({PRE}, live: Bool, -q: Bk.Quan, -v: M.Val, -x: T.Tm, -env: List<&2, M.Val>, -k: List<&2, M.Frame>, r: {REACH("k", "Bk.Term.App{q, " + B("v") + ", " + C("x", "env", 0) + "}")}) -> {FROM("M.Mode.bind(live, x, env, M.Frame.fun{q, v}, M.Mode.call{v, q, M.Val.Lazy{x, env}})", "k")}:
  match live:
    case True{{}}:
      r
    case False{{}}:
      r

# the def d on the spine sp: the walk of its body starts right, or the call stays
def step_def({PRE}, body: Maybe<&2, T.Tm>, +d: Nat, +sp: List<&2, M.Arg>, -k: List<&2, M.Frame>, ea: V.Entry.Agrees(ds, ns, d, body), r: {REACH("k", CALL("d", "sp"))}) -> {FROM("M.Mode.of_def(body, d, sp)", "k")}:
  match body:
    case None{{}}:
      r
    case Some{{+v}}:
      match ea:
        case (n, (A, (o, (eg, +ec)))):
          (((%def_spine(ns, l, d, sp, Nil{{}}) : {PARS("_", SPINE(ARGS("M.Args.of(sp, Nil{})"), C("v", "Nil{}", 0)))}; spine_pars(ds, {ARGS("M.Args.of(sp, Nil{})")}, Bk.Term.Ref{{Sh.Names.def(ns, d)}}, {C("v", "Nil{}", 0)}, delta_pars(ds, ns, d, v, n, A, o, eg, ec))), ec), r)

# The meet
# --------

# a value that the machine has as the label of q: its term is that label
def val_quan(+ns: Sh.Names, +l: Nat, v: M.Val, q: Bk.Quan, h: {{True{{}} == M.Val.is_quan(v, q) : Bool}}) -> {{Th.Term.quan(q) == {B("v")} : Bk.Term}}:
  match v q:
""")
for qi in range(3):
    emit(f"""    case M.Val.Lab{{+k}} Bk.Quan.Q{qi}{{}}:
      %Equal.sym(T.Label, k, T.Label{{{qi}n}}, Sp.label_same(k, T.Label{{{qi}n}}, Equal.sym(Bool, True{{}}, T.Label.is_eq(k, T.Label{{{qi}n}}), h))) : {{{Q(qi)} == {B("M.Val.Lab{_}")} : Bk.Term}}
      {{==}}""")
for name, fields in VAL:
    if name == "Lab": continue
    e = exp("M.Val.", name, fields, "a")
    emit(f"""    case {e} r:
      K.ft({{Th.Term.quan(r) == {B(e)} : Bk.Term}}, h)""")

emit(f"""
# a term that the theory has as the label of q is that label
def term_quan(t: Bk.Term, +q: Bk.Quan, h: {{True{{}} == Th.Term.is_quan(t, q) : Bool}}) -> {{Th.Term.quan(q) == t : Bk.Term}}:
  match t:
    case Bk.Term.Lab{{+k}}:
      Equal.cong(List<&2, Word(8n)>, Bk.Term, n => Bk.Term.Lab{{n}}, Ev.Quan.name(q), k, Equal.sym(List<&2, Word(8n)>, k, Ev.Quan.name(q), Pk.name.eq(k, Ev.Quan.name(q), Equal.sym(Bool, True{{}}, Sd.Name.is_eq(k, Ev.Quan.name(q)), h))))""")
for name, n in BK:
    if name == "Lab": continue
    e = "Bk.Term." + name + "{" + ", ".join(f"p{i+1}" for i in range(n)) + "}"
    emit(f"""    case {e}:
      K.ft({{Th.Term.quan(q) == {e} : Bk.Term}}, h)""")

def PICK(x2, y2, x0, y0, both, a, b): return f"Th.Term.qmin.pick({x2}, {y2}, {x0}, {y0}, {both}, {a}, {b})"
def QPICK(a, b, **over):
    d = dict(x2=TQ(a, 2), y2=TQ(b, 2), x0=TQ(a, 0), y0=TQ(b, 0), both=f"{TQ(a, 1)} && {TQ(b, 1)}")
    d.update(over)
    return PICK(d["x2"], d["y2"], d["x0"], d["y0"], d["both"], a, b)
def MEET(a, b, eu): return f"Th.Par.meet{{{a}, {a}, {b}, {b}, P.refl(ds, {a}), P.refl(ds, {b}), {{==}}, {eu}}}"
Ba, Bb = B("a"), B("b")
emit(f"""
# the meet of a term and the label of 2 is the term
def meet_two(t2: Bool, +A: Bk.Term, +e: {{t2 == {TQ("A", 2)} : Bool}}) -> {{A == Th.Term.qmin(A, {Q(2)}) : Bk.Term}}:
  match t2:
    case True{{}}:
      %e : {{A == {QPICK("A", Q(2), x2="_")} : Bk.Term}}
      Equal.sym(Bk.Term, {Q(2)}, A, term_quan(A, Bk.Quan.Q2{{}}, e))
    case False{{}}:
      %e : {{A == {QPICK("A", Q(2), x2="_")} : Bk.Term}}
      {{==}}

# the meet of the label of 0 and a term is the label of 0
def meet_zero_a(u2: Bool, +b: Bk.Term, e: {{u2 == {TQ("b", 2)} : Bool}}) -> {{{Q(0)} == Th.Term.qmin({Q(0)}, b) : Bk.Term}}:
  match u2:
    case True{{}}:
      %e : {{{Q(0)} == {QPICK(Q(0), "b", y2="_")} : Bk.Term}}
      {{==}}
    case False{{}}:
      %e : {{{Q(0)} == {QPICK(Q(0), "b", y2="_")} : Bk.Term}}
      {{==}}

# the meet of a term and the label of 0 is the label of 0
def meet_zero_b(t2: Bool, t0: Bool, +a: Bk.Term, e2: {{t2 == {TQ("a", 2)} : Bool}}, e0: {{t0 == {TQ("a", 0)} : Bool}}) -> {{{Q(0)} == Th.Term.qmin(a, {Q(0)}) : Bk.Term}}:
  match t2 t0:
    case True{{}} _:
      %e2 : {{{Q(0)} == {QPICK("a", Q(0), x2="_")} : Bk.Term}}
      {{==}}
    case False{{}} True{{}}:
      %e2 : {{{Q(0)} == {QPICK("a", Q(0), x2="_")} : Bk.Term}}
      %e0 : {{{Q(0)} == {QPICK("a", Q(0), x2="False{}", x0="_")} : Bk.Term}}
      {{==}}
    case False{{}} False{{}}:
      %e2 : {{{Q(0)} == {QPICK("a", Q(0), x2="_")} : Bk.Term}}
      %e0 : {{{Q(0)} == {QPICK("a", Q(0), x2="False{}", x0="_")} : Bk.Term}}
      {{==}}

# the meet of two values, as the machine picks it, is one that the theory reduces to
def meet_pick(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, a2: Bool, b2: Bool, a0: Bool, b0: Bool, both1: Bool, +a: M.Val, +b: M.Val, ha2: {{a2 == {IQ("a", 2)} : Bool}}, hb2: {{b2 == {IQ("b", 2)} : Bool}}, ha0: {{a0 == {IQ("a", 0)} : Bool}}, hb0: {{b0 == {IQ("b", 0)} : Bool}}, +h1: {{both1 == ({IQ("a", 1)} && {IQ("b", 1)}) : Bool}}) -> {PARS("Bk.Term.Min{" + Ba + ", " + Bb + "}", B("M.Val.qmin.pick(a2, b2, a0, b0, both1, a, b)"))}:
  match a2 b2 a0 b0 both1:
    case True{{}} _ _ _ _:
      %val_quan(ns, l, a, Bk.Quan.Q2{{}}, ha2) : {PARS("Bk.Term.Min{_, " + Bb + "}", Bb)}
      P.one(ds, Bk.Term.Min{{{Q(2)}, {Bb}}}, {Bb}, {MEET(Q(2), Bb, "{==}")})
    case False{{}} True{{}} _ _ _:
      %val_quan(ns, l, b, Bk.Quan.Q2{{}}, hb2) : {PARS("Bk.Term.Min{" + Ba + ", _}", Ba)}
      P.one(ds, Bk.Term.Min{{{Ba}, {Q(2)}}}, {Ba}, {MEET(Ba, Q(2), "meet_two(" + TQ(Ba, 2) + ", " + Ba + ", {==})")})
    case False{{}} False{{}} True{{}} _ _:
      %val_quan(ns, l, a, Bk.Quan.Q0{{}}, ha0) : {PARS("Bk.Term.Min{_, " + Bb + "}", Q(0))}
      P.one(ds, Bk.Term.Min{{{Q(0)}, {Bb}}}, {Q(0)}, {MEET(Q(0), Bb, "meet_zero_a(" + TQ(Bb, 2) + ", " + Bb + ", {==})")})
    case False{{}} False{{}} False{{}} True{{}} _:
      %val_quan(ns, l, b, Bk.Quan.Q0{{}}, hb0) : {PARS("Bk.Term.Min{" + Ba + ", _}", Q(0))}
      P.one(ds, Bk.Term.Min{{{Ba}, {Q(0)}}}, {Q(0)}, {MEET(Ba, Q(0), "meet_zero_b(" + TQ(Ba, 2) + ", " + TQ(Ba, 0) + ", " + Ba + ", {==}, {==})")})
    case False{{}} False{{}} False{{}} False{{}} True{{}}:
      %val_quan(ns, l, a, Bk.Quan.Q1{{}}, Equal.sym(Bool, {IQ("a", 1)}, True{{}}, K.and.l({IQ("a", 1)}, {IQ("b", 1)}, Equal.sym(Bool, True{{}}, Bool.and({IQ("a", 1)}, {IQ("b", 1)}), h1)))) : {PARS("Bk.Term.Min{_, " + Bb + "}", Q(1))}
      %val_quan(ns, l, b, Bk.Quan.Q1{{}}, Equal.sym(Bool, {IQ("b", 1)}, True{{}}, K.and.r({IQ("a", 1)}, {IQ("b", 1)}, Equal.sym(Bool, True{{}}, Bool.and({IQ("a", 1)}, {IQ("b", 1)}), h1)))) : {PARS("Bk.Term.Min{" + Q(1) + ", _}", Q(1))}
      P.one(ds, Bk.Term.Min{{{Q(1)}, {Q(1)}}}, {Q(1)}, {MEET(Q(1), Q(1), "{==}")})
    case False{{}} False{{}} False{{}} False{{}} False{{}}:
      Th.Pars.refl{{{{==}}}}

# the second value of a meet comes back: the meet of the two values
def step_meet({PRE}, +a: M.Val, +v: M.Val, k: List<&2, M.Frame>, r: {REACH("Con{M.Frame.min_b{a}, k}", B("v"))}) -> V.Reach.val(ds, ns, l, s, M.Val.qmin(a, v), k):
  val_of({A}, M.Val.qmin(a, v), k, more({A}, k, Bk.Term.Min{{{B("a")}, {B("v")}}}, {B("M.Val.qmin(a, v)")}, r, meet_pick(ds, ns, l, {IQ("a", 2)}, {IQ("v", 2)}, {IQ("a", 0)}, {IQ("v", 0)}, {IQ("a", 1)} && {IQ("v", 1)}, a, v, {{==}}, {{==}}, {{==}}, {{==}}, {{==}})))
""")


# ---------------------------------------------------------------------------------------
# Part 2: the walk, the leaf, run_pars
# ---------------------------------------------------------------------------------------

def LB(j): return f"Mn.Label.back(ns, {j})"
def APP(q, f, x): return f"Bk.Term.App{{{q}, {f}, {x}}}"
def CLOSED(t, env): return f"Th.Term.is_closed(Mn.Tm.back(ns, {t}), V.Env.len({env}))"
Ch, Cm = C("h", "env", 0), C("m", "env", 0)
MAT = f"Bk.Term.Mat{{{LB('j')}, {Ch}, {Cm}}}"
XS = ARGS("args")
def UNDER(t1, t2, step): return f"P.trans(ds, {CALL('d', 'sp')}, {SPINE(XS, t1)}, {SPINE(XS, t2)}, run, spine_pars(ds, {XS}, {t1}, {t2}, {step}))"
WPRE = PRE + ", +d: Nat, +sp: List<&2, M.Arg>"

emit(f"""
# The walk of a case tree
# -----------------------

# a pair match on a pair reduces to its body on the two fields
def split_pars(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +r: Bk.Quan, +h: T.Tm, +env: List<&2, M.Val>, +a: M.Val, +b: M.Val) -> {PARS(APP("q", "Bk.Term.Prj{" + Ch + "}", "Bk.Term.Tup{r, " + B("a") + ", " + B("b") + "}"), APP("q", APP("Ev.Quan.fld(r, q)", Ch, B("a")), B("b")))}:
  P.one(ds, {APP("q", "Bk.Term.Prj{" + Ch + "}", "Bk.Term.Tup{r, " + B("a") + ", " + B("b") + "}")}, {APP("q", APP("Ev.Quan.fld(r, q)", Ch, B("a")), B("b"))}, Th.Par.split{{q, r, {Ch}, {Ch}, {B("a")}, {B("a")}, {B("b")}, {B("b")}, P.refl(ds, {Ch}), P.refl(ds, {B("a")}), P.refl(ds, {B("b")}), {{==}}, {{==}}}})

# a λ-match on its own label reduces to its case
def hit_pars(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +j: T.Label, +h: T.Tm, +m: T.Tm, +env: List<&2, M.Val>) -> {PARS(APP("q", MAT, "Bk.Term.Lab{" + LB("j") + "}"), Ch)}:
  P.one(ds, {APP("q", MAT, "Bk.Term.Lab{" + LB("j") + "}")}, {Ch}, Th.Par.hit{{q, {LB("j")}, {Ch}, {Cm}, P.refl(ds, {Ch}), {{==}}}})

# a λ-match on another label reduces to its other case on the label
def miss_pars(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +j: T.Label, +h: T.Tm, +m: T.Tm, +env: List<&2, M.Val>, +i: T.Label, ap: V.Names.Apart(ns), e: {{T.Label.is_eq(i, j) == False{{}} : Bool}}) -> {PARS(APP("q", MAT, "Bk.Term.Lab{" + LB("i") + "}"), APP("q", Cm, "Bk.Term.Lab{" + LB("i") + "}"))}:
  P.one(ds, {APP("q", MAT, "Bk.Term.Lab{" + LB("i") + "}")}, {APP("q", Cm, "Bk.Term.Lab{" + LB("i") + "}")}, Th.Par.miss{{q, {LB("i")}, {LB("j")}, {Ch}, {Cm}, {Cm}, P.refl(ds, {Cm}), ap(i, j, e), {{==}}, {{==}}}})

# the frames of the arguments that are left at a leaf: the first argument is taken first
def Frames.on(args: List<&2, M.Arg>, k: List<&2, M.Frame>) -> List<&2, M.Frame>:
  match args:
    case Nil{{}}:
      k
    case Con{{M.Arg{{q, x}}, rest}}:
      Con{{M.Frame.app{{q, x}}, Frames.on(rest, k)}}

# a mode after a frame for each argument comes from what the mode in those frames comes from
def on_from({PRE}, args: List<&2, M.Arg>, -mode: M.Mode, -k: List<&2, M.Frame>, st: {FROM("mode", "Frames.on(args, k)")}) -> {FROM("M.Mode.on(args, mode)", "k")}:
  match args:
    case Nil{{}}:
      st
    case Con{{M.Arg{{q, x}}, rest}}:
      on_from({A}, rest, M.Mode.push{{M.Frame.app{{q, x}}, mode}}, k, st)

# a term on arguments, in the frames k, is the term in the frames of the arguments and then k
def spine_reach({PRE}, args: List<&2, M.Arg>, -k: List<&2, M.Frame>, -h: Bk.Term, r: {REACH("k", SPINE(XS, "h"))}) -> {REACH("Frames.on(args, k)", "h")}:
  match args:
    case Nil{{}}:
      r
    case Con{{M.Arg{{q, x}}, rest}}:
      spine_reach({A}, rest, k, Bk.Term.App{{q, h, {B("x")}}}, r)

# a leaf of the tree: the leaf, with the values of env, takes the arguments that are left
def walk_leaf({WPRE}, +leaf: T.Tm, +env: List<&2, M.Val>, +args: List<&2, M.Arg>, +k: List<&2, M.Frame>, st: {FROM(WALK("d", "sp", "leaf", "env", "args"), "k")}) -> {FROM("M.Mode.on(args, M.Mode.eval{leaf, env})", "k")}:
  match st:
    case ((run, ec), r):
      on_from({A}, args, M.Mode.eval{{leaf, env}}, k, spine_reach({A}, args, k, {C("leaf", "env", 0)}, more({A}, k, {CALL("d", "sp")}, {SPINE(XS, C("leaf", "env", 0))}, r, run)))

# a walk that stops: the call stays as it was
def walk_stay({PRE}, -d: Nat, -sp: List<&2, M.Arg>, -tree: T.Tm, -env: List<&2, M.Val>, -args: List<&2, M.Arg>, -k: List<&2, M.Frame>, st: {FROM(WALK("d", "sp", "tree", "env", "args"), "k")}) -> {REACH("k", CALL("d", "sp"))}:
  match st:
    case (w, r):
      r

# a node of the tree needs its argument reduced: the walk goes on when the value comes back
def walk_wait({PRE}, -d: Nat, -sp: List<&2, M.Arg>, -tree: T.Tm, -env: List<&2, M.Val>, -q: Bk.Quan, t: T.Tm, e: List<&2, M.Val>, -args: List<&2, M.Arg>, -k: List<&2, M.Frame>, st: {FROM(WALK("d", "sp", "tree", "env", "Con{M.Arg{q, M.Val.Lazy{t, e}}, args}"), "k")}) -> {FROM("M.Mode.eval{t, e}", "Con{M.Frame.walk{d, sp, tree, env, q, args}, k}")}:
  match st:
    case (w, r):
      ({C("t", "e", 0)}, (Th.Pars.refl{{{{==}}}}, (w, r)))

# the value of an argument of a walk comes back: the walk has it as its next argument
def walk_arg({WPRE}, +tree: T.Tm, +env: List<&2, M.Val>, +q: Bk.Quan, +args: List<&2, M.Arg>, +v: M.Val, -k: List<&2, M.Frame>, r: {REACH("Con{M.Frame.walk{d, sp, tree, env, q, args}, k}", B("v"))}) -> {FROM(WALK("d", "sp", "tree", "env", "Con{M.Arg{q, v}, args}"), "k")}:
  match r:
    case (+o, (po, ((run, ec), rk))):
      (({UNDER(APP("q", C("tree", "env", 0), "o"), APP("q", C("tree", "env", 0), B("v")), "Ps.app_x(ds, q, " + C("tree", "env", 0) + ", o, " + B("v") + ", po, o, {==})")}, ec), rk)

# a λ of the tree takes the next argument
def walk_lam({WPRE}, +p: Bk.Quan, +f: T.Tm, +env: List<&2, M.Val>, +q: Bk.Quan, +x: M.Val, +args: List<&2, M.Arg>, -k: List<&2, M.Frame>, st: {FROM(WALK("d", "sp", "T.Tm.Lam{p, f}", "env", "Con{M.Arg{q, x}, args}"), "k")}) -> {FROM(WALK("d", "sp", "f", "Con{x, env}", "args"), "k")}:
  match st:
    case ((run, ec), rk):
      (({UNDER(APP("q", "Bk.Term.Lam{p, " + C("f", "env", 1) + "}", B("x")), C("f", "Con{x, env}", 0), "beta_pars(ds, ns, l, q, p, f, env, x)")}, ec), rk)

# a pair match of the tree takes the two fields of a pair
def walk_split({WPRE}, +h: T.Tm, +env: List<&2, M.Val>, +q: Bk.Quan, +r: Bk.Quan, +a: M.Val, +b: M.Val, +args: List<&2, M.Arg>, -k: List<&2, M.Frame>, st: {FROM(WALK("d", "sp", "T.Tm.Prj{h}", "env", "Con{M.Arg{q, M.Val.Tup{r, a, b}}, args}"), "k")}) -> {FROM(WALK("d", "sp", "h", "env", "Con{M.Arg{Ev.Quan.fld(r, q), a}, Con{M.Arg{q, b}, args}}"), "k")}:
  match st:
    case ((run, ec), rk):
      (({UNDER(APP("q", "Bk.Term.Prj{" + Ch + "}", "Bk.Term.Tup{r, " + B("a") + ", " + B("b") + "}"), APP("q", APP("Ev.Quan.fld(r, q)", Ch, B("a")), B("b")), "split_pars(ds, ns, l, q, r, h, env, a, b)")}, ec), rk)

# a λ-match of the tree on a label: its own case, or its other case on the label
def walk_mat({WPRE}, same: Bool, +j: T.Label, +h: T.Tm, +m: T.Tm, +env: List<&2, M.Val>, +q: Bk.Quan, +i: T.Label, +args: List<&2, M.Arg>, -k: List<&2, M.Frame>, ap: V.Names.Apart(ns), e: {{T.Label.is_eq(i, j) == same : Bool}}, st: {FROM(WALK("d", "sp", "T.Tm.Mat{j, h, m}", "env", "Con{M.Arg{q, M.Val.Lab{i}}, args}"), "k")}) -> {FROM("M.Mode.walk_mat(same, d, sp, q, i, h, m, env, args)", "k")}:
  match same:
    case True{{}}:
      match st:
        case ((run, ec), rk):
          (({UNDER(APP("q", MAT, "Bk.Term.Lab{" + LB("i") + "}"), Ch, "(%Equal.sym(T.Label, i, j, Sp.label_same(i, j, e)) : " + PARS(APP("q", MAT, "Bk.Term.Lab{" + LB("_") + "}"), Ch) + "; hit_pars(ds, ns, l, q, j, h, m, env))")}, K.and.l({CLOSED("h", "env")}, {CLOSED("m", "env")}, ec)), rk)
    case False{{}}:
      match st:
        case ((run, ec), rk):
          (({UNDER(APP("q", MAT, "Bk.Term.Lab{" + LB("i") + "}"), APP("q", Cm, "Bk.Term.Lab{" + LB("i") + "}"), "miss_pars(ds, ns, l, q, j, h, m, env, i, ap, e)")}, K.and.r({CLOSED("h", "env")}, {CLOSED("m", "env")}, ec)), rk)

# a variable of the tree as the argument of a node: the walk has its value as its next
# argument. On no node it is a leaf
def walk_var({WPRE}, node: Bool, +q: Bk.Quan, +f: T.Tm, +v: Nat, +env: List<&2, M.Val>, +args: List<&2, M.Arg>, +k: List<&2, M.Frame>, st: {FROM(WALK("d", "sp", "T.Tm.App{q, f, T.Tm.Var{v}}", "env", "args"), "k")}) -> {FROM("M.Mode.walk_app(node, d, sp, q, f, v, env, args)", "k")}:
  match node:
    case True{{}}:
      match st:
        case ((run, +ec), rk):
          (((%at_back(ns, l, env, v, K.and.r({CLOSED("f", "env")}, Nat.is_lt(v, V.Env.len(env)), ec)) : {PARS(CALL("d", "sp"), SPINE(XS, APP("q", C("f", "env", 0), "_")))}; run), K.and.l({CLOSED("f", "env")}, Nat.is_lt(v, V.Env.len(env)), ec)), rk)
    case False{{}}:
      walk_leaf({A}, d, sp, T.Tm.App{{q, f, T.Tm.Var{{v}}}}, env, args, k, st)

# The run
# -------

# a run from a state that the term s reduces to gives, when the fuel did not end, a value
# that s reduces to. It takes each hypothesis once for each unit of fuel: a function is used
# once
def run_pars(n: Nat, -ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +tb: M.Table<T.Tm>, ag: V.Many(n, V.Table.Agrees(ds, ns, tb)), ap: V.Many(n, V.Names.Apart(ns)), -s: Bk.Term, mode: M.Mode, k: List<&2, M.Frame>, -log: List<&2, Nat>, inv: V.State.From(ds, ns, l, s, mode, k)) -> V.Ran.From(ds, ns, l, s, M.Machine.run(n, tb, mode, k, log)):
  match n ag ap mode k:
    case 0n _ _ _ _:
      Unit{{}}
""")

def row(mode, k, body):
    emit(f"    case 1n+p Tuple{{ag1, ags}} Tuple{{ap1, aps}} {mode} {k}:\n      {body}")
def RUN(mode, k, pf, log="log"):
    return f"run_pars(p, ds, ns, l, tb, ags, aps, s, {mode}, {k}, {log}, {pf})"
def V_(name, fields, tag): return exp("M.Val.", name, fields, tag)
def T_(name, fields, tag): return exp("T.Tm.", name, fields, tag)
LOGD = lambda d: f"M.Log.put(log, M.Log.body({d}))"
GET = lambda d: f"M.Table.get(T.Tm, tb, {d})"

row("M.Mode.push{frame, then}", "k", RUN("then", "Con{frame, k}", "inv"))

# a term
EVAL = {
    "Var": lambda: RUN("M.Mode.ret{M.Env.at(env, ti)}", "k", f"at_reach({A}, env, ti, k, inv)"),
    "Ref": lambda: RUN(f"M.Mode.of_def({GET('td')}, td, Nil{{}})", "k", f"step_def({A}, {GET('td')}, td, Nil{{}}, k, ag1(td), inv)", LOGD("td")),
    "Out": lambda: RUN("M.Mode.ret{M.Val.Rigid{M.Head.Out{tj}, Nil{}}}", "k", "inv"),
    "Ann": lambda: RUN("M.Mode.eval{tx, env}", "k", f"step_unann({A}, tx, tA, env, k, inv)"),
    "Let": lambda: RUN("M.Mode.bind(Ev.Quan.live(tq), tv, env, M.Frame.let{tf, env}, M.Mode.eval{tf, Con{M.Val.Lazy{tv, env}, env}})", "k", f"step_let({A}, Ev.Quan.live(tq), tq, tv, tf, env, k, inv)"),
    "Typ": lambda: RUN("M.Mode.ret{M.Val.Typ{M.Val.Lazy{tq, env}}}", "k", "inv"),
    "Min": lambda: RUN("M.Mode.eval{ta, env}", "Con{M.Frame.min_a{tb2, env}, k}", "inv"),
    "All": lambda: RUN("M.Mode.ret{M.Val.All{tq, M.Val.Lazy{tA, env}, tB, env}}", "k", "inv"),
    "Lam": lambda: RUN("M.Mode.ret{M.Val.Lam{tq, tf, env}}", "k", "inv"),
    "App": lambda: RUN("M.Mode.eval{tf, env}", "Con{M.Frame.arg{tq, tx, env}, k}", "inv"),
    "Sig": lambda: RUN("M.Mode.ret{M.Val.Sig{tq, M.Val.Lazy{tA, env}, tB, env}}", "k", "inv"),
    "Tup": lambda: RUN("M.Mode.bind(Ev.Quan.live(tq), ta, env, M.Frame.tup_a{tq, tb2, env}, M.Mode.push{M.Frame.tup_b{tq, M.Val.Lazy{ta, env}}, M.Mode.eval{tb2, env}})", "k", f"step_tup({A}, Ev.Quan.live(tq), tq, ta, tb2, env, k, inv)"),
    "Prj": lambda: RUN("M.Mode.ret{M.Val.Prj{th, env}}", "k", "inv"),
    "Enu": lambda: RUN("M.Mode.ret{M.Val.Enu{tks}}", "k", "inv"),
    "Lab": lambda: RUN("M.Mode.ret{M.Val.Lab{tj}}", "k", "inv"),
    "Mat": lambda: RUN("M.Mode.ret{M.Val.Mat{tj, th, tm, env}}", "k", "inv"),
    "Efq": lambda: RUN("M.Mode.ret{M.Val.Efq{}}", "k", "inv"),
    "Eql": lambda: RUN("M.Mode.ret{M.Val.Eql{M.Val.Lazy{ta, env}, M.Val.Lazy{tb2, env}, M.Val.Lazy{tA, env}}}", "k", "inv"),
    "Rfl": lambda: RUN("M.Mode.ret{M.Val.Rfl{}}", "k", "inv"),
    "Rwt": lambda: RUN("M.Mode.eval{te, env}", "Con{M.Frame.rwt{tP, tf, env}, k}", "inv"),
}
# the field b of a term is tb2: tb is the table
def tmf(fields): return ["b2" if f == "b" else f for f in fields]
for name, fields in TM:
    row("M.Mode.eval{" + pat("T.Tm.", name, tmf(fields), "t") + ", +env}", "+k", EVAL[name]())

# a value comes back
row("M.Mode.ret{M.Val.Stop{}}", "Nil{}", "Unit{}")
row("M.Mode.ret{M.Val.Lazy{at, aenv}}", "Nil{}", RUN("M.Mode.eval{at, aenv}", "Nil{}", "inv"))
for fname, ff in FRAME:
    fp, fe = pat("M.Frame.", fname, ff, "f"), exp("M.Frame.", fname, ff, "f")
    row("M.Mode.ret{M.Val.Stop{}}", "Con{" + fp + ", k}", "Unit{}")
    row("M.Mode.ret{M.Val.Lazy{at, aenv}}", "Con{" + fp + ", k}", RUN("M.Mode.eval{at, aenv}", "Con{" + fe + ", k}", "inv"))
RET = {
    "arg": lambda v: RUN(f"M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{{fq, {v}}}, M.Mode.call{{{v}, fq, M.Val.Lazy{{fx, fenv}}}})", "k", f"step_arg({A}, Ev.Quan.live(fq), fq, {v}, fx, fenv, k, inv)"),
    "app": lambda v: RUN(f"M.Mode.call{{{v}, fq, fx}}", "k", "inv"),
    "fun": lambda v: RUN(f"M.Mode.call{{ff, fq, {v}}}", "k", "inv"),
    "let": lambda v: RUN(f"M.Mode.eval{{ff, Con{{{v}, fenv}}}}", "k", f"step_unlet({A}, ff, fenv, {v}, k, inv)"),
    "rwt": lambda v: RUN(f"M.Mode.ret{{M.Val.Rigid{{M.Head.Rwt{{{v}, fP, ff, fenv}}, Nil{{}}}}}}", "k", "inv"),
    "min_a": lambda v: RUN("M.Mode.eval{fb, fenv}", f"Con{{M.Frame.min_b{{{v}}}, k}}", "inv"),
    "min_b": lambda v: RUN(f"M.Mode.ret{{M.Val.qmin(fa, {v})}}", "k", f"step_meet({A}, fa, {v}, k, inv)"),
    "tup_a": lambda v: RUN("M.Mode.eval{fb, fenv}", f"Con{{M.Frame.tup_b{{fq, {v}}}, k}}", "inv"),
    "tup_b": lambda v: RUN(f"M.Mode.ret{{M.Val.Tup{{fq, fa, {v}}}}}", "k", "inv"),
    "walk": lambda v: RUN(f"M.Mode.walk{{fd, fsp, ftree, fenv, Con{{M.Arg{{fq, {v}}}, fargs}}}}", "k", f"walk_arg({A}, fd, fsp, ftree, fenv, fq, fargs, {v}, k, inv)"),
}
for name, fields in VAL:
    if name in ("Stop", "Lazy"): continue
    vp, ve = pat("M.Val.", name, fields, "a"), V_(name, fields, "a")
    row("M.Mode.ret{" + vp + "}", "Nil{}", "inv")
    for fname, ff in FRAME:
        body = RET[fname](ve)
        if name == "Rfl" and fname == "rwt":
            body = RUN("M.Mode.eval{ff, fenv}", "k", f"step_cast({A}, fP, ff, fenv, k, inv)")
        row("M.Mode.ret{" + vp + "}", "Con{" + pat("M.Frame.", fname, ff, "f") + ", +k}", body)

# a function takes an argument
def CUT(f, x): return RUN(f"M.Mode.ret{{M.Val.Rigid{{M.Head.Cut{{{f}}}, Con{{M.Arg{{q, {x}}}, Nil{{}}}}}}}}", "k", "inv")
for name, fields in VAL:
    fp, fe = pat("M.Val.", name, fields, "a"), V_(name, fields, "a")
    def crow(x, body, fp=fp): row("M.Mode.call{" + fp + ", +q, " + x + "}", "+k", body)
    if name == "Stop":
        row("M.Mode.call{M.Val.Stop{}, q, x}", "k", "Unit{}")
    elif name == "Lazy":
        crow("+x", RUN("M.Mode.eval{at, aenv}", "Con{M.Frame.app{q, x}, k}", "inv"))
    elif name == "Lam":
        crow("+x", RUN("M.Mode.eval{af, Con{x, aenv}}", "k", f"step_beta({A}, aq, af, aenv, q, x, k, inv)"))
    elif name in ("Prj", "Mat"):
        for xname, xf in VAL:
            xp, xe = pat("M.Val.", xname, xf, "b"), V_(xname, xf, "b")
            if xname == "Lazy":
                crow(xp, RUN("M.Mode.eval{bt, benv}", f"Con{{M.Frame.fun{{q, {fe}}}, k}}", "inv"))
            elif name == "Prj" and xname == "Tup":
                crow(xp, RUN("M.Mode.eval{ah, aenv}", "Con{M.Frame.app{Ev.Quan.fld(bq, q), ba}, Con{M.Frame.app{q, bb}, k}}", f"step_split({A}, ah, aenv, q, bq, ba, bb, k, inv)"))
            elif name == "Mat" and xname == "Lab":
                crow(xp, RUN("M.Mode.mat(T.Label.is_eq(bj, aj), q, bj, ah, am, aenv)", "k", f"step_mat({A}, T.Label.is_eq(bj, aj), aj, ah, am, aenv, q, bj, k, ap1, {{==}}, inv)"))
            else:
                crow(xp, CUT(fe, xe))
    elif name == "Rigid":
        for hname, hf in HEAD:
            hp, he = pat("M.Head.", hname, hf, "h"), exp("M.Head.", hname, hf, "h")
            mp = "M.Mode.call{M.Val.Rigid{" + hp + ", +sp}, +q, +x}"
            if hname == "Def":
                row(mp, "+k", RUN(f"M.Mode.of_def({GET('hd')}, hd, Con{{M.Arg{{q, x}}, sp}})", "k", f"step_def({A}, {GET('hd')}, hd, Con{{M.Arg{{q, x}}, sp}}, k, ag1(hd), inv)", LOGD("hd")))
            else:
                row(mp, "+k", RUN(f"M.Mode.ret{{M.Val.Rigid{{{he}, Con{{M.Arg{{q, x}}, sp}}}}}}", "k", "inv"))
    else:
        crow("+x", CUT(fe, "x"))

# the case tree of a def
STAY = RUN("M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}", "k", None)
def wrow(tree, args, body): row("M.Mode.walk{+d, +sp, " + tree + ", +env, " + args + "}", "+k", body)
def stay(tree, args): return RUN("M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}", "k", f"walk_stay({A}, d, sp, {tree}, env, {args}, k, inv)")
def leaf(tree, args): return RUN(f"M.Mode.on({args}, M.Mode.eval{{{tree}, env}})", "k", f"walk_leaf({A}, d, sp, {tree}, env, {args}, k, inv)")
for name, fields in TM:
    tp, te = pat("T.Tm.", name, tmf(fields), "t"), T_(name, tmf(fields), "t")
    if name == "Lam":
        wrow(tp, "Nil{}", stay(te, "Nil{}"))
        wrow(tp, "Con{M.Arg{+q, +x}, +rest}", RUN("M.Mode.walk{d, sp, tf, Con{x, env}, rest}", "k", f"walk_lam({A}, d, sp, tq, tf, env, q, x, rest, k, inv)"))
    elif name in ("Prj", "Mat"):
        wrow(tp, "Nil{}", stay(te, "Nil{}"))
        for xname, xf in VAL:
            xp, xe = pat("M.Val.", xname, xf, "b"), V_(xname, xf, "b")
            ap_, ae = "Con{M.Arg{+q, " + xp + "}, +rest}", "Con{M.Arg{q, " + xe + "}, rest}"
            if xname == "Lazy":
                wrow(tp, ap_, RUN("M.Mode.eval{bt, benv}", f"Con{{M.Frame.walk{{d, sp, {te}, env, q, rest}}, k}}", f"walk_wait({A}, d, sp, {te}, env, q, bt, benv, rest, k, inv)"))
            elif name == "Prj" and xname == "Tup":
                wrow(tp, ap_, RUN("M.Mode.walk{d, sp, th, env, Con{M.Arg{Ev.Quan.fld(bq, q), ba}, Con{M.Arg{q, bb}, rest}}}", "k", f"walk_split({A}, d, sp, th, env, q, bq, ba, bb, rest, k, inv)"))
            elif name == "Mat" and xname == "Lab":
                wrow(tp, ap_, RUN("M.Mode.walk_mat(T.Label.is_eq(bj, tj), d, sp, q, bj, th, tm, env, rest)", "k", f"walk_mat({A}, d, sp, T.Label.is_eq(bj, tj), tj, th, tm, env, q, bj, rest, k, ap1, {{==}}, inv)"))
            else:
                wrow(tp, ap_, stay(te, ae))
    elif name == "Efq":
        wrow(tp, "+args", stay(te, "args"))
    elif name == "App":
        for xname, xf in TM:
            xp, xe = pat("T.Tm.", xname, tmf(xf), "x"), T_(xname, tmf(xf), "x")
            tp2, te2 = "T.Tm.App{+tq, +tf, " + xp + "}", "T.Tm.App{tq, tf, " + xe + "}"
            if xname == "Var":
                wrow(tp2, "+args", RUN("M.Mode.walk_app(L.Term.takes(L.Term.head(tf)), d, sp, tq, tf, xi, env, args)", "k", f"walk_var({A}, d, sp, L.Term.takes(L.Term.head(tf)), tq, tf, xi, env, args, k, inv)"))
            else:
                wrow(tp2, "+args", leaf(te2, "args"))
    else:
        wrow(tp, "+args", leaf(te, "args"))

emit(f"""
# the weak head of a value, when the fuel did not end, is a value that the term of the value
# reduces to
def force_pars(n: Nat, -ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +tb: M.Table<T.Tm>, ag: V.Many(n, V.Table.Agrees(ds, ns, tb)), ap: V.Many(n, V.Names.Apart(ns)), +v: M.Val, -log: List<&2, Nat>) -> V.Ran.From(ds, ns, l, {B("v")}, M.Val.force(n, tb, v, log)):
  run_pars(n, ds, ns, l, tb, ag, ap, {B("v")}, M.Mode.ret{{v}}, Nil{{}}, log, val_of(ds, ns, l, {B("v")}, v, Nil{{}}, Th.Pars.refl{{{{==}}}}))
""")

emit("""
# Open
# ----
#
# log_grows: not started.
""")

open(PATH, "w").write(re.sub(r"\n{3,}", "\n\n", "\n".join(out)).rstrip("\n") + "\n")

# Writes src/Solver/Terms/proofs/sound.bend whole: Forces for V.Val.Scoped, Parts from the two
# binder equations, and same_sound.
import re
PATH = "/home/user/bend-bootstrap/src/Solver/Terms/proofs/sound.bend"
from gen_scoped import VAL, HEAD, VPAT, pat, exp
out = []
def emit(s): out.append(s.rstrip("\n") + "\n")
U = "Unit{}"
SC = "Sc(ns)"
def VS(v, l="l"): return f"V.Val.Scoped(ns, {l}, {v})"
def ES(v, l="l"): return f"V.Env.Scoped(ns, {l}, {v})"
def B(v): return f"V.Val.back(ns, l, {v})"
def TS(t): return f"Cv.Todo.Scoped({SC}, {t})"
def TC(t): return f"Cv.Todo.Conv(ds, ns, {t})"
def DONE(a, b, rest="rest"): return f"Cv.Done(ds, ns, l, {a}, {b}, {rest})"
def CONV(a, b): return f"Th.Conv<ds, {B(a)}, {B(b)}>"
def RG(g, xs): return f"M.Val.Rigid{{{g}, {xs}}}"
NIL = "Nil{}"
TD = "~ds: List<&2, Bk.Def>, ~ns: Sh.Names"
def PAIR(a, b, l="l"): return f"C.Todo.pair{{{l}, {a}, {b}}}"
def LZ(t, env): return f"M.Val.Lazy{{{t}, {env}}}"
def LZ1(t, env): return LZ(t, f"Con{{C.Val.var(l), {env}}}")
def LZ2(t, env): return LZ(t, f"Con{{C.Val.var(1n+l), Con{{C.Val.var(l), {env}}}}}")
def CONS(*xs): return xs[0] if len(xs) == 1 else f"Con{{{xs[0]}, {CONS(*xs[1:])}}}"
def UE(env, se, l="l"): return f"up_env(ns, {l}, {env}, {se})"

emit(f"""import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/par.bend as P
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../impl.bend as T
import ../show.bend as Sh
import ../meaning.bend as Mn
import ../machine.bend as M
import ../values.bend as V
import ../conv.bend as C
import ./subst.bend as Sp
import ./machine.bend as Mp
import ./scoped.bend as Ss
import ./conv.bend as Cv

# Conversion is sound for well scoped values
# ==========================================
#
# same_sound: when C.Val.same says yes for two well scoped values, their terms convert in the
# theory. It is Cv.same_conv with its invariant as V.Val.Scoped, its hypothesis on forcing
# proven (forces) and its hypothesis on the parts proven (parts) from two equations of the
# kernel's substitution, Bind1 and Bind2, which it takes as hypotheses. ./bind.bend proves
# both, and has the two theorems with no such hypothesis.

# Statements
# ----------

# the invariant of Cv.same_conv: a value is well scoped
def Sc(ns: Sh.Names) -> Nat -> M.Val -> Type:
  l => v => V.Val.Scoped(ns, l, v)

# the body f of a binder of a well scoped value, on the new variable and one level up, is the
# body as the term of the value has it
def Bind1(ns: Sh.Names) -> Type:
  @l: Nat -> @f: T.Tm -> @env: List<&2, M.Val> -> V.Tm.Closed(ns, f, 1n+V.Env.len(env)) -> {ES('env')} -> {{V.Val.back(ns, 1n+l, {LZ1('f', 'env')}) == V.Tm.close(ns, l, f, env, 1n) : Bk.Term}}

# the same for the motive of a rewrite, on its two new variables
def Bind2(ns: Sh.Names) -> Type:
  @l: Nat -> @f: T.Tm -> @env: List<&2, M.Val> -> V.Tm.Closed(ns, f, 2n+V.Env.len(env)) -> {ES('env')} -> {{V.Val.back(ns, 2n+l, {LZ2('f', 'env')}) == V.Tm.close(ns, l, f, env, 2n) : Bk.Term}}

# Forcing
# -------

# as many of a hypothesis as asked
def many(~P: Type, ~x: P, n: Nat) -> V.Many(n, P):
  match n:
    case 0n:
      {U}
    case 1n+m:
      (x, many(P, x, m))

# what Mp.force_pars and Ss.force_scoped give for a run is what Cv.Forces asks
def forced(-ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, -v: M.Val, r: M.Ran, x: V.Ran.From(ds, ns, l, {B('v')}, r), s: {VS('M.Ran.val(r)')}) -> Cv.Forced.if({SC}, C.Val.is_stop(M.Ran.val(r)), ds, ns, l, v, M.Ran.val(r)):
  match r:
    case M.Ran{{w, lg}}:
      match w:
        case M.Val.Stop{{}}:
          {U}""")
for name, fields in VAL:
    if name != "Stop": emit(f"        case {exp('M.Val.', name, fields, 'a')}:\n          (x, s)")
AG, AP = "V.Table.Agrees(ds, ns, tb)", "V.Names.Apart(ns)"
emit(f"""
# FORCES: forcing reaches its result by steps of the theory, and keeps values well scoped
def forces({TD}, ~tb: M.Table<T.Tm>, ~ag: {AG}, ~ap: {AP}) -> Cv.Forces({SC}, ds, ns, tb):
  m0 => l0 => v0 => log0 => sv => (+m = m0; +l = l0; +v = v0; +log = log0; forced(ds, ns, l, v, M.Val.force(m, tb, v, log), Mp.force_pars(m, ds, ns, l, tb, many({AG}, ag, m), many({AP}, ap, m), v, log), Ss.force_scoped(m, ds, ns, l, tb, many({AG}, ag, m), v, log, sv)))

# One level up
# ------------

def lt_self(l: Nat) -> {{Nat.is_lt(l, 1n+l) == True{{}} : Bool}}:
  match l:
    case 0n:
      {{==}}
    case 1n+p:
      lt_self(p)

# values that are well scoped under l binders are well scoped under one more
def up_env(-ns: Sh.Names, +l: Nat, vs: List<&2, M.Val>, s: {ES('vs')}) -> {ES('vs', '1n+l')}:
  match vs:
    case Nil{{}}:
      {U}""")
def PLUS(p): return re.sub(r"\b([A-Za-z]\w*)\b(?![.{])", r"+\1", p)
def UV(x, sx): return f"Ss.head_scoped(ns, 1n+l, {x}, rest, up_env(ns, l, Con{{{x}, rest}}, Ss.con_scoped(ns, l, {x}, rest, {sx}, sr)))"
UPS = [("(e, sr)", "K.lt.succ(i, l, e)"), ("(_, sr)", U), ("(_, sr)", U), ("(sf, sr)", UV("f", "sf")),
    ("((se, (cP, (cf, senv))), sr)", f"({UV('e', 'se')}, (cP, (cf, {UE('env', 'senv')})))"),
    ("((sx, ssp), sr)", f"({UV('x', 'sx')}, {UV('M.Val.Rigid{h, sp}', 'ssp')})"),
    ("((cf, senv), sr)", f"(cf, {UE('env', 'senv')})"), ("((cf, senv), sr)", f"(cf, {UE('env', 'senv')})"),
    ("((ch, (cm, senv)), sr)", f"(ch, (cm, {UE('env', 'senv')}))"), ("(_, sr)", U), ("(sq, sr)", UV("q", "sq")),
    ("((sa, sb), sr)", f"({UV('a', 'sa')}, {UV('b', 'sb')})"),
    ("((sA, (cB, senv)), sr)", f"({UV('A', 'sA')}, (cB, {UE('env', 'senv')}))"), ("((sA, (cB, senv)), sr)", f"({UV('A', 'sA')}, (cB, {UE('env', 'senv')}))"),
    ("((sa, sb), sr)", f"({UV('a', 'sa')}, {UV('b', 'sb')})"), ("(_, sr)", U), ("(_, sr)", U),
    ("((sa, (sb, sA)), sr)", f"({UV('a', 'sa')}, ({UV('b', 'sb')}, {UV('A', 'sA')}))"), ("(_, sr)", U),
    ("((ct, senv), sr)", f"(ct, {UE('env', 'senv')})"), ("(_, sr)", U)]
for p, (ep, x) in zip(VPAT, UPS):
    emit(f"    case Con{{{PLUS(p)}, +rest}}:\n      match s:\n        case {ep[:-3]}+sr):\n          ({x}, {UE('rest', 'sr')})")

HP = [exp("M.Head.", n, f, "") for n, f in HEAD]
emit(f"""
# Parts
# -----

def if_scoped(-ns: Sh.Names, c: Bool, -pairs: List<&2, C.Todo>, -rest: List<&2, C.Todo>, s: {TS('pairs')}) -> {TS('C.Todo.if(c, pairs, rest)')}:
  match c:
    case True{{}}:
      s
    case False{{}}:
      {U}

# the pairs of a C.Todo.if convert only when its test passed: then what they give
def if_done(-ds: List<&2, Bk.Def>, -ns: Sh.Names, -G: Type, c: Bool, -pairs: List<&2, C.Todo>, -rest: List<&2, C.Todo>, x: {TC('C.Todo.if(c, pairs, rest)')}, k: {{c == True{{}} : Bool}} -> {TC('pairs')} -> G) -> G:
  match c:
    case True{{}}:
      k({{==}}, x)
    case False{{}}:
      Empty.absurd(G, x)

def labels_one(+ks: List<&2, T.Label>, +js: List<&2, T.Label>, +h: {{C.Labels.is_eq(ks, js) == True{{}} : Bool}}) -> {{ks == js : List<&2, T.Label>}}:
  match ks js:
    case Nil{{}} Nil{{}}:
      {{==}}
    case Nil{{}} Con{{j, jt}}:
      K.ff({{Nil{{}} == Con{{j, jt}} : List<&2, T.Label>}}, h)
    case Con{{k, kt}} Nil{{}}:
      K.ff({{Con{{k, kt}} == Nil{{}} : List<&2, T.Label>}}, h)
    case Con{{+k, +kt}} Con{{+j, +jt}}:
      %labels_one(kt, jt, K.and.r(T.Label.is_eq(k, j), C.Labels.is_eq(kt, jt), h)) : {{Con{{k, kt}} == Con{{j, _}} : List<&2, T.Label>}}
      %Sp.label_same(k, j, K.and.l(T.Label.is_eq(k, j), C.Labels.is_eq(kt, jt), h)) : {{Con{{k, kt}} == Con{{_, kt}} : List<&2, T.Label>}}
      {{==}}

def enu_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +ks: List<&2, T.Label>, +js: List<&2, T.Label>, +e: {{C.Labels.is_eq(ks, js) == True{{}} : Bool}}) -> {CONV('M.Val.Enu{ks}', 'M.Val.Enu{js}')}:
  %labels_one(ks, js, e) : {CONV('M.Val.Enu{ks}', 'M.Val.Enu{_}')}
  P.conv_refl(ds, {B('M.Val.Enu{ks}')})

# the head of a well scoped call
def head_of(-ns: Sh.Names, -l: Nat, xs: List<&2, M.Arg>, g: M.Head, s: {VS(RG('g', 'xs'))}) -> {VS(RG('g', NIL))}:
  match xs g:""")
for h in HP:
    emit(f"    case Nil{{}} {h}:\n      s")
    emit(f"    case Con{{M.Arg{{q, x}}, rest}} {h}:\n      match s:\n        case ((sx, sr), _):\n          head_of(ns, l, rest, {h}, sr)")
emit(f"""
# the arguments of a well scoped call
def spine_args(-ns: Sh.Names, -l: Nat, xs: List<&2, M.Arg>, g: M.Head, s: {VS(RG('g', 'xs'))}) -> V.Args.Scoped(ns, l, xs):
  match xs g:""")
for h in HP:
    emit(f"    case Nil{{}} {h}:\n      {U}")
    emit(f"    case Con{{M.Arg{{q, x}}, rest}} {h}:\n      match s:\n        case ((sx, sr), _):\n          (sx, spine_args(ns, l, rest, {h}, sr))")
SPN = lambda xs, ys: f"C.Todo.spine(l, {xs}, {ys}, rest)"
SPAIRS = CONS(PAIR("x", "y"), SPN("xt", "yt"))
emit(f"""
def spine_scoped(-ns: Sh.Names, -l: Nat, xs: List<&2, M.Arg>, ys: List<&2, M.Arg>, -rest: List<&2, C.Todo>, ax: V.Args.Scoped(ns, l, xs), ay: V.Args.Scoped(ns, l, ys), sr: {TS('rest')}) -> {TS(SPN('xs', 'ys'))}:
  match xs ys:
    case Nil{{}} Nil{{}}:
      sr
    case Nil{{}} Con{{y, yt}}:
      {U}
    case Con{{x, xt}} Nil{{}}:
      {U}
    case Con{{M.Arg{{q, x}}, xt}} Con{{M.Arg{{p, y}}, yt}}:
      match ax:
        case (sx, axt):
          match ay:
            case (sy, ayt):
              if_scoped(ns, Th.Quan.is_eq(q, p), {SPAIRS}, rest, (sx, (sy, spine_scoped(ns, l, xt, yt, rest, axt, ayt, sr))))

def spine_pair(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +g: M.Head, +h: M.Head, +q: Bk.Quan, +p: Bk.Quan, +x: M.Val, +y: M.Val, +xt: List<&2, M.Arg>, +yt: List<&2, M.Arg>, -rest: List<&2, C.Todo>, e: {{Th.Quan.is_eq(q, p) == True{{}} : Bool}}, cxy: {CONV('x', 'y')}, d: {DONE(RG('g', 'xt'), RG('h', 'yt'))}) -> {DONE(RG('g', 'Con{M.Arg{q, x}, xt}'), RG('h', 'Con{M.Arg{p, y}, yt}'))}:
  match d:
    case (cf, cr):
      (Cv.app_conv(ds, ns, l, g, h, q, p, x, y, xt, yt, e, cxy, cf), cr)

def spine_step(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +g: M.Head, +h: M.Head, +q: Bk.Quan, +p: Bk.Quan, +x: M.Val, +y: M.Val, +xt: List<&2, M.Arg>, +yt: List<&2, M.Arg>, -rest: List<&2, C.Todo>, e: {{Th.Quan.is_eq(q, p) == True{{}} : Bool}}, cp: {TC(SPAIRS)}, k: {TC(SPN('xt', 'yt'))} -> {DONE(RG('g', 'xt'), RG('h', 'yt'))}) -> {DONE(RG('g', 'Con{M.Arg{q, x}, xt}'), RG('h', 'Con{M.Arg{p, y}, yt}'))}:
  match cp:
    case (cxy, ct):
      spine_pair(ds, ns, l, g, h, q, p, x, y, xt, yt, rest, e, cxy, k(ct))

# when the pairs of two spines convert, and the two heads, the two calls convert
def spine_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, xs: List<&2, M.Arg>, ys: List<&2, M.Arg>, +g: M.Head, +h: M.Head, -rest: List<&2, C.Todo>, cf: {CONV(RG('g', NIL), RG('h', NIL))}, c: {TC(SPN('xs', 'ys'))}) -> {DONE(RG('g', 'xs'), RG('h', 'ys'))}:
  match xs ys:
    case Nil{{}} Nil{{}}:
      (cf, c)
    case Nil{{}} Con{{y, yt}}:
      Empty.absurd({DONE(RG('g', NIL), RG('h', 'Con{y, yt}'))}, c)
    case Con{{x, xt}} Nil{{}}:
      Empty.absurd({DONE(RG('g', 'Con{x, xt}'), RG('h', NIL))}, c)
    case Con{{M.Arg{{+q, +x}}, +xt}} Con{{M.Arg{{+p, +y}}, +yt}}:
      if_done(ds, ns, {DONE(RG('g', 'Con{M.Arg{q, x}, xt}'), RG('h', 'Con{M.Arg{p, y}, yt}'))}, Th.Quan.is_eq(q, p), {SPAIRS}, rest, c, e => cp => spine_step(ds, ns, l, g, h, q, p, x, y, xt, yt, rest, e, cp, ct => spine_conv(ds, ns, l, xt, yt, g, h, rest, cf, ct)))
""")
# heads
HD = lambda a, b: f"C.Todo.heads(l, {a}, {b}, R)"
def S2(c, se, env): return f"(({c}, (lt_self(1n+l), (K.lt.succ(l, 1n+l, lt_self(l)), {UE(env, UE(env, se), '1n+l')}))), {U})"
emit(f"""def heads_scoped(-ns: Sh.Names, +l: Nat, g: M.Head, h: M.Head, -R: List<&2, C.Todo>, sg: {VS(RG('g', NIL))}, sh: {VS(RG('h', NIL))}, sR: {TS('R')}) -> {TS(HD('g', 'h'))}:
  match g h:""")
HSAME = {"Var": "Nat.is_eq(ai, bi)", "Def": "Nat.is_eq(ad, bd)", "Out": "Nm.Name.same(aj, bj)"}
RWP = lambda t: f"(({t}se, (+{t}cP, (+{t}cf, +{t}senv))), _)"
for an, af in HEAD:
    for bn, bf in HEAD:
        emit(f"    case {pat('M.Head.', an, af, 'a')} {pat('M.Head.', bn, bf, 'b')}:")
        if an != bn: emit(f"      {U}")
        elif an in HSAME: emit(f"      if_scoped(ns, {HSAME[an]}, R, R, sR)")
        elif an == "Cut": emit(f"      match sg:\n        case (sf, _):\n          match sh:\n            case (sf2, _):\n              (sf, (sf2, sR))")
        else: emit(f"      match sg:\n        case {RWP('a')}:\n          match sh:\n            case {RWP('b')}:\n              (ase, (bse, ({S2('acP', 'asenv', 'aenv')}, ({S2('bcP', 'bsenv', 'benv')}, (((acf, asenv), {U}), (((bcf, bsenv), {U}), sR))))))")
emit(f"""
# when the pairs of two heads convert, the two heads convert
def heads_conv({TD}, ~b2: Bind2(ns), +l: Nat, g: M.Head, h: M.Head, -R: List<&2, C.Todo>, sg: {VS(RG('g', NIL))}, sh: {VS(RG('h', NIL))}, c: {TC(HD('g', 'h'))}) -> {DONE(RG('g', NIL), RG('h', NIL), 'R')}:
  match g h:""")
HCONV = {"Var": "Cv.var_conv(ds, ns, l, ai, bi, e)", "Def": "Cv.def_conv(ds, ns, l, ad, bd, e)", "Out": "Cv.out_conv(ds, ns, l, aj, bj, e)"}
for an, af in HEAD:
    for bn, bf in HEAD:
        ae, be = exp('M.Head.', an, af, 'a'), exp('M.Head.', bn, bf, 'b')
        D = DONE(RG(ae, NIL), RG(be, NIL), 'R')
        emit(f"    case {pat('M.Head.', an, af, 'a')} {pat('M.Head.', bn, bf, 'b')}:")
        if an != bn: emit(f"      Empty.absurd({D}, c)")
        elif an in HSAME: emit(f"      if_done(ds, ns, {D}, {HSAME[an]}, R, R, c, e => cr => ({HCONV[an]}, cr))")
        elif an == "Cut": emit(f"      match c:\n        case (c1, cr):\n          (Cv.cut_conv(ds, ns, l, af, bf, c1), cr)")
        else: emit(f"      match sg:\n        case ((_, (acP, (_, asenv))), _):\n          match sh:\n            case ((_, (bcP, (_, bsenv))), _):\n              Cv.rwt_done(ds, ns, l, ae, aP, af, aenv, be, bP, bf, benv, R, b2(l, aP, aenv, acP, asenv), b2(l, bP, benv, bcP, bsenv), c)")
SP = "C.Todo.spine(l, xs, ys, rest)"
emit(f"""
def rigid_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +g: M.Head, +h: M.Head, xs: List<&2, M.Arg>, ys: List<&2, M.Arg>, -rest: List<&2, C.Todo>, r: {DONE(RG('g', NIL), RG('h', NIL), SP)}) -> {DONE(RG('g', 'xs'), RG('h', 'ys'))}:
  match r:
    case (cf, cs):
      spine_conv(ds, ns, l, xs, ys, g, h, rest, cf, cs)

# PARTS: the parts that C.Todo.parts gives for two well scoped weak heads are well scoped,
# and when they convert, the two heads convert
def parts_sound({TD}, ~b1: Bind1(ns), ~b2: Bind2(ns), +l: Nat, a: M.Val, b: M.Val, -rest: List<&2, C.Todo>, +sa: {VS('a')}, +sb: {VS('b')}, sr: {TS('rest')}) -> Cv.Step({SC}, ds, ns, l, a, b, rest, C.Todo.parts(l, a, b, rest)):
  match a b:""")
def S1(c, se, env): return f"(({c}, (lt_self(l), {UE(env, se)})), {U})"
def LZS(c, se): return f"(({c}, {se}), {U})"
def IFS(cond, pairs, s): return f"if_scoped(ns, {cond}, {pairs}, rest, {s})"
def IFD(D, cond, pairs, k): return f"c => if_done(ds, ns, {D}, {cond}, {pairs}, rest, c, {k})"
def same(name, D):
    # the patterns of sa and sb (None: no match), the scoped part, the conversion
    if name == "Rigid":
        ha, hb = "head_of(ns, l, asp, ah, sa)", "head_of(ns, l, bsp, bh, sb)"
        sp = "C.Todo.spine(l, asp, bsp, rest)"
        return None, f"heads_scoped(ns, l, ah, bh, {sp}, {ha}, {hb}, spine_scoped(ns, l, asp, bsp, rest, spine_args(ns, l, asp, ah, sa), spine_args(ns, l, bsp, bh, sb), sr))", f"c => rigid_done(ds, ns, l, ah, bh, asp, bsp, rest, heads_conv(ds, ns, b2, l, ah, bh, {sp}, {ha}, {hb}, c))"
    if name == "Lam":
        cond, pairs = "Th.Quan.is_eq(Th.Quan.lin(aq), Th.Quan.lin(bq))", CONS(PAIR(LZ1("af", "aenv"), LZ1("bf", "benv"), "1n+l"), "rest")
        return "((+c{0}, +se{0}), _)", IFS(cond, pairs, f"({S1('ca', 'sea', 'aenv')}, ({S1('cb', 'seb', 'benv')}, sr))"), IFD(D, cond, pairs, "e => cp => Cv.lam_done(ds, ns, l, aq, af, aenv, bq, bf, benv, rest, e, b1(l, af, aenv, ca, sea), b1(l, bf, benv, cb, seb), cp)")
    if name == "Prj":
        return None, "(sa, (sb, sr))", "c => Cv.prj_done(ds, ns, l, ah, aenv, bh, benv, rest, c)"
    if name == "Mat":
        cond, pairs = "T.Label.is_eq(aj, bj)", CONS(PAIR(LZ("ah", "aenv"), LZ("bh", "benv")), PAIR(LZ("am", "aenv"), LZ("bm", "benv")), "rest")
        return "((ch{0}, (cm{0}, +se{0})), _)", IFS(cond, pairs, f"({LZS('cha', 'sea')}, ({LZS('chb', 'seb')}, ({LZS('cma', 'sea')}, ({LZS('cmb', 'seb')}, sr))))"), IFD(D, cond, pairs, "e => cp => Cv.mat_done(ds, ns, l, aj, ah, am, aenv, bj, bh, bm, benv, rest, e, cp)")
    if name in ("Efq", "Rfl"):
        return None, "sr", f"c => (P.conv_refl(ds, Bk.Term.{name}{{}}), c)"
    if name == "Typ":
        return "(sq{0}, _)", "(sqa, (sqb, sr))", "c => Cv.typ_done(ds, ns, l, aq, bq, rest, c)"
    if name == "Min":
        return "((sx{0}, sy{0}), _)", "(sxa, (sxb, (sya, (syb, sr))))", "c => Cv.min_done(ds, ns, l, aa, ab, ba, bb, rest, c)"
    if name in ("All", "Sig"):
        cond, pairs = "Th.Quan.is_eq(aq, bq)", CONS(PAIR("aA", "bA"), PAIR(LZ1("aB", "aenv"), LZ1("bB", "benv"), "1n+l"), "rest")
        return "((sA{0}, (+c{0}, +se{0})), _)", IFS(cond, pairs, f"(sAa, (sAb, ({S1('ca', 'sea', 'aenv')}, ({S1('cb', 'seb', 'benv')}, sr))))"), IFD(D, cond, pairs, f"e => cp => Cv.{name.lower()}_done(ds, ns, l, aq, aA, aB, aenv, bq, bA, bB, benv, rest, e, b1(l, aB, aenv, ca, sea), b1(l, bB, benv, cb, seb), cp)")
    if name == "Tup":
        cond, pairs = "Th.Quan.is_eq(aq, bq)", CONS(PAIR("aa", "ba"), PAIR("ab", "bb"), "rest")
        return "((sx{0}, sy{0}), _)", IFS(cond, pairs, "(sxa, (sxb, (sya, (syb, sr))))"), IFD(D, cond, pairs, "e => cp => Cv.tup_done(ds, ns, l, aq, aa, ab, bq, ba, bb, rest, e, cp)")
    if name == "Enu":
        cond = "C.Labels.is_eq(aks, bks)"
        return None, IFS(cond, "rest", "sr"), IFD(D, cond, "rest", "e => cr => (enu_conv(ds, ns, l, aks, bks, e), cr)")
    if name == "Lab":
        cond = "T.Label.is_eq(aj, bj)"
        return None, IFS(cond, "rest", "sr"), IFD(D, cond, "rest", "e => cr => (Cv.lab_conv(ds, ns, l, aj, bj, e), cr)")
    if name == "Eql":
        return "((sx{0}, (sy{0}, sA{0})), _)", "(sxa, (sxb, (sya, (syb, (sAa, (sAb, sr))))))", "c => Cv.eql_done(ds, ns, l, aa, ab, aA, ba, bb, bA, rest, c)"
    return None
for an, af in VAL:
    for bn, bf in VAL:
        D = DONE(exp('M.Val.', an, af, 'a'), exp('M.Val.', bn, bf, 'b'))
        emit(f"    case {pat('M.Val.', an, af, 'a')} {pat('M.Val.', bn, bf, 'b')}:")
        r = same(an, D) if an == bn else None
        if r is None: emit(f"      ({U}, c => Empty.absurd({D}, c))")
        elif r[0] is None: emit(f"      ({r[1]}, {r[2]})")
        else: emit(f"      match sa:\n        case {r[0].format('a')}:\n          match sb:\n            case {r[0].format('b')}:\n              ({r[1]}, {r[2]})")
emit(f"""
def parts({TD}, ~b1: Bind1(ns), ~b2: Bind2(ns)) -> Cv.Parts({SC}, ds, ns):
  l => a => b => rest => sa => sb => sr => parts_sound(ds, ns, b1, b2, l, a, b, rest, sa, sb, sr)

# THE THEOREM. When C.Val.same says yes for two values that are well scoped under l binders,
# their terms convert in the theory of the book ds: for a table that agrees with the book,
# names that are apart, and the two binder equations
def same_sound({TD}, ~tb: M.Table<T.Tm>, ~ag: {AG}, ~ap: {AP}, ~b1: Bind1(ns), ~b2: Bind2(ns), +m: Nat, +l: Nat, +a: M.Val, +b: M.Val, +log: List<&2, Nat>, sa: {VS('a')}, sb: {VS('b')}, e: {{Cv.Got.yes(C.Val.same(m, tb, l, a, b, log)) == True{{}} : Bool}}) -> {CONV('a', 'b')}:
  Cv.same_conv(ds, {SC}, ns, tb, forces(ds, ns, tb, ag, ap), parts(ds, ns, b1, b2), m, l, a, b, log, sa, sb, e)
""")
import peel_part
peel_part.part(emit, B, VS, SC, U)
open(PATH, "w").write(re.sub(r"\n{3,}", "\n\n", "\n".join(out)).rstrip("\n") + "\n")

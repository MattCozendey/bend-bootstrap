import Base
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
# kernel's substitution, which are the hypotheses that are left: Bind1 and Bind2. See Open.

# Statements
# ----------

# the invariant of Cv.same_conv: a value is well scoped
def Sc(ns: Sh.Names) -> Nat -> M.Val -> Type:
  l => v => V.Val.Scoped(ns, l, v)

# the body f of a binder of a well scoped value, on the new variable and one level up, is the
# body as the term of the value has it
def Bind1(ns: Sh.Names) -> Type:
  @l: Nat -> @f: T.Tm -> @env: List<&2, M.Val> -> V.Tm.Closed(ns, f, 1n+V.Env.len(env)) -> V.Env.Scoped(ns, l, env) -> {V.Val.back(ns, 1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}) == V.Tm.close(ns, l, f, env, 1n) : Bk.Term}

# the same for the motive of a rewrite, on its two new variables
def Bind2(ns: Sh.Names) -> Type:
  @l: Nat -> @f: T.Tm -> @env: List<&2, M.Val> -> V.Tm.Closed(ns, f, 2n+V.Env.len(env)) -> V.Env.Scoped(ns, l, env) -> {V.Val.back(ns, 2n+l, M.Val.Lazy{f, Con{C.Val.var(1n+l), Con{C.Val.var(l), env}}}) == V.Tm.close(ns, l, f, env, 2n) : Bk.Term}

# Forcing
# -------

# as many of a hypothesis as asked
def many(~P: Type, ~x: P, n: Nat) -> V.Many(n, P):
  match n:
    case 0n:
      Unit{}
    case 1n+m:
      (x, many(P, x, m))

# what Mp.force_pars and Ss.force_scoped give for a run is what Cv.Forces asks
def forced(-ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, -v: M.Val, r: M.Ran, x: V.Ran.From(ds, ns, l, V.Val.back(ns, l, v), r), s: V.Val.Scoped(ns, l, M.Ran.val(r))) -> Cv.Forced.if(Sc(ns), C.Val.is_stop(M.Ran.val(r)), ds, ns, l, v, M.Ran.val(r)):
  match r:
    case M.Ran{w, lg}:
      match w:
        case M.Val.Stop{}:
          Unit{}

        case M.Val.Rigid{ah, asp}:
          (x, s)

        case M.Val.Lam{aq, af, aenv}:
          (x, s)

        case M.Val.Prj{ah, aenv}:
          (x, s)

        case M.Val.Mat{aj, ah, am, aenv}:
          (x, s)

        case M.Val.Efq{}:
          (x, s)

        case M.Val.Typ{aq}:
          (x, s)

        case M.Val.Min{aa, ab}:
          (x, s)

        case M.Val.All{aq, aA, aB, aenv}:
          (x, s)

        case M.Val.Sig{aq, aA, aB, aenv}:
          (x, s)

        case M.Val.Tup{aq, aa, ab}:
          (x, s)

        case M.Val.Enu{aks}:
          (x, s)

        case M.Val.Lab{aj}:
          (x, s)

        case M.Val.Eql{aa, ab, aA}:
          (x, s)

        case M.Val.Rfl{}:
          (x, s)

        case M.Val.Lazy{at, aenv}:
          (x, s)

# FORCES: forcing reaches its result by steps of the theory, and keeps values well scoped
def forces(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~ag: V.Table.Agrees(ds, ns, tb), ~ap: V.Names.Apart(ns)) -> Cv.Forces(Sc(ns), ds, ns, tb):
  m0 => l0 => v0 => log0 => sv => (+m = m0; +l = l0; +v = v0; +log = log0; forced(ds, ns, l, v, M.Val.force(m, tb, v, log), Mp.force_pars(m, ds, ns, l, tb, many(V.Table.Agrees(ds, ns, tb), ag, m), many(V.Names.Apart(ns), ap, m), v, log), Ss.force_scoped(m, ds, ns, l, tb, many(V.Table.Agrees(ds, ns, tb), ag, m), v, log, sv)))

# One level up
# ------------

def lt_self(l: Nat) -> {Nat.is_lt(l, 1n+l) == True{} : Bool}:
  match l:
    case 0n:
      {==}
    case 1n+p:
      lt_self(p)

# values that are well scoped under l binders are well scoped under one more
def up_env(-ns: Sh.Names, +l: Nat, vs: List<&2, M.Val>, s: V.Env.Scoped(ns, l, vs)) -> V.Env.Scoped(ns, 1n+l, vs):
  match vs:
    case Nil{}:
      Unit{}

    case Con{M.Val.Rigid{M.Head.Var{+i}, Nil{}}, +rest}:
      match s:
        case (e, +sr):
          (K.lt.succ(i, l, e), up_env(ns, l, rest, sr))

    case Con{M.Val.Rigid{M.Head.Def{+d}, Nil{}}, +rest}:
      match s:
        case (_, +sr):
          (Unit{}, up_env(ns, l, rest, sr))

    case Con{M.Val.Rigid{M.Head.Out{+k}, Nil{}}, +rest}:
      match s:
        case (_, +sr):
          (Unit{}, up_env(ns, l, rest, sr))

    case Con{M.Val.Rigid{M.Head.Cut{+f}, Nil{}}, +rest}:
      match s:
        case (sf, +sr):
          (Ss.head_scoped(ns, 1n+l, f, rest, up_env(ns, l, Con{f, rest}, Ss.con_scoped(ns, l, f, rest, sf, sr))), up_env(ns, l, rest, sr))

    case Con{M.Val.Rigid{M.Head.Rwt{+e, +P, +f, +env}, Nil{}}, +rest}:
      match s:
        case ((se, (cP, (cf, senv))), +sr):
          ((Ss.head_scoped(ns, 1n+l, e, rest, up_env(ns, l, Con{e, rest}, Ss.con_scoped(ns, l, e, rest, se, sr))), (cP, (cf, up_env(ns, l, env, senv)))), up_env(ns, l, rest, sr))

    case Con{M.Val.Rigid{+h, Con{M.Arg{+q, +x}, +sp}}, +rest}:
      match s:
        case ((sx, ssp), +sr):
          ((Ss.head_scoped(ns, 1n+l, x, rest, up_env(ns, l, Con{x, rest}, Ss.con_scoped(ns, l, x, rest, sx, sr))), Ss.head_scoped(ns, 1n+l, M.Val.Rigid{h, sp}, rest, up_env(ns, l, Con{M.Val.Rigid{h, sp}, rest}, Ss.con_scoped(ns, l, M.Val.Rigid{h, sp}, rest, ssp, sr)))), up_env(ns, l, rest, sr))

    case Con{M.Val.Lam{+q, +f, +env}, +rest}:
      match s:
        case ((cf, senv), +sr):
          ((cf, up_env(ns, l, env, senv)), up_env(ns, l, rest, sr))

    case Con{M.Val.Prj{+h, +env}, +rest}:
      match s:
        case ((cf, senv), +sr):
          ((cf, up_env(ns, l, env, senv)), up_env(ns, l, rest, sr))

    case Con{M.Val.Mat{+k, +h, +m, +env}, +rest}:
      match s:
        case ((ch, (cm, senv)), +sr):
          ((ch, (cm, up_env(ns, l, env, senv))), up_env(ns, l, rest, sr))

    case Con{M.Val.Efq{}, +rest}:
      match s:
        case (_, +sr):
          (Unit{}, up_env(ns, l, rest, sr))

    case Con{M.Val.Typ{+q}, +rest}:
      match s:
        case (sq, +sr):
          (Ss.head_scoped(ns, 1n+l, q, rest, up_env(ns, l, Con{q, rest}, Ss.con_scoped(ns, l, q, rest, sq, sr))), up_env(ns, l, rest, sr))

    case Con{M.Val.Min{+a, +b}, +rest}:
      match s:
        case ((sa, sb), +sr):
          ((Ss.head_scoped(ns, 1n+l, a, rest, up_env(ns, l, Con{a, rest}, Ss.con_scoped(ns, l, a, rest, sa, sr))), Ss.head_scoped(ns, 1n+l, b, rest, up_env(ns, l, Con{b, rest}, Ss.con_scoped(ns, l, b, rest, sb, sr)))), up_env(ns, l, rest, sr))

    case Con{M.Val.All{+q, +A, +B, +env}, +rest}:
      match s:
        case ((sA, (cB, senv)), +sr):
          ((Ss.head_scoped(ns, 1n+l, A, rest, up_env(ns, l, Con{A, rest}, Ss.con_scoped(ns, l, A, rest, sA, sr))), (cB, up_env(ns, l, env, senv))), up_env(ns, l, rest, sr))

    case Con{M.Val.Sig{+q, +A, +B, +env}, +rest}:
      match s:
        case ((sA, (cB, senv)), +sr):
          ((Ss.head_scoped(ns, 1n+l, A, rest, up_env(ns, l, Con{A, rest}, Ss.con_scoped(ns, l, A, rest, sA, sr))), (cB, up_env(ns, l, env, senv))), up_env(ns, l, rest, sr))

    case Con{M.Val.Tup{+q, +a, +b}, +rest}:
      match s:
        case ((sa, sb), +sr):
          ((Ss.head_scoped(ns, 1n+l, a, rest, up_env(ns, l, Con{a, rest}, Ss.con_scoped(ns, l, a, rest, sa, sr))), Ss.head_scoped(ns, 1n+l, b, rest, up_env(ns, l, Con{b, rest}, Ss.con_scoped(ns, l, b, rest, sb, sr)))), up_env(ns, l, rest, sr))

    case Con{M.Val.Enu{+ks}, +rest}:
      match s:
        case (_, +sr):
          (Unit{}, up_env(ns, l, rest, sr))

    case Con{M.Val.Lab{+k}, +rest}:
      match s:
        case (_, +sr):
          (Unit{}, up_env(ns, l, rest, sr))

    case Con{M.Val.Eql{+a, +b, +A}, +rest}:
      match s:
        case ((sa, (sb, sA)), +sr):
          ((Ss.head_scoped(ns, 1n+l, a, rest, up_env(ns, l, Con{a, rest}, Ss.con_scoped(ns, l, a, rest, sa, sr))), (Ss.head_scoped(ns, 1n+l, b, rest, up_env(ns, l, Con{b, rest}, Ss.con_scoped(ns, l, b, rest, sb, sr))), Ss.head_scoped(ns, 1n+l, A, rest, up_env(ns, l, Con{A, rest}, Ss.con_scoped(ns, l, A, rest, sA, sr))))), up_env(ns, l, rest, sr))

    case Con{M.Val.Rfl{}, +rest}:
      match s:
        case (_, +sr):
          (Unit{}, up_env(ns, l, rest, sr))

    case Con{M.Val.Lazy{+t, +env}, +rest}:
      match s:
        case ((ct, senv), +sr):
          ((ct, up_env(ns, l, env, senv)), up_env(ns, l, rest, sr))

    case Con{M.Val.Stop{}, +rest}:
      match s:
        case (_, +sr):
          (Unit{}, up_env(ns, l, rest, sr))

# Parts
# -----

def if_scoped(-ns: Sh.Names, c: Bool, -pairs: List<&2, C.Todo>, -rest: List<&2, C.Todo>, s: Cv.Todo.Scoped(Sc(ns), pairs)) -> Cv.Todo.Scoped(Sc(ns), C.Todo.if(c, pairs, rest)):
  match c:
    case True{}:
      s
    case False{}:
      Unit{}

# the pairs of a C.Todo.if convert only when its test passed: then what they give
def if_done(-ds: List<&2, Bk.Def>, -ns: Sh.Names, -G: Type, c: Bool, -pairs: List<&2, C.Todo>, -rest: List<&2, C.Todo>, x: Cv.Todo.Conv(ds, ns, C.Todo.if(c, pairs, rest)), k: {c == True{} : Bool} -> Cv.Todo.Conv(ds, ns, pairs) -> G) -> G:
  match c:
    case True{}:
      k({==}, x)
    case False{}:
      Empty.absurd(G, x)

def labels_one(+ks: List<&2, T.Label>, +js: List<&2, T.Label>, +h: {C.Labels.is_eq(ks, js) == True{} : Bool}) -> {ks == js : List<&2, T.Label>}:
  match ks js:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{j, jt}:
      K.ff({Nil{} == Con{j, jt} : List<&2, T.Label>}, h)
    case Con{k, kt} Nil{}:
      K.ff({Con{k, kt} == Nil{} : List<&2, T.Label>}, h)
    case Con{+k, +kt} Con{+j, +jt}:
      %labels_one(kt, jt, K.and.r(T.Label.is_eq(k, j), C.Labels.is_eq(kt, jt), h)) : {Con{k, kt} == Con{j, _} : List<&2, T.Label>}
      %Sp.label_same(k, j, K.and.l(T.Label.is_eq(k, j), C.Labels.is_eq(kt, jt), h)) : {Con{k, kt} == Con{_, kt} : List<&2, T.Label>}
      {==}

def enu_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +ks: List<&2, T.Label>, +js: List<&2, T.Label>, +e: {C.Labels.is_eq(ks, js) == True{} : Bool}) -> Th.Conv<ds, V.Val.back(ns, l, M.Val.Enu{ks}), V.Val.back(ns, l, M.Val.Enu{js})>:
  %labels_one(ks, js, e) : Th.Conv<ds, V.Val.back(ns, l, M.Val.Enu{ks}), V.Val.back(ns, l, M.Val.Enu{_})>
  P.conv_refl(ds, V.Val.back(ns, l, M.Val.Enu{ks}))

# the head of a well scoped call
def head_of(-ns: Sh.Names, -l: Nat, xs: List<&2, M.Arg>, g: M.Head, s: V.Val.Scoped(ns, l, M.Val.Rigid{g, xs})) -> V.Val.Scoped(ns, l, M.Val.Rigid{g, Nil{}}):
  match xs g:

    case Nil{} M.Head.Var{i}:
      s

    case Con{M.Arg{q, x}, rest} M.Head.Var{i}:
      match s:
        case ((sx, sr), _):
          head_of(ns, l, rest, M.Head.Var{i}, sr)

    case Nil{} M.Head.Def{d}:
      s

    case Con{M.Arg{q, x}, rest} M.Head.Def{d}:
      match s:
        case ((sx, sr), _):
          head_of(ns, l, rest, M.Head.Def{d}, sr)

    case Nil{} M.Head.Out{j}:
      s

    case Con{M.Arg{q, x}, rest} M.Head.Out{j}:
      match s:
        case ((sx, sr), _):
          head_of(ns, l, rest, M.Head.Out{j}, sr)

    case Nil{} M.Head.Cut{f}:
      s

    case Con{M.Arg{q, x}, rest} M.Head.Cut{f}:
      match s:
        case ((sx, sr), _):
          head_of(ns, l, rest, M.Head.Cut{f}, sr)

    case Nil{} M.Head.Rwt{e, P, f, env}:
      s

    case Con{M.Arg{q, x}, rest} M.Head.Rwt{e, P, f, env}:
      match s:
        case ((sx, sr), _):
          head_of(ns, l, rest, M.Head.Rwt{e, P, f, env}, sr)

# the arguments of a well scoped call
def spine_args(-ns: Sh.Names, -l: Nat, xs: List<&2, M.Arg>, g: M.Head, s: V.Val.Scoped(ns, l, M.Val.Rigid{g, xs})) -> V.Args.Scoped(ns, l, xs):
  match xs g:

    case Nil{} M.Head.Var{i}:
      Unit{}

    case Con{M.Arg{q, x}, rest} M.Head.Var{i}:
      match s:
        case ((sx, sr), _):
          (sx, spine_args(ns, l, rest, M.Head.Var{i}, sr))

    case Nil{} M.Head.Def{d}:
      Unit{}

    case Con{M.Arg{q, x}, rest} M.Head.Def{d}:
      match s:
        case ((sx, sr), _):
          (sx, spine_args(ns, l, rest, M.Head.Def{d}, sr))

    case Nil{} M.Head.Out{j}:
      Unit{}

    case Con{M.Arg{q, x}, rest} M.Head.Out{j}:
      match s:
        case ((sx, sr), _):
          (sx, spine_args(ns, l, rest, M.Head.Out{j}, sr))

    case Nil{} M.Head.Cut{f}:
      Unit{}

    case Con{M.Arg{q, x}, rest} M.Head.Cut{f}:
      match s:
        case ((sx, sr), _):
          (sx, spine_args(ns, l, rest, M.Head.Cut{f}, sr))

    case Nil{} M.Head.Rwt{e, P, f, env}:
      Unit{}

    case Con{M.Arg{q, x}, rest} M.Head.Rwt{e, P, f, env}:
      match s:
        case ((sx, sr), _):
          (sx, spine_args(ns, l, rest, M.Head.Rwt{e, P, f, env}, sr))

def spine_scoped(-ns: Sh.Names, -l: Nat, xs: List<&2, M.Arg>, ys: List<&2, M.Arg>, -rest: List<&2, C.Todo>, ax: V.Args.Scoped(ns, l, xs), ay: V.Args.Scoped(ns, l, ys), sr: Cv.Todo.Scoped(Sc(ns), rest)) -> Cv.Todo.Scoped(Sc(ns), C.Todo.spine(l, xs, ys, rest)):
  match xs ys:
    case Nil{} Nil{}:
      sr
    case Nil{} Con{y, yt}:
      Unit{}
    case Con{x, xt} Nil{}:
      Unit{}
    case Con{M.Arg{q, x}, xt} Con{M.Arg{p, y}, yt}:
      match ax:
        case (sx, axt):
          match ay:
            case (sy, ayt):
              if_scoped(ns, Th.Quan.is_eq(q, p), Con{C.Todo.pair{l, x, y}, C.Todo.spine(l, xt, yt, rest)}, rest, (sx, (sy, spine_scoped(ns, l, xt, yt, rest, axt, ayt, sr))))

def spine_pair(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +g: M.Head, +h: M.Head, +q: Bk.Quan, +p: Bk.Quan, +x: M.Val, +y: M.Val, +xt: List<&2, M.Arg>, +yt: List<&2, M.Arg>, -rest: List<&2, C.Todo>, e: {Th.Quan.is_eq(q, p) == True{} : Bool}, cxy: Th.Conv<ds, V.Val.back(ns, l, x), V.Val.back(ns, l, y)>, d: Cv.Done(ds, ns, l, M.Val.Rigid{g, xt}, M.Val.Rigid{h, yt}, rest)) -> Cv.Done(ds, ns, l, M.Val.Rigid{g, Con{M.Arg{q, x}, xt}}, M.Val.Rigid{h, Con{M.Arg{p, y}, yt}}, rest):
  match d:
    case (cf, cr):
      (Cv.app_conv(ds, ns, l, g, h, q, p, x, y, xt, yt, e, cxy, cf), cr)

def spine_step(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +g: M.Head, +h: M.Head, +q: Bk.Quan, +p: Bk.Quan, +x: M.Val, +y: M.Val, +xt: List<&2, M.Arg>, +yt: List<&2, M.Arg>, -rest: List<&2, C.Todo>, e: {Th.Quan.is_eq(q, p) == True{} : Bool}, cp: Cv.Todo.Conv(ds, ns, Con{C.Todo.pair{l, x, y}, C.Todo.spine(l, xt, yt, rest)}), k: Cv.Todo.Conv(ds, ns, C.Todo.spine(l, xt, yt, rest)) -> Cv.Done(ds, ns, l, M.Val.Rigid{g, xt}, M.Val.Rigid{h, yt}, rest)) -> Cv.Done(ds, ns, l, M.Val.Rigid{g, Con{M.Arg{q, x}, xt}}, M.Val.Rigid{h, Con{M.Arg{p, y}, yt}}, rest):
  match cp:
    case (cxy, ct):
      spine_pair(ds, ns, l, g, h, q, p, x, y, xt, yt, rest, e, cxy, k(ct))

# when the pairs of two spines convert, and the two heads, the two calls convert
def spine_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, xs: List<&2, M.Arg>, ys: List<&2, M.Arg>, +g: M.Head, +h: M.Head, -rest: List<&2, C.Todo>, cf: Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{g, Nil{}}), V.Val.back(ns, l, M.Val.Rigid{h, Nil{}})>, c: Cv.Todo.Conv(ds, ns, C.Todo.spine(l, xs, ys, rest))) -> Cv.Done(ds, ns, l, M.Val.Rigid{g, xs}, M.Val.Rigid{h, ys}, rest):
  match xs ys:
    case Nil{} Nil{}:
      (cf, c)
    case Nil{} Con{y, yt}:
      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{g, Nil{}}, M.Val.Rigid{h, Con{y, yt}}, rest), c)
    case Con{x, xt} Nil{}:
      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{g, Con{x, xt}}, M.Val.Rigid{h, Nil{}}, rest), c)
    case Con{M.Arg{+q, +x}, +xt} Con{M.Arg{+p, +y}, +yt}:
      if_done(ds, ns, Cv.Done(ds, ns, l, M.Val.Rigid{g, Con{M.Arg{q, x}, xt}}, M.Val.Rigid{h, Con{M.Arg{p, y}, yt}}, rest), Th.Quan.is_eq(q, p), Con{C.Todo.pair{l, x, y}, C.Todo.spine(l, xt, yt, rest)}, rest, c, e => cp => spine_step(ds, ns, l, g, h, q, p, x, y, xt, yt, rest, e, cp, ct => spine_conv(ds, ns, l, xt, yt, g, h, rest, cf, ct)))

def heads_scoped(-ns: Sh.Names, +l: Nat, g: M.Head, h: M.Head, -R: List<&2, C.Todo>, sg: V.Val.Scoped(ns, l, M.Val.Rigid{g, Nil{}}), sh: V.Val.Scoped(ns, l, M.Val.Rigid{h, Nil{}}), sR: Cv.Todo.Scoped(Sc(ns), R)) -> Cv.Todo.Scoped(Sc(ns), C.Todo.heads(l, g, h, R)):
  match g h:

    case M.Head.Var{+ai} M.Head.Var{+bi}:

      if_scoped(ns, Nat.is_eq(ai, bi), R, R, sR)

    case M.Head.Var{+ai} M.Head.Def{+bd}:

      Unit{}

    case M.Head.Var{+ai} M.Head.Out{+bj}:

      Unit{}

    case M.Head.Var{+ai} M.Head.Cut{+bf}:

      Unit{}

    case M.Head.Var{+ai} M.Head.Rwt{+be, +bP, +bf, +benv}:

      Unit{}

    case M.Head.Def{+ad} M.Head.Var{+bi}:

      Unit{}

    case M.Head.Def{+ad} M.Head.Def{+bd}:

      if_scoped(ns, Nat.is_eq(ad, bd), R, R, sR)

    case M.Head.Def{+ad} M.Head.Out{+bj}:

      Unit{}

    case M.Head.Def{+ad} M.Head.Cut{+bf}:

      Unit{}

    case M.Head.Def{+ad} M.Head.Rwt{+be, +bP, +bf, +benv}:

      Unit{}

    case M.Head.Out{+aj} M.Head.Var{+bi}:

      Unit{}

    case M.Head.Out{+aj} M.Head.Def{+bd}:

      Unit{}

    case M.Head.Out{+aj} M.Head.Out{+bj}:

      if_scoped(ns, Nm.Name.same(aj, bj), R, R, sR)

    case M.Head.Out{+aj} M.Head.Cut{+bf}:

      Unit{}

    case M.Head.Out{+aj} M.Head.Rwt{+be, +bP, +bf, +benv}:

      Unit{}

    case M.Head.Cut{+af} M.Head.Var{+bi}:

      Unit{}

    case M.Head.Cut{+af} M.Head.Def{+bd}:

      Unit{}

    case M.Head.Cut{+af} M.Head.Out{+bj}:

      Unit{}

    case M.Head.Cut{+af} M.Head.Cut{+bf}:

      match sg:
        case (sf, _):
          match sh:
            case (sf2, _):
              (sf, (sf2, sR))

    case M.Head.Cut{+af} M.Head.Rwt{+be, +bP, +bf, +benv}:

      Unit{}

    case M.Head.Rwt{+ae, +aP, +af, +aenv} M.Head.Var{+bi}:

      Unit{}

    case M.Head.Rwt{+ae, +aP, +af, +aenv} M.Head.Def{+bd}:

      Unit{}

    case M.Head.Rwt{+ae, +aP, +af, +aenv} M.Head.Out{+bj}:

      Unit{}

    case M.Head.Rwt{+ae, +aP, +af, +aenv} M.Head.Cut{+bf}:

      Unit{}

    case M.Head.Rwt{+ae, +aP, +af, +aenv} M.Head.Rwt{+be, +bP, +bf, +benv}:

      match sg:
        case ((ase, (+acP, (+acf, +asenv))), _):
          match sh:
            case ((bse, (+bcP, (+bcf, +bsenv))), _):
              (ase, (bse, (((acP, (lt_self(1n+l), (K.lt.succ(l, 1n+l, lt_self(l)), up_env(ns, 1n+l, aenv, up_env(ns, l, aenv, asenv))))), Unit{}), (((bcP, (lt_self(1n+l), (K.lt.succ(l, 1n+l, lt_self(l)), up_env(ns, 1n+l, benv, up_env(ns, l, benv, bsenv))))), Unit{}), (((acf, asenv), Unit{}), (((bcf, bsenv), Unit{}), sR))))))

# when the pairs of two heads convert, the two heads convert
def heads_conv(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~b2: Bind2(ns), +l: Nat, g: M.Head, h: M.Head, -R: List<&2, C.Todo>, sg: V.Val.Scoped(ns, l, M.Val.Rigid{g, Nil{}}), sh: V.Val.Scoped(ns, l, M.Val.Rigid{h, Nil{}}), c: Cv.Todo.Conv(ds, ns, C.Todo.heads(l, g, h, R))) -> Cv.Done(ds, ns, l, M.Val.Rigid{g, Nil{}}, M.Val.Rigid{h, Nil{}}, R):
  match g h:

    case M.Head.Var{+ai} M.Head.Var{+bi}:

      if_done(ds, ns, Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Var{ai}, Nil{}}, M.Val.Rigid{M.Head.Var{bi}, Nil{}}, R), Nat.is_eq(ai, bi), R, R, c, e => cr => (Cv.var_conv(ds, ns, l, ai, bi, e), cr))

    case M.Head.Var{+ai} M.Head.Def{+bd}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Var{ai}, Nil{}}, M.Val.Rigid{M.Head.Def{bd}, Nil{}}, R), c)

    case M.Head.Var{+ai} M.Head.Out{+bj}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Var{ai}, Nil{}}, M.Val.Rigid{M.Head.Out{bj}, Nil{}}, R), c)

    case M.Head.Var{+ai} M.Head.Cut{+bf}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Var{ai}, Nil{}}, M.Val.Rigid{M.Head.Cut{bf}, Nil{}}, R), c)

    case M.Head.Var{+ai} M.Head.Rwt{+be, +bP, +bf, +benv}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Var{ai}, Nil{}}, M.Val.Rigid{M.Head.Rwt{be, bP, bf, benv}, Nil{}}, R), c)

    case M.Head.Def{+ad} M.Head.Var{+bi}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Def{ad}, Nil{}}, M.Val.Rigid{M.Head.Var{bi}, Nil{}}, R), c)

    case M.Head.Def{+ad} M.Head.Def{+bd}:

      if_done(ds, ns, Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Def{ad}, Nil{}}, M.Val.Rigid{M.Head.Def{bd}, Nil{}}, R), Nat.is_eq(ad, bd), R, R, c, e => cr => (Cv.def_conv(ds, ns, l, ad, bd, e), cr))

    case M.Head.Def{+ad} M.Head.Out{+bj}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Def{ad}, Nil{}}, M.Val.Rigid{M.Head.Out{bj}, Nil{}}, R), c)

    case M.Head.Def{+ad} M.Head.Cut{+bf}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Def{ad}, Nil{}}, M.Val.Rigid{M.Head.Cut{bf}, Nil{}}, R), c)

    case M.Head.Def{+ad} M.Head.Rwt{+be, +bP, +bf, +benv}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Def{ad}, Nil{}}, M.Val.Rigid{M.Head.Rwt{be, bP, bf, benv}, Nil{}}, R), c)

    case M.Head.Out{+aj} M.Head.Var{+bi}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Out{aj}, Nil{}}, M.Val.Rigid{M.Head.Var{bi}, Nil{}}, R), c)

    case M.Head.Out{+aj} M.Head.Def{+bd}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Out{aj}, Nil{}}, M.Val.Rigid{M.Head.Def{bd}, Nil{}}, R), c)

    case M.Head.Out{+aj} M.Head.Out{+bj}:

      if_done(ds, ns, Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Out{aj}, Nil{}}, M.Val.Rigid{M.Head.Out{bj}, Nil{}}, R), Nm.Name.same(aj, bj), R, R, c, e => cr => (Cv.out_conv(ds, ns, l, aj, bj, e), cr))

    case M.Head.Out{+aj} M.Head.Cut{+bf}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Out{aj}, Nil{}}, M.Val.Rigid{M.Head.Cut{bf}, Nil{}}, R), c)

    case M.Head.Out{+aj} M.Head.Rwt{+be, +bP, +bf, +benv}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Out{aj}, Nil{}}, M.Val.Rigid{M.Head.Rwt{be, bP, bf, benv}, Nil{}}, R), c)

    case M.Head.Cut{+af} M.Head.Var{+bi}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Cut{af}, Nil{}}, M.Val.Rigid{M.Head.Var{bi}, Nil{}}, R), c)

    case M.Head.Cut{+af} M.Head.Def{+bd}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Cut{af}, Nil{}}, M.Val.Rigid{M.Head.Def{bd}, Nil{}}, R), c)

    case M.Head.Cut{+af} M.Head.Out{+bj}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Cut{af}, Nil{}}, M.Val.Rigid{M.Head.Out{bj}, Nil{}}, R), c)

    case M.Head.Cut{+af} M.Head.Cut{+bf}:

      match c:
        case (c1, cr):
          (Cv.cut_conv(ds, ns, l, af, bf, c1), cr)

    case M.Head.Cut{+af} M.Head.Rwt{+be, +bP, +bf, +benv}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Cut{af}, Nil{}}, M.Val.Rigid{M.Head.Rwt{be, bP, bf, benv}, Nil{}}, R), c)

    case M.Head.Rwt{+ae, +aP, +af, +aenv} M.Head.Var{+bi}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Rwt{ae, aP, af, aenv}, Nil{}}, M.Val.Rigid{M.Head.Var{bi}, Nil{}}, R), c)

    case M.Head.Rwt{+ae, +aP, +af, +aenv} M.Head.Def{+bd}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Rwt{ae, aP, af, aenv}, Nil{}}, M.Val.Rigid{M.Head.Def{bd}, Nil{}}, R), c)

    case M.Head.Rwt{+ae, +aP, +af, +aenv} M.Head.Out{+bj}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Rwt{ae, aP, af, aenv}, Nil{}}, M.Val.Rigid{M.Head.Out{bj}, Nil{}}, R), c)

    case M.Head.Rwt{+ae, +aP, +af, +aenv} M.Head.Cut{+bf}:

      Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{M.Head.Rwt{ae, aP, af, aenv}, Nil{}}, M.Val.Rigid{M.Head.Cut{bf}, Nil{}}, R), c)

    case M.Head.Rwt{+ae, +aP, +af, +aenv} M.Head.Rwt{+be, +bP, +bf, +benv}:

      match sg:
        case ((_, (acP, (_, asenv))), _):
          match sh:
            case ((_, (bcP, (_, bsenv))), _):
              Cv.rwt_done(ds, ns, l, ae, aP, af, aenv, be, bP, bf, benv, R, b2(l, aP, aenv, acP, asenv), b2(l, bP, benv, bcP, bsenv), c)

def rigid_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +g: M.Head, +h: M.Head, xs: List<&2, M.Arg>, ys: List<&2, M.Arg>, -rest: List<&2, C.Todo>, r: Cv.Done(ds, ns, l, M.Val.Rigid{g, Nil{}}, M.Val.Rigid{h, Nil{}}, C.Todo.spine(l, xs, ys, rest))) -> Cv.Done(ds, ns, l, M.Val.Rigid{g, xs}, M.Val.Rigid{h, ys}, rest):
  match r:
    case (cf, cs):
      spine_conv(ds, ns, l, xs, ys, g, h, rest, cf, cs)

# PARTS: the parts that C.Todo.parts gives for two well scoped weak heads are well scoped,
# and when they convert, the two heads convert
def parts_sound(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~b1: Bind1(ns), ~b2: Bind2(ns), +l: Nat, a: M.Val, b: M.Val, -rest: List<&2, C.Todo>, +sa: V.Val.Scoped(ns, l, a), +sb: V.Val.Scoped(ns, l, b), sr: Cv.Todo.Scoped(Sc(ns), rest)) -> Cv.Step(Sc(ns), ds, ns, l, a, b, rest, C.Todo.parts(l, a, b, rest)):
  match a b:

    case M.Val.Rigid{+ah, +asp} M.Val.Rigid{+bh, +bsp}:

      (heads_scoped(ns, l, ah, bh, C.Todo.spine(l, asp, bsp, rest), head_of(ns, l, asp, ah, sa), head_of(ns, l, bsp, bh, sb), spine_scoped(ns, l, asp, bsp, rest, spine_args(ns, l, asp, ah, sa), spine_args(ns, l, bsp, bh, sb), sr)), c => rigid_done(ds, ns, l, ah, bh, asp, bsp, rest, heads_conv(ds, ns, b2, l, ah, bh, C.Todo.spine(l, asp, bsp, rest), head_of(ns, l, asp, ah, sa), head_of(ns, l, bsp, bh, sb), c)))

    case M.Val.Rigid{+ah, +asp} M.Val.Lam{+bq, +bf, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{ah, asp}, M.Val.Lam{bq, bf, benv}, rest), c))

    case M.Val.Rigid{+ah, +asp} M.Val.Prj{+bh, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{ah, asp}, M.Val.Prj{bh, benv}, rest), c))

    case M.Val.Rigid{+ah, +asp} M.Val.Mat{+bj, +bh, +bm, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{ah, asp}, M.Val.Mat{bj, bh, bm, benv}, rest), c))

    case M.Val.Rigid{+ah, +asp} M.Val.Efq{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{ah, asp}, M.Val.Efq{}, rest), c))

    case M.Val.Rigid{+ah, +asp} M.Val.Typ{+bq}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{ah, asp}, M.Val.Typ{bq}, rest), c))

    case M.Val.Rigid{+ah, +asp} M.Val.Min{+ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{ah, asp}, M.Val.Min{ba, bb}, rest), c))

    case M.Val.Rigid{+ah, +asp} M.Val.All{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{ah, asp}, M.Val.All{bq, bA, bB, benv}, rest), c))

    case M.Val.Rigid{+ah, +asp} M.Val.Sig{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{ah, asp}, M.Val.Sig{bq, bA, bB, benv}, rest), c))

    case M.Val.Rigid{+ah, +asp} M.Val.Tup{+bq, +ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{ah, asp}, M.Val.Tup{bq, ba, bb}, rest), c))

    case M.Val.Rigid{+ah, +asp} M.Val.Enu{+bks}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{ah, asp}, M.Val.Enu{bks}, rest), c))

    case M.Val.Rigid{+ah, +asp} M.Val.Lab{+bj}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{ah, asp}, M.Val.Lab{bj}, rest), c))

    case M.Val.Rigid{+ah, +asp} M.Val.Eql{+ba, +bb, +bA}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{ah, asp}, M.Val.Eql{ba, bb, bA}, rest), c))

    case M.Val.Rigid{+ah, +asp} M.Val.Rfl{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{ah, asp}, M.Val.Rfl{}, rest), c))

    case M.Val.Rigid{+ah, +asp} M.Val.Lazy{+bt, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{ah, asp}, M.Val.Lazy{bt, benv}, rest), c))

    case M.Val.Rigid{+ah, +asp} M.Val.Stop{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rigid{ah, asp}, M.Val.Stop{}, rest), c))

    case M.Val.Lam{+aq, +af, +aenv} M.Val.Rigid{+bh, +bsp}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lam{aq, af, aenv}, M.Val.Rigid{bh, bsp}, rest), c))

    case M.Val.Lam{+aq, +af, +aenv} M.Val.Lam{+bq, +bf, +benv}:

      match sa:
        case ((+ca, +sea), _):
          match sb:
            case ((+cb, +seb), _):
              (if_scoped(ns, Th.Quan.is_eq(Th.Quan.lin(aq), Th.Quan.lin(bq)), Con{C.Todo.pair{1n+l, M.Val.Lazy{af, Con{C.Val.var(l), aenv}}, M.Val.Lazy{bf, Con{C.Val.var(l), benv}}}, rest}, rest, (((ca, (lt_self(l), up_env(ns, l, aenv, sea))), Unit{}), (((cb, (lt_self(l), up_env(ns, l, benv, seb))), Unit{}), sr))), c => if_done(ds, ns, Cv.Done(ds, ns, l, M.Val.Lam{aq, af, aenv}, M.Val.Lam{bq, bf, benv}, rest), Th.Quan.is_eq(Th.Quan.lin(aq), Th.Quan.lin(bq)), Con{C.Todo.pair{1n+l, M.Val.Lazy{af, Con{C.Val.var(l), aenv}}, M.Val.Lazy{bf, Con{C.Val.var(l), benv}}}, rest}, rest, c, e => cp => Cv.lam_done(ds, ns, l, aq, af, aenv, bq, bf, benv, rest, e, b1(l, af, aenv, ca, sea), b1(l, bf, benv, cb, seb), cp)))

    case M.Val.Lam{+aq, +af, +aenv} M.Val.Prj{+bh, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lam{aq, af, aenv}, M.Val.Prj{bh, benv}, rest), c))

    case M.Val.Lam{+aq, +af, +aenv} M.Val.Mat{+bj, +bh, +bm, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lam{aq, af, aenv}, M.Val.Mat{bj, bh, bm, benv}, rest), c))

    case M.Val.Lam{+aq, +af, +aenv} M.Val.Efq{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lam{aq, af, aenv}, M.Val.Efq{}, rest), c))

    case M.Val.Lam{+aq, +af, +aenv} M.Val.Typ{+bq}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lam{aq, af, aenv}, M.Val.Typ{bq}, rest), c))

    case M.Val.Lam{+aq, +af, +aenv} M.Val.Min{+ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lam{aq, af, aenv}, M.Val.Min{ba, bb}, rest), c))

    case M.Val.Lam{+aq, +af, +aenv} M.Val.All{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lam{aq, af, aenv}, M.Val.All{bq, bA, bB, benv}, rest), c))

    case M.Val.Lam{+aq, +af, +aenv} M.Val.Sig{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lam{aq, af, aenv}, M.Val.Sig{bq, bA, bB, benv}, rest), c))

    case M.Val.Lam{+aq, +af, +aenv} M.Val.Tup{+bq, +ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lam{aq, af, aenv}, M.Val.Tup{bq, ba, bb}, rest), c))

    case M.Val.Lam{+aq, +af, +aenv} M.Val.Enu{+bks}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lam{aq, af, aenv}, M.Val.Enu{bks}, rest), c))

    case M.Val.Lam{+aq, +af, +aenv} M.Val.Lab{+bj}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lam{aq, af, aenv}, M.Val.Lab{bj}, rest), c))

    case M.Val.Lam{+aq, +af, +aenv} M.Val.Eql{+ba, +bb, +bA}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lam{aq, af, aenv}, M.Val.Eql{ba, bb, bA}, rest), c))

    case M.Val.Lam{+aq, +af, +aenv} M.Val.Rfl{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lam{aq, af, aenv}, M.Val.Rfl{}, rest), c))

    case M.Val.Lam{+aq, +af, +aenv} M.Val.Lazy{+bt, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lam{aq, af, aenv}, M.Val.Lazy{bt, benv}, rest), c))

    case M.Val.Lam{+aq, +af, +aenv} M.Val.Stop{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lam{aq, af, aenv}, M.Val.Stop{}, rest), c))

    case M.Val.Prj{+ah, +aenv} M.Val.Rigid{+bh, +bsp}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Prj{ah, aenv}, M.Val.Rigid{bh, bsp}, rest), c))

    case M.Val.Prj{+ah, +aenv} M.Val.Lam{+bq, +bf, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Prj{ah, aenv}, M.Val.Lam{bq, bf, benv}, rest), c))

    case M.Val.Prj{+ah, +aenv} M.Val.Prj{+bh, +benv}:

      ((sa, (sb, sr)), c => Cv.prj_done(ds, ns, l, ah, aenv, bh, benv, rest, c))

    case M.Val.Prj{+ah, +aenv} M.Val.Mat{+bj, +bh, +bm, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Prj{ah, aenv}, M.Val.Mat{bj, bh, bm, benv}, rest), c))

    case M.Val.Prj{+ah, +aenv} M.Val.Efq{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Prj{ah, aenv}, M.Val.Efq{}, rest), c))

    case M.Val.Prj{+ah, +aenv} M.Val.Typ{+bq}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Prj{ah, aenv}, M.Val.Typ{bq}, rest), c))

    case M.Val.Prj{+ah, +aenv} M.Val.Min{+ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Prj{ah, aenv}, M.Val.Min{ba, bb}, rest), c))

    case M.Val.Prj{+ah, +aenv} M.Val.All{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Prj{ah, aenv}, M.Val.All{bq, bA, bB, benv}, rest), c))

    case M.Val.Prj{+ah, +aenv} M.Val.Sig{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Prj{ah, aenv}, M.Val.Sig{bq, bA, bB, benv}, rest), c))

    case M.Val.Prj{+ah, +aenv} M.Val.Tup{+bq, +ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Prj{ah, aenv}, M.Val.Tup{bq, ba, bb}, rest), c))

    case M.Val.Prj{+ah, +aenv} M.Val.Enu{+bks}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Prj{ah, aenv}, M.Val.Enu{bks}, rest), c))

    case M.Val.Prj{+ah, +aenv} M.Val.Lab{+bj}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Prj{ah, aenv}, M.Val.Lab{bj}, rest), c))

    case M.Val.Prj{+ah, +aenv} M.Val.Eql{+ba, +bb, +bA}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Prj{ah, aenv}, M.Val.Eql{ba, bb, bA}, rest), c))

    case M.Val.Prj{+ah, +aenv} M.Val.Rfl{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Prj{ah, aenv}, M.Val.Rfl{}, rest), c))

    case M.Val.Prj{+ah, +aenv} M.Val.Lazy{+bt, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Prj{ah, aenv}, M.Val.Lazy{bt, benv}, rest), c))

    case M.Val.Prj{+ah, +aenv} M.Val.Stop{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Prj{ah, aenv}, M.Val.Stop{}, rest), c))

    case M.Val.Mat{+aj, +ah, +am, +aenv} M.Val.Rigid{+bh, +bsp}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Mat{aj, ah, am, aenv}, M.Val.Rigid{bh, bsp}, rest), c))

    case M.Val.Mat{+aj, +ah, +am, +aenv} M.Val.Lam{+bq, +bf, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Mat{aj, ah, am, aenv}, M.Val.Lam{bq, bf, benv}, rest), c))

    case M.Val.Mat{+aj, +ah, +am, +aenv} M.Val.Prj{+bh, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Mat{aj, ah, am, aenv}, M.Val.Prj{bh, benv}, rest), c))

    case M.Val.Mat{+aj, +ah, +am, +aenv} M.Val.Mat{+bj, +bh, +bm, +benv}:

      match sa:
        case ((cha, (cma, +sea)), _):
          match sb:
            case ((chb, (cmb, +seb)), _):
              (if_scoped(ns, T.Label.is_eq(aj, bj), Con{C.Todo.pair{l, M.Val.Lazy{ah, aenv}, M.Val.Lazy{bh, benv}}, Con{C.Todo.pair{l, M.Val.Lazy{am, aenv}, M.Val.Lazy{bm, benv}}, rest}}, rest, (((cha, sea), Unit{}), (((chb, seb), Unit{}), (((cma, sea), Unit{}), (((cmb, seb), Unit{}), sr))))), c => if_done(ds, ns, Cv.Done(ds, ns, l, M.Val.Mat{aj, ah, am, aenv}, M.Val.Mat{bj, bh, bm, benv}, rest), T.Label.is_eq(aj, bj), Con{C.Todo.pair{l, M.Val.Lazy{ah, aenv}, M.Val.Lazy{bh, benv}}, Con{C.Todo.pair{l, M.Val.Lazy{am, aenv}, M.Val.Lazy{bm, benv}}, rest}}, rest, c, e => cp => Cv.mat_done(ds, ns, l, aj, ah, am, aenv, bj, bh, bm, benv, rest, e, cp)))

    case M.Val.Mat{+aj, +ah, +am, +aenv} M.Val.Efq{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Mat{aj, ah, am, aenv}, M.Val.Efq{}, rest), c))

    case M.Val.Mat{+aj, +ah, +am, +aenv} M.Val.Typ{+bq}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Mat{aj, ah, am, aenv}, M.Val.Typ{bq}, rest), c))

    case M.Val.Mat{+aj, +ah, +am, +aenv} M.Val.Min{+ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Mat{aj, ah, am, aenv}, M.Val.Min{ba, bb}, rest), c))

    case M.Val.Mat{+aj, +ah, +am, +aenv} M.Val.All{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Mat{aj, ah, am, aenv}, M.Val.All{bq, bA, bB, benv}, rest), c))

    case M.Val.Mat{+aj, +ah, +am, +aenv} M.Val.Sig{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Mat{aj, ah, am, aenv}, M.Val.Sig{bq, bA, bB, benv}, rest), c))

    case M.Val.Mat{+aj, +ah, +am, +aenv} M.Val.Tup{+bq, +ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Mat{aj, ah, am, aenv}, M.Val.Tup{bq, ba, bb}, rest), c))

    case M.Val.Mat{+aj, +ah, +am, +aenv} M.Val.Enu{+bks}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Mat{aj, ah, am, aenv}, M.Val.Enu{bks}, rest), c))

    case M.Val.Mat{+aj, +ah, +am, +aenv} M.Val.Lab{+bj}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Mat{aj, ah, am, aenv}, M.Val.Lab{bj}, rest), c))

    case M.Val.Mat{+aj, +ah, +am, +aenv} M.Val.Eql{+ba, +bb, +bA}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Mat{aj, ah, am, aenv}, M.Val.Eql{ba, bb, bA}, rest), c))

    case M.Val.Mat{+aj, +ah, +am, +aenv} M.Val.Rfl{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Mat{aj, ah, am, aenv}, M.Val.Rfl{}, rest), c))

    case M.Val.Mat{+aj, +ah, +am, +aenv} M.Val.Lazy{+bt, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Mat{aj, ah, am, aenv}, M.Val.Lazy{bt, benv}, rest), c))

    case M.Val.Mat{+aj, +ah, +am, +aenv} M.Val.Stop{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Mat{aj, ah, am, aenv}, M.Val.Stop{}, rest), c))

    case M.Val.Efq{} M.Val.Rigid{+bh, +bsp}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Efq{}, M.Val.Rigid{bh, bsp}, rest), c))

    case M.Val.Efq{} M.Val.Lam{+bq, +bf, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Efq{}, M.Val.Lam{bq, bf, benv}, rest), c))

    case M.Val.Efq{} M.Val.Prj{+bh, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Efq{}, M.Val.Prj{bh, benv}, rest), c))

    case M.Val.Efq{} M.Val.Mat{+bj, +bh, +bm, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Efq{}, M.Val.Mat{bj, bh, bm, benv}, rest), c))

    case M.Val.Efq{} M.Val.Efq{}:

      (sr, c => (P.conv_refl(ds, Bk.Term.Efq{}), c))

    case M.Val.Efq{} M.Val.Typ{+bq}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Efq{}, M.Val.Typ{bq}, rest), c))

    case M.Val.Efq{} M.Val.Min{+ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Efq{}, M.Val.Min{ba, bb}, rest), c))

    case M.Val.Efq{} M.Val.All{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Efq{}, M.Val.All{bq, bA, bB, benv}, rest), c))

    case M.Val.Efq{} M.Val.Sig{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Efq{}, M.Val.Sig{bq, bA, bB, benv}, rest), c))

    case M.Val.Efq{} M.Val.Tup{+bq, +ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Efq{}, M.Val.Tup{bq, ba, bb}, rest), c))

    case M.Val.Efq{} M.Val.Enu{+bks}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Efq{}, M.Val.Enu{bks}, rest), c))

    case M.Val.Efq{} M.Val.Lab{+bj}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Efq{}, M.Val.Lab{bj}, rest), c))

    case M.Val.Efq{} M.Val.Eql{+ba, +bb, +bA}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Efq{}, M.Val.Eql{ba, bb, bA}, rest), c))

    case M.Val.Efq{} M.Val.Rfl{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Efq{}, M.Val.Rfl{}, rest), c))

    case M.Val.Efq{} M.Val.Lazy{+bt, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Efq{}, M.Val.Lazy{bt, benv}, rest), c))

    case M.Val.Efq{} M.Val.Stop{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Efq{}, M.Val.Stop{}, rest), c))

    case M.Val.Typ{+aq} M.Val.Rigid{+bh, +bsp}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Typ{aq}, M.Val.Rigid{bh, bsp}, rest), c))

    case M.Val.Typ{+aq} M.Val.Lam{+bq, +bf, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Typ{aq}, M.Val.Lam{bq, bf, benv}, rest), c))

    case M.Val.Typ{+aq} M.Val.Prj{+bh, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Typ{aq}, M.Val.Prj{bh, benv}, rest), c))

    case M.Val.Typ{+aq} M.Val.Mat{+bj, +bh, +bm, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Typ{aq}, M.Val.Mat{bj, bh, bm, benv}, rest), c))

    case M.Val.Typ{+aq} M.Val.Efq{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Typ{aq}, M.Val.Efq{}, rest), c))

    case M.Val.Typ{+aq} M.Val.Typ{+bq}:

      match sa:
        case (sqa, _):
          match sb:
            case (sqb, _):
              ((sqa, (sqb, sr)), c => Cv.typ_done(ds, ns, l, aq, bq, rest, c))

    case M.Val.Typ{+aq} M.Val.Min{+ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Typ{aq}, M.Val.Min{ba, bb}, rest), c))

    case M.Val.Typ{+aq} M.Val.All{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Typ{aq}, M.Val.All{bq, bA, bB, benv}, rest), c))

    case M.Val.Typ{+aq} M.Val.Sig{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Typ{aq}, M.Val.Sig{bq, bA, bB, benv}, rest), c))

    case M.Val.Typ{+aq} M.Val.Tup{+bq, +ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Typ{aq}, M.Val.Tup{bq, ba, bb}, rest), c))

    case M.Val.Typ{+aq} M.Val.Enu{+bks}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Typ{aq}, M.Val.Enu{bks}, rest), c))

    case M.Val.Typ{+aq} M.Val.Lab{+bj}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Typ{aq}, M.Val.Lab{bj}, rest), c))

    case M.Val.Typ{+aq} M.Val.Eql{+ba, +bb, +bA}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Typ{aq}, M.Val.Eql{ba, bb, bA}, rest), c))

    case M.Val.Typ{+aq} M.Val.Rfl{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Typ{aq}, M.Val.Rfl{}, rest), c))

    case M.Val.Typ{+aq} M.Val.Lazy{+bt, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Typ{aq}, M.Val.Lazy{bt, benv}, rest), c))

    case M.Val.Typ{+aq} M.Val.Stop{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Typ{aq}, M.Val.Stop{}, rest), c))

    case M.Val.Min{+aa, +ab} M.Val.Rigid{+bh, +bsp}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Min{aa, ab}, M.Val.Rigid{bh, bsp}, rest), c))

    case M.Val.Min{+aa, +ab} M.Val.Lam{+bq, +bf, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Min{aa, ab}, M.Val.Lam{bq, bf, benv}, rest), c))

    case M.Val.Min{+aa, +ab} M.Val.Prj{+bh, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Min{aa, ab}, M.Val.Prj{bh, benv}, rest), c))

    case M.Val.Min{+aa, +ab} M.Val.Mat{+bj, +bh, +bm, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Min{aa, ab}, M.Val.Mat{bj, bh, bm, benv}, rest), c))

    case M.Val.Min{+aa, +ab} M.Val.Efq{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Min{aa, ab}, M.Val.Efq{}, rest), c))

    case M.Val.Min{+aa, +ab} M.Val.Typ{+bq}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Min{aa, ab}, M.Val.Typ{bq}, rest), c))

    case M.Val.Min{+aa, +ab} M.Val.Min{+ba, +bb}:

      match sa:
        case ((sxa, sya), _):
          match sb:
            case ((sxb, syb), _):
              ((sxa, (sxb, (sya, (syb, sr)))), c => Cv.min_done(ds, ns, l, aa, ab, ba, bb, rest, c))

    case M.Val.Min{+aa, +ab} M.Val.All{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Min{aa, ab}, M.Val.All{bq, bA, bB, benv}, rest), c))

    case M.Val.Min{+aa, +ab} M.Val.Sig{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Min{aa, ab}, M.Val.Sig{bq, bA, bB, benv}, rest), c))

    case M.Val.Min{+aa, +ab} M.Val.Tup{+bq, +ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Min{aa, ab}, M.Val.Tup{bq, ba, bb}, rest), c))

    case M.Val.Min{+aa, +ab} M.Val.Enu{+bks}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Min{aa, ab}, M.Val.Enu{bks}, rest), c))

    case M.Val.Min{+aa, +ab} M.Val.Lab{+bj}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Min{aa, ab}, M.Val.Lab{bj}, rest), c))

    case M.Val.Min{+aa, +ab} M.Val.Eql{+ba, +bb, +bA}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Min{aa, ab}, M.Val.Eql{ba, bb, bA}, rest), c))

    case M.Val.Min{+aa, +ab} M.Val.Rfl{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Min{aa, ab}, M.Val.Rfl{}, rest), c))

    case M.Val.Min{+aa, +ab} M.Val.Lazy{+bt, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Min{aa, ab}, M.Val.Lazy{bt, benv}, rest), c))

    case M.Val.Min{+aa, +ab} M.Val.Stop{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Min{aa, ab}, M.Val.Stop{}, rest), c))

    case M.Val.All{+aq, +aA, +aB, +aenv} M.Val.Rigid{+bh, +bsp}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.All{aq, aA, aB, aenv}, M.Val.Rigid{bh, bsp}, rest), c))

    case M.Val.All{+aq, +aA, +aB, +aenv} M.Val.Lam{+bq, +bf, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.All{aq, aA, aB, aenv}, M.Val.Lam{bq, bf, benv}, rest), c))

    case M.Val.All{+aq, +aA, +aB, +aenv} M.Val.Prj{+bh, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.All{aq, aA, aB, aenv}, M.Val.Prj{bh, benv}, rest), c))

    case M.Val.All{+aq, +aA, +aB, +aenv} M.Val.Mat{+bj, +bh, +bm, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.All{aq, aA, aB, aenv}, M.Val.Mat{bj, bh, bm, benv}, rest), c))

    case M.Val.All{+aq, +aA, +aB, +aenv} M.Val.Efq{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.All{aq, aA, aB, aenv}, M.Val.Efq{}, rest), c))

    case M.Val.All{+aq, +aA, +aB, +aenv} M.Val.Typ{+bq}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.All{aq, aA, aB, aenv}, M.Val.Typ{bq}, rest), c))

    case M.Val.All{+aq, +aA, +aB, +aenv} M.Val.Min{+ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.All{aq, aA, aB, aenv}, M.Val.Min{ba, bb}, rest), c))

    case M.Val.All{+aq, +aA, +aB, +aenv} M.Val.All{+bq, +bA, +bB, +benv}:

      match sa:
        case ((sAa, (+ca, +sea)), _):
          match sb:
            case ((sAb, (+cb, +seb)), _):
              (if_scoped(ns, Th.Quan.is_eq(aq, bq), Con{C.Todo.pair{l, aA, bA}, Con{C.Todo.pair{1n+l, M.Val.Lazy{aB, Con{C.Val.var(l), aenv}}, M.Val.Lazy{bB, Con{C.Val.var(l), benv}}}, rest}}, rest, (sAa, (sAb, (((ca, (lt_self(l), up_env(ns, l, aenv, sea))), Unit{}), (((cb, (lt_self(l), up_env(ns, l, benv, seb))), Unit{}), sr))))), c => if_done(ds, ns, Cv.Done(ds, ns, l, M.Val.All{aq, aA, aB, aenv}, M.Val.All{bq, bA, bB, benv}, rest), Th.Quan.is_eq(aq, bq), Con{C.Todo.pair{l, aA, bA}, Con{C.Todo.pair{1n+l, M.Val.Lazy{aB, Con{C.Val.var(l), aenv}}, M.Val.Lazy{bB, Con{C.Val.var(l), benv}}}, rest}}, rest, c, e => cp => Cv.all_done(ds, ns, l, aq, aA, aB, aenv, bq, bA, bB, benv, rest, e, b1(l, aB, aenv, ca, sea), b1(l, bB, benv, cb, seb), cp)))

    case M.Val.All{+aq, +aA, +aB, +aenv} M.Val.Sig{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.All{aq, aA, aB, aenv}, M.Val.Sig{bq, bA, bB, benv}, rest), c))

    case M.Val.All{+aq, +aA, +aB, +aenv} M.Val.Tup{+bq, +ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.All{aq, aA, aB, aenv}, M.Val.Tup{bq, ba, bb}, rest), c))

    case M.Val.All{+aq, +aA, +aB, +aenv} M.Val.Enu{+bks}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.All{aq, aA, aB, aenv}, M.Val.Enu{bks}, rest), c))

    case M.Val.All{+aq, +aA, +aB, +aenv} M.Val.Lab{+bj}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.All{aq, aA, aB, aenv}, M.Val.Lab{bj}, rest), c))

    case M.Val.All{+aq, +aA, +aB, +aenv} M.Val.Eql{+ba, +bb, +bA}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.All{aq, aA, aB, aenv}, M.Val.Eql{ba, bb, bA}, rest), c))

    case M.Val.All{+aq, +aA, +aB, +aenv} M.Val.Rfl{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.All{aq, aA, aB, aenv}, M.Val.Rfl{}, rest), c))

    case M.Val.All{+aq, +aA, +aB, +aenv} M.Val.Lazy{+bt, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.All{aq, aA, aB, aenv}, M.Val.Lazy{bt, benv}, rest), c))

    case M.Val.All{+aq, +aA, +aB, +aenv} M.Val.Stop{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.All{aq, aA, aB, aenv}, M.Val.Stop{}, rest), c))

    case M.Val.Sig{+aq, +aA, +aB, +aenv} M.Val.Rigid{+bh, +bsp}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Sig{aq, aA, aB, aenv}, M.Val.Rigid{bh, bsp}, rest), c))

    case M.Val.Sig{+aq, +aA, +aB, +aenv} M.Val.Lam{+bq, +bf, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Sig{aq, aA, aB, aenv}, M.Val.Lam{bq, bf, benv}, rest), c))

    case M.Val.Sig{+aq, +aA, +aB, +aenv} M.Val.Prj{+bh, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Sig{aq, aA, aB, aenv}, M.Val.Prj{bh, benv}, rest), c))

    case M.Val.Sig{+aq, +aA, +aB, +aenv} M.Val.Mat{+bj, +bh, +bm, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Sig{aq, aA, aB, aenv}, M.Val.Mat{bj, bh, bm, benv}, rest), c))

    case M.Val.Sig{+aq, +aA, +aB, +aenv} M.Val.Efq{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Sig{aq, aA, aB, aenv}, M.Val.Efq{}, rest), c))

    case M.Val.Sig{+aq, +aA, +aB, +aenv} M.Val.Typ{+bq}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Sig{aq, aA, aB, aenv}, M.Val.Typ{bq}, rest), c))

    case M.Val.Sig{+aq, +aA, +aB, +aenv} M.Val.Min{+ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Sig{aq, aA, aB, aenv}, M.Val.Min{ba, bb}, rest), c))

    case M.Val.Sig{+aq, +aA, +aB, +aenv} M.Val.All{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Sig{aq, aA, aB, aenv}, M.Val.All{bq, bA, bB, benv}, rest), c))

    case M.Val.Sig{+aq, +aA, +aB, +aenv} M.Val.Sig{+bq, +bA, +bB, +benv}:

      match sa:
        case ((sAa, (+ca, +sea)), _):
          match sb:
            case ((sAb, (+cb, +seb)), _):
              (if_scoped(ns, Th.Quan.is_eq(aq, bq), Con{C.Todo.pair{l, aA, bA}, Con{C.Todo.pair{1n+l, M.Val.Lazy{aB, Con{C.Val.var(l), aenv}}, M.Val.Lazy{bB, Con{C.Val.var(l), benv}}}, rest}}, rest, (sAa, (sAb, (((ca, (lt_self(l), up_env(ns, l, aenv, sea))), Unit{}), (((cb, (lt_self(l), up_env(ns, l, benv, seb))), Unit{}), sr))))), c => if_done(ds, ns, Cv.Done(ds, ns, l, M.Val.Sig{aq, aA, aB, aenv}, M.Val.Sig{bq, bA, bB, benv}, rest), Th.Quan.is_eq(aq, bq), Con{C.Todo.pair{l, aA, bA}, Con{C.Todo.pair{1n+l, M.Val.Lazy{aB, Con{C.Val.var(l), aenv}}, M.Val.Lazy{bB, Con{C.Val.var(l), benv}}}, rest}}, rest, c, e => cp => Cv.sig_done(ds, ns, l, aq, aA, aB, aenv, bq, bA, bB, benv, rest, e, b1(l, aB, aenv, ca, sea), b1(l, bB, benv, cb, seb), cp)))

    case M.Val.Sig{+aq, +aA, +aB, +aenv} M.Val.Tup{+bq, +ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Sig{aq, aA, aB, aenv}, M.Val.Tup{bq, ba, bb}, rest), c))

    case M.Val.Sig{+aq, +aA, +aB, +aenv} M.Val.Enu{+bks}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Sig{aq, aA, aB, aenv}, M.Val.Enu{bks}, rest), c))

    case M.Val.Sig{+aq, +aA, +aB, +aenv} M.Val.Lab{+bj}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Sig{aq, aA, aB, aenv}, M.Val.Lab{bj}, rest), c))

    case M.Val.Sig{+aq, +aA, +aB, +aenv} M.Val.Eql{+ba, +bb, +bA}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Sig{aq, aA, aB, aenv}, M.Val.Eql{ba, bb, bA}, rest), c))

    case M.Val.Sig{+aq, +aA, +aB, +aenv} M.Val.Rfl{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Sig{aq, aA, aB, aenv}, M.Val.Rfl{}, rest), c))

    case M.Val.Sig{+aq, +aA, +aB, +aenv} M.Val.Lazy{+bt, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Sig{aq, aA, aB, aenv}, M.Val.Lazy{bt, benv}, rest), c))

    case M.Val.Sig{+aq, +aA, +aB, +aenv} M.Val.Stop{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Sig{aq, aA, aB, aenv}, M.Val.Stop{}, rest), c))

    case M.Val.Tup{+aq, +aa, +ab} M.Val.Rigid{+bh, +bsp}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Tup{aq, aa, ab}, M.Val.Rigid{bh, bsp}, rest), c))

    case M.Val.Tup{+aq, +aa, +ab} M.Val.Lam{+bq, +bf, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Tup{aq, aa, ab}, M.Val.Lam{bq, bf, benv}, rest), c))

    case M.Val.Tup{+aq, +aa, +ab} M.Val.Prj{+bh, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Tup{aq, aa, ab}, M.Val.Prj{bh, benv}, rest), c))

    case M.Val.Tup{+aq, +aa, +ab} M.Val.Mat{+bj, +bh, +bm, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Tup{aq, aa, ab}, M.Val.Mat{bj, bh, bm, benv}, rest), c))

    case M.Val.Tup{+aq, +aa, +ab} M.Val.Efq{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Tup{aq, aa, ab}, M.Val.Efq{}, rest), c))

    case M.Val.Tup{+aq, +aa, +ab} M.Val.Typ{+bq}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Tup{aq, aa, ab}, M.Val.Typ{bq}, rest), c))

    case M.Val.Tup{+aq, +aa, +ab} M.Val.Min{+ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Tup{aq, aa, ab}, M.Val.Min{ba, bb}, rest), c))

    case M.Val.Tup{+aq, +aa, +ab} M.Val.All{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Tup{aq, aa, ab}, M.Val.All{bq, bA, bB, benv}, rest), c))

    case M.Val.Tup{+aq, +aa, +ab} M.Val.Sig{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Tup{aq, aa, ab}, M.Val.Sig{bq, bA, bB, benv}, rest), c))

    case M.Val.Tup{+aq, +aa, +ab} M.Val.Tup{+bq, +ba, +bb}:

      match sa:
        case ((sxa, sya), _):
          match sb:
            case ((sxb, syb), _):
              (if_scoped(ns, Th.Quan.is_eq(aq, bq), Con{C.Todo.pair{l, aa, ba}, Con{C.Todo.pair{l, ab, bb}, rest}}, rest, (sxa, (sxb, (sya, (syb, sr))))), c => if_done(ds, ns, Cv.Done(ds, ns, l, M.Val.Tup{aq, aa, ab}, M.Val.Tup{bq, ba, bb}, rest), Th.Quan.is_eq(aq, bq), Con{C.Todo.pair{l, aa, ba}, Con{C.Todo.pair{l, ab, bb}, rest}}, rest, c, e => cp => Cv.tup_done(ds, ns, l, aq, aa, ab, bq, ba, bb, rest, e, cp)))

    case M.Val.Tup{+aq, +aa, +ab} M.Val.Enu{+bks}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Tup{aq, aa, ab}, M.Val.Enu{bks}, rest), c))

    case M.Val.Tup{+aq, +aa, +ab} M.Val.Lab{+bj}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Tup{aq, aa, ab}, M.Val.Lab{bj}, rest), c))

    case M.Val.Tup{+aq, +aa, +ab} M.Val.Eql{+ba, +bb, +bA}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Tup{aq, aa, ab}, M.Val.Eql{ba, bb, bA}, rest), c))

    case M.Val.Tup{+aq, +aa, +ab} M.Val.Rfl{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Tup{aq, aa, ab}, M.Val.Rfl{}, rest), c))

    case M.Val.Tup{+aq, +aa, +ab} M.Val.Lazy{+bt, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Tup{aq, aa, ab}, M.Val.Lazy{bt, benv}, rest), c))

    case M.Val.Tup{+aq, +aa, +ab} M.Val.Stop{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Tup{aq, aa, ab}, M.Val.Stop{}, rest), c))

    case M.Val.Enu{+aks} M.Val.Rigid{+bh, +bsp}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Enu{aks}, M.Val.Rigid{bh, bsp}, rest), c))

    case M.Val.Enu{+aks} M.Val.Lam{+bq, +bf, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Enu{aks}, M.Val.Lam{bq, bf, benv}, rest), c))

    case M.Val.Enu{+aks} M.Val.Prj{+bh, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Enu{aks}, M.Val.Prj{bh, benv}, rest), c))

    case M.Val.Enu{+aks} M.Val.Mat{+bj, +bh, +bm, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Enu{aks}, M.Val.Mat{bj, bh, bm, benv}, rest), c))

    case M.Val.Enu{+aks} M.Val.Efq{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Enu{aks}, M.Val.Efq{}, rest), c))

    case M.Val.Enu{+aks} M.Val.Typ{+bq}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Enu{aks}, M.Val.Typ{bq}, rest), c))

    case M.Val.Enu{+aks} M.Val.Min{+ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Enu{aks}, M.Val.Min{ba, bb}, rest), c))

    case M.Val.Enu{+aks} M.Val.All{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Enu{aks}, M.Val.All{bq, bA, bB, benv}, rest), c))

    case M.Val.Enu{+aks} M.Val.Sig{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Enu{aks}, M.Val.Sig{bq, bA, bB, benv}, rest), c))

    case M.Val.Enu{+aks} M.Val.Tup{+bq, +ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Enu{aks}, M.Val.Tup{bq, ba, bb}, rest), c))

    case M.Val.Enu{+aks} M.Val.Enu{+bks}:

      (if_scoped(ns, C.Labels.is_eq(aks, bks), rest, rest, sr), c => if_done(ds, ns, Cv.Done(ds, ns, l, M.Val.Enu{aks}, M.Val.Enu{bks}, rest), C.Labels.is_eq(aks, bks), rest, rest, c, e => cr => (enu_conv(ds, ns, l, aks, bks, e), cr)))

    case M.Val.Enu{+aks} M.Val.Lab{+bj}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Enu{aks}, M.Val.Lab{bj}, rest), c))

    case M.Val.Enu{+aks} M.Val.Eql{+ba, +bb, +bA}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Enu{aks}, M.Val.Eql{ba, bb, bA}, rest), c))

    case M.Val.Enu{+aks} M.Val.Rfl{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Enu{aks}, M.Val.Rfl{}, rest), c))

    case M.Val.Enu{+aks} M.Val.Lazy{+bt, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Enu{aks}, M.Val.Lazy{bt, benv}, rest), c))

    case M.Val.Enu{+aks} M.Val.Stop{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Enu{aks}, M.Val.Stop{}, rest), c))

    case M.Val.Lab{+aj} M.Val.Rigid{+bh, +bsp}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lab{aj}, M.Val.Rigid{bh, bsp}, rest), c))

    case M.Val.Lab{+aj} M.Val.Lam{+bq, +bf, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lab{aj}, M.Val.Lam{bq, bf, benv}, rest), c))

    case M.Val.Lab{+aj} M.Val.Prj{+bh, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lab{aj}, M.Val.Prj{bh, benv}, rest), c))

    case M.Val.Lab{+aj} M.Val.Mat{+bj, +bh, +bm, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lab{aj}, M.Val.Mat{bj, bh, bm, benv}, rest), c))

    case M.Val.Lab{+aj} M.Val.Efq{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lab{aj}, M.Val.Efq{}, rest), c))

    case M.Val.Lab{+aj} M.Val.Typ{+bq}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lab{aj}, M.Val.Typ{bq}, rest), c))

    case M.Val.Lab{+aj} M.Val.Min{+ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lab{aj}, M.Val.Min{ba, bb}, rest), c))

    case M.Val.Lab{+aj} M.Val.All{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lab{aj}, M.Val.All{bq, bA, bB, benv}, rest), c))

    case M.Val.Lab{+aj} M.Val.Sig{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lab{aj}, M.Val.Sig{bq, bA, bB, benv}, rest), c))

    case M.Val.Lab{+aj} M.Val.Tup{+bq, +ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lab{aj}, M.Val.Tup{bq, ba, bb}, rest), c))

    case M.Val.Lab{+aj} M.Val.Enu{+bks}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lab{aj}, M.Val.Enu{bks}, rest), c))

    case M.Val.Lab{+aj} M.Val.Lab{+bj}:

      (if_scoped(ns, T.Label.is_eq(aj, bj), rest, rest, sr), c => if_done(ds, ns, Cv.Done(ds, ns, l, M.Val.Lab{aj}, M.Val.Lab{bj}, rest), T.Label.is_eq(aj, bj), rest, rest, c, e => cr => (Cv.lab_conv(ds, ns, l, aj, bj, e), cr)))

    case M.Val.Lab{+aj} M.Val.Eql{+ba, +bb, +bA}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lab{aj}, M.Val.Eql{ba, bb, bA}, rest), c))

    case M.Val.Lab{+aj} M.Val.Rfl{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lab{aj}, M.Val.Rfl{}, rest), c))

    case M.Val.Lab{+aj} M.Val.Lazy{+bt, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lab{aj}, M.Val.Lazy{bt, benv}, rest), c))

    case M.Val.Lab{+aj} M.Val.Stop{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lab{aj}, M.Val.Stop{}, rest), c))

    case M.Val.Eql{+aa, +ab, +aA} M.Val.Rigid{+bh, +bsp}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Eql{aa, ab, aA}, M.Val.Rigid{bh, bsp}, rest), c))

    case M.Val.Eql{+aa, +ab, +aA} M.Val.Lam{+bq, +bf, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Eql{aa, ab, aA}, M.Val.Lam{bq, bf, benv}, rest), c))

    case M.Val.Eql{+aa, +ab, +aA} M.Val.Prj{+bh, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Eql{aa, ab, aA}, M.Val.Prj{bh, benv}, rest), c))

    case M.Val.Eql{+aa, +ab, +aA} M.Val.Mat{+bj, +bh, +bm, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Eql{aa, ab, aA}, M.Val.Mat{bj, bh, bm, benv}, rest), c))

    case M.Val.Eql{+aa, +ab, +aA} M.Val.Efq{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Eql{aa, ab, aA}, M.Val.Efq{}, rest), c))

    case M.Val.Eql{+aa, +ab, +aA} M.Val.Typ{+bq}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Eql{aa, ab, aA}, M.Val.Typ{bq}, rest), c))

    case M.Val.Eql{+aa, +ab, +aA} M.Val.Min{+ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Eql{aa, ab, aA}, M.Val.Min{ba, bb}, rest), c))

    case M.Val.Eql{+aa, +ab, +aA} M.Val.All{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Eql{aa, ab, aA}, M.Val.All{bq, bA, bB, benv}, rest), c))

    case M.Val.Eql{+aa, +ab, +aA} M.Val.Sig{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Eql{aa, ab, aA}, M.Val.Sig{bq, bA, bB, benv}, rest), c))

    case M.Val.Eql{+aa, +ab, +aA} M.Val.Tup{+bq, +ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Eql{aa, ab, aA}, M.Val.Tup{bq, ba, bb}, rest), c))

    case M.Val.Eql{+aa, +ab, +aA} M.Val.Enu{+bks}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Eql{aa, ab, aA}, M.Val.Enu{bks}, rest), c))

    case M.Val.Eql{+aa, +ab, +aA} M.Val.Lab{+bj}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Eql{aa, ab, aA}, M.Val.Lab{bj}, rest), c))

    case M.Val.Eql{+aa, +ab, +aA} M.Val.Eql{+ba, +bb, +bA}:

      match sa:
        case ((sxa, (sya, sAa)), _):
          match sb:
            case ((sxb, (syb, sAb)), _):
              ((sxa, (sxb, (sya, (syb, (sAa, (sAb, sr)))))), c => Cv.eql_done(ds, ns, l, aa, ab, aA, ba, bb, bA, rest, c))

    case M.Val.Eql{+aa, +ab, +aA} M.Val.Rfl{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Eql{aa, ab, aA}, M.Val.Rfl{}, rest), c))

    case M.Val.Eql{+aa, +ab, +aA} M.Val.Lazy{+bt, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Eql{aa, ab, aA}, M.Val.Lazy{bt, benv}, rest), c))

    case M.Val.Eql{+aa, +ab, +aA} M.Val.Stop{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Eql{aa, ab, aA}, M.Val.Stop{}, rest), c))

    case M.Val.Rfl{} M.Val.Rigid{+bh, +bsp}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rfl{}, M.Val.Rigid{bh, bsp}, rest), c))

    case M.Val.Rfl{} M.Val.Lam{+bq, +bf, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rfl{}, M.Val.Lam{bq, bf, benv}, rest), c))

    case M.Val.Rfl{} M.Val.Prj{+bh, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rfl{}, M.Val.Prj{bh, benv}, rest), c))

    case M.Val.Rfl{} M.Val.Mat{+bj, +bh, +bm, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rfl{}, M.Val.Mat{bj, bh, bm, benv}, rest), c))

    case M.Val.Rfl{} M.Val.Efq{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rfl{}, M.Val.Efq{}, rest), c))

    case M.Val.Rfl{} M.Val.Typ{+bq}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rfl{}, M.Val.Typ{bq}, rest), c))

    case M.Val.Rfl{} M.Val.Min{+ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rfl{}, M.Val.Min{ba, bb}, rest), c))

    case M.Val.Rfl{} M.Val.All{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rfl{}, M.Val.All{bq, bA, bB, benv}, rest), c))

    case M.Val.Rfl{} M.Val.Sig{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rfl{}, M.Val.Sig{bq, bA, bB, benv}, rest), c))

    case M.Val.Rfl{} M.Val.Tup{+bq, +ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rfl{}, M.Val.Tup{bq, ba, bb}, rest), c))

    case M.Val.Rfl{} M.Val.Enu{+bks}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rfl{}, M.Val.Enu{bks}, rest), c))

    case M.Val.Rfl{} M.Val.Lab{+bj}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rfl{}, M.Val.Lab{bj}, rest), c))

    case M.Val.Rfl{} M.Val.Eql{+ba, +bb, +bA}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rfl{}, M.Val.Eql{ba, bb, bA}, rest), c))

    case M.Val.Rfl{} M.Val.Rfl{}:

      (sr, c => (P.conv_refl(ds, Bk.Term.Rfl{}), c))

    case M.Val.Rfl{} M.Val.Lazy{+bt, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rfl{}, M.Val.Lazy{bt, benv}, rest), c))

    case M.Val.Rfl{} M.Val.Stop{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Rfl{}, M.Val.Stop{}, rest), c))

    case M.Val.Lazy{+at, +aenv} M.Val.Rigid{+bh, +bsp}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lazy{at, aenv}, M.Val.Rigid{bh, bsp}, rest), c))

    case M.Val.Lazy{+at, +aenv} M.Val.Lam{+bq, +bf, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lazy{at, aenv}, M.Val.Lam{bq, bf, benv}, rest), c))

    case M.Val.Lazy{+at, +aenv} M.Val.Prj{+bh, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lazy{at, aenv}, M.Val.Prj{bh, benv}, rest), c))

    case M.Val.Lazy{+at, +aenv} M.Val.Mat{+bj, +bh, +bm, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lazy{at, aenv}, M.Val.Mat{bj, bh, bm, benv}, rest), c))

    case M.Val.Lazy{+at, +aenv} M.Val.Efq{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lazy{at, aenv}, M.Val.Efq{}, rest), c))

    case M.Val.Lazy{+at, +aenv} M.Val.Typ{+bq}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lazy{at, aenv}, M.Val.Typ{bq}, rest), c))

    case M.Val.Lazy{+at, +aenv} M.Val.Min{+ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lazy{at, aenv}, M.Val.Min{ba, bb}, rest), c))

    case M.Val.Lazy{+at, +aenv} M.Val.All{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lazy{at, aenv}, M.Val.All{bq, bA, bB, benv}, rest), c))

    case M.Val.Lazy{+at, +aenv} M.Val.Sig{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lazy{at, aenv}, M.Val.Sig{bq, bA, bB, benv}, rest), c))

    case M.Val.Lazy{+at, +aenv} M.Val.Tup{+bq, +ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lazy{at, aenv}, M.Val.Tup{bq, ba, bb}, rest), c))

    case M.Val.Lazy{+at, +aenv} M.Val.Enu{+bks}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lazy{at, aenv}, M.Val.Enu{bks}, rest), c))

    case M.Val.Lazy{+at, +aenv} M.Val.Lab{+bj}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lazy{at, aenv}, M.Val.Lab{bj}, rest), c))

    case M.Val.Lazy{+at, +aenv} M.Val.Eql{+ba, +bb, +bA}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lazy{at, aenv}, M.Val.Eql{ba, bb, bA}, rest), c))

    case M.Val.Lazy{+at, +aenv} M.Val.Rfl{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lazy{at, aenv}, M.Val.Rfl{}, rest), c))

    case M.Val.Lazy{+at, +aenv} M.Val.Lazy{+bt, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lazy{at, aenv}, M.Val.Lazy{bt, benv}, rest), c))

    case M.Val.Lazy{+at, +aenv} M.Val.Stop{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Lazy{at, aenv}, M.Val.Stop{}, rest), c))

    case M.Val.Stop{} M.Val.Rigid{+bh, +bsp}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Stop{}, M.Val.Rigid{bh, bsp}, rest), c))

    case M.Val.Stop{} M.Val.Lam{+bq, +bf, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Stop{}, M.Val.Lam{bq, bf, benv}, rest), c))

    case M.Val.Stop{} M.Val.Prj{+bh, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Stop{}, M.Val.Prj{bh, benv}, rest), c))

    case M.Val.Stop{} M.Val.Mat{+bj, +bh, +bm, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Stop{}, M.Val.Mat{bj, bh, bm, benv}, rest), c))

    case M.Val.Stop{} M.Val.Efq{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Stop{}, M.Val.Efq{}, rest), c))

    case M.Val.Stop{} M.Val.Typ{+bq}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Stop{}, M.Val.Typ{bq}, rest), c))

    case M.Val.Stop{} M.Val.Min{+ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Stop{}, M.Val.Min{ba, bb}, rest), c))

    case M.Val.Stop{} M.Val.All{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Stop{}, M.Val.All{bq, bA, bB, benv}, rest), c))

    case M.Val.Stop{} M.Val.Sig{+bq, +bA, +bB, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Stop{}, M.Val.Sig{bq, bA, bB, benv}, rest), c))

    case M.Val.Stop{} M.Val.Tup{+bq, +ba, +bb}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Stop{}, M.Val.Tup{bq, ba, bb}, rest), c))

    case M.Val.Stop{} M.Val.Enu{+bks}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Stop{}, M.Val.Enu{bks}, rest), c))

    case M.Val.Stop{} M.Val.Lab{+bj}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Stop{}, M.Val.Lab{bj}, rest), c))

    case M.Val.Stop{} M.Val.Eql{+ba, +bb, +bA}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Stop{}, M.Val.Eql{ba, bb, bA}, rest), c))

    case M.Val.Stop{} M.Val.Rfl{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Stop{}, M.Val.Rfl{}, rest), c))

    case M.Val.Stop{} M.Val.Lazy{+bt, +benv}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Stop{}, M.Val.Lazy{bt, benv}, rest), c))

    case M.Val.Stop{} M.Val.Stop{}:

      (Unit{}, c => Empty.absurd(Cv.Done(ds, ns, l, M.Val.Stop{}, M.Val.Stop{}, rest), c))

def parts(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~b1: Bind1(ns), ~b2: Bind2(ns)) -> Cv.Parts(Sc(ns), ds, ns):
  l => a => b => rest => sa => sb => sr => parts_sound(ds, ns, b1, b2, l, a, b, rest, sa, sb, sr)

# THE THEOREM. When C.Val.same says yes for two values that are well scoped under l binders,
# their terms convert in the theory of the book ds: for a table that agrees with the book,
# names that are apart, and the two binder equations
def same_sound(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~ag: V.Table.Agrees(ds, ns, tb), ~ap: V.Names.Apart(ns), ~b1: Bind1(ns), ~b2: Bind2(ns), +m: Nat, +l: Nat, +a: M.Val, +b: M.Val, +log: List<&2, Nat>, sa: V.Val.Scoped(ns, l, a), sb: V.Val.Scoped(ns, l, b), e: {Cv.Got.yes(C.Val.same(m, tb, l, a, b, log)) == True{} : Bool}) -> Th.Conv<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>:
  Cv.same_conv(ds, Sc(ns), ns, tb, forces(ds, ns, tb, ag, ap), parts(ds, ns, b1, b2), m, l, a, b, log, sa, sb, e)

# Peeling
# -------

# what C.Val.peel gives, when it is w, for the term s: nothing when the fuel ended (stop)
def Peel.Ok(stop: Bool, ds: List<&2, Bk.Def>, ns: Sh.Names, +l: Nat, s: Bk.Term, +w: M.Val) -> Type:
  match stop:
    case True{}:
      Unit
    case False{}:
      Sigma<Th.Pars<ds, s, V.Val.back(ns, l, w)>, _ => V.Val.Scoped(ns, l, w)>

def pk_step(-ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, stop: Bool, -s: Bk.Term, -s2: Bk.Term, -w: M.Val, run: Th.Pars<ds, s, s2>, x: Peel.Ok(stop, ds, ns, l, s2, w)) -> Peel.Ok(stop, ds, ns, l, s, w):
  match stop:
    case True{}:
      Unit{}
    case False{}:
      match x:
        case (r, sw):
          (P.trans(ds, s, s2, V.Val.back(ns, l, w), run, r), sw)

# a well scoped call on one more well scoped argument
def rigid_scoped(-ns: Sh.Names, -l: Nat, g: M.Head, -q: Bk.Quan, -x: M.Val, -xs: List<&2, M.Arg>, sx: V.Val.Scoped(ns, l, x), sg: V.Val.Scoped(ns, l, M.Val.Rigid{g, xs})) -> V.Val.Scoped(ns, l, M.Val.Rigid{g, Con{M.Arg{q, x}, xs}}):
  match g:
    case M.Head.Var{i}:
      ((sx, sg), Unit{})
    case M.Head.Def{d}:
      ((sx, sg), Unit{})
    case M.Head.Out{k}:
      ((sx, sg), Unit{})
    case M.Head.Cut{f}:
      ((sx, sg), Unit{})
    case M.Head.Rwt{e, P, f, env}:
      ((sx, sg), Unit{})

# the term of a well scoped value on well scoped arguments reduces to the term of what
# C.Val.peel gives for them, and that is well scoped
def peel_ok(n: Nat, -ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, v: M.Val, sp: List<&2, M.Arg>, sv: V.Val.Scoped(ns, l, v), ssp: V.Args.Scoped(ns, l, sp)) -> Peel.Ok(C.Val.is_stop(C.Val.peel(n, v, sp)), ds, ns, l, Ev.Term.spine(V.Args.back(ns, l, sp), V.Val.back(ns, l, v)), C.Val.peel(n, v, sp)):
  match n v sp:
    case 0n _ _:
      Unit{}
    case 1n++p M.Val.Stop{} Nil{}:
      Unit{}
    case 1n++p M.Val.Stop{} Con{y, yt}:
      Unit{}

    case 1n++p M.Val.Lazy{T.Tm.Var{+ti}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          %Equal.sym(Bk.Term, Ev.Env.sub(V.Env.back(ns, l, env), ti), V.Val.back(ns, l, M.Env.at(env, ti)), Mp.at_back(ns, l, env, ti, c)) : Peel.Ok(C.Val.is_stop(C.Val.peel(p, M.Env.at(env, ti), Nil{})), ds, ns, l, Ev.Term.spine(V.Args.back(ns, l, Nil{}), _), C.Val.peel(p, M.Env.at(env, ti), Nil{}))
          peel_ok(p, ds, ns, l, M.Env.at(env, ti), Nil{}, Ss.at_scoped(ns, l, env, ti, se), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Var{+ti}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          %Equal.sym(Bk.Term, Ev.Env.sub(V.Env.back(ns, l, env), ti), V.Val.back(ns, l, M.Env.at(env, ti)), Mp.at_back(ns, l, env, ti, c)) : Peel.Ok(C.Val.is_stop(C.Val.peel(p, M.Env.at(env, ti), Con{M.Arg{yq, y}, yt})), ds, ns, l, Ev.Term.spine(V.Args.back(ns, l, Con{M.Arg{yq, y}, yt}), _), C.Val.peel(p, M.Env.at(env, ti), Con{M.Arg{yq, y}, yt}))
          peel_ok(p, ds, ns, l, M.Env.at(env, ti), Con{M.Arg{yq, y}, yt}, Ss.at_scoped(ns, l, env, ti, se), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Ref{+td}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Def{td}, Nil{}}, Nil{}, (Unit{}, Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Ref{+td}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Def{td}, Nil{}}, Con{M.Arg{yq, y}, yt}, (Unit{}, Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Out{+tj}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Out{tj}, Nil{}}, Nil{}, (Unit{}, Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Out{+tj}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Out{tj}, Nil{}}, Con{M.Arg{yq, y}, yt}, (Unit{}, Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Ann{+tx, +tA}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          pk_step(ds, ns, l, C.Val.is_stop(C.Val.peel(p, M.Val.Lazy{tx, env}, Nil{})), Ev.Term.spine(V.Args.back(ns, l, Nil{}), Bk.Term.Ann{V.Tm.close(ns, l, tx, env, 0n), V.Tm.close(ns, l, tA, env, 0n)}), Ev.Term.spine(V.Args.back(ns, l, Nil{}), V.Tm.close(ns, l, tx, env, 0n)), C.Val.peel(p, M.Val.Lazy{tx, env}, Nil{}), Mp.spine_pars(ds, V.Args.back(ns, l, Nil{}), Bk.Term.Ann{V.Tm.close(ns, l, tx, env, 0n), V.Tm.close(ns, l, tA, env, 0n)}, V.Tm.close(ns, l, tx, env, 0n), P.one(ds, Bk.Term.Ann{V.Tm.close(ns, l, tx, env, 0n), V.Tm.close(ns, l, tA, env, 0n)}, V.Tm.close(ns, l, tx, env, 0n), Th.Par.unann{V.Tm.close(ns, l, tx, env, 0n), V.Tm.close(ns, l, tA, env, 0n), P.refl(ds, V.Tm.close(ns, l, tx, env, 0n)), {==}})), peel_ok(p, ds, ns, l, M.Val.Lazy{tx, env}, Nil{}, ((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tx), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), c), se), Unit{}), ssp))

    case 1n++p M.Val.Lazy{T.Tm.Ann{+tx, +tA}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          pk_step(ds, ns, l, C.Val.is_stop(C.Val.peel(p, M.Val.Lazy{tx, env}, Con{M.Arg{yq, y}, yt})), Ev.Term.spine(V.Args.back(ns, l, Con{M.Arg{yq, y}, yt}), Bk.Term.Ann{V.Tm.close(ns, l, tx, env, 0n), V.Tm.close(ns, l, tA, env, 0n)}), Ev.Term.spine(V.Args.back(ns, l, Con{M.Arg{yq, y}, yt}), V.Tm.close(ns, l, tx, env, 0n)), C.Val.peel(p, M.Val.Lazy{tx, env}, Con{M.Arg{yq, y}, yt}), Mp.spine_pars(ds, V.Args.back(ns, l, Con{M.Arg{yq, y}, yt}), Bk.Term.Ann{V.Tm.close(ns, l, tx, env, 0n), V.Tm.close(ns, l, tA, env, 0n)}, V.Tm.close(ns, l, tx, env, 0n), P.one(ds, Bk.Term.Ann{V.Tm.close(ns, l, tx, env, 0n), V.Tm.close(ns, l, tA, env, 0n)}, V.Tm.close(ns, l, tx, env, 0n), Th.Par.unann{V.Tm.close(ns, l, tx, env, 0n), V.Tm.close(ns, l, tA, env, 0n), P.refl(ds, V.Tm.close(ns, l, tx, env, 0n)), {==}})), peel_ok(p, ds, ns, l, M.Val.Lazy{tx, env}, Con{M.Arg{yq, y}, yt}, ((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tx), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), c), se), Unit{}), ssp))

    case 1n++p M.Val.Lazy{T.Tm.Let{+tq, +tv, +tf}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          pk_step(ds, ns, l, C.Val.is_stop(C.Val.peel(p, M.Val.Lazy{tf, Con{M.Val.Lazy{tv, env}, env}}, Nil{})), Ev.Term.spine(V.Args.back(ns, l, Nil{}), Bk.Term.Let{tq, V.Tm.close(ns, l, tv, env, 0n), V.Tm.close(ns, l, tf, env, 1n)}), Ev.Term.spine(V.Args.back(ns, l, Nil{}), V.Tm.close(ns, l, tf, Con{M.Val.Lazy{tv, env}, env}, 0n)), C.Val.peel(p, M.Val.Lazy{tf, Con{M.Val.Lazy{tv, env}, env}}, Nil{}), Mp.spine_pars(ds, V.Args.back(ns, l, Nil{}), Bk.Term.Let{tq, V.Tm.close(ns, l, tv, env, 0n), V.Tm.close(ns, l, tf, env, 1n)}, V.Tm.close(ns, l, tf, Con{M.Val.Lazy{tv, env}, env}, 0n), Mp.unlet_pars(ds, ns, l, tq, tf, env, M.Val.Lazy{tv, env})), peel_ok(p, ds, ns, l, M.Val.Lazy{tf, Con{M.Val.Lazy{tv, env}, env}}, Nil{}, ((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, tv), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tf), 1n+V.Env.len(env)), c), ((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tv), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tf), 1n+V.Env.len(env)), c), se), se)), Unit{}), ssp))

    case 1n++p M.Val.Lazy{T.Tm.Let{+tq, +tv, +tf}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          pk_step(ds, ns, l, C.Val.is_stop(C.Val.peel(p, M.Val.Lazy{tf, Con{M.Val.Lazy{tv, env}, env}}, Con{M.Arg{yq, y}, yt})), Ev.Term.spine(V.Args.back(ns, l, Con{M.Arg{yq, y}, yt}), Bk.Term.Let{tq, V.Tm.close(ns, l, tv, env, 0n), V.Tm.close(ns, l, tf, env, 1n)}), Ev.Term.spine(V.Args.back(ns, l, Con{M.Arg{yq, y}, yt}), V.Tm.close(ns, l, tf, Con{M.Val.Lazy{tv, env}, env}, 0n)), C.Val.peel(p, M.Val.Lazy{tf, Con{M.Val.Lazy{tv, env}, env}}, Con{M.Arg{yq, y}, yt}), Mp.spine_pars(ds, V.Args.back(ns, l, Con{M.Arg{yq, y}, yt}), Bk.Term.Let{tq, V.Tm.close(ns, l, tv, env, 0n), V.Tm.close(ns, l, tf, env, 1n)}, V.Tm.close(ns, l, tf, Con{M.Val.Lazy{tv, env}, env}, 0n), Mp.unlet_pars(ds, ns, l, tq, tf, env, M.Val.Lazy{tv, env})), peel_ok(p, ds, ns, l, M.Val.Lazy{tf, Con{M.Val.Lazy{tv, env}, env}}, Con{M.Arg{yq, y}, yt}, ((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, tv), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tf), 1n+V.Env.len(env)), c), ((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tv), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tf), 1n+V.Env.len(env)), c), se), se)), Unit{}), ssp))

    case 1n++p M.Val.Lazy{T.Tm.Typ{+tq}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Typ{M.Val.Lazy{tq, env}}, Nil{}, (((c, se), Unit{}), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Typ{+tq}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Typ{M.Val.Lazy{tq, env}}, Con{M.Arg{yq, y}, yt}, (((c, se), Unit{}), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Min{+ta, +tb2}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Min{M.Val.Lazy{ta, env}, M.Val.Lazy{tb2, env}}, Nil{}, ((((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), c), se), Unit{}), ((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), c), se), Unit{})), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Min{+ta, +tb2}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Min{M.Val.Lazy{ta, env}, M.Val.Lazy{tb2, env}}, Con{M.Arg{yq, y}, yt}, ((((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), c), se), Unit{}), ((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), c), se), Unit{})), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.All{+tq, +tA, +tB}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.All{tq, M.Val.Lazy{tA, env}, tB, env}, Nil{}, ((((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tB), 1n+V.Env.len(env)), c), se), Unit{}), (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tB), 1n+V.Env.len(env)), c), se)), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.All{+tq, +tA, +tB}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.All{tq, M.Val.Lazy{tA, env}, tB, env}, Con{M.Arg{yq, y}, yt}, ((((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tB), 1n+V.Env.len(env)), c), se), Unit{}), (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tB), 1n+V.Env.len(env)), c), se)), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Lam{+tq, +tf}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Lam{tq, tf, env}, Nil{}, ((c, se), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Lam{+tq, +tf}, +env} Con{M.Arg{+xq, +x}, +rest}:
      match sv:
        case ((+c, +se), _):
          match ssp:
            case (sx, sr):
              pk_step(ds, ns, l, C.Val.is_stop(C.Val.peel(p, M.Val.Lazy{tf, Con{x, env}}, rest)), Ev.Term.spine(V.Args.back(ns, l, rest), Bk.Term.App{xq, Bk.Term.Lam{tq, V.Tm.close(ns, l, tf, env, 1n)}, V.Val.back(ns, l, x)}), Ev.Term.spine(V.Args.back(ns, l, rest), V.Tm.close(ns, l, tf, Con{x, env}, 0n)), C.Val.peel(p, M.Val.Lazy{tf, Con{x, env}}, rest), Mp.spine_pars(ds, V.Args.back(ns, l, rest), Bk.Term.App{xq, Bk.Term.Lam{tq, V.Tm.close(ns, l, tf, env, 1n)}, V.Val.back(ns, l, x)}, V.Tm.close(ns, l, tf, Con{x, env}, 0n), Mp.beta_pars(ds, ns, l, xq, tq, tf, env, x)), peel_ok(p, ds, ns, l, M.Val.Lazy{tf, Con{x, env}}, rest, ((c, Ss.con_scoped(ns, l, x, env, sx, se)), Unit{}), sr))

    case 1n++p M.Val.Lazy{T.Tm.App{+tq, +tf, +tx}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Lazy{tf, env}, Con{M.Arg{tq, M.Val.Lazy{tx, env}}, Nil{}}, ((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tf), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tx), V.Env.len(env)), c), se), Unit{}), (((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, tf), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tx), V.Env.len(env)), c), se), Unit{}), ssp))

    case 1n++p M.Val.Lazy{T.Tm.App{+tq, +tf, +tx}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Lazy{tf, env}, Con{M.Arg{tq, M.Val.Lazy{tx, env}}, Con{M.Arg{yq, y}, yt}}, ((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tf), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tx), V.Env.len(env)), c), se), Unit{}), (((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, tf), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tx), V.Env.len(env)), c), se), Unit{}), ssp))

    case 1n++p M.Val.Lazy{T.Tm.Sig{+tq, +tA, +tB}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Sig{tq, M.Val.Lazy{tA, env}, tB, env}, Nil{}, ((((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tB), 1n+V.Env.len(env)), c), se), Unit{}), (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tB), 1n+V.Env.len(env)), c), se)), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Sig{+tq, +tA, +tB}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Sig{tq, M.Val.Lazy{tA, env}, tB, env}, Con{M.Arg{yq, y}, yt}, ((((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tB), 1n+V.Env.len(env)), c), se), Unit{}), (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tB), 1n+V.Env.len(env)), c), se)), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Tup{+tq, +ta, +tb2}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Tup{tq, M.Val.Lazy{ta, env}, M.Val.Lazy{tb2, env}}, Nil{}, ((((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), c), se), Unit{}), ((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), c), se), Unit{})), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Tup{+tq, +ta, +tb2}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Tup{tq, M.Val.Lazy{ta, env}, M.Val.Lazy{tb2, env}}, Con{M.Arg{yq, y}, yt}, ((((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), c), se), Unit{}), ((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), c), se), Unit{})), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Prj{+th}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Prj{th, env}, Nil{}, ((c, se), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Prj{+th}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Prj{th, env}, Con{M.Arg{yq, y}, yt}, ((c, se), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Enu{+tks}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Enu{tks}, Nil{}, (Unit{}, Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Enu{+tks}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Enu{tks}, Con{M.Arg{yq, y}, yt}, (Unit{}, Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Lab{+tj}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Lab{tj}, Nil{}, (Unit{}, Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Lab{+tj}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Lab{tj}, Con{M.Arg{yq, y}, yt}, (Unit{}, Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Mat{+tj, +th, +tm}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Mat{tj, th, tm, env}, Nil{}, ((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, th), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tm), V.Env.len(env)), c), (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, th), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tm), V.Env.len(env)), c), se)), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Mat{+tj, +th, +tm}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Mat{tj, th, tm, env}, Con{M.Arg{yq, y}, yt}, ((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, th), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tm), V.Env.len(env)), c), (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, th), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tm), V.Env.len(env)), c), se)), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Efq{}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Efq{}, Nil{}, (Unit{}, Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Efq{}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Efq{}, Con{M.Arg{yq, y}, yt}, (Unit{}, Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Eql{+ta, +tb2, +tA}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Eql{M.Val.Lazy{ta, env}, M.Val.Lazy{tb2, env}, M.Val.Lazy{tA, env}}, Nil{}, ((((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), K.and.l(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), c)), se), Unit{}), (((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), K.and.l(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), c)), se), Unit{}), ((K.and.r(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), c), se), Unit{}))), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Eql{+ta, +tb2, +tA}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Eql{M.Val.Lazy{ta, env}, M.Val.Lazy{tb2, env}, M.Val.Lazy{tA, env}}, Con{M.Arg{yq, y}, yt}, ((((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), K.and.l(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), c)), se), Unit{}), (((K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env)), K.and.l(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), c)), se), Unit{}), ((K.and.r(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, ta), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tb2), V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tA), V.Env.len(env)), c), se), Unit{}))), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Rfl{}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Rfl{}, Nil{}, (Unit{}, Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Rfl{}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Rfl{}, Con{M.Arg{yq, y}, yt}, (Unit{}, Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Rwt{+te, +tP, +tf}, +env} Nil{}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Rwt{M.Val.Lazy{te, env}, tP, tf, env}, Nil{}}, Nil{}, ((((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, te), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tP), 2n+V.Env.len(env)), K.and.l(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, te), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tP), 2n+V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tf), V.Env.len(env)), c)), se), Unit{}), (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, te), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tP), 2n+V.Env.len(env)), K.and.l(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, te), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tP), 2n+V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tf), V.Env.len(env)), c)), (K.and.r(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, te), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tP), 2n+V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tf), V.Env.len(env)), c), se))), Unit{}), ssp)

    case 1n++p M.Val.Lazy{T.Tm.Rwt{+te, +tP, +tf}, +env} Con{M.Arg{+yq, +y}, +yt}:
      match sv:
        case ((+c, +se), _):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Rwt{M.Val.Lazy{te, env}, tP, tf, env}, Nil{}}, Con{M.Arg{yq, y}, yt}, ((((K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, te), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tP), 2n+V.Env.len(env)), K.and.l(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, te), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tP), 2n+V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tf), V.Env.len(env)), c)), se), Unit{}), (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, te), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tP), 2n+V.Env.len(env)), K.and.l(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, te), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tP), 2n+V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tf), V.Env.len(env)), c)), (K.and.r(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, te), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, tP), 2n+V.Env.len(env))), Th.Term.is_closed(Mn.Tm.back(ns, tf), V.Env.len(env)), c), se))), Unit{}), ssp)

    case 1n++p M.Val.Rigid{+ah, +asp} Nil{}:
      (P.one(ds, V.Val.back(ns, l, M.Val.Rigid{ah, asp}), V.Val.back(ns, l, M.Val.Rigid{ah, asp}), P.refl(ds, V.Val.back(ns, l, M.Val.Rigid{ah, asp}))), sv)

    case 1n++p M.Val.Rigid{+ah, +asp} Con{M.Arg{+xq, +x}, +rest}:
      match ssp:
        case (sx, sr):
          %Cv.back_app(ns, l, ah, xq, x, asp) : Peel.Ok(C.Val.is_stop(C.Val.peel(p, M.Val.Rigid{ah, Con{M.Arg{xq, x}, asp}}, rest)), ds, ns, l, Ev.Term.spine(V.Args.back(ns, l, rest), _), C.Val.peel(p, M.Val.Rigid{ah, Con{M.Arg{xq, x}, asp}}, rest))
          peel_ok(p, ds, ns, l, M.Val.Rigid{ah, Con{M.Arg{xq, x}, asp}}, rest, rigid_scoped(ns, l, ah, xq, x, asp, sx, sv), sr)

    case 1n++p M.Val.Lam{+aq, +af, +aenv} Nil{}:
      (P.one(ds, V.Val.back(ns, l, M.Val.Lam{aq, af, aenv}), V.Val.back(ns, l, M.Val.Lam{aq, af, aenv}), P.refl(ds, V.Val.back(ns, l, M.Val.Lam{aq, af, aenv}))), sv)

    case 1n++p M.Val.Lam{+tq, +tf, +env} Con{M.Arg{+xq, +x}, +rest}:
      match sv:
        case ((+c, +se), _):
          match ssp:
            case (sx, sr):
              pk_step(ds, ns, l, C.Val.is_stop(C.Val.peel(p, M.Val.Lazy{tf, Con{x, env}}, rest)), Ev.Term.spine(V.Args.back(ns, l, rest), Bk.Term.App{xq, Bk.Term.Lam{tq, V.Tm.close(ns, l, tf, env, 1n)}, V.Val.back(ns, l, x)}), Ev.Term.spine(V.Args.back(ns, l, rest), V.Tm.close(ns, l, tf, Con{x, env}, 0n)), C.Val.peel(p, M.Val.Lazy{tf, Con{x, env}}, rest), Mp.spine_pars(ds, V.Args.back(ns, l, rest), Bk.Term.App{xq, Bk.Term.Lam{tq, V.Tm.close(ns, l, tf, env, 1n)}, V.Val.back(ns, l, x)}, V.Tm.close(ns, l, tf, Con{x, env}, 0n), Mp.beta_pars(ds, ns, l, xq, tq, tf, env, x)), peel_ok(p, ds, ns, l, M.Val.Lazy{tf, Con{x, env}}, rest, ((c, Ss.con_scoped(ns, l, x, env, sx, se)), Unit{}), sr))

    case 1n++p M.Val.Prj{+ah, +aenv} Nil{}:
      (P.one(ds, V.Val.back(ns, l, M.Val.Prj{ah, aenv}), V.Val.back(ns, l, M.Val.Prj{ah, aenv}), P.refl(ds, V.Val.back(ns, l, M.Val.Prj{ah, aenv}))), sv)

    case 1n++p M.Val.Prj{+ah, +aenv} Con{M.Arg{+xq, +x}, +rest}:
      match ssp:
        case (sx, sr):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{xq, x}, Nil{}}}, rest, ((sx, (sv, Unit{})), Unit{}), sr)

    case 1n++p M.Val.Mat{+aj, +ah, +am, +aenv} Nil{}:
      (P.one(ds, V.Val.back(ns, l, M.Val.Mat{aj, ah, am, aenv}), V.Val.back(ns, l, M.Val.Mat{aj, ah, am, aenv}), P.refl(ds, V.Val.back(ns, l, M.Val.Mat{aj, ah, am, aenv}))), sv)

    case 1n++p M.Val.Mat{+aj, +ah, +am, +aenv} Con{M.Arg{+xq, +x}, +rest}:
      match ssp:
        case (sx, sr):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{xq, x}, Nil{}}}, rest, ((sx, (sv, Unit{})), Unit{}), sr)

    case 1n++p M.Val.Efq{} Nil{}:
      (P.one(ds, V.Val.back(ns, l, M.Val.Efq{}), V.Val.back(ns, l, M.Val.Efq{}), P.refl(ds, V.Val.back(ns, l, M.Val.Efq{}))), sv)

    case 1n++p M.Val.Efq{} Con{M.Arg{+xq, +x}, +rest}:
      match ssp:
        case (sx, sr):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Cut{M.Val.Efq{}}, Con{M.Arg{xq, x}, Nil{}}}, rest, ((sx, (sv, Unit{})), Unit{}), sr)

    case 1n++p M.Val.Typ{+aq} Nil{}:
      (P.one(ds, V.Val.back(ns, l, M.Val.Typ{aq}), V.Val.back(ns, l, M.Val.Typ{aq}), P.refl(ds, V.Val.back(ns, l, M.Val.Typ{aq}))), sv)

    case 1n++p M.Val.Typ{+aq} Con{M.Arg{+xq, +x}, +rest}:
      match ssp:
        case (sx, sr):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Cut{M.Val.Typ{aq}}, Con{M.Arg{xq, x}, Nil{}}}, rest, ((sx, (sv, Unit{})), Unit{}), sr)

    case 1n++p M.Val.Min{+aa, +ab} Nil{}:
      (P.one(ds, V.Val.back(ns, l, M.Val.Min{aa, ab}), V.Val.back(ns, l, M.Val.Min{aa, ab}), P.refl(ds, V.Val.back(ns, l, M.Val.Min{aa, ab}))), sv)

    case 1n++p M.Val.Min{+aa, +ab} Con{M.Arg{+xq, +x}, +rest}:
      match ssp:
        case (sx, sr):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Cut{M.Val.Min{aa, ab}}, Con{M.Arg{xq, x}, Nil{}}}, rest, ((sx, (sv, Unit{})), Unit{}), sr)

    case 1n++p M.Val.All{+aq, +aA, +aB, +aenv} Nil{}:
      (P.one(ds, V.Val.back(ns, l, M.Val.All{aq, aA, aB, aenv}), V.Val.back(ns, l, M.Val.All{aq, aA, aB, aenv}), P.refl(ds, V.Val.back(ns, l, M.Val.All{aq, aA, aB, aenv}))), sv)

    case 1n++p M.Val.All{+aq, +aA, +aB, +aenv} Con{M.Arg{+xq, +x}, +rest}:
      match ssp:
        case (sx, sr):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Cut{M.Val.All{aq, aA, aB, aenv}}, Con{M.Arg{xq, x}, Nil{}}}, rest, ((sx, (sv, Unit{})), Unit{}), sr)

    case 1n++p M.Val.Sig{+aq, +aA, +aB, +aenv} Nil{}:
      (P.one(ds, V.Val.back(ns, l, M.Val.Sig{aq, aA, aB, aenv}), V.Val.back(ns, l, M.Val.Sig{aq, aA, aB, aenv}), P.refl(ds, V.Val.back(ns, l, M.Val.Sig{aq, aA, aB, aenv}))), sv)

    case 1n++p M.Val.Sig{+aq, +aA, +aB, +aenv} Con{M.Arg{+xq, +x}, +rest}:
      match ssp:
        case (sx, sr):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Cut{M.Val.Sig{aq, aA, aB, aenv}}, Con{M.Arg{xq, x}, Nil{}}}, rest, ((sx, (sv, Unit{})), Unit{}), sr)

    case 1n++p M.Val.Tup{+aq, +aa, +ab} Nil{}:
      (P.one(ds, V.Val.back(ns, l, M.Val.Tup{aq, aa, ab}), V.Val.back(ns, l, M.Val.Tup{aq, aa, ab}), P.refl(ds, V.Val.back(ns, l, M.Val.Tup{aq, aa, ab}))), sv)

    case 1n++p M.Val.Tup{+aq, +aa, +ab} Con{M.Arg{+xq, +x}, +rest}:
      match ssp:
        case (sx, sr):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Cut{M.Val.Tup{aq, aa, ab}}, Con{M.Arg{xq, x}, Nil{}}}, rest, ((sx, (sv, Unit{})), Unit{}), sr)

    case 1n++p M.Val.Enu{+aks} Nil{}:
      (P.one(ds, V.Val.back(ns, l, M.Val.Enu{aks}), V.Val.back(ns, l, M.Val.Enu{aks}), P.refl(ds, V.Val.back(ns, l, M.Val.Enu{aks}))), sv)

    case 1n++p M.Val.Enu{+aks} Con{M.Arg{+xq, +x}, +rest}:
      match ssp:
        case (sx, sr):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Cut{M.Val.Enu{aks}}, Con{M.Arg{xq, x}, Nil{}}}, rest, ((sx, (sv, Unit{})), Unit{}), sr)

    case 1n++p M.Val.Lab{+aj} Nil{}:
      (P.one(ds, V.Val.back(ns, l, M.Val.Lab{aj}), V.Val.back(ns, l, M.Val.Lab{aj}), P.refl(ds, V.Val.back(ns, l, M.Val.Lab{aj}))), sv)

    case 1n++p M.Val.Lab{+aj} Con{M.Arg{+xq, +x}, +rest}:
      match ssp:
        case (sx, sr):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Cut{M.Val.Lab{aj}}, Con{M.Arg{xq, x}, Nil{}}}, rest, ((sx, (sv, Unit{})), Unit{}), sr)

    case 1n++p M.Val.Eql{+aa, +ab, +aA} Nil{}:
      (P.one(ds, V.Val.back(ns, l, M.Val.Eql{aa, ab, aA}), V.Val.back(ns, l, M.Val.Eql{aa, ab, aA}), P.refl(ds, V.Val.back(ns, l, M.Val.Eql{aa, ab, aA}))), sv)

    case 1n++p M.Val.Eql{+aa, +ab, +aA} Con{M.Arg{+xq, +x}, +rest}:
      match ssp:
        case (sx, sr):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Cut{M.Val.Eql{aa, ab, aA}}, Con{M.Arg{xq, x}, Nil{}}}, rest, ((sx, (sv, Unit{})), Unit{}), sr)

    case 1n++p M.Val.Rfl{} Nil{}:
      (P.one(ds, V.Val.back(ns, l, M.Val.Rfl{}), V.Val.back(ns, l, M.Val.Rfl{}), P.refl(ds, V.Val.back(ns, l, M.Val.Rfl{}))), sv)

    case 1n++p M.Val.Rfl{} Con{M.Arg{+xq, +x}, +rest}:
      match ssp:
        case (sx, sr):
          peel_ok(p, ds, ns, l, M.Val.Rigid{M.Head.Cut{M.Val.Rfl{}}, Con{M.Arg{xq, x}, Nil{}}}, rest, ((sx, (sv, Unit{})), Unit{}), sr)

def peel_fin(-ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, -v: M.Val, stop: Bool, -w: M.Val, x: Peel.Ok(stop, ds, ns, l, V.Val.back(ns, l, v), w)) -> Cv.Forced.if(Sc(ns), stop, ds, ns, l, v, w):
  match stop:
    case True{}:
      Unit{}
    case False{}:
      x

# PEELS: C.Val.peel reaches its result by steps of the theory, and keeps values well scoped
def peels(~ds: List<&2, Bk.Def>, ~ns: Sh.Names) -> Cv.Peels(Sc(ns), ds, ns):
  l0 => v0 => sv => (+l = l0; +v = v0; peel_fin(ds, ns, l, v, C.Val.is_stop(C.Val.peel(1000n, v, Nil{})), C.Val.peel(1000n, v, Nil{}), peel_ok(1000n, ds, ns, l, v, Nil{}, sv, Unit{})))

# when C.Val.alike says yes for two values that are well scoped under l binders, their terms
# convert in the theory of the book ds, with no table of bodies
def alike_sound(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~b1: Bind1(ns), ~b2: Bind2(ns), +l: Nat, +a: M.Val, +b: M.Val, sa: V.Val.Scoped(ns, l, a), sb: V.Val.Scoped(ns, l, b), e: {C.Val.alike(l, a, b) == True{} : Bool}) -> Th.Conv<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>:
  Cv.alike_conv(ds, Sc(ns), ns, peels(ds, ns), parts(ds, ns, b1, b2), l, a, b, sa, sb, e)

# The binder equations
# --------------------
#
# Bind1 and Bind2 at one value each, by computation: a closure of one value, itself a closure
# of the variable of the level 1, under 2 binders.
def bind1_at(ns: Sh.Names) -> {V.Val.back(ns, 3n, M.Val.Lazy{T.Tm.Lam{Bk.Quan.Q1{}, T.Tm.App{Bk.Quan.Q1{}, T.Tm.Var{0n}, T.Tm.App{Bk.Quan.Q1{}, T.Tm.Var{1n}, T.Tm.Var{2n}}}}, Con{C.Val.var(2n), Con{M.Val.Lam{Bk.Quan.Q1{}, T.Tm.Var{1n}, Con{C.Val.var(1n), Nil{}}}, Nil{}}}}) == V.Tm.close(ns, 2n, T.Tm.Lam{Bk.Quan.Q1{}, T.Tm.App{Bk.Quan.Q1{}, T.Tm.Var{0n}, T.Tm.App{Bk.Quan.Q1{}, T.Tm.Var{1n}, T.Tm.Var{2n}}}}, Con{M.Val.Lam{Bk.Quan.Q1{}, T.Tm.Var{1n}, Con{C.Val.var(1n), Nil{}}}, Nil{}}, 1n) : Bk.Term}:
  {==}

def bind2_at(ns: Sh.Names) -> {V.Val.back(ns, 4n, M.Val.Lazy{T.Tm.Lam{Bk.Quan.Q1{}, T.Tm.App{Bk.Quan.Q1{}, T.Tm.Var{1n}, T.Tm.App{Bk.Quan.Q1{}, T.Tm.Var{2n}, T.Tm.Var{3n}}}}, Con{C.Val.var(3n), Con{C.Val.var(2n), Con{M.Val.Lam{Bk.Quan.Q1{}, T.Tm.Var{1n}, Con{C.Val.var(1n), Nil{}}}, Nil{}}}}}) == V.Tm.close(ns, 2n, T.Tm.Lam{Bk.Quan.Q1{}, T.Tm.App{Bk.Quan.Q1{}, T.Tm.Var{1n}, T.Tm.App{Bk.Quan.Q1{}, T.Tm.Var{2n}, T.Tm.Var{3n}}}}, Con{M.Val.Lam{Bk.Quan.Q1{}, T.Tm.Var{1n}, Con{C.Val.var(1n), Nil{}}}, Nil{}}, 2n) : Bk.Term}:
  {==}

# Open
# ----
#
# Bind1 and Bind2 are hypotheses of same_sound. They are equations of the kernel's
# substitution (Ev.Term.subst, Ev.Term.shift) and of V.Env.back, with no step of the theory.
# With ups(es) for Th.Term.up of each term of es, they follow from:
#
#   back_up: V.Env.Scoped(ns, l, vs) gives
#     {V.Env.back(ns, 1n+l, vs) == ups(V.Env.back(ns, l, vs))}
#     by the cases of V.Env.back, with up_env for a second level, and for a closure:
#   shift_subst: {Th.Term.is_closed(t, Nat.add(d, len(es))) == True{}} gives
#     {Ev.Term.shift(Ev.Term.subst(t, es, d), 1n, d) == Ev.Term.subst(t, ups(es), d)}
#     whose case of a variable asks
#     {Ev.Term.shift(Ev.Term.shift(x, a, c), 1n, Nat.add(c, a)) == Ev.Term.shift(Ev.Term.shift(x, 1n, c), a, c)}
#   unshift_var: {Ev.Term.subst(Ev.Term.shift(u, 1n, 1n+d), Con{Bk.Term.Var{0n}, Nil{}}, d) == u}
#
# Then, by subst_inst.at of ../../../Theory/proofs/subst.bend, shift_subst and unshift_var:
#   {Ev.Term.subst(t, Con{Bk.Term.Var{0n}, ups(es)}, d) == Ev.Term.subst(t, es, 1n+d)}
# which is Bind1 at d = 0, and Bind2 at d = 0 and then at d = 1. None of the three is in
# ../../../Theory/proofs yet. No case is known to fail.
#

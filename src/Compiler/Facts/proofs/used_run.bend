# Facts: a run reads only the defs that its term can reach
# =======================================================
#
# Two books that give the same def for each name of a list, with all names of these defs in the
# list, run a term with names of the list alike.

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Names/proof.bend as Np
import ../../Build/proofs/kit.bend as K
import ./used_names.bend as N

def P2(A: Type) -> Type:
  Sigma<A, _ => A>

def Eq2(-A: Type, p: P2(A)) -> Type:
  match p:
    case Tuple{x, y}:
      {x == y : A}

# Terms with names of the list
# ----------------------------

def envs(e: List<&2, Bk.Term>, +N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match e:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Bool.and(N.known(t, N), envs(rest, N))

def args(xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{El.Arg{_, t}, rest}:
      Bool.and(N.known(t, N), args(rest, N))

def one(m: Maybe<Bk.Term>, N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match m:
    case Some{t}:
      N.known(t, N)
    case None{}:
      True{}

def two(m: Maybe<Maybe<Bk.Term>>, N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match m:
    case Some{r}:
      one(r, N)
    case None{}:
      True{}

type ShiftC is Data:
  ShiftC{d: Nat, N: List<&2, List<&2, Word(8n)>>}

def shift.p(sc: ShiftC, c: Nat, t: Bk.Term) -> Bool:
  match sc:
    case ShiftC{_, N}:
      N.known(t, N)

def shift.q(sc: ShiftC, c: Nat, t: Bk.Term) -> Bool:
  match sc:
    case ShiftC{d, N}:
      N.known(El.Term.shift(t, d, c), N)

def shift.pr(sc: ShiftC, c: Nat, k: List<&2, Word(8n)>) -> Bool:
  match sc:
    case ShiftC{_, N}:
      N.has(N, k)

def shift.ep(sc: ShiftC, +c: Nat) -> {Vt.term.def_f(Bool, shift.p(sc, c)) == Vt.term.bstep(~ShiftC, ~Nat, ~True{}, ~(n => e => Nat.add(n, e)), ~(_ => _ => _ => True{}), ~shift.pr, ~shift.p, sc, c) : Bk.Term -> Bool}:
  match sc:
    case ShiftC{_, _}:
      {==}

def shift.eq(sc: ShiftC, +c: Nat) -> {Vt.term.def_f(Bool, shift.q(sc, c)) == Vt.term.bstep(~ShiftC, ~Nat, ~True{}, ~(n => e => Nat.add(n, e)), ~(_ => _ => _ => True{}), ~shift.pr, ~shift.q, sc, c) : Bk.Term -> Bool}:
  match sc:
    case ShiftC{_, _}:
      {==}

def shift(t: Bk.Term, +d: Nat, +c: Nat, +N: List<&2, List<&2, Word(8n)>>, +hh: {N.known(t, N) == True{} : Bool}) -> {N.known(El.Term.shift(t, d, c), N) == True{} : Bool}:
  Vt.term.bool_imp(~ShiftC, ~(_ => Unit), ~Nat, ~True{}, ~True{}, ~(n => e => Nat.add(n, e)),
    ~shift.p, ~shift.q, ~(_ => _ => _ => True{}), ~(_ => _ => _ => True{}), ~shift.pr, ~shift.pr,
    ~(+sc => +c0 => shift.ep(sc, c0)), ~(+sc => +c0 => shift.eq(sc, c0)),
    ~(_ => _ => _ => _ => _ => {==}), ~(_ => _ => _ => _ => +h => h),
    t, ShiftC{d, N}, Unit{}, c, hh)

def sub(e: List<&2, Bk.Term>, i: Nat, +N: List<&2, List<&2, Word(8n)>>, +h: {envs(e, N) == True{} : Bool}) -> {N.known(El.Env.sub(e, i), N) == True{} : Bool}:
  match e i:
    case Nil{} j:
      {==}
    case Con{+x, +rest} 0n:
      Kt.and.l(N.known(x, N), envs(rest, N), h)
    case Con{+x, +rest} 1n+j:
      sub(rest, j, N, Kt.and.r(N.known(x, N), envs(rest, N), h))

def lift.at(b: Bool, -i: Nat, -v: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, h: {N.known(v, N) == True{} : Bool}) -> {N.known(El.Term.lift.at(b, i, v), N) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def lift(+e: List<&2, Bk.Term>, d: Nat, +i: Nat, +N: List<&2, List<&2, Word(8n)>>, +h: {envs(e, N) == True{} : Bool}) -> {N.known(El.Term.lift(e, d, i), N) == True{} : Bool}:
  match d:
    case 0n:
      sub(e, i, N, h)
    case 1n++p:
      lift.at(Nat.is_lt(i, 1n+p), i, El.Term.shift(El.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n), N, shift(El.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n, N, sub(e, Nat.sub(i, 1n+p), N, h)))

type SubstC is Data:
  SubstC{e: List<&2, Bk.Term>, N: List<&2, List<&2, Word(8n)>>}

def SubstW(sc: SubstC) -> Data:
  match sc:
    case SubstC{e, N}:
      {envs(e, N) == True{} : Bool}

def subst.p(sc: SubstC, c: Nat, t: Bk.Term) -> Bool:
  match sc:
    case SubstC{_, N}:
      N.known(t, N)

def subst.q(sc: SubstC, c: Nat, t: Bk.Term) -> Bool:
  match sc:
    case SubstC{e, N}:
      N.known(El.Term.subst(t, e, c), N)

def subst.qv(sc: SubstC, c: Nat, i: Nat) -> Bool:
  match sc:
    case SubstC{e, N}:
      N.known(El.Term.lift(e, c, i), N)

def subst.pr(sc: SubstC, c: Nat, k: List<&2, Word(8n)>) -> Bool:
  match sc:
    case SubstC{_, N}:
      N.has(N, k)

def subst.ep(sc: SubstC, +c: Nat) -> {Vt.term.def_f(Bool, subst.p(sc, c)) == Vt.term.bstep(~SubstC, ~Nat, ~True{}, ~(n => e => Nat.add(n, e)), ~(_ => _ => _ => True{}), ~subst.pr, ~subst.p, sc, c) : Bk.Term -> Bool}:
  match sc:
    case SubstC{_, _}:
      {==}

def subst.eq(sc: SubstC, +c: Nat) -> {Vt.term.def_f(Bool, subst.q(sc, c)) == Vt.term.bstep(~SubstC, ~Nat, ~True{}, ~(n => e => Nat.add(n, e)), ~subst.qv, ~subst.pr, ~subst.q, sc, c) : Bk.Term -> Bool}:
  match sc:
    case SubstC{_, _}:
      {==}

def subst.hv(sc: SubstC, +w: SubstW(sc), +d: Nat, +i: Nat, +h: {True{} == True{} : Bool}) -> {subst.qv(sc, d, i) == True{} : Bool}:
  match sc:
    case SubstC{e, N}:
      lift(e, d, i, N, w)

def subst(t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +N: List<&2, List<&2, Word(8n)>>, +hh: {N.known(t, N) == True{} : Bool}, +g: {envs(e, N) == True{} : Bool}) -> {N.known(El.Term.subst(t, e, d), N) == True{} : Bool}:
  Vt.term.bool_imp(~SubstC, ~SubstW, ~Nat, ~True{}, ~True{}, ~(n => e0 => Nat.add(n, e0)),
    ~subst.p, ~subst.q, ~(_ => _ => _ => True{}), ~subst.qv, ~subst.pr, ~subst.pr,
    ~(+sc => +c0 => subst.ep(sc, c0)), ~(+sc => +c0 => subst.eq(sc, c0)),
    ~(+sc => +w => +c0 => +i => +h => subst.hv(sc, w, c0, i, h)), ~(_ => _ => _ => _ => +h => h),
    t, SubstC{e, N}, g, d, hh)

def inst(+f: Bk.Term, +v: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, h: {N.known(f, N) == True{} : Bool}, g: {N.known(v, N) == True{} : Bool}) -> {N.known(El.Term.inst(f, v), N) == True{} : Bool}:
  subst(f, Con{v, Nil{}}, 0n, N, h, N.both(N.known(v, N), True{}, g, {==}))

def spine(xs: List<&2, El.Arg>, +t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +h: {args(xs, N) == True{} : Bool}, g: {N.known(t, N) == True{} : Bool}) -> {N.known(El.Term.spine(xs, t), N) == True{} : Bool}:
  match xs:
    case Nil{}:
      g
    case Con{El.Arg{+q, +x}, +rest}:
      spine(rest, Bk.Term.App{q, t, x}, N, Kt.and.r(N.known(x, N), args(rest, N), h), N.both(N.known(t, N), N.known(x, N), g, Kt.and.l(N.known(x, N), args(rest, N), h)))

def head(t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(t, N) == True{} : Bool}) -> {N.known(El.Term.head(t), N) == True{} : Bool}:
  Vt.term.app_ind(~Bk.Term, ~El.Term.head, ~(u => u),
    ~(u => r => @+N0: List<&2, List<&2, Word(8n)>> -> @+h0: {N.known(u, N0) == True{} : Bool} -> {N.known(r, N0) == True{} : Bool}),
    ~(_ => _ => +h0 => h0), ~{==},
    ~(_ => +f => +x => ih => +N0 => +h0 => ih(N0, Kt.and.l(N.known(f, N0), N.known(x, N0), h0))), t)(N, h)

def spread(t: Bk.Term, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(t, N) == True{} : Bool}, g: {args(xs, N) == True{} : Bool}) -> {args(El.Term.args(t, xs), N) == True{} : Bool}:
  Vt.term.app_ind(~(List<&2, El.Arg> -> List<&2, El.Arg>), ~(u => xs0 => El.Term.args(u, xs0)), ~(_ => xs0 => xs0),
    ~(u => r => @+xs0: List<&2, El.Arg> -> @+N0: List<&2, List<&2, Word(8n)>> -> @+h0: {N.known(u, N0) == True{} : Bool} -> @g0: {args(xs0, N0) == True{} : Bool} -> {args(r(xs0), N0) == True{} : Bool}),
    ~(_ => _ => _ => _ => g0 => g0), ~{==},
    ~(+q => +f => +x => ih => +xs0 => +N0 => +h0 => g0 => ih(Con{El.Arg{q, x}, xs0}, N0, Kt.and.l(N.known(f, N0), N.known(x, N0), h0), N.both(N.known(x, N0), args(xs0, N0), Kt.and.r(N.known(f, N0), N.known(x, N0), h0), g0))), t)(xs, N, h, g)

# Calls
# -----

def walk.if(b: Bool, r: Maybe<Maybe<Bk.Term>>, -N: List<&2, List<&2, Word(8n)>>, h: {two(r, N) == True{} : Bool}) -> {two(El.Eval.walk.if(b, r), N) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def walk.pick(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>, -N: List<&2, List<&2, Word(8n)>>, h: {two(r, N) == True{} : Bool}, g: {two(s, N) == True{} : Bool}) -> {two(El.Eval.walk.pick(b, r, s), N) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      g

def walk.app(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -u: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, h: {two(r, N) == True{} : Bool}, g: {N.known(u, N) == True{} : Bool}) -> {two(El.Eval.walk.app(b, r, u), N) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      g

def walk.leaf(b: Bool, xs: List<&2, El.Arg>, -u: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, g: {N.known(u, N) == True{} : Bool}) -> {two(El.Eval.walk.leaf(b, xs, u), N) == True{} : Bool}:
  match b xs:
    case True{} Nil{}:
      {==}
    case True{} Con{_, _}:
      {==}
    case False{} _:
      g

def leaf(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, h: {N.known(t, N) == True{} : Bool}, g: {envs(e, N) == True{} : Bool}, k: {args(xs, N) == True{} : Bool}) -> {two(El.Eval.walk.leaf(El.Term.takes(t), xs, El.Term.spine(xs, El.Term.subst(t, e, 0n))), N) == True{} : Bool}:
  walk.leaf(El.Term.takes(t), xs, El.Term.spine(xs, El.Term.subst(t, e, 0n)), N, spine(xs, El.Term.subst(t, e, 0n), N, k, subst(t, e, 0n, N, h, g)))

def WalkG(u: Bk.Term, f0: @+e0: List<&2, Bk.Term> -> @+xs0: List<&2, El.Arg> -> Maybe<Maybe<Bk.Term>>) -> Type:
  @+e: List<&2, Bk.Term> -> @+xs: List<&2, El.Arg> -> @+N: List<&2, List<&2, Word(8n)>> -> @+h: {N.known(u, N) == True{} : Bool} -> @+g: {envs(e, N) == True{} : Bool} -> @+k: {args(xs, N) == True{} : Bool} -> {two(f0(e, xs), N) == True{} : Bool}

def walk.lam(+p: Bk.Quan, +f: Bk.Term, ih: WalkG(f, El.Eval.walk(f)), +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(Bk.Term.Lam{p, f}, N) == True{} : Bool}, +g: {envs(e, N) == True{} : Bool}, +k: {args(xs, N) == True{} : Bool}) -> {two(El.Eval.walk(Bk.Term.Lam{p, f}, e, xs), N) == True{} : Bool}:
  match xs:
    case Nil{}:
      leaf(Bk.Term.Lam{p, f}, e, Nil{}, N, h, g, k)
    case Con{El.Arg{+q, +x}, +rest}:
      walk.if(El.Quan.binds(p, q, x), El.Eval.walk(f, Con{x, e}, rest), N,
        ih(Con{x, e}, rest, N, h, N.both(N.known(x, N), envs(e, N), Kt.and.l(N.known(x, N), args(rest, N), k), g), Kt.and.r(N.known(x, N), args(rest, N), k)))

def walk.prj(+f: Bk.Term, ih: WalkG(f, El.Eval.walk(f)), +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(Bk.Term.Prj{f}, N) == True{} : Bool}, +g: {envs(e, N) == True{} : Bool}, +k: {args(xs, N) == True{} : Bool}) -> {two(El.Eval.walk(Bk.Term.Prj{f}, e, xs), N) == True{} : Bool}:
  match xs:
    case Nil{}:
      leaf(Bk.Term.Prj{f}, e, Nil{}, N, h, g, k)
    case Con{El.Arg{+q, +y}, +rest}:
      Vt.term.at.f(10n, Maybe<Maybe<Bk.Term>>, y,
        u => El.Eval.walk(Bk.Term.Prj{f}, e, Con{El.Arg{q, u}, rest}),
        u => El.Eval.walk.leaf(El.Term.takes(Bk.Term.Prj{f}), Con{El.Arg{q, u}, rest}, El.Term.spine(Con{El.Arg{q, u}, rest}, El.Term.subst(Bk.Term.Prj{f}, e, 0n))),
        u => r => @+k0: {args(Con{El.Arg{q, u}, rest}, N) == True{} : Bool} -> {two(r, N) == True{} : Bool},
        +u => +k0 => leaf(Bk.Term.Prj{f}, e, Con{El.Arg{q, u}, rest}, N, h, g, k0), {==},
        +r => +a => +b => +k0 =>
          (+ab = {Kt.and.l(Bool.and(N.known(a, N), N.known(b, N)), args(rest, N), k0) : {Bool.and(N.known(a, N), N.known(b, N)) == True{} : Bool}};
          walk.if(El.Quan.live(q), El.Eval.walk(f, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}), N,
            ih(e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}, N, h, g,
              N.both(N.known(a, N), Bool.and(N.known(b, N), args(rest, N)), Kt.and.l(N.known(a, N), N.known(b, N), ab),
                N.both(N.known(b, N), args(rest, N), Kt.and.r(N.known(a, N), N.known(b, N), ab), Kt.and.r(Bool.and(N.known(a, N), N.known(b, N)), args(rest, N), k0)))))))(k)

def walk.mat(+j: List<&2, Word(8n)>, +f: Bk.Term, +m: Bk.Term, ihf: WalkG(f, El.Eval.walk(f)), ihm: WalkG(m, El.Eval.walk(m)), +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(Bk.Term.Mat{j, f, m}, N) == True{} : Bool}, +g: {envs(e, N) == True{} : Bool}, +k: {args(xs, N) == True{} : Bool}) -> {two(El.Eval.walk(Bk.Term.Mat{j, f, m}, e, xs), N) == True{} : Bool}:
  match xs:
    case Nil{}:
      leaf(Bk.Term.Mat{j, f, m}, e, Nil{}, N, h, g, k)
    case Con{El.Arg{+q, +y}, +rest}:
      Vt.term.at.f(13n, Maybe<Maybe<Bk.Term>>, y,
        u => El.Eval.walk(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, u}, rest}),
        u => El.Eval.walk.leaf(El.Term.takes(Bk.Term.Mat{j, f, m}), Con{El.Arg{q, u}, rest}, El.Term.spine(Con{El.Arg{q, u}, rest}, El.Term.subst(Bk.Term.Mat{j, f, m}, e, 0n))),
        u => r => @+k0: {args(Con{El.Arg{q, u}, rest}, N) == True{} : Bool} -> {two(r, N) == True{} : Bool},
        +u => +k0 => leaf(Bk.Term.Mat{j, f, m}, e, Con{El.Arg{q, u}, rest}, N, h, g, k0), {==},
        +l => +k0 =>
          walk.if(El.Quan.live(q), El.Eval.walk.pick(Sd.Name.is_eq(l, j), El.Eval.walk(f, e, rest), El.Eval.walk(m, e, Con{El.Arg{q, Bk.Term.Lab{l}}, rest})), N,
            walk.pick(Sd.Name.is_eq(l, j), El.Eval.walk(f, e, rest), El.Eval.walk(m, e, Con{El.Arg{q, Bk.Term.Lab{l}}, rest}), N,
              ihf(e, rest, N, Kt.and.l(N.known(f, N), N.known(m, N), h), g, k0),
              ihm(e, Con{El.Arg{q, Bk.Term.Lab{l}}, rest}, N, Kt.and.r(N.known(f, N), N.known(m, N), h), g, k0))))(k)

def walk.c_app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, ih: WalkG(f, El.Eval.walk(f)), +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(Bk.Term.App{q, f, x}, N) == True{} : Bool}, +g: {envs(e, N) == True{} : Bool}, +k: {args(xs, N) == True{} : Bool}) -> {two(El.Eval.walk(Bk.Term.App{q, f, x}, e, xs), N) == True{} : Bool}:
  Vt.term.at.f(0n, Maybe<Maybe<Bk.Term>>, x,
    u => El.Eval.walk(Bk.Term.App{q, f, u}, e, xs),
    u => El.Eval.walk.leaf(El.Term.takes(Bk.Term.App{q, f, u}), xs, El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, u}, e, 0n))),
    u => r => @+h0: {N.known(Bk.Term.App{q, f, u}, N) == True{} : Bool} -> {two(r, N) == True{} : Bool},
    +u => +h0 => leaf(Bk.Term.App{q, f, u}, e, xs, N, h0, g, k), {==},
    +v => +h0 =>
      walk.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, xs}), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n)), N,
        ih(e, Con{El.Arg{q, El.Env.sub(e, v)}, xs}, N, Kt.and.l(N.known(f, N), True{}, h0), g, N.both(N.known(El.Env.sub(e, v), N), args(xs, N), sub(e, v, N, g), k)),
        spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n), N, k, subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n, N, h0, g))))(h)

def walk(t: Bk.Term, +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(t, N) == True{} : Bool}, +g: {envs(e, N) == True{} : Bool}, +k: {args(xs, N) == True{} : Bool}) -> {two(El.Eval.walk(t, e, xs), N) == True{} : Bool}:
  Vt.term.walk_ind(
    ~(@+e0: List<&2, Bk.Term> -> @+xs0: List<&2, El.Arg> -> Maybe<Maybe<Bk.Term>>),
    ~(u => +e0 => +xs0 => El.Eval.walk(u, e0, xs0)),
    ~(u => +e0 => +xs0 => El.Eval.walk.leaf(El.Term.takes(u), xs0, El.Term.spine(xs0, El.Term.subst(u, e0, 0n)))),
    ~WalkG,
    ~(+u => +e0 => +xs0 => +N0 => +h0 => +g0 => +k0 => leaf(u, e0, xs0, N0, h0, g0, k0)),
    ~{==},
    ~(+p => +f => ih => +e0 => +xs0 => +N0 => +h0 => +g0 => +k0 => walk.lam(p, f, ih, e0, xs0, N0, h0, g0, k0)),
    ~walk.c_app,
    ~(+f => ih => +e0 => +xs0 => +N0 => +h0 => +g0 => +k0 => walk.prj(f, ih, e0, xs0, N0, h0, g0, k0)),
    ~(+j => +f => +m => ihf => ihm => +e0 => +xs0 => +N0 => +h0 => +g0 => +k0 => walk.mat(j, f, m, ihf, ihm, e0, xs0, N0, h0, g0, k0)),
    ~(+e0 => +xs0 => +N0 => +h0 => +g0 => +k0 => leaf(Bk.Term.Efq{}, e0, xs0, N0, h0, g0, k0)),
    t)(e, xs, N, h, g, k)

# Books that agree
# ----------------

def defs(m: Maybe<Bk.Def>, +N: List<&2, List<&2, Word(8n)>>) -> Bool:
  match m:
    case Some{Bk.Def{_, T, v, _}}:
      Bool.and(N.known(T, N), N.known(v, N))
    case None{}:
      True{}

# ds and es give the same def for each name of M, and N has all names of these defs
def Agree(M: List<&2, List<&2, Word(8n)>>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>) -> Data:
  match M:
    case Nil{}:
      Unit
    case Con{+k, rest}:
      K.P2(K.P2({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, {defs(El.Book.get(ds, k), N) == True{} : Bool}), Agree(rest, N, ds, es))

def At(+k: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>) -> Data:
  K.P2({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, {defs(El.Book.get(ds, k), N) == True{} : Bool})

def at.if(b: Bool, -c: Bool, -j: List<&2, Word(8n)>, -k: List<&2, Word(8n)>, -N: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, e: {Sd.Name.is_eq(j, k) == b : Bool}, a: At(j, N, ds, es), g: {Bool.or(b, c) == True{} : Bool}, r: @x: {c == True{} : Bool} -> At(k, N, ds, es), q: @x: {Sd.Name.is_eq(j, k) == True{} : Bool} -> {j == k : List<&2, Word(8n)>}) -> At(k, N, ds, es):
  match b:
    case True{}:
      %q(e) : At(_, N, ds, es)
      a
    case False{}:
      r(g)

def at(M: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, a: Agree(M, N, ds, es), h: {N.has(M, k) == True{} : Bool}) -> At(k, N, ds, es):
  match M:
    case Nil{}:
      Kt.ff(At(k, N, ds, es), h)
    case Con{+j, +rest}:
      (one, more) = a
      at.if(Sd.Name.is_eq(j, k), N.has(rest, k), j, k, N, ds, es, {==}, one, h, x => at(rest, k, N, ds, es, more, x), x => Np.name.eq(j, k, x))

def same(-k: List<&2, Word(8n)>, -N: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, a: At(k, N, ds, es)) -> {El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}:
  K.p2.fst({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, {defs(El.Book.get(ds, k), N) == True{} : Bool}, a)

def within(-k: List<&2, Word(8n)>, -N: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, a: At(k, N, ds, es)) -> {defs(El.Book.get(ds, k), N) == True{} : Bool}:
  K.p2.snd({El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, {defs(El.Book.get(ds, k), N) == True{} : Bool}, a)

# The walk of a call
# ------------------

def call.head.same(h: Bk.Term, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, a: Agree(N, N, ds, es), hh: {N.known(h, N) == True{} : Bool}) -> {El.Eval.callWalk.head(ds, h, xs) == El.Eval.callWalk.head(es, h, xs) : Maybe<Maybe<Bk.Term>>}:
  Vt.term.at.f(1n, P2(Maybe<Maybe<Bk.Term>>), h,
    u => Tuple{El.Eval.callWalk.head(ds, u, xs), El.Eval.callWalk.head(es, u, xs)},
    _ => Tuple{None{}, None{}},
    u => p => {N.known(u, N) == True{} : Bool} -> Eq2(Maybe<Maybe<Bk.Term>>, p),
    _ => _ => {==}, {==},
    +k => h0 => (%same(k, N, ds, es, at(N, k, N, ds, es, a, h0)) : {El.Eval.callWalk.def(El.Book.get(ds, k), xs) == El.Eval.callWalk.def(_, xs) : Maybe<Maybe<Bk.Term>>}; {==}))(hh)

def call.same(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, a: Agree(N, N, ds, es), h: {N.known(t, N) == True{} : Bool}) -> {El.Eval.callWalk(ds, t) == El.Eval.callWalk(es, t) : Maybe<Maybe<Bk.Term>>}:
  call.head.same(El.Term.head(t), El.Term.args(t, Nil{}), N, ds, es, a, head(t, N, h))

def call.def(m: Maybe<Bk.Def>, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, h: {defs(m, N) == True{} : Bool}, g: {args(xs, N) == True{} : Bool}) -> {two(El.Eval.callWalk.def(m, xs), N) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{+k, +T, +v, +o}}:
      walk(v, Nil{}, xs, N, Kt.and.r(N.known(T, N), N.known(v, N), h), {==}, g)

def call.head.in(h: Bk.Term, +xs: List<&2, El.Arg>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, a: Agree(N, N, ds, es), hh: {N.known(h, N) == True{} : Bool}, g: {args(xs, N) == True{} : Bool}) -> {two(El.Eval.callWalk.head(ds, h, xs), N) == True{} : Bool}:
  Vt.term.at.f(1n, Maybe<Maybe<Bk.Term>>, h,
    u => El.Eval.callWalk.head(ds, u, xs), _ => None{},
    u => r => {N.known(u, N) == True{} : Bool} -> {two(r, N) == True{} : Bool},
    _ => _ => {==}, {==},
    +k => h0 => call.def(El.Book.get(ds, k), xs, N, within(k, N, ds, es, at(N, k, N, ds, es, a, h0)), g))(hh)

def call.in(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {two(El.Eval.callWalk(ds, t), N) == True{} : Bool}:
  call.head.in(El.Term.head(t), El.Term.args(t, Nil{}), N, ds, es, a, head(t, N, h), spread(t, Nil{}, N, h, {==}))

# Values
# ------

def ValsG(u: Bk.Term, f0: List<&2, Bk.Def> -> List<&2, Bk.Def> -> Bool -> P2(Bool)) -> Type:
  @+b: Bool -> @+N: List<&2, List<&2, Word(8n)>> -> @+ds: List<&2, Bk.Def> -> @+es: List<&2, Bk.Def> -> @+a: Agree(N, N, ds, es) -> @+h: {N.known(u, N) == True{} : Bool} -> Eq2(Bool, f0(ds, es, b))

def vals.tup(+q: Bk.Quan, +x: Bk.Term, +y: Bk.Term,
  ihx: ValsG(x, ds => es => b => Tuple{El.Eval.vals(ds, x, b), El.Eval.vals(es, x, b)}),
  ihy: ValsG(y, ds => es => b => Tuple{El.Eval.vals(ds, y, b), El.Eval.vals(es, y, b)}),
  b: Bool, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(Bk.Term.Tup{q, x, y}, N) == True{} : Bool}) ->
  {El.Eval.vals(ds, Bk.Term.Tup{q, x, y}, b) == El.Eval.vals(es, Bk.Term.Tup{q, x, y}, b) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      %ihx(False{}, N, ds, es, a, Kt.and.l(N.known(x, N), N.known(y, N), h)) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{})), El.Eval.vals(ds, y, False{})) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), El.Eval.vals(es, y, False{})) : Bool}
      %ihy(False{}, N, ds, es, a, Kt.and.r(N.known(x, N), N.known(y, N), h)) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{})), El.Eval.vals(ds, y, False{})) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{})), _) : Bool}
      {==}

def vals.app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  ihf: ValsG(f, ds => es => b => Tuple{El.Eval.vals(ds, f, b), El.Eval.vals(es, f, b)}),
  ihx: ValsG(x, ds => es => b => Tuple{El.Eval.vals(ds, x, b), El.Eval.vals(es, x, b)}),
  +b: Bool, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(Bk.Term.App{q, f, x}, N) == True{} : Bool}) ->
  {El.Eval.vals(ds, Bk.Term.App{q, f, x}, b) == El.Eval.vals(es, Bk.Term.App{q, f, x}, b) : Bool}:
  +l = {El.Eval.vals.app(b, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))), El.Eval.callWalk(ds, Bk.Term.App{q, f, x})) : Bool}
  %ihf(True{}, N, ds, es, a, Kt.and.l(N.known(f, N), N.known(x, N), h)) : {l == El.Eval.vals.app(b, Bool.and(_, Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(es, x, False{}))), El.Eval.callWalk(es, Bk.Term.App{q, f, x})) : Bool}
  %ihx(False{}, N, ds, es, a, Kt.and.r(N.known(f, N), N.known(x, N), h)) : {l == El.Eval.vals.app(b, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), _)), El.Eval.callWalk(es, Bk.Term.App{q, f, x})) : Bool}
  %call.same(Bk.Term.App{q, f, x}, N, ds, es, a, h) : {l == El.Eval.vals.app(b, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))), _) : Bool}
  {==}

def vals.same(t: Bk.Term, b: Bool, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {El.Eval.vals(ds, t, b) == El.Eval.vals(es, t, b) : Bool}:
  Vt.term.vals_ind(
    ~(List<&2, Bk.Def> -> List<&2, Bk.Def> -> Bool -> P2(Bool)),
    ~(u => ds0 => es0 => b0 => Tuple{El.Eval.vals(ds0, u, b0), El.Eval.vals(es0, u, b0)}),
    ~(u => _ => _ => b0 => Tuple{El.Eval.vals(Nil{}, u, b0), El.Eval.vals(Nil{}, u, b0)}),
    ~ValsG,
    ~(_ => _ => _ => _ => _ => _ => _ => {==}), ~{==},
    ~(+k => +b0 => +N0 => +ds0 => +es0 => +a0 => +h0 => (%call.same(Bk.Term.Ref{k}, N0, ds0, es0, a0, h0) : {El.Eval.vals.ref(b0, El.Eval.callWalk(ds0, Bk.Term.Ref{k})) == El.Eval.vals.ref(b0, _) : Bool}; {==})),
    ~vals.app,
    ~(+q => +x => +y => ihx => ihy => +b0 => +N0 => +ds0 => +es0 => +a0 => +h0 => vals.tup(q, x, y, ihx, ihy, b0, N0, ds0, es0, a0, h0)),
    t)(b, N, ds, es, a, h)

# Steps
# -----

def run.same(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {El.Eval.call(ds, t) == El.Eval.call(es, t) : Maybe<Bk.Term>}:
  %vals.same(t, True{}, N, ds, es, a, h) : {El.Eval.call(ds, t) == El.Eval.call.if(_, El.Eval.callWalk(es, t)) : Maybe<Bk.Term>}
  %call.same(t, N, ds, es, a, h) : {El.Eval.call(ds, t) == El.Eval.call.if(El.Eval.vals(ds, t, True{}), _) : Maybe<Bk.Term>}
  {==}

def run.if(b: Bool, r: Maybe<Maybe<Bk.Term>>, -N: List<&2, List<&2, Word(8n)>>, h: {two(r, N) == True{} : Bool}) -> {one(El.Eval.call.if(b, r), N) == True{} : Bool}:
  match b r:
    case True{} Some{Some{+u}}:
      h
    case True{} Some{None{}}:
      {==}
    case True{} None{}:
      {==}
    case False{} _:
      {==}

def run.in(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {one(El.Eval.call(ds, t), N) == True{} : Bool}:
  run.if(El.Eval.vals(ds, t, True{}), El.Eval.callWalk(ds, t), N, call.in(t, N, ds, es, a, h))

def redex.if(b: Bool, -u: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, h: {N.known(u, N) == True{} : Bool}) -> {one(El.Eval.redex.if(b, u), N) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def redex.pick(b: Bool, -u: Bk.Term, -v: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, h: {N.known(u, N) == True{} : Bool}, g: {N.known(v, N) == True{} : Bool}) -> {N.known(El.Eval.redex.pick(b, u, v), N) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      g

def Redex(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>) -> Data:
  K.P2({El.Eval.redex(ds, q, f, x) == El.Eval.redex(es, q, f, x) : Maybe<Bk.Term>}, {one(El.Eval.redex(ds, q, f, x), N) == True{} : Bool})

def RedexG(p: P2(Maybe<Bk.Term>), +N: List<&2, List<&2, Word(8n)>>) -> Data:
  match p:
    case Tuple{a, b}:
      K.P2({a == b : Maybe<Bk.Term>}, {one(a, N) == True{} : Bool})

def redex.other(+t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> K.P2({El.Eval.call(ds, t) == El.Eval.call(es, t) : Maybe<Bk.Term>}, {one(El.Eval.call(ds, t), N) == True{} : Bool}):
  Tuple{run.same(t, N, ds, es, a, h), run.in(t, N, ds, es, a, h)}

def redex(+q: Bk.Quan, f: Bk.Term, +x: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(f, N) == True{} : Bool}, +g: {N.known(x, N) == True{} : Bool}) -> Redex(q, f, x, N, ds, es):
  Vt.term.at.redex(P2(Maybe<Bk.Term>), f,
    u => Tuple{El.Eval.redex(ds, q, u, x), El.Eval.redex(es, q, u, x)},
    u => Tuple{El.Eval.call(ds, Bk.Term.App{q, u, x}), El.Eval.call(es, Bk.Term.App{q, u, x})},
    u => p => @+h0: {N.known(u, N) == True{} : Bool} -> RedexG(p, N),
    +u => +h0 => redex.other(Bk.Term.App{q, u, x}, N, ds, es, a, N.both(N.known(u, N), N.known(x, N), h0, g)), {==},
    +p => +b => +h0 => Tuple{{==}, redex.if(El.Quan.binds(p, q, x), El.Term.inst(b, x), N, inst(b, x, N, h0, g))},
    +u => +h0 => Vt.term.at.f(10n, P2(Maybe<Bk.Term>), x,
      v => Tuple{El.Eval.redex(ds, q, Bk.Term.Prj{u}, v), El.Eval.redex(es, q, Bk.Term.Prj{u}, v)},
      v => Tuple{El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Prj{u}, v}), El.Eval.call(es, Bk.Term.App{q, Bk.Term.Prj{u}, v})},
      v => p => @+g0: {N.known(v, N) == True{} : Bool} -> RedexG(p, N),
      +v => +g0 => redex.other(Bk.Term.App{q, Bk.Term.Prj{u}, v}, N, ds, es, a, N.both(N.known(Bk.Term.Prj{u}, N), N.known(v, N), h0, g0)), {==},
      +r => +c => +b => +g0 => Tuple{{==}, redex.if(El.Quan.live(q), Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), u, c}, b}, N,
        N.both(Bool.and(N.known(u, N), N.known(c, N)), N.known(b, N), N.both(N.known(u, N), N.known(c, N), h0, Kt.and.l(N.known(c, N), N.known(b, N), g0)), Kt.and.r(N.known(c, N), N.known(b, N), g0)))})(g),
    +k => +u => +m => +h0 => Vt.term.at.f(13n, P2(Maybe<Bk.Term>), x,
      v => Tuple{El.Eval.redex(ds, q, Bk.Term.Mat{k, u, m}, v), El.Eval.redex(es, q, Bk.Term.Mat{k, u, m}, v)},
      v => Tuple{El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, u, m}, v}), El.Eval.call(es, Bk.Term.App{q, Bk.Term.Mat{k, u, m}, v})},
      v => p => @+g0: {N.known(v, N) == True{} : Bool} -> RedexG(p, N),
      +v => +g0 => redex.other(Bk.Term.App{q, Bk.Term.Mat{k, u, m}, v}, N, ds, es, a, N.both(N.known(Bk.Term.Mat{k, u, m}, N), N.known(v, N), h0, g0)), {==},
      +j => +g0 => Tuple{{==}, redex.if(El.Quan.live(q), El.Eval.redex.pick(Sd.Name.is_eq(j, k), u, Bk.Term.App{q, m, Bk.Term.Lab{j}}), N,
        redex.pick(Sd.Name.is_eq(j, k), u, Bk.Term.App{q, m, Bk.Term.Lab{j}}, N, Kt.and.l(N.known(u, N), N.known(m, N), h0),
          N.both(N.known(m, N), True{}, Kt.and.r(N.known(u, N), N.known(m, N), h0), {==})))})(g))(h)

def redex.same(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, r: Redex(q, f, x, N, ds, es)) -> {El.Eval.redex(ds, q, f, x) == El.Eval.redex(es, q, f, x) : Maybe<Bk.Term>}:
  K.p2.fst({El.Eval.redex(ds, q, f, x) == El.Eval.redex(es, q, f, x) : Maybe<Bk.Term>}, {one(El.Eval.redex(ds, q, f, x), N) == True{} : Bool}, r)

def redex.in(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, r: Redex(q, f, x, N, ds, es)) -> {one(El.Eval.redex(ds, q, f, x), N) == True{} : Bool}:
  K.p2.snd({El.Eval.redex(ds, q, f, x) == El.Eval.redex(es, q, f, x) : Maybe<Bk.Term>}, {one(El.Eval.redex(ds, q, f, x), N) == True{} : Bool}, r)

def StepSameG(u: Bk.Term, f0: List<&2, Bk.Def> -> List<&2, Bk.Def> -> P2(Maybe<Bk.Term>)) -> Type:
  @+N: List<&2, List<&2, Word(8n)>> -> @+ds: List<&2, Bk.Def> -> @+es: List<&2, Bk.Def> -> @+a: Agree(N, N, ds, es) -> @+h: {N.known(u, N) == True{} : Bool} -> Eq2(Maybe<Bk.Term>, f0(ds, es))

def step.s_let(+q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, ihv: StepSameG(v, ds => es => Tuple{El.Eval.step(ds, v), El.Eval.step(es, v)}),
  +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(Bk.Term.Let{q, v, f}, N) == True{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.Let{q, v, f}) == El.Eval.step(es, Bk.Term.Let{q, v, f}) : Maybe<Bk.Term>}:
  %ihv(N, ds, es, a, Kt.and.l(N.known(v, N), N.known(f, N), h)) : {El.Eval.step.let(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == El.Eval.step.let(q, v, f, El.Quan.live(q), _, El.Eval.vals(es, v, False{}), El.Quan.fits(q, v)) : Maybe<Bk.Term>}
  %vals.same(v, False{}, N, ds, es, a, Kt.and.l(N.known(v, N), N.known(f, N), h)) : {El.Eval.step.let(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == El.Eval.step.let(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), _, El.Quan.fits(q, v)) : Maybe<Bk.Term>}
  {==}

def step.s_min(+x: Bk.Term, +y: Bk.Term, ihx: StepSameG(x, ds => es => Tuple{El.Eval.step(ds, x), El.Eval.step(es, x)}), ihy: StepSameG(y, ds => es => Tuple{El.Eval.step(ds, y), El.Eval.step(es, y)}),
  +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(Bk.Term.Min{x, y}, N) == True{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.Min{x, y}) == El.Eval.step(es, Bk.Term.Min{x, y}) : Maybe<Bk.Term>}:
  %ihx(N, ds, es, a, Kt.and.l(N.known(x, N), N.known(y, N), h)) : {El.Eval.step.min(x, y, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), El.Eval.vals(ds, y, False{}), El.Eval.meet(x, y)) == El.Eval.step.min(x, y, _, El.Eval.vals(es, x, False{}), El.Eval.step(es, y), El.Eval.vals(es, y, False{}), El.Eval.meet(x, y)) : Maybe<Bk.Term>}
  %vals.same(x, False{}, N, ds, es, a, Kt.and.l(N.known(x, N), N.known(y, N), h)) : {El.Eval.step.min(x, y, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), El.Eval.vals(ds, y, False{}), El.Eval.meet(x, y)) == El.Eval.step.min(x, y, El.Eval.step(ds, x), _, El.Eval.step(es, y), El.Eval.vals(es, y, False{}), El.Eval.meet(x, y)) : Maybe<Bk.Term>}
  %ihy(N, ds, es, a, Kt.and.r(N.known(x, N), N.known(y, N), h)) : {El.Eval.step.min(x, y, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), El.Eval.vals(ds, y, False{}), El.Eval.meet(x, y)) == El.Eval.step.min(x, y, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), _, El.Eval.vals(es, y, False{}), El.Eval.meet(x, y)) : Maybe<Bk.Term>}
  %vals.same(y, False{}, N, ds, es, a, Kt.and.r(N.known(x, N), N.known(y, N), h)) : {El.Eval.step.min(x, y, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), El.Eval.vals(ds, y, False{}), El.Eval.meet(x, y)) == El.Eval.step.min(x, y, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), _, El.Eval.meet(x, y)) : Maybe<Bk.Term>}
  {==}

def step.s_app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, ihf: StepSameG(f, ds => es => Tuple{El.Eval.step(ds, f), El.Eval.step(es, f)}), ihx: StepSameG(x, ds => es => Tuple{El.Eval.step(ds, x), El.Eval.step(es, x)}),
  +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(Bk.Term.App{q, f, x}, N) == True{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.App{q, f, x}) == El.Eval.step(es, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}:
  %ihf(N, ds, es, a, Kt.and.l(N.known(f, N), N.known(x, N), h)) : {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.step.app(q, f, x, _, El.Eval.vals(es, f, False{}), El.Quan.live(q), El.Eval.step(es, x), El.Eval.vals(es, x, False{}), El.Eval.redex(es, q, f, x)) : Maybe<Bk.Term>}
  %vals.same(f, False{}, N, ds, es, a, Kt.and.l(N.known(f, N), N.known(x, N), h)) : {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.step.app(q, f, x, El.Eval.step(ds, f), _, El.Quan.live(q), El.Eval.step(es, x), El.Eval.vals(es, x, False{}), El.Eval.redex(es, q, f, x)) : Maybe<Bk.Term>}
  %ihx(N, ds, es, a, Kt.and.r(N.known(f, N), N.known(x, N), h)) : {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), _, El.Eval.vals(es, x, False{}), El.Eval.redex(es, q, f, x)) : Maybe<Bk.Term>}
  %vals.same(x, False{}, N, ds, es, a, Kt.and.r(N.known(f, N), N.known(x, N), h)) : {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), _, El.Eval.redex(es, q, f, x)) : Maybe<Bk.Term>}
  %redex.same(q, f, x, N, ds, es, redex(q, f, x, N, ds, es, a, Kt.and.l(N.known(f, N), N.known(x, N), h), Kt.and.r(N.known(f, N), N.known(x, N), h))) : {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), _) : Maybe<Bk.Term>}
  {==}

def step.s_tup(+q: Bk.Quan, +x: Bk.Term, +y: Bk.Term, ihx: StepSameG(x, ds => es => Tuple{El.Eval.step(ds, x), El.Eval.step(es, x)}), ihy: StepSameG(y, ds => es => Tuple{El.Eval.step(ds, y), El.Eval.step(es, y)}),
  +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(Bk.Term.Tup{q, x, y}, N) == True{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.Tup{q, x, y}) == El.Eval.step(es, Bk.Term.Tup{q, x, y}) : Maybe<Bk.Term>}:
  %ihx(N, ds, es, a, Kt.and.l(N.known(x, N), N.known(y, N), h)) : {El.Eval.step.tup(q, x, y, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y)) == El.Eval.step.tup(q, x, y, El.Quan.live(q), _, El.Eval.vals(es, x, False{}), El.Eval.step(es, y)) : Maybe<Bk.Term>}
  %vals.same(x, False{}, N, ds, es, a, Kt.and.l(N.known(x, N), N.known(y, N), h)) : {El.Eval.step.tup(q, x, y, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y)) == El.Eval.step.tup(q, x, y, El.Quan.live(q), El.Eval.step(ds, x), _, El.Eval.step(es, y)) : Maybe<Bk.Term>}
  %ihy(N, ds, es, a, Kt.and.r(N.known(x, N), N.known(y, N), h)) : {El.Eval.step.tup(q, x, y, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y)) == El.Eval.step.tup(q, x, y, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), _) : Maybe<Bk.Term>}
  {==}

def step.s_rwt(+e: Bk.Term, +P: Bk.Term, +f: Bk.Term, ihe: StepSameG(e, ds => es => Tuple{El.Eval.step(ds, e), El.Eval.step(es, e)}),
  +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(Bk.Term.Rwt{e, P, f}, N) == True{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.Rwt{e, P, f}) == El.Eval.step(es, Bk.Term.Rwt{e, P, f}) : Maybe<Bk.Term>}:
  %ihe(N, ds, es, a, Kt.and.l(N.known(e, N), Bool.and(N.known(P, N), N.known(f, N)), h)) : {El.Eval.step.rwt(e, P, f, El.Eval.step(ds, e), El.Eval.vals(ds, e, False{})) == El.Eval.step.rwt(e, P, f, _, El.Eval.vals(es, e, False{})) : Maybe<Bk.Term>}
  %vals.same(e, False{}, N, ds, es, a, Kt.and.l(N.known(e, N), Bool.and(N.known(P, N), N.known(f, N)), h)) : {El.Eval.step.rwt(e, P, f, El.Eval.step(ds, e), El.Eval.vals(ds, e, False{})) == El.Eval.step.rwt(e, P, f, El.Eval.step(ds, e), _) : Maybe<Bk.Term>}
  {==}

def step.same(t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {El.Eval.step(ds, t) == El.Eval.step(es, t) : Maybe<Bk.Term>}:
  Vt.term.step_ind(
    ~(List<&2, Bk.Def> -> List<&2, Bk.Def> -> P2(Maybe<Bk.Term>)),
    ~(u => ds0 => es0 => Tuple{El.Eval.step(ds0, u), El.Eval.step(es0, u)}),
    ~(_ => _ => _ => Tuple{None{}, None{}}),
    ~StepSameG,
    ~(_ => _ => _ => _ => _ => _ => {==}), ~{==},
    ~(_ => _ => _ => _ => _ => _ => {==}),
    ~(+k => +N0 => +ds0 => +es0 => +a0 => +h0 => run.same(Bk.Term.Ref{k}, N0, ds0, es0, a0, h0)),
    ~(_ => _ => _ => _ => _ => _ => _ => {==}),
    ~step.s_let,
    ~step.s_min,
    ~step.s_app,
    ~step.s_tup,
    ~step.s_rwt,
    t)(N, ds, es, a, h)

def App.in(q: Bk.Quan, +f: Bk.Term, -x: Bk.Term, sf: Maybe<Bk.Term>, vf: Bool, live: Bool, sx: Maybe<Bk.Term>, vx: Bool, -r: Maybe<Bk.Term>, +N: List<&2, List<&2, Word(8n)>>, h: {N.known(f, N) == True{} : Bool}, g: {N.known(x, N) == True{} : Bool}, i: {one(sf, N) == True{} : Bool}, j: {one(sx, N) == True{} : Bool}, k: {one(r, N) == True{} : Bool}) -> {one(El.Eval.step.app(q, f, x, sf, vf, live, sx, vx, r), N) == True{} : Bool}:
  match sf vf live sx vx:
    case Some{f2} _ _ _ _:
      N.both(N.known(f2, N), N.known(x, N), i, g)
    case None{} False{} _ _ _:
      {==}
    case None{} True{} False{} _ _:
      k
    case None{} True{} True{} Some{x2} _:
      N.both(N.known(f, N), N.known(x2, N), h, j)
    case None{} True{} True{} None{} True{}:
      k
    case None{} True{} True{} None{} False{}:
      {==}

def unlet(b: Bool, -f: Bk.Term, -v: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, h: {N.known(El.Term.inst(f, v), N) == True{} : Bool}) -> {one(El.Eval.step.unlet(b, f, v), N) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def Let.in(-q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, live: Bool, sv: Maybe<Bk.Term>, vv: Bool, fits: Bool, +N: List<&2, List<&2, Word(8n)>>, +h: {N.known(v, N) == True{} : Bool}, +g: {N.known(f, N) == True{} : Bool}, i: {one(sv, N) == True{} : Bool}) -> {one(El.Eval.step.let(q, v, f, live, sv, vv, fits), N) == True{} : Bool}:
  match live sv vv:
    case False{} _ _:
      unlet(fits, f, v, N, inst(f, v, N, g, h))
    case True{} Some{v2} _:
      N.both(N.known(v2, N), N.known(f, N), i, g)
    case True{} None{} True{}:
      unlet(fits, f, v, N, inst(f, v, N, g, h))
    case True{} None{} False{}:
      {==}

def tup_b(-q: Bk.Quan, +x: Bk.Term, s: Maybe<Bk.Term>, +N: List<&2, List<&2, Word(8n)>>, h: {N.known(x, N) == True{} : Bool}, i: {one(s, N) == True{} : Bool}) -> {one(El.Eval.step.tup_b(q, x, s), N) == True{} : Bool}:
  match s:
    case Some{b2}:
      N.both(N.known(x, N), N.known(b2, N), h, i)
    case None{}:
      {==}

def Tup.in(-q: Bk.Quan, +x: Bk.Term, -y: Bk.Term, live: Bool, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, +N: List<&2, List<&2, Word(8n)>>, h: {N.known(x, N) == True{} : Bool}, g: {N.known(y, N) == True{} : Bool}, i: {one(sa, N) == True{} : Bool}, j: {one(sb, N) == True{} : Bool}) -> {one(El.Eval.step.tup(q, x, y, live, sa, va, sb), N) == True{} : Bool}:
  match live sa va:
    case False{} _ _:
      tup_b(q, x, sb, N, h, j)
    case True{} Some{a2} _:
      N.both(N.known(a2, N), N.known(y, N), i, g)
    case True{} None{} True{}:
      tup_b(q, x, sb, N, h, j)
    case True{} None{} False{}:
      {==}

def cast(e: Bk.Term, -f: Bk.Term, -N: List<&2, List<&2, Word(8n)>>, h: {N.known(f, N) == True{} : Bool}) -> {one(El.Eval.step.cast(e, f), N) == True{} : Bool}:
  Vt.term.at.f(17n, Maybe<Bk.Term>, e, u => El.Eval.step.cast(u, f), _ => None{}, _ => r => {one(r, N) == True{} : Bool}, _ => {==}, {==}, h)

def Rwt.in(e: Bk.Term, -P: Bk.Term, +f: Bk.Term, se: Maybe<Bk.Term>, ve: Bool, +N: List<&2, List<&2, Word(8n)>>, h: {Bool.and(N.known(P, N), N.known(f, N)) == True{} : Bool}, g: {N.known(f, N) == True{} : Bool}, i: {one(se, N) == True{} : Bool}) -> {one(El.Eval.step.rwt(e, P, f, se, ve), N) == True{} : Bool}:
  match se ve:
    case Some{e2} _:
      N.both(N.known(e2, N), Bool.and(N.known(P, N), N.known(f, N)), i, h)
    case None{} True{}:
      cast(e, f, N, g)
    case None{} False{}:
      {==}

def meet.of(i: Maybe<Bk.Quan>, j: Maybe<Bk.Quan>, -N: List<&2, List<&2, Word(8n)>>) -> {one(El.Eval.meet.of(i, j), N) == True{} : Bool}:
  match i j:
    case Some{_} Some{_}:
      {==}
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

def meet(x: Bk.Term, y: Bk.Term, -N: List<&2, List<&2, Word(8n)>>) -> {one(El.Eval.meet(x, y), N) == True{} : Bool}:
  Vt.term.at.f(13n, Maybe<Bk.Term>, x, u => El.Eval.meet(u, y), _ => None{}, _ => r => {one(r, N) == True{} : Bool}, _ => {==}, {==},
    +i => Vt.term.at.f(13n, Maybe<Bk.Term>, y, v => El.Eval.meet(Bk.Term.Lab{i}, v), _ => None{}, _ => r => {one(r, N) == True{} : Bool}, _ => {==}, {==},
      +j => meet.of(El.Quan.read(i), El.Quan.read(j), N)))

def Min.in(+x: Bk.Term, -y: Bk.Term, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, vb: Bool, -m: Maybe<Bk.Term>, +N: List<&2, List<&2, Word(8n)>>, h: {N.known(x, N) == True{} : Bool}, g: {N.known(y, N) == True{} : Bool}, i: {one(sa, N) == True{} : Bool}, j: {one(sb, N) == True{} : Bool}, k: {one(m, N) == True{} : Bool}) -> {one(El.Eval.step.min(x, y, sa, va, sb, vb, m), N) == True{} : Bool}:
  match sa va sb vb:
    case Some{a2} _ _ _:
      N.both(N.known(a2, N), N.known(y, N), i, g)
    case None{} False{} _ _:
      {==}
    case None{} True{} Some{b2} _:
      N.both(N.known(x, N), N.known(b2, N), h, j)
    case None{} True{} None{} True{}:
      k
    case None{} True{} None{} False{}:
      {==}

def StepInG(u: Bk.Term, f0: List<&2, Bk.Def> -> Maybe<Bk.Term>) -> Type:
  @+N: List<&2, List<&2, Word(8n)>> -> @+ds: List<&2, Bk.Def> -> @+es: List<&2, Bk.Def> -> @+a: Agree(N, N, ds, es) -> @+h: {N.known(u, N) == True{} : Bool} -> {one(f0(ds), N) == True{} : Bool}

def step.i_let(+q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, ihv: StepInG(v, ds => El.Eval.step(ds, v)),
  +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(Bk.Term.Let{q, v, f}, N) == True{} : Bool}) ->
  {one(El.Eval.step(ds, Bk.Term.Let{q, v, f}), N) == True{} : Bool}:
  +hv = {Kt.and.l(N.known(v, N), N.known(f, N), h) : {N.known(v, N) == True{} : Bool}}
  Let.in(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v), N, hv, Kt.and.r(N.known(v, N), N.known(f, N), h), ihv(N, ds, es, a, hv))

def step.i_min(+x: Bk.Term, +y: Bk.Term, ihx: StepInG(x, ds => El.Eval.step(ds, x)), ihy: StepInG(y, ds => El.Eval.step(ds, y)),
  +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(Bk.Term.Min{x, y}, N) == True{} : Bool}) ->
  {one(El.Eval.step(ds, Bk.Term.Min{x, y}), N) == True{} : Bool}:
  +hx = {Kt.and.l(N.known(x, N), N.known(y, N), h) : {N.known(x, N) == True{} : Bool}}
  +hy = {Kt.and.r(N.known(x, N), N.known(y, N), h) : {N.known(y, N) == True{} : Bool}}
  Min.in(x, y, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), El.Eval.vals(ds, y, False{}), El.Eval.meet(x, y), N, hx, hy, ihx(N, ds, es, a, hx), ihy(N, ds, es, a, hy), meet(x, y, N))

def step.i_app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, ihf: StepInG(f, ds => El.Eval.step(ds, f)), ihx: StepInG(x, ds => El.Eval.step(ds, x)),
  +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(Bk.Term.App{q, f, x}, N) == True{} : Bool}) ->
  {one(El.Eval.step(ds, Bk.Term.App{q, f, x}), N) == True{} : Bool}:
  +hf = {Kt.and.l(N.known(f, N), N.known(x, N), h) : {N.known(f, N) == True{} : Bool}}
  +hx = {Kt.and.r(N.known(f, N), N.known(x, N), h) : {N.known(x, N) == True{} : Bool}}
  App.in(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x), N, hf, hx,
    ihf(N, ds, es, a, hf), ihx(N, ds, es, a, hx), redex.in(q, f, x, N, ds, es, redex(q, f, x, N, ds, es, a, hf, hx)))

def step.i_tup(+q: Bk.Quan, +x: Bk.Term, +y: Bk.Term, ihx: StepInG(x, ds => El.Eval.step(ds, x)), ihy: StepInG(y, ds => El.Eval.step(ds, y)),
  +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(Bk.Term.Tup{q, x, y}, N) == True{} : Bool}) ->
  {one(El.Eval.step(ds, Bk.Term.Tup{q, x, y}), N) == True{} : Bool}:
  +hx = {Kt.and.l(N.known(x, N), N.known(y, N), h) : {N.known(x, N) == True{} : Bool}}
  +hy = {Kt.and.r(N.known(x, N), N.known(y, N), h) : {N.known(y, N) == True{} : Bool}}
  Tup.in(q, x, y, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.step(ds, y), N, hx, hy, ihx(N, ds, es, a, hx), ihy(N, ds, es, a, hy))

def step.i_rwt(+e: Bk.Term, +P: Bk.Term, +f: Bk.Term, ihe: StepInG(e, ds => El.Eval.step(ds, e)),
  +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(Bk.Term.Rwt{e, P, f}, N) == True{} : Bool}) ->
  {one(El.Eval.step(ds, Bk.Term.Rwt{e, P, f}), N) == True{} : Bool}:
  +hp = {Kt.and.r(N.known(e, N), Bool.and(N.known(P, N), N.known(f, N)), h) : {Bool.and(N.known(P, N), N.known(f, N)) == True{} : Bool}}
  Rwt.in(e, P, f, El.Eval.step(ds, e), El.Eval.vals(ds, e, False{}), N, hp, Kt.and.r(N.known(P, N), N.known(f, N), hp), ihe(N, ds, es, a, Kt.and.l(N.known(e, N), Bool.and(N.known(P, N), N.known(f, N)), h)))

def step.in(t: Bk.Term, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) -> {one(El.Eval.step(ds, t), N) == True{} : Bool}:
  Vt.term.step_ind(
    ~(List<&2, Bk.Def> -> Maybe<Bk.Term>),
    ~(u => ds0 => El.Eval.step(ds0, u)),
    ~(_ => _ => None{}),
    ~StepInG,
    ~(_ => _ => _ => _ => _ => _ => {==}), ~{==},
    ~(_ => _ => _ => _ => _ => _ => {==}),
    ~(+k => +N0 => +ds0 => +es0 => +a0 => +h0 => run.in(Bk.Term.Ref{k}, N0, ds0, es0, a0, h0)),
    ~(+x => +T => +N0 => _ => _ => _ => +h0 => Kt.and.l(N.known(x, N0), N.known(T, N0), h0)),
    ~step.i_let,
    ~step.i_min,
    ~step.i_app,
    ~step.i_tup,
    ~step.i_rwt,
    t)(N, ds, es, a, h)

# Runs
# ----

# FACT: books that agree on the names of a term run it alike, for any number of steps
def runs(n: Nat, m: Maybe<Bk.Term>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {one(m, N) == True{} : Bool}) -> {El.Eval.run(n, ds, m) == El.Eval.run(n, es, m) : Maybe<Bk.Term>}:
  match n m:
    case 0n _:
      {==}
    case 1n+_ None{}:
      {==}
    case 1n++p Some{+t}:
      %step.same(t, N, ds, es, a, h) : {El.Eval.run(p, ds, El.Eval.step(ds, t)) == El.Eval.run(p, es, _) : Maybe<Bk.Term>}
      runs(p, El.Eval.step(ds, t), N, ds, es, a, step.in(t, N, ds, es, a, h))

# the start of a program has no name but main
def word(n: Nat, w: Word(n), +N: List<&2, List<&2, Word(8n)>>) -> {N.known(Pg.Program.word(n, w), N) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      match w:
        case WCon{b, +t}:
          match b:
            case True{}:
              N.both(N.known(Pg.Program.word(p, t), N), True{}, word(p, t, N), {==})
            case False{}:
              N.both(N.known(Pg.Program.word(p, t), N), True{}, word(p, t, N), {==})

def bytes(i: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>) -> {N.known(Pg.Program.bytes(i), N) == True{} : Bool}:
  match i:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      N.both(N.known(Pg.Program.word(8n, b), N), Bool.and(N.known(Pg.Program.bytes(rest), N), True{}), word(8n, b, N),
        N.both(N.known(Pg.Program.bytes(rest), N), True{}, bytes(rest, N), {==}))

# FACT: books that agree on names with main among them run a program alike
def programs(+n: Nat, +i: List<&2, Word(8n)>, +N: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: Agree(N, N, ds, es), +h: {N.has(N, Pg.Program.name.main()) == True{} : Bool}) -> {El.Eval.steps(n, ds, Pg.Program.start(i)) == El.Eval.steps(n, es, Pg.Program.start(i)) : Maybe<Bk.Term>}:
  runs(n, Some{Pg.Program.start(i)}, N, ds, es, a, N.both(N.has(N, Pg.Program.name.main()), N.known(Pg.Program.bytes(i), N), h, bytes(i, N)))

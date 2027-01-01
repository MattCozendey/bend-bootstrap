# Prims: what the leaf of a case tree evaluates to
# ================================================
#
# A leaf is made of plain terms, constructors and calls. An X says of which ones,
# and what its calls give. When that is right for each call, the leaf evaluates
# to X.res.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ./kit.bend as K
import ./ctx.bend as C
import ./walk.bend as W
import ./call.bend as L
import ./plain.bend as P
import ../spec.bend as Sp

# The leaf of a call
# ------------------

def next(m: Maybe<Maybe<Bk.Term>>, r: Maybe<Bk.Term>) -> Maybe<Bk.Term>:
  match m:
    case Some{None{}}:
      r
    case _:
      None{}

def last(m: Maybe<Maybe<Bk.Term>>) -> Maybe<Bk.Term>:
  match m:
    case Some{Some{u}}:
      Some{u}
    case _:
      None{}

def snoc(xs: List<&2, W.A>, x: W.A) -> List<&2, W.A>:
  List.append(&2, W.A, xs, [x])

# the leaf that the case tree b gets to with the arguments xs, then as, when it
# waits for each one of as
def walks(as: List<&2, W.A>, +b: Bk.Term, +xs: List<&2, W.A>) -> Maybe<Bk.Term>:
  match as:
    case Nil{}:
      last(W.walk(b, Nil{}, xs))
    case Con{a, rest}:
      next(W.walk(b, Nil{}, xs), walks(rest, b, snoc(xs, a)))

def next.l(m: Maybe<Maybe<Bk.Term>>, -r: Maybe<Bk.Term>, -u: Bk.Term, h: {next(m, r) == Some{u} : Maybe<Bk.Term>}) -> {m == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  match m:
    case Some{None{}}:
      {==}
    case Some{Some{+x}}:
      K.ns(Bk.Term, u, {Some{Some{x}} == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case None{}:
      K.ns(Bk.Term, u, {None{} == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)

def next.r(m: Maybe<Maybe<Bk.Term>>, -r: Maybe<Bk.Term>, -u: Bk.Term, h: {next(m, r) == Some{u} : Maybe<Bk.Term>}) -> {r == Some{u} : Maybe<Bk.Term>}:
  match m:
    case Some{None{}}:
      h
    case Some{Some{+x}}:
      K.ns(Bk.Term, u, {r == Some{u} : Maybe<Bk.Term>}, h)
    case None{}:
      K.ns(Bk.Term, u, {r == Some{u} : Maybe<Bk.Term>}, h)

def last.eq(m: Maybe<Maybe<Bk.Term>>, +u: Bk.Term, h: {last(m) == Some{u} : Maybe<Bk.Term>}) -> {m == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}:
  match m:
    case Some{Some{+x}}:
      %K.inj(Bk.Term, x, u, h) : {Some{Some{x}} == Some{Some{_}} : Maybe<Maybe<Bk.Term>>}
      {==}
    case Some{None{}}:
      K.ns(Bk.Term, u, {Some{None{}} == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, h)
    case None{}:
      K.ns(Bk.Term, u, {None{} == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}, h)

# the call of the def k with the arguments xs gives the plain term r
type Cl<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -xs: List<&2, W.A>, -r: Bk.Term> is Data:
  Cl.mk{b: Bk.Term, u: Bk.Term, hb: L.Body(ds, k, b), hw: {walks(xs, b, Nil{}) == Some{u} : Maybe<Bk.Term>}, hu: K.Rn(ds, u, r), hr: C.Pl(r)}

# Leaves
# ------

# a value that is plain
type Lf is Data:
  Lf.n{n: Nat}
  Lf.w{n: Nat, w: Word(n)}
  Lf.b{b: Bool}
  Lf.u{x: U32}
  Lf.k{k: List<&2, Word(8n)>}

def Lf.tm(l: Lf) -> Bk.Term:
  match l:
    case Lf.n{n}:
      Sp.T.nat(n)
    case Lf.w{+n, w}:
      Sp.T.word(n, w)
    case Lf.b{b}:
      Sp.T.bool(b)
    case Lf.u{x}:
      Sp.T.u32(x)
    case Lf.k{k}:
      Bk.Term.Lab{k}

def Lf.pl(l: Lf) -> C.Pl(Lf.tm(l)):
  match l:
    case Lf.n{+n}:
      P.nat(n)
    case Lf.w{+n, +w}:
      P.word(n, w)
    case Lf.b{+b}:
      P.bool(b)
    case Lf.u{+x}:
      P.u32(x)
    case Lf.k{k}:
      {==}

type X is Data:
  X.l{l: Lf}
  # a plain term
  X.v{t: Bk.Term}
  # the constructor k with its fields
  X.c1{k: List<&2, Word(8n)>, a: X}
  X.c2{k: List<&2, Word(8n)>, a: X, b: X}
  # a pair
  X.tup{a: X, b: X}
  # a term t that evaluates to r
  X.run{t: Bk.Term, r: Bk.Term}
  # the call of the def k with the arguments as, which gives r
  X.f{k: List<&2, Word(8n)>, as: X, r: Bk.Term}
  X.ann{x: X, T: Bk.Term}
  # a let of x in f, which is y then
  X.let{q: Bk.Quan, x: X, f: Bk.Term, y: X}
  # a list of arguments: live ones, and dead ones
  X.nil{}
  X.arg{q: Bk.Quan, x: X, rest: X}
  X.dead{t: Bk.Term, rest: X}

def pair(a: Bk.Term, b: Bk.Term) -> Bk.Term:
  Bk.Term.Tup{Bk.Quan.Q1{}, a, b}

def unit() -> Bk.Term:
  Bk.Term.Lab{Pg.Program.name.unit()}

# the leaf; f with the arguments, for a list of them
def X.tm(x: X, f: Bk.Term) -> Bk.Term:
  match x:
    case X.l{l}:
      Lf.tm(l)
    case X.v{t}:
      t
    case X.c1{k, a}:
      pair(Bk.Term.Lab{k}, pair(X.tm(a, Bk.Term.Efq{}), unit()))
    case X.c2{k, a, b}:
      pair(Bk.Term.Lab{k}, pair(X.tm(a, Bk.Term.Efq{}), pair(X.tm(b, Bk.Term.Efq{}), unit())))
    case X.tup{a, b}:
      pair(X.tm(a, Bk.Term.Efq{}), X.tm(b, Bk.Term.Efq{}))
    case X.run{t, _}:
      t
    case X.f{k, as, _}:
      X.tm(as, Bk.Term.Ref{k})
    case X.ann{x0, T}:
      Bk.Term.Ann{X.tm(x0, Bk.Term.Efq{}), T}
    case X.let{q, x0, g, _}:
      Bk.Term.Let{q, X.tm(x0, Bk.Term.Efq{}), g}
    case X.nil{}:
      f
    case X.arg{q, x0, rest}:
      X.tm(rest, Bk.Term.App{q, f, X.tm(x0, Bk.Term.Efq{})})
    case X.dead{t, rest}:
      X.tm(rest, Bk.Term.App{Bk.Quan.Q0{}, f, t})

def X.res(x: X) -> Bk.Term:
  match x:
    case X.l{l}:
      Lf.tm(l)
    case X.v{t}:
      t
    case X.c1{k, a}:
      pair(Bk.Term.Lab{k}, pair(X.res(a), unit()))
    case X.c2{k, a, b}:
      pair(Bk.Term.Lab{k}, pair(X.res(a), pair(X.res(b), unit())))
    case X.tup{a, b}:
      pair(X.res(a), X.res(b))
    case X.run{_, r}:
      r
    case X.f{_, _, r}:
      r
    case X.ann{x0, _}:
      X.res(x0)
    case X.let{_, _, _, y}:
      X.res(y)
    case _:
      Bk.Term.Efq{}

# the arguments that the def gets
def X.vals(x: X) -> List<&2, W.A>:
  match x:
    case X.arg{_, x0, rest}:
      Con{W.A.l{X.res(x0)}, X.vals(rest)}
    case X.dead{t, rest}:
      Con{W.A.d{t}, X.vals(rest)}
    case _:
      Nil{}

# t evaluates to the plain term v
def Ev(-ds: List<&2, Bk.Def>, -t: Bk.Term, -v: Bk.Term) -> Data:
  K.P2(K.Rn(ds, t, v), C.Pl(v))

# what x says is right. m: x is one term, not a list of arguments
def X.ok(-ds: List<&2, Bk.Def>, x: X, m: Bool) -> Data:
  match x m:
    case X.l{_} True{}:
      Unit
    case X.v{t} True{}:
      C.Pl(t)
    case X.c1{_, a} True{}:
      X.ok(ds, a, True{})
    case X.c2{_, a, b} True{}:
      K.P2(X.ok(ds, a, True{}), X.ok(ds, b, True{}))
    case X.tup{a, b} True{}:
      K.P2(X.ok(ds, a, True{}), X.ok(ds, b, True{}))
    case X.run{t, r} True{}:
      Ev(ds, t, r)
    case X.f{k, +as, r} True{}:
      K.P2(X.ok(ds, as, False{}), Cl<ds, k, X.vals(as), r>)
    case X.ann{x0, _} True{}:
      X.ok(ds, x0, True{})
    case X.let{q, +x0, g, +y} True{}:
      K.P2(K.P2(C.Live(q), X.ok(ds, x0, True{})), K.P2({El.Term.inst(g, X.res(x0)) == X.tm(y, Bk.Term.Efq{}) : Bk.Term}, X.ok(ds, y, True{})))
    case X.nil{} False{}:
      Unit
    case X.arg{q, x0, rest} False{}:
      K.P2(K.P2(C.Live(q), X.ok(ds, x0, True{})), X.ok(ds, rest, False{}))
    case X.dead{_, rest} False{}:
      X.ok(ds, rest, False{})
    case _ _:
      Empty

# the same for each argument of a list
def Evs(-ds: List<&2, Bk.Def>, as: X) -> Data:
  match as:
    case X.arg{q, +x0, rest}:
      K.P2(K.P2(C.Live(q), Ev(ds, X.tm(x0, Bk.Term.Efq{}), X.res(x0))), Evs(ds, rest))
    case X.dead{_, rest}:
      Evs(ds, rest)
    case X.nil{}:
      Unit
    case _:
      Empty

# Calls with arguments that evaluate
# ----------------------------------

# a run of the def inside of its arguments
def tm.run(as: X, +ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Bk.Term, h: K.Rn(ds, t, v)) -> K.Rn(ds, X.tm(as, t), X.tm(as, v)):
  match as:
    case X.arg{+q, +x0, rest}:
      tm.run(rest, ds, Bk.Term.App{q, t, X.tm(x0, Bk.Term.Efq{})}, Bk.Term.App{q, v, X.tm(x0, Bk.Term.Efq{})}, C.plug.run(C.Cx.fun{q, X.tm(x0, Bk.Term.Efq{})}, ds, t, v, Unit{}, h))
    case X.dead{+u, rest}:
      tm.run(rest, ds, Bk.Term.App{Bk.Quan.Q0{}, t, u}, Bk.Term.App{Bk.Quan.Q0{}, v, u}, C.plug.run(C.Cx.fun{Bk.Quan.Q0{}, u}, ds, t, v, Unit{}, h))
    case X.nil{}:
      h
    case X.l{_}:
      K.rn.refl(ds, X.tm(as, t))
    case X.v{_}:
      K.rn.refl(ds, X.tm(as, t))
    case X.c1{_, _}:
      K.rn.refl(ds, X.tm(as, t))
    case X.c2{_, _, _}:
      K.rn.refl(ds, X.tm(as, t))
    case X.tup{_, _}:
      K.rn.refl(ds, X.tm(as, t))
    case X.run{_, _}:
      K.rn.refl(ds, X.tm(as, t))
    case X.f{_, _, _}:
      K.rn.refl(ds, X.tm(as, t))
    case X.ann{_, _}:
      K.rn.refl(ds, X.tm(as, t))
    case X.let{_, _, _, _}:
      K.rn.refl(ds, X.tm(as, t))

def flat.snoc(ys: List<&2, El.Arg>, +q: Bk.Quan, +x: Bk.Term) -> {W.flat(L.app(ys, [El.Arg{q, x}])) == snoc(W.flat(ys), W.A.of(q, x)) : List<&2, W.A>}:
  match ys:
    case Nil{}:
      {==}
    case Con{El.Arg{+p, +y}, +rest}:
      Equal.cong(List<&2, W.A>, List<&2, W.A>, z => Con{W.A.of(p, y), z}, W.flat(L.app(rest, [El.Arg{q, x}])), snoc(W.flat(rest), W.A.of(q, x)), flat.snoc(rest, q, x))

def oks.snoc(xs: List<&2, W.A>, +a: W.A, h: W.Oks(xs), ha: W.A.ok(a)) -> W.Oks(snoc(xs, a)):
  match xs:
    case Nil{}:
      (ha, Unit{})
    case Con{+x, +rest}:
      (hx, hr) = h
      (hx, oks.snoc(rest, a, hr, ha))

def of.live(q: Bk.Quan, -x: Bk.Term, h: C.Live(q)) -> {W.A.of(q, x) == W.A.l{x} : W.A}:
  match q:
    case Bk.Quan.Q0{}:
      K.ff({W.A.of(Bk.Quan.Q0{}, x) == W.A.l{x} : W.A}, h)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# the case tree of f waits, or it gets to a leaf
def cw(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term, -f: Bk.Term, +ys: List<&2, El.Arg>, -r: Maybe<Bk.Term>, s: L.Sp<ds, k, f, ys>, hb: L.Body(ds, k, b), +ho: W.Oks(W.flat(ys)),
  +hw: {W.walk(b, Nil{}, W.flat(ys)) == Some{r} : Maybe<Maybe<Bk.Term>>}) -> {El.Eval.callWalk(ds, f) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, f), El.Eval.walk(b, Nil{}, ys), Some{r}, L.sp.walk(ds, k, b, f, ys, s, hb), W.walk.ok(b, Nil{}, ys, r, Unit{}, ho, hw))

# f, a def with some arguments, goes on with the arguments as, and gets to u
def args.run(as: X, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term, +hb: L.Body(ds, k, b), +f: Bk.Term, +ys: List<&2, El.Arg>, +u: Bk.Term, +s: L.Sp<ds, k, f, ys>, +ho: W.Oks(W.flat(ys)), +hs: Evs(ds, as),
  +hw: {walks(X.vals(as), b, W.flat(ys)) == Some{u} : Maybe<Bk.Term>}) -> K.Rn(ds, X.tm(as, f), u):
  match as:
    case X.arg{+q, +x, +rest}:
      ((+hq, +ex), +hr) = hs
      (+rx, +px) = ex
      +v = X.res(x)
      +y = {El.Arg{q, v} : El.Arg}
      +wt = next.l(W.walk(b, Nil{}, W.flat(ys)), walks(X.vals(rest), b, snoc(W.flat(ys), W.A.l{v})), u, hw)
      +vf = L.sp.val(ds, k, f, ys, s, cw(ds, k, b, f, ys, None{}, s, hb, ho, wt))
      +ea = Equal.trans(List<&2, W.A>, W.flat(L.app(ys, [y])), snoc(W.flat(ys), W.A.of(q, v)), snoc(W.flat(ys), W.A.l{v}), flat.snoc(ys, q, v), Equal.cong(W.A, List<&2, W.A>, z => snoc(W.flat(ys), z), W.A.of(q, v), W.A.l{v}, of.live(q, v, hq)))
      K.rn.trans(ds, X.tm(rest, Bk.Term.App{q, f, X.tm(x, Bk.Term.Efq{})}), X.tm(rest, Bk.Term.App{q, f, v}), u,
        tm.run(rest, ds, Bk.Term.App{q, f, X.tm(x, Bk.Term.Efq{})}, Bk.Term.App{q, f, v}, C.plug.run(C.Cx.arg{q, f}, ds, X.tm(x, Bk.Term.Efq{}), v, (hq, vf), rx)),
        args.run(rest, ds, k, b, hb, Bk.Term.App{q, f, v}, L.app(ys, [y]), u, L.sp.next(ds, k, f, ys, s, vf, q, v, L.rx.live(q, ds, v, hq, C.pl.vl(v, ds, px))),
          (%Equal.sym(List<&2, W.A>, W.flat(L.app(ys, [y])), snoc(W.flat(ys), W.A.l{v}), ea) : W.Oks(_); oks.snoc(W.flat(ys), W.A.l{v}, ho, px)), hr,
          (%Equal.sym(List<&2, W.A>, W.flat(L.app(ys, [y])), snoc(W.flat(ys), W.A.l{v}), ea) : {walks(X.vals(rest), b, _) == Some{u} : Maybe<Bk.Term>};
           next.r(W.walk(b, Nil{}, W.flat(ys)), walks(X.vals(rest), b, snoc(W.flat(ys), W.A.l{v})), u, hw))))
    case X.dead{+t, +rest}:
      +y = {El.Arg{Bk.Quan.Q0{}, t} : El.Arg}
      +wt = next.l(W.walk(b, Nil{}, W.flat(ys)), walks(X.vals(rest), b, snoc(W.flat(ys), W.A.d{t})), u, hw)
      +vf = L.sp.val(ds, k, f, ys, s, cw(ds, k, b, f, ys, None{}, s, hb, ho, wt))
      +ea = flat.snoc(ys, Bk.Quan.Q0{}, t)
      args.run(rest, ds, k, b, hb, Bk.Term.App{Bk.Quan.Q0{}, f, t}, L.app(ys, [y]), u, L.sp.next(ds, k, f, ys, s, vf, Bk.Quan.Q0{}, t, Unit{}),
        (%Equal.sym(List<&2, W.A>, W.flat(L.app(ys, [y])), snoc(W.flat(ys), W.A.d{t}), ea) : W.Oks(_); oks.snoc(W.flat(ys), W.A.d{t}, ho, Unit{})), hs,
        (%Equal.sym(List<&2, W.A>, W.flat(L.app(ys, [y])), snoc(W.flat(ys), W.A.d{t}), ea) : {walks(X.vals(rest), b, _) == Some{u} : Maybe<Bk.Term>};
         next.r(W.walk(b, Nil{}, W.flat(ys)), walks(X.vals(rest), b, snoc(W.flat(ys), W.A.d{t})), u, hw)))
    case X.nil{}:
      K.rn.step(ds, f, u, u, L.sp.step(ds, k, f, ys, u, s, cw(ds, k, b, f, ys, Some{u}, s, hb, ho, last.eq(W.walk(b, Nil{}, W.flat(ys)), u, hw))), K.rn.refl(ds, u))
    case X.l{+x0}:
      Empty.absurd(K.Rn(ds, X.tm(X.l{x0}, f), u), hs)
    case X.v{+x0}:
      Empty.absurd(K.Rn(ds, X.tm(X.v{x0}, f), u), hs)
    case X.c1{+x0, +x1}:
      Empty.absurd(K.Rn(ds, X.tm(X.c1{x0, x1}, f), u), hs)
    case X.c2{+x0, +x1, +x2}:
      Empty.absurd(K.Rn(ds, X.tm(X.c2{x0, x1, x2}, f), u), hs)
    case X.tup{+x0, +x1}:
      Empty.absurd(K.Rn(ds, X.tm(X.tup{x0, x1}, f), u), hs)
    case X.run{+x0, +x1}:
      Empty.absurd(K.Rn(ds, X.tm(X.run{x0, x1}, f), u), hs)
    case X.f{+x0, +x1, +x2}:
      Empty.absurd(K.Rn(ds, X.tm(X.f{x0, x1, x2}, f), u), hs)
    case X.ann{+x0, +x1}:
      Empty.absurd(K.Rn(ds, X.tm(X.ann{x0, x1}, f), u), hs)
    case X.let{+x0, +x1, +x2, +x3}:
      Empty.absurd(K.Rn(ds, X.tm(X.let{x0, x1, x2, x3}, f), u), hs)

# a call whose arguments evaluate
def f.run(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +as: X, +r: Bk.Term, hs: Evs(ds, as), c: Cl<ds, k, X.vals(as), r>) -> Ev(ds, X.tm(as, Bk.Term.Ref{k}), r):
  match c:
    case Cl.mk{+b, +u, hb, hw, hu, hr}:
      (K.rn.trans(ds, X.tm(as, Bk.Term.Ref{k}), u, r, args.run(as, ds, k, b, hb, Bk.Term.Ref{k}, Nil{}, u, L.sp.ref(ds, k), Unit{}, hs, hw), hu), hr)

# Leaves that evaluate
# --------------------

# x evaluates to X.res; or each argument of x does
def Sem(-ds: List<&2, Bk.Def>, x: X, m: Bool) -> Data:
  match m:
    case True{}:
      Ev(ds, X.tm(x, Bk.Term.Efq{}), X.res(x))
    case False{}:
      Evs(ds, x)

def c1.ev(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +a: Bk.Term, +v: Bk.Term, h: Ev(ds, a, v)) -> Ev(ds, pair(Bk.Term.Lab{k}, pair(a, unit())), pair(Bk.Term.Lab{k}, pair(v, unit()))):
  (r, +p) = h
  (C.plug.run(C.Cx.snd{Bk.Term.Lab{k}}, ds, pair(a, unit()), pair(v, unit()), ({==}, {==}), C.plug.run(C.Cx.fst{unit()}, ds, a, v, Unit{}, r)),
    K.and.i(C.plain(v), True{}, p, {==}))

def c2.ev(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term, +v: Bk.Term, +w: Bk.Term, h: Ev(ds, a, v), g: Ev(ds, b, w)) ->
  Ev(ds, pair(Bk.Term.Lab{k}, pair(a, pair(b, unit()))), pair(Bk.Term.Lab{k}, pair(v, pair(w, unit())))):
  (r, +p) = h
  (s, +q) = g
  (C.plug.run(C.Cx.snd{Bk.Term.Lab{k}}, ds, pair(a, pair(b, unit())), pair(v, pair(w, unit())), ({==}, {==}),
      K.rn.trans(ds, pair(a, pair(b, unit())), pair(v, pair(b, unit())), pair(v, pair(w, unit())),
        C.plug.run(C.Cx.fst{pair(b, unit())}, ds, a, v, Unit{}, r),
        C.plug.run(C.Cx.snd{v}, ds, pair(b, unit()), pair(w, unit()), C.pl.vl(v, ds, p), C.plug.run(C.Cx.fst{unit()}, ds, b, w, Unit{}, s)))),
    K.and.i(C.plain(v), C.plain(pair(w, unit())), p, K.and.i(C.plain(w), True{}, q, {==})))

def tup.ev(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +v: Bk.Term, +w: Bk.Term, h: Ev(ds, a, v), g: Ev(ds, b, w)) -> Ev(ds, pair(a, b), pair(v, w)):
  (r, +p) = h
  (s, +q) = g
  (K.rn.trans(ds, pair(a, b), pair(v, b), pair(v, w), C.plug.run(C.Cx.fst{b}, ds, a, v, Unit{}, r), C.plug.run(C.Cx.snd{v}, ds, b, w, C.pl.vl(v, ds, p), s)),
    K.and.i(C.plain(v), C.plain(w), p, q))

def ann.ev(+ds: List<&2, Bk.Def>, -x: Bk.Term, -T: Bk.Term, -v: Bk.Term, h: Ev(ds, x, v)) -> Ev(ds, Bk.Term.Ann{x, T}, v):
  (r, p) = h
  (K.rn.step(ds, Bk.Term.Ann{x, T}, x, v, {==}, r), p)

def let.ev(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +x: Bk.Term, +v: Bk.Term, +g: Bk.Term, +t: Bk.Term, +w: Bk.Term, +hq: C.Live(q), h: Ev(ds, x, v), e: {El.Term.inst(g, v) == t : Bk.Term}, i: Ev(ds, t, w)) -> Ev(ds, Bk.Term.Let{q, x, g}, w):
  (r, +p) = h
  (s, pw) = i
  (K.rn.trans(ds, Bk.Term.Let{q, x, g}, Bk.Term.Let{q, v, g}, w, C.plug.run(C.Cx.let{q, g}, ds, x, v, hq, r),
    K.rn.step(ds, Bk.Term.Let{q, v, g}, El.Term.inst(g, v), w, C.let.step(ds, q, v, g, hq, p), (%Equal.sym(Bk.Term, El.Term.inst(g, v), t, e) : K.Rn(ds, _, w); s))), pw)

def ev(x: X, m: Bool, +ds: List<&2, Bk.Def>, h: X.ok(ds, x, m)) -> Sem(ds, x, m):
  match x m:
    case X.l{+l} True{}:
      (K.rn.refl(ds, Lf.tm(l)), Lf.pl(l))
    case X.v{+t} True{}:
      (K.rn.refl(ds, t), h)
    case X.c1{+k, +a} True{}:
      c1.ev(ds, k, X.tm(a, Bk.Term.Efq{}), X.res(a), ev(a, True{}, ds, h))
    case X.c2{+k, +a, +b} True{}:
      (ha, hb) = h
      c2.ev(ds, k, X.tm(a, Bk.Term.Efq{}), X.tm(b, Bk.Term.Efq{}), X.res(a), X.res(b), ev(a, True{}, ds, ha), ev(b, True{}, ds, hb))
    case X.tup{+a, +b} True{}:
      (ha, hb) = h
      tup.ev(ds, X.tm(a, Bk.Term.Efq{}), X.tm(b, Bk.Term.Efq{}), X.res(a), X.res(b), ev(a, True{}, ds, ha), ev(b, True{}, ds, hb))
    case X.run{+t, +r} True{}:
      h
    case X.f{+k, +as, +r} True{}:
      (ha, hc) = h
      f.run(ds, k, as, r, ev(as, False{}, ds, ha), hc)
    case X.ann{+x0, +T} True{}:
      ann.ev(ds, X.tm(x0, Bk.Term.Efq{}), T, X.res(x0), ev(x0, True{}, ds, h))
    case X.let{+q, +x0, +g, +y} True{}:
      ((hq, hx), (he, hy)) = h
      let.ev(ds, q, X.tm(x0, Bk.Term.Efq{}), X.res(x0), g, X.tm(y, Bk.Term.Efq{}), X.res(y), hq, ev(x0, True{}, ds, hx), he, ev(y, True{}, ds, hy))
    case X.nil{} False{}:
      Unit{}
    case X.arg{+q, +x0, +rest} False{}:
      ((hq, hx), hr) = h
      ((hq, ev(x0, True{}, ds, hx)), ev(rest, False{}, ds, hr))
    case X.dead{+t, +rest} False{}:
      ev(rest, False{}, ds, h)
    case X.l{+l} False{}:
      h
    case X.v{+t} False{}:
      h
    case X.c1{+k, +a} False{}:
      h
    case X.c2{+k, +a, +b} False{}:
      h
    case X.tup{+a, +b} False{}:
      h
    case X.run{+t, +r} False{}:
      h
    case X.f{+k, +as, +r} False{}:
      h
    case X.ann{+x0, +T} False{}:
      h
    case X.let{+q, +x0, +g, +y} False{}:
      h
    case X.nil{} True{}:
      Empty.absurd(Sem(ds, X.nil{}, True{}), h)
    case X.arg{+q, +x0, +rest} True{}:
      Empty.absurd(Sem(ds, X.arg{q, x0, rest}, True{}), h)
    case X.dead{+t, +rest} True{}:
      Empty.absurd(Sem(ds, X.dead{t, rest}, True{}), h)

# the call of a def whose leaf is x
def cl(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -xs: List<&2, W.A>, +r: Bk.Term, +b: Bk.Term, +x: X, hb: L.Body(ds, k, b), hw: {walks(xs, b, Nil{}) == Some{X.tm(x, Bk.Term.Efq{})} : Maybe<Bk.Term>},
  h: X.ok(ds, x, True{}), +hr: {X.res(x) == r : Bk.Term}) -> Cl<ds, k, xs, r>:
  K.both(K.Rn(ds, X.tm(x, Bk.Term.Efq{}), X.res(x)), C.Pl(X.res(x)), Cl<ds, k, xs, r>, ev(x, True{}, ds, h), hu => hp =>
    Cl.mk{b, X.tm(x, Bk.Term.Efq{}), hb, hw, K.rn.eq(ds, X.tm(x, Bk.Term.Efq{}), X.res(x), r, hr, hu), (%hr : C.Pl(_); hp)})

# What is left to show of x: its calls. Then k
# --------------------------------------------

def Lv(q: Bk.Quan, k: Data) -> Data:
  match q:
    case Bk.Quan.Q0{}:
      Empty
    case _:
      k

def Need(-ds: List<&2, Bk.Def>, x: X, m: Bool, k: Data) -> Data:
  match x m:
    case X.l{_} True{}:
      k
    case X.v{t} True{}:
      K.P2(C.Pl(t), k)
    case X.c1{_, a} True{}:
      Need(ds, a, True{}, k)
    case X.c2{_, a, b} True{}:
      Need(ds, a, True{}, Need(ds, b, True{}, k))
    case X.tup{a, b} True{}:
      Need(ds, a, True{}, Need(ds, b, True{}, k))
    case X.run{t, r} True{}:
      K.P2(Ev(ds, t, r), k)
    case X.f{n, +as, r} True{}:
      Need(ds, as, False{}, K.P2(Cl<ds, n, X.vals(as), r>, k))
    case X.ann{x0, _} True{}:
      Need(ds, x0, True{}, k)
    case X.let{q, +x0, g, +y} True{}:
      Lv(q, Need(ds, x0, True{}, K.P2({El.Term.inst(g, X.res(x0)) == X.tm(y, Bk.Term.Efq{}) : Bk.Term}, Need(ds, y, True{}, k))))
    case X.nil{} False{}:
      k
    case X.arg{q, x0, rest} False{}:
      Lv(q, Need(ds, x0, True{}, Need(ds, rest, False{}, k)))
    case X.dead{_, rest} False{}:
      Need(ds, rest, False{}, k)
    case _ _:
      Empty

def lv(q: Bk.Quan, -k: Data, -R: Data, h: Lv(q, k), f: C.Live(q) -> k -> R) -> R:
  match q:
    case Bk.Quan.Q0{}:
      Empty.absurd(R, h)
    case Bk.Quan.Q1{}:
      f({==}, h)
    case Bk.Quan.Q2{}:
      f({==}, h)

def met(x: X, m: Bool, -ds: List<&2, Bk.Def>, -k: Data, -R: Data, h: Need(ds, x, m, k), f: X.ok(ds, x, m) -> k -> R) -> R:
  match x m:
    case X.l{_} True{}:
      f(Unit{}, h)
    case X.v{_} True{}:
      (p, r) = h
      f(p, r)
    case X.c1{_, a} True{}:
      met(a, True{}, ds, k, R, h, f)
    case X.c2{_, a, +b} True{}:
      met(a, True{}, ds, Need(ds, b, True{}, k), R, h, ha => h1 => met(b, True{}, ds, k, R, h1, hb => r => f((ha, hb), r)))
    case X.tup{a, +b} True{}:
      met(a, True{}, ds, Need(ds, b, True{}, k), R, h, ha => h1 => met(b, True{}, ds, k, R, h1, hb => r => f((ha, hb), r)))
    case X.run{_, _} True{}:
      (p, r) = h
      f(p, r)
    case X.f{+n, +as, +r0} True{}:
      met(as, False{}, ds, K.P2(Cl<ds, n, X.vals(as), r0>, k), R, h, ha => h1 => K.both(Cl<ds, n, X.vals(as), r0>, k, R, h1, c => r => f((ha, c), r)))
    case X.ann{x0, _} True{}:
      met(x0, True{}, ds, k, R, h, f)
    case X.let{+q, +x0, +g, +y} True{}:
      lv(q, Need(ds, x0, True{}, K.P2({El.Term.inst(g, X.res(x0)) == X.tm(y, Bk.Term.Efq{}) : Bk.Term}, Need(ds, y, True{}, k))), R, h, hq => h0 =>
        met(x0, True{}, ds, K.P2({El.Term.inst(g, X.res(x0)) == X.tm(y, Bk.Term.Efq{}) : Bk.Term}, Need(ds, y, True{}, k)), R, h0, hx => h1 =>
          K.both({El.Term.inst(g, X.res(x0)) == X.tm(y, Bk.Term.Efq{}) : Bk.Term}, Need(ds, y, True{}, k), R, h1, he => h2 => met(y, True{}, ds, k, R, h2, hy => r => f(((hq, hx), (he, hy)), r)))))
    case X.nil{} False{}:
      f(Unit{}, h)
    case X.arg{+q, +x0, +rest} False{}:
      lv(q, Need(ds, x0, True{}, Need(ds, rest, False{}, k)), R, h, hq => h0 =>
        met(x0, True{}, ds, Need(ds, rest, False{}, k), R, h0, hx => h1 => met(rest, False{}, ds, k, R, h1, hr => r => f(((hq, hx), hr), r))))
    case X.dead{_, rest} False{}:
      met(rest, False{}, ds, k, R, h, f)
    case X.l{_} False{}:
      Empty.absurd(R, h)
    case X.v{_} False{}:
      Empty.absurd(R, h)
    case X.c1{_, _} False{}:
      Empty.absurd(R, h)
    case X.c2{_, _, _} False{}:
      Empty.absurd(R, h)
    case X.tup{_, _} False{}:
      Empty.absurd(R, h)
    case X.run{_, _} False{}:
      Empty.absurd(R, h)
    case X.f{_, _, _} False{}:
      Empty.absurd(R, h)
    case X.ann{_, _} False{}:
      Empty.absurd(R, h)
    case X.let{_, _, _, _} False{}:
      Empty.absurd(R, h)
    case X.nil{} True{}:
      Empty.absurd(R, h)
    case X.arg{_, _, _} True{}:
      Empty.absurd(R, h)
    case X.dead{_, _} True{}:
      Empty.absurd(R, h)

# the call of a def whose leaf is x, from the calls of x
def cn(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -xs: List<&2, W.A>, +r: Bk.Term, +b: Bk.Term, +x: X, hb: L.Body(ds, k, b), hw: {walks(xs, b, Nil{}) == Some{X.tm(x, Bk.Term.Efq{})} : Maybe<Bk.Term>},
  +hr: {X.res(x) == r : Bk.Term}, h: Need(ds, x, True{}, Unit)) -> Cl<ds, k, xs, r>:
  met(x, True{}, ds, Unit, Cl<ds, k, xs, r>, h, ho => u => cl(ds, k, xs, r, b, x, hb, hw, ho, hr))

# Short forms
# -----------

def n(n: Nat) -> X:
  X.l{Lf.n{n}}

def w(+n: Nat, w: Word(n)) -> X:
  X.l{Lf.w{n, w}}

def b(b: Bool) -> X:
  X.l{Lf.b{b}}

def u(x: U32) -> X:
  X.l{Lf.u{x}}

def k(k: List<&2, Word(8n)>) -> X:
  X.l{Lf.k{k}}

def a1(x: X, rest: X) -> X:
  X.arg{Bk.Quan.Q1{}, x, rest}

def a2(x: X, rest: X) -> X:
  X.arg{Bk.Quan.Q2{}, x, rest}

# the call of k with arguments at the quantity Q1
def f1(k: List<&2, Word(8n)>, x: X, r: Bk.Term) -> X:
  X.f{k, X.arg{Bk.Quan.Q1{}, x, X.nil{}}, r}

def f2(k: List<&2, Word(8n)>, x: X, y: X, r: Bk.Term) -> X:
  X.f{k, X.arg{Bk.Quan.Q1{}, x, X.arg{Bk.Quan.Q1{}, y, X.nil{}}}, r}

def f3(k: List<&2, Word(8n)>, x: X, y: X, z: X, r: Bk.Term) -> X:
  X.f{k, X.arg{Bk.Quan.Q1{}, x, X.arg{Bk.Quan.Q1{}, y, X.arg{Bk.Quan.Q1{}, z, X.nil{}}}}, r}

def ok1(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -x: X, -r: Bk.Term, hx: X.ok(ds, x, True{}), c: Cl<ds, k, [W.A.l{X.res(x)}], r>) -> X.ok(ds, f1(k, x, r), True{}):
  ((({==}, hx), Unit{}), c)

def ok2(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -x: X, -y: X, -r: Bk.Term, hx: X.ok(ds, x, True{}), hy: X.ok(ds, y, True{}), c: Cl<ds, k, [W.A.l{X.res(x)}, W.A.l{X.res(y)}], r>) ->
  X.ok(ds, f2(k, x, y, r), True{}):
  ((({==}, hx), (({==}, hy), Unit{})), c)

def ok3(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -x: X, -y: X, -z: X, -r: Bk.Term, hx: X.ok(ds, x, True{}), hy: X.ok(ds, y, True{}), hz: X.ok(ds, z, True{}),
  c: Cl<ds, k, [W.A.l{X.res(x)}, W.A.l{X.res(y)}, W.A.l{X.res(z)}], r>) -> X.ok(ds, f3(k, x, y, z, r), True{}):
  ((({==}, hx), (({==}, hy), (({==}, hz), Unit{}))), c)

# Prims: the case tree of a def on plain arguments
# ================================================
#
# walk is Eval.walk for arguments that are plain or dead. It does not look at
# the quantity of a live one, and it gives a leaf only when no argument is left.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
import ../../../Eval/impl.bend as El
import ./kit.bend as K
import ./ctx.bend as C

# an argument: dead, or live
type A is Data:
  A.d{x: Bk.Term}
  A.l{x: Bk.Term}

def A.term(a: A) -> Bk.Term:
  match a:
    case A.d{x}:
      x
    case A.l{x}:
      x

def terms(as: List<&2, A>) -> List<&2, Bk.Term>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{A.term(a), terms(rest)}

def A.of(q: Bk.Quan, x: Bk.Term) -> A:
  match q:
    case Bk.Quan.Q0{}:
      A.d{x}
    case Bk.Quan.Q1{}:
      A.l{x}
    case Bk.Quan.Q2{}:
      A.l{x}

# the arguments xs without the quantities of the live ones
def flat(xs: List<&2, El.Arg>) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{El.Arg{q, x}, rest}:
      Con{A.of(q, x), flat(rest)}

def A.ok(a: A) -> Data:
  match a:
    case A.d{_}:
      Unit
    case A.l{x}:
      C.Pl(x)

# the live ones are plain
def Oks(as: List<&2, A>) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{a, rest}:
      K.P2(A.ok(a), Oks(rest))

# The walk
# --------

def binds(p: Bk.Quan, a: A) -> Bool:
  match p a:
    case Bk.Quan.Q0{} A.d{_}:
      True{}
    case Bk.Quan.Q1{} A.l{_}:
      True{}
    case Bk.Quan.Q2{} A.l{_}:
      True{}
    case _ _:
      False{}

def leaf(takes: Bool, xs: List<&2, A>, u: Bk.Term) -> Maybe<Maybe<Bk.Term>>:
  match takes xs:
    case True{} Nil{}:
      Some{None{}}
    case False{} Nil{}:
      Some{Some{u}}
    case _ Con{_, _}:
      None{}

# the live variable i of e
def at(e: List<&2, A>, i: Nat) -> Maybe<&2, Bk.Term>:
  match e i:
    case Con{A.l{x}, _} 0n:
      Some{x}
    case Con{_, rest} 1n+p:
      at(rest, p)
    case _ _:
      None{}

def app(node: Bool, live: Bool, a: Maybe<&2, Bk.Term>, r: @+x: Bk.Term -> Maybe<Maybe<Bk.Term>>, s: Maybe<Maybe<Bk.Term>>) -> Maybe<Maybe<Bk.Term>>:
  match node live a:
    case True{} True{} Some{x}:
      r(x)
    case True{} True{} None{}:
      None{}
    case True{} False{} _:
      None{}
    case False{} _ _:
      s

def walk(+t: Bk.Term, +e: List<&2, A>, +xs: List<&2, A>) -> Maybe<Maybe<Bk.Term>>:
  match t xs:
    case Bk.Term.Lam{p, f} Con{+a, rest}:
      El.Eval.walk.if(binds(p, a), walk(f, Con{a, e}, rest))
    case Bk.Term.Prj{h} Con{A.l{Bk.Term.Tup{Bk.Quan.Q1{}, a, b}}, rest}:
      walk(h, e, Con{A.l{a}, Con{A.l{b}, rest}})
    case Bk.Term.Mat{k, h, m} Con{A.l{Bk.Term.Lab{j}}, rest}:
      El.Eval.walk.pick(Sd.Name.is_eq(j, k), walk(h, e, rest), walk(m, e, Con{A.l{Bk.Term.Lab{j}}, rest}))
    case Bk.Term.App{q, f, Bk.Term.Var{v}} ys:
      app(El.Term.takes(El.Term.head(f)), El.Quan.live(q), at(e, v), x => walk(f, e, Con{A.l{x}, ys}), leaf(False{}, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, terms(e), 0n)))
    case u ys:
      leaf(El.Term.takes(u), ys, El.Term.subst(u, terms(e), 0n))

# Eval's walk gives the same
# --------------------------

def at.ok(e: List<&2, A>, i: Nat, +x: Bk.Term, +he: Oks(e), +h: {at(e, i) == Some{x} : Maybe<&2, Bk.Term>}) -> K.P2({El.Env.sub(terms(e), i) == x : Bk.Term}, C.Pl(x)):
  match e i:
    case Nil{} +j:
      K.ns2(Bk.Term, x, K.P2({El.Env.sub(terms(Nil{}), j) == x : Bk.Term}, C.Pl(x)), h)
    case Con{A.d{+y}, +rest} 0n:
      K.ns2(Bk.Term, x, K.P2({y == x : Bk.Term}, C.Pl(x)), h)
    case Con{A.l{+y}, +rest} 0n:
      (hy, _) = he
      %K.inj2(Bk.Term, y, x, h) : K.P2({y == _ : Bk.Term}, C.Pl(_))
      ({==}, hy)
    case Con{A.d{+y}, +rest} 1n++p:
      (_, hr) = he
      at.ok(rest, p, x, hr, h)
    case Con{A.l{+y}, +rest} 1n++p:
      (_, hr) = he
      at.ok(rest, p, x, hr, h)

def leaf.ok(ys: List<&2, El.Arg>, -u: Bk.Term, -r: Maybe<Bk.Term>, h: {leaf(False{}, flat(ys), u) == Some{r} : Maybe<Maybe<Bk.Term>>}) -> {Some{Some{El.Term.spine(ys, u)}} == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match ys:
    case Nil{}:
      h
    case Con{El.Arg{+q, +x}, +rest}:
      K.ns(Maybe<Bk.Term>, r, {Some{Some{El.Term.spine(Con{El.Arg{q, x}, rest}, u)}} == Some{r} : Maybe<Maybe<Bk.Term>>}, h)

# a node of the tree that is applied to a variable
def app.at(+ys: List<&2, El.Arg>, +e: List<&2, A>, +q: Bk.Quan, +f: Bk.Term, +v: Nat, -r: Maybe<Bk.Term>, +he: Oks(e), hl: C.Live(q), m: Maybe<&2, Bk.Term>, +hm: {at(e, v) == m : Maybe<&2, Bk.Term>},
  h: {app(True{}, True{}, m, x => walk(f, e, Con{A.l{x}, flat(ys)}), leaf(False{}, flat(ys), El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, terms(e), 0n))) == Some{r} : Maybe<Maybe<Bk.Term>>},
  ih: @+x: Bk.Term -> C.Pl(x) -> C.Live(q) -> {walk(f, e, Con{A.l{x}, flat(ys)}) == Some{r} : Maybe<Maybe<Bk.Term>>} -> {El.Eval.walk(f, terms(e), Con{El.Arg{q, x}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(f, terms(e), Con{El.Arg{q, El.Env.sub(terms(e), v)}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match m:
    case None{}:
      K.ns(Maybe<Bk.Term>, r, {El.Eval.walk(f, terms(e), Con{El.Arg{q, El.Env.sub(terms(e), v)}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}, h)
    case Some{+x}:
      K.both({El.Env.sub(terms(e), v) == x : Bk.Term}, C.Pl(x), {El.Eval.walk(f, terms(e), Con{El.Arg{q, El.Env.sub(terms(e), v)}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}, at.ok(e, v, x, he, hm), ex => px => (
        %Equal.sym(Bk.Term, El.Env.sub(terms(e), v), x, ex) : {El.Eval.walk(f, terms(e), Con{El.Arg{q, _}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}
        ih(x)(px)(hl)(h)))

def app.live(b: Bool, +ys: List<&2, El.Arg>, +e: List<&2, A>, +q: Bk.Quan, +f: Bk.Term, +v: Nat, -r: Maybe<Bk.Term>, +he: Oks(e), +hb: {El.Quan.live(q) == b : Bool},
  h: {app(True{}, b, at(e, v), x => walk(f, e, Con{A.l{x}, flat(ys)}), leaf(False{}, flat(ys), El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, terms(e), 0n))) == Some{r} : Maybe<Maybe<Bk.Term>>},
  ih: @+x: Bk.Term -> C.Pl(x) -> C.Live(q) -> {walk(f, e, Con{A.l{x}, flat(ys)}) == Some{r} : Maybe<Maybe<Bk.Term>>} -> {El.Eval.walk(f, terms(e), Con{El.Arg{q, x}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(f, terms(e), Con{El.Arg{q, El.Env.sub(terms(e), v)}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      app.at(ys, e, q, f, v, r, he, hb, at(e, v), {==}, h, ih)
    case False{}:
      K.ns(Maybe<Bk.Term>, r, {El.Eval.walk(f, terms(e), Con{El.Arg{q, El.Env.sub(terms(e), v)}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}, h)

def app.ok(b: Bool, +ys: List<&2, El.Arg>, +e: List<&2, A>, +q: Bk.Quan, +f: Bk.Term, +v: Nat, -r: Maybe<Bk.Term>, +he: Oks(e),
  h: {app(b, El.Quan.live(q), at(e, v), x => walk(f, e, Con{A.l{x}, flat(ys)}), leaf(False{}, flat(ys), El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, terms(e), 0n))) == Some{r} : Maybe<Maybe<Bk.Term>>},
  ih: @+x: Bk.Term -> C.Pl(x) -> C.Live(q) -> {walk(f, e, Con{A.l{x}, flat(ys)}) == Some{r} : Maybe<Maybe<Bk.Term>>} -> {El.Eval.walk(f, terms(e), Con{El.Arg{q, x}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk.app(b, El.Eval.walk(f, terms(e), Con{El.Arg{q, El.Env.sub(terms(e), v)}, ys}), El.Term.spine(ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, terms(e), 0n))) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      app.live(El.Quan.live(q), ys, e, q, f, v, r, he, {==}, h, ih)
    case False{}:
      leaf.ok(ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, terms(e), 0n), r, h)

def mat.ok(b: Bool, -w1: Maybe<Maybe<Bk.Term>>, -w2: Maybe<Maybe<Bk.Term>>, -u1: Maybe<Maybe<Bk.Term>>, -u2: Maybe<Maybe<Bk.Term>>, -r: Maybe<Bk.Term>, h: {El.Eval.walk.pick(b, w1, w2) == Some{r} : Maybe<Maybe<Bk.Term>>},
  g1: {w1 == Some{r} : Maybe<Maybe<Bk.Term>>} -> {u1 == Some{r} : Maybe<Maybe<Bk.Term>>}, g2: {w2 == Some{r} : Maybe<Maybe<Bk.Term>>} -> {u2 == Some{r} : Maybe<Maybe<Bk.Term>>}) -> {El.Eval.walk.pick(b, u1, u2) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      g1(h)
    case False{}:
      g2(h)

def P2(A: Type) -> Type:
  Sigma<A, _ => A>

def WkP(+u: Bk.Term, +e: List<&2, A>, +ys: List<&2, El.Arg>) -> P2(Maybe<Maybe<Bk.Term>>):
  Tuple{walk(u, e, flat(ys)), El.Eval.walk(u, terms(e), ys)}

def WkD(+u: Bk.Term, +e: List<&2, A>, +ys: List<&2, El.Arg>) -> P2(Maybe<Maybe<Bk.Term>>):
  Tuple{leaf(False{}, flat(ys), El.Term.subst(u, terms(e), 0n)), Some{Some{El.Term.spine(ys, El.Term.subst(u, terms(e), 0n))}}}

def WkEq(p: P2(Maybe<Maybe<Bk.Term>>), -r: Maybe<Bk.Term>) -> Type:
  match p:
    case Tuple{a, b}:
      @+h: {a == Some{r} : Maybe<Maybe<Bk.Term>>} -> {b == Some{r} : Maybe<Maybe<Bk.Term>>}

def WkG(u: Bk.Term, f0: @+e: List<&2, A> -> @+ys: List<&2, El.Arg> -> P2(Maybe<Maybe<Bk.Term>>)) -> Type:
  @+e: List<&2, A> -> @+ys: List<&2, El.Arg> -> @-r: Maybe<Bk.Term> -> @+he: Oks(e) -> @+hy: Oks(flat(ys)) -> WkEq(f0(e, ys), r)

def walk.lam.q(p: Bk.Quan, q: Bk.Quan, +f: Bk.Term, ih: WkG(f, +e => +ys => WkP(f, e, ys)), +e: List<&2, A>, +x: Bk.Term, +rest: List<&2, El.Arg>, -r: Maybe<Bk.Term>,
  +he: Oks(e), +hy: Oks(flat(Con{El.Arg{q, x}, rest})), +h: {walk(Bk.Term.Lam{p, f}, e, flat(Con{El.Arg{q, x}, rest})) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(Bk.Term.Lam{p, f}, terms(e), Con{El.Arg{q, x}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      (hx, hr) = hy
      ih(Con{A.d{x}, e}, rest, r, (hx, he), hr, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      (hx, hr) = hy
      ih(Con{A.l{x}, e}, rest, r, (hx, he), hr, h)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      (hx, hr) = hy
      ih(Con{A.l{x}, e}, rest, r, (hx, he), hr, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      (hx, hr) = hy
      %Equal.sym(Bool, El.Term.is_data(x), True{}, C.pl.data(x, hx)) : {El.Eval.walk.if(_, El.Eval.walk(f, Con{x, terms(e)}, rest)) == Some{r} : Maybe<Maybe<Bk.Term>>}
      ih(Con{A.l{x}, e}, rest, r, (hx, he), hr, h)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      (hx, hr) = hy
      %Equal.sym(Bool, El.Term.is_data(x), True{}, C.pl.data(x, hx)) : {El.Eval.walk.if(_, El.Eval.walk(f, Con{x, terms(e)}, rest)) == Some{r} : Maybe<Maybe<Bk.Term>>}
      ih(Con{A.l{x}, e}, rest, r, (hx, he), hr, h)
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      h
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      h
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      h

def walk.lam(+p: Bk.Quan, +f: Bk.Term, ih: WkG(f, +e => +ys => WkP(f, e, ys)), +e: List<&2, A>, ys: List<&2, El.Arg>, -r: Maybe<Bk.Term>,
  +he: Oks(e), +hy: Oks(flat(ys)), +h: {walk(Bk.Term.Lam{p, f}, e, flat(ys)) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(Bk.Term.Lam{p, f}, terms(e), ys) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match ys:
    case Nil{}:
      h
    case Con{El.Arg{+q, +x}, +rest}:
      walk.lam.q(p, q, f, ih, e, x, rest, r, he, hy, h)

def prj.tup(q: Bk.Quan, r0: Bk.Quan, +f: Bk.Term, ih: WkG(f, +e => +ys => WkP(f, e, ys)), +e: List<&2, A>, +a: Bk.Term, +b: Bk.Term, +rest: List<&2, El.Arg>, -r: Maybe<Bk.Term>,
  +hq: {binds(q, A.l{Bk.Term.Rfl{}}) == True{} : Bool}, +he: Oks(e), +hx: C.Pl(Bk.Term.Tup{r0, a, b}), +hr: Oks(flat(rest)),
  +h: {walk(Bk.Term.Prj{f}, e, Con{A.l{Bk.Term.Tup{r0, a, b}}, flat(rest)}) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(Bk.Term.Prj{f}, terms(e), Con{El.Arg{q, Bk.Term.Tup{r0, a, b}}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match q r0:
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      ih(e, Con{El.Arg{Bk.Quan.Q1{}, a}, Con{El.Arg{Bk.Quan.Q1{}, b}, rest}}, r, he, (K.and.l(C.plain(a), C.plain(b), hx), (K.and.r(C.plain(a), C.plain(b), hx), hr)), h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      ih(e, Con{El.Arg{Bk.Quan.Q2{}, a}, Con{El.Arg{Bk.Quan.Q2{}, b}, rest}}, r, he, (K.and.l(C.plain(a), C.plain(b), hx), (K.and.r(C.plain(a), C.plain(b), hx), hr)), h)
    case Bk.Quan.Q0{} _:
      K.ff({El.Eval.walk(Bk.Term.Prj{f}, terms(e), Con{El.Arg{Bk.Quan.Q0{}, Bk.Term.Tup{r0, a, b}}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}, hq)
    case _ Bk.Quan.Q0{}:
      K.ns(Maybe<Bk.Term>, r, {El.Eval.walk(Bk.Term.Prj{f}, terms(e), Con{El.Arg{q, Bk.Term.Tup{Bk.Quan.Q0{}, a, b}}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}, h)
    case _ Bk.Quan.Q2{}:
      K.ns(Maybe<Bk.Term>, r, {El.Eval.walk(Bk.Term.Prj{f}, terms(e), Con{El.Arg{q, Bk.Term.Tup{Bk.Quan.Q2{}, a, b}}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}, h)

def prj.at(+q: Bk.Quan, +f: Bk.Term, ih: WkG(f, +e => +ys => WkP(f, e, ys)), +e: List<&2, A>, x: Bk.Term, +rest: List<&2, El.Arg>, -r: Maybe<Bk.Term>,
  +hq: {binds(q, A.l{Bk.Term.Rfl{}}) == True{} : Bool}, +he: Oks(e), +hx: C.Pl(x), +hr: Oks(flat(rest)),
  +h: {walk(Bk.Term.Prj{f}, e, Con{A.l{x}, flat(rest)}) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(Bk.Term.Prj{f}, terms(e), Con{El.Arg{q, x}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  Vt.term.at.f(10n, P2(Maybe<Maybe<Bk.Term>>), x,
    u => Tuple{walk(Bk.Term.Prj{f}, e, Con{A.l{u}, flat(rest)}), El.Eval.walk(Bk.Term.Prj{f}, terms(e), Con{El.Arg{q, u}, rest})},
    _ => Tuple{None{}, None{}}, u => p => @+hx0: C.Pl(u) -> WkEq(p, r),
    _ => _ => +h0 => h0, {==},
    +r0 => +a => +b => +hx0 => +h0 => prj.tup(q, r0, f, ih, e, a, b, rest, r, hq, he, hx0, hr, h0))(hx, h)

def walk.prj.q(q: Bk.Quan, +f: Bk.Term, ih: WkG(f, +e => +ys => WkP(f, e, ys)), +e: List<&2, A>, +x: Bk.Term, +rest: List<&2, El.Arg>, -r: Maybe<Bk.Term>,
  +he: Oks(e), +hy: Oks(flat(Con{El.Arg{q, x}, rest})), +h: {walk(Bk.Term.Prj{f}, e, flat(Con{El.Arg{q, x}, rest})) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(Bk.Term.Prj{f}, terms(e), Con{El.Arg{q, x}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match q:
    case Bk.Quan.Q0{}:
      K.ns(Maybe<Bk.Term>, r, {El.Eval.walk(Bk.Term.Prj{f}, terms(e), Con{El.Arg{Bk.Quan.Q0{}, x}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Quan.Q1{}:
      (hx, hr) = hy
      prj.at(Bk.Quan.Q1{}, f, ih, e, x, rest, r, {==}, he, hx, hr, h)
    case Bk.Quan.Q2{}:
      (hx, hr) = hy
      prj.at(Bk.Quan.Q2{}, f, ih, e, x, rest, r, {==}, he, hx, hr, h)

def walk.prj(+f: Bk.Term, ih: WkG(f, +e => +ys => WkP(f, e, ys)), +e: List<&2, A>, ys: List<&2, El.Arg>, -r: Maybe<Bk.Term>,
  +he: Oks(e), +hy: Oks(flat(ys)), +h: {walk(Bk.Term.Prj{f}, e, flat(ys)) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(Bk.Term.Prj{f}, terms(e), ys) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match ys:
    case Nil{}:
      h
    case Con{El.Arg{+q, +x}, +rest}:
      walk.prj.q(q, f, ih, e, x, rest, r, he, hy, h)

def mat.lab(q: Bk.Quan, +k: List<&2, Word(8n)>, +f: Bk.Term, +g: Bk.Term, ihf: WkG(f, +e => +ys => WkP(f, e, ys)), ihg: WkG(g, +e => +ys => WkP(g, e, ys)),
  +e: List<&2, A>, +j: List<&2, Word(8n)>, +rest: List<&2, El.Arg>, -r: Maybe<Bk.Term>, +hq: {binds(q, A.l{Bk.Term.Rfl{}}) == True{} : Bool}, +he: Oks(e), +hx: C.Pl(Bk.Term.Lab{j}), +hr: Oks(flat(rest)),
  +h: {walk(Bk.Term.Mat{k, f, g}, e, Con{A.l{Bk.Term.Lab{j}}, flat(rest)}) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(Bk.Term.Mat{k, f, g}, terms(e), Con{El.Arg{q, Bk.Term.Lab{j}}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match q:
    case Bk.Quan.Q0{}:
      K.ff({El.Eval.walk(Bk.Term.Mat{k, f, g}, terms(e), Con{El.Arg{Bk.Quan.Q0{}, Bk.Term.Lab{j}}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}, hq)
    case Bk.Quan.Q1{}:
      mat.ok(Sd.Name.is_eq(j, k), walk(f, e, flat(rest)), walk(g, e, Con{A.l{Bk.Term.Lab{j}}, flat(rest)}), El.Eval.walk(f, terms(e), rest), El.Eval.walk(g, terms(e), Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Lab{j}}, rest}), r, h,
        +h1 => ihf(e, rest, r, he, hr, h1), +h2 => ihg(e, Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Lab{j}}, rest}, r, he, (hx, hr), h2))
    case Bk.Quan.Q2{}:
      mat.ok(Sd.Name.is_eq(j, k), walk(f, e, flat(rest)), walk(g, e, Con{A.l{Bk.Term.Lab{j}}, flat(rest)}), El.Eval.walk(f, terms(e), rest), El.Eval.walk(g, terms(e), Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Lab{j}}, rest}), r, h,
        +h1 => ihf(e, rest, r, he, hr, h1), +h2 => ihg(e, Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Lab{j}}, rest}, r, he, (hx, hr), h2))

def mat.at(+q: Bk.Quan, +k: List<&2, Word(8n)>, +f: Bk.Term, +g: Bk.Term, ihf: WkG(f, +e => +ys => WkP(f, e, ys)), ihg: WkG(g, +e => +ys => WkP(g, e, ys)),
  +e: List<&2, A>, x: Bk.Term, +rest: List<&2, El.Arg>, -r: Maybe<Bk.Term>, +hq: {binds(q, A.l{Bk.Term.Rfl{}}) == True{} : Bool}, +he: Oks(e), +hx: C.Pl(x), +hr: Oks(flat(rest)),
  +h: {walk(Bk.Term.Mat{k, f, g}, e, Con{A.l{x}, flat(rest)}) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(Bk.Term.Mat{k, f, g}, terms(e), Con{El.Arg{q, x}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  Vt.term.at.f(13n, P2(Maybe<Maybe<Bk.Term>>), x,
    u => Tuple{walk(Bk.Term.Mat{k, f, g}, e, Con{A.l{u}, flat(rest)}), El.Eval.walk(Bk.Term.Mat{k, f, g}, terms(e), Con{El.Arg{q, u}, rest})},
    _ => Tuple{None{}, None{}}, u => p => @+hx0: C.Pl(u) -> WkEq(p, r),
    _ => _ => +h0 => h0, {==},
    +j => +hx0 => +h0 => mat.lab(q, k, f, g, ihf, ihg, e, j, rest, r, hq, he, hx0, hr, h0))(hx, h)

def walk.mat.q(q: Bk.Quan, +k: List<&2, Word(8n)>, +f: Bk.Term, +g: Bk.Term, ihf: WkG(f, +e => +ys => WkP(f, e, ys)), ihg: WkG(g, +e => +ys => WkP(g, e, ys)),
  +e: List<&2, A>, +x: Bk.Term, +rest: List<&2, El.Arg>, -r: Maybe<Bk.Term>, +he: Oks(e), +hy: Oks(flat(Con{El.Arg{q, x}, rest})),
  +h: {walk(Bk.Term.Mat{k, f, g}, e, flat(Con{El.Arg{q, x}, rest})) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(Bk.Term.Mat{k, f, g}, terms(e), Con{El.Arg{q, x}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match q:
    case Bk.Quan.Q0{}:
      K.ns(Maybe<Bk.Term>, r, {El.Eval.walk(Bk.Term.Mat{k, f, g}, terms(e), Con{El.Arg{Bk.Quan.Q0{}, x}, rest}) == Some{r} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Quan.Q1{}:
      (hx, hr) = hy
      mat.at(Bk.Quan.Q1{}, k, f, g, ihf, ihg, e, x, rest, r, {==}, he, hx, hr, h)
    case Bk.Quan.Q2{}:
      (hx, hr) = hy
      mat.at(Bk.Quan.Q2{}, k, f, g, ihf, ihg, e, x, rest, r, {==}, he, hx, hr, h)

def walk.mat(+k: List<&2, Word(8n)>, +f: Bk.Term, +g: Bk.Term, ihf: WkG(f, +e => +ys => WkP(f, e, ys)), ihg: WkG(g, +e => +ys => WkP(g, e, ys)),
  +e: List<&2, A>, ys: List<&2, El.Arg>, -r: Maybe<Bk.Term>, +he: Oks(e), +hy: Oks(flat(ys)),
  +h: {walk(Bk.Term.Mat{k, f, g}, e, flat(ys)) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(Bk.Term.Mat{k, f, g}, terms(e), ys) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match ys:
    case Nil{}:
      h
    case Con{El.Arg{+q, +x}, +rest}:
      walk.mat.q(q, k, f, g, ihf, ihg, e, x, rest, r, he, hy, h)

def app.var(q: Bk.Quan, +f: Bk.Term, ih: WkG(f, +e => +ys => WkP(f, e, ys)), +v: Nat, +e: List<&2, A>, +ys: List<&2, El.Arg>, -r: Maybe<Bk.Term>,
  +he: Oks(e), +hy: Oks(flat(ys)), +h: {walk(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, flat(ys)) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(Bk.Term.App{q, f, Bk.Term.Var{v}}, terms(e), ys) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match q:
    case Bk.Quan.Q0{}:
      app.ok(El.Term.takes(El.Term.head(f)), ys, e, Bk.Quan.Q0{}, f, v, r, he, h, x => px => hl => h1 => K.ff({El.Eval.walk(f, terms(e), Con{El.Arg{Bk.Quan.Q0{}, x}, ys}) == Some{r} : Maybe<Maybe<Bk.Term>>}, hl))
    case Bk.Quan.Q1{}:
      app.ok(El.Term.takes(El.Term.head(f)), ys, e, Bk.Quan.Q1{}, f, v, r, he, h, x => +px => hl => +h1 => ih(e, Con{El.Arg{Bk.Quan.Q1{}, x}, ys}, r, he, (px, hy), h1))
    case Bk.Quan.Q2{}:
      app.ok(El.Term.takes(El.Term.head(f)), ys, e, Bk.Quan.Q2{}, f, v, r, he, h, x => +px => hl => +h1 => ih(e, Con{El.Arg{Bk.Quan.Q2{}, x}, ys}, r, he, (px, hy), h1))

def walk.c_app(+q: Bk.Quan, +f: Bk.Term, x: Bk.Term, ih: WkG(f, +e => +ys => WkP(f, e, ys)), +e: List<&2, A>, +ys: List<&2, El.Arg>, -r: Maybe<Bk.Term>,
  +he: Oks(e), +hy: Oks(flat(ys)), +h: {walk(Bk.Term.App{q, f, x}, e, flat(ys)) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(Bk.Term.App{q, f, x}, terms(e), ys) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  Vt.term.at.f(0n, P2(Maybe<Maybe<Bk.Term>>), x,
    u => WkP(Bk.Term.App{q, f, u}, e, ys), u => WkD(Bk.Term.App{q, f, u}, e, ys), _ => p => WkEq(p, r),
    +u => +h0 => leaf.ok(ys, El.Term.subst(Bk.Term.App{q, f, u}, terms(e), 0n), r, h0), {==},
    +v => +h0 => app.var(q, f, ih, v, e, ys, r, he, hy, h0))(h)

def walk.efq(ys: List<&2, El.Arg>, -e: List<&2, A>, -r: Maybe<Bk.Term>, +h: {walk(Bk.Term.Efq{}, e, flat(ys)) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(Bk.Term.Efq{}, terms(e), ys) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  match ys:
    case Nil{}:
      h
    case Con{El.Arg{q, _}, _}:
      match q:
        case Bk.Quan.Q0{}:
          h
        case Bk.Quan.Q1{}:
          h
        case Bk.Quan.Q2{}:
          h

def walk.ok(t: Bk.Term, +e: List<&2, A>, +ys: List<&2, El.Arg>, -r: Maybe<Bk.Term>, +he: Oks(e), +hy: Oks(flat(ys)), +h: {walk(t, e, flat(ys)) == Some{r} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.walk(t, terms(e), ys) == Some{r} : Maybe<Maybe<Bk.Term>>}:
  Vt.term.walk_ind(
    ~(@+e0: List<&2, A> -> @+ys0: List<&2, El.Arg> -> P2(Maybe<Maybe<Bk.Term>>)),
    ~(u => +e0 => +ys0 => WkP(u, e0, ys0)),
    ~(u => +e0 => +ys0 => WkD(u, e0, ys0)),
    ~WkG,
    ~(+u => +e0 => +ys0 => r0 => _ => _ => +h0 => leaf.ok(ys0, El.Term.subst(u, terms(e0), 0n), r0, h0)),
    ~{==},
    ~(+p => +f => ih => +e0 => +ys0 => r0 => +he0 => +hy0 => +h0 => walk.lam(p, f, ih, e0, ys0, r0, he0, hy0, h0)),
    ~(+q => +f => +x => ih => +e0 => +ys0 => r0 => +he0 => +hy0 => +h0 => walk.c_app(q, f, x, ih, e0, ys0, r0, he0, hy0, h0)),
    ~(+f => ih => +e0 => +ys0 => r0 => +he0 => +hy0 => +h0 => walk.prj(f, ih, e0, ys0, r0, he0, hy0, h0)),
    ~(+k => +f => +g => ihf => ihg => +e0 => +ys0 => r0 => +he0 => +hy0 => +h0 => walk.mat(k, f, g, ihf, ihg, e0, ys0, r0, he0, hy0, h0)),
    ~(+e0 => +ys0 => r0 => _ => _ => +h0 => walk.efq(ys0, e0, r0, h0)),
    t)(e, ys, r, he, hy, h)

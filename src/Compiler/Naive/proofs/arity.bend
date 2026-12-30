# Naive: a walk with too few arguments
# ====================================
#
# With fewer arguments than Term.arity says, a walk ends at no leaf.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
import ../../../Eval/impl.bend as El
import ../impl.bend as Nv
import ./kit.bend as K
import ./walk.bend as W

def is_leaf(w: W.WR) -> Bool:
  match w:
    case W.WR.leaf{_, _, _}:
      True{}
    case _:
      False{}

def is_wait(w: W.WR) -> Bool:
  match w:
    case W.WR.waits{_, _}:
      True{}
    case _:
      False{}

def alen(xs: List<&2, El.Arg>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+alen(rest)

# l arguments are fewer than n, when there is an n
def few(n: Maybe<&2, Nat>, l: Nat) -> Bool:
  match n:
    case Some{m}:
      Nat.is_lt(l, m)
    case None{}:
      True{}

def lt0(-G: Type, l: Nat, h: {Nat.is_lt(l, 0n) == True{} : Bool}) -> G:
  match l:
    case 0n:
      K.ff(G, h)
    case 1n+_:
      K.ff(G, h)

def lt1(-G: Type, l: Nat, h: {Nat.is_lt(1n+l, 1n) == True{} : Bool}) -> G:
  lt0(G, l, h)

def lt.min(l: Nat, x: Nat, y: Nat, h: {Nat.is_lt(l, Nat.min(x, y)) == True{} : Bool}) ->
  K.P2({Nat.is_lt(l, x) == True{} : Bool}, {Nat.is_lt(l, y) == True{} : Bool}):
  match l x y:
    case +l0 0n +y0:
      lt0(K.P2({Nat.is_lt(l0, 0n) == True{} : Bool}, {Nat.is_lt(l0, y0) == True{} : Bool}), l0, h)
    case +l0 1n++x0 0n:
      lt0(K.P2({Nat.is_lt(l0, 1n+x0) == True{} : Bool}, {Nat.is_lt(l0, 0n) == True{} : Bool}), l0, h)
    case 0n 1n+_ 1n+_:
      ({==}, {==})
    case 1n+l0 1n+x0 1n+y0:
      lt.min(l0, x0, y0, h)

def few.lam(n: Maybe<&2, Nat>, l: Nat, h: {few(Nv.Arity.lam(n), 1n+l) == True{} : Bool}) -> {few(n, l) == True{} : Bool}:
  match n:
    case Some{m}:
      h
    case None{}:
      {==}

def few.prj(n: Maybe<&2, Nat>, +l: Nat, h: {few(Nv.Arity.prj(n), 1n+l) == True{} : Bool}) -> {few(n, 2n+l) == True{} : Bool}:
  match n:
    case Some{2n+m}:
      h
    case Some{0n}:
      lt1({few(Some{0n}, 2n+l) == True{} : Bool}, l, h)
    case Some{1n}:
      lt1({few(Some{1n}, 2n+l) == True{} : Bool}, l, h)
    case None{}:
      {==}

def few.hit(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>, +l: Nat, h: {few(Nv.Arity.mat(a, b), 1n+l) == True{} : Bool}) -> {few(a, l) == True{} : Bool}:
  match a b:
    case Some{+x} Some{0n}:
      lt1({Nat.is_lt(l, x) == True{} : Bool}, l, h)
    case Some{+x} Some{1n++y}:
      K.p2.fst({Nat.is_lt(l, x) == True{} : Bool}, {Nat.is_lt(l, y) == True{} : Bool}, lt.min(l, x, y, h))
    case Some{+x} None{}:
      h
    case None{} b0:
      {==}

def few.miss(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>, +l: Nat, h: {few(Nv.Arity.mat(a, b), 1n+l) == True{} : Bool}) -> {few(b, 1n+l) == True{} : Bool}:
  match a b:
    case Some{+x} Some{0n}:
      lt1({few(Some{0n}, 1n+l) == True{} : Bool}, l, h)
    case Some{+x} Some{1n++y}:
      K.p2.snd({Nat.is_lt(l, x) == True{} : Bool}, {Nat.is_lt(l, y) == True{} : Bool}, lt.min(l, x, y, h))
    case Some{+x} None{}:
      {==}
    case None{} Some{0n}:
      lt1({few(Some{0n}, 1n+l) == True{} : Bool}, l, h)
    case None{} Some{1n++y}:
      h
    case None{} None{}:
      {==}

def few.app(n: Maybe<&2, Nat>, +l: Nat, h: {few(Nv.Arity.app(n), l) == True{} : Bool}) -> {few(n, 1n+l) == True{} : Bool}:
  match n:
    case Some{1n+m}:
      h
    case Some{0n}:
      lt0({few(Some{0n}, 1n+l) == True{} : Bool}, l, h)
    case None{}:
      {==}

# a term whose head is no node takes no argument
def ar.app(+q: Bk.Quan, +f: Bk.Term, x: Bk.Term, ih: {El.Term.takes(El.Term.head(f)) == False{} : Bool} -> {Nv.Term.arity(f) == Some{0n} : Maybe<&2, Nat>}, h: {El.Term.takes(El.Term.head(Bk.Term.App{q, f, x})) == False{} : Bool}) ->
  {Nv.Term.arity(Bk.Term.App{q, f, x}) == Some{0n} : Maybe<&2, Nat>}:
  Vt.term.at.f(0n, Maybe<&2, Nat>, x,
    u => Nv.Term.arity(Bk.Term.App{q, f, u}), _ => Some{0n},
    u => m => {El.Term.takes(El.Term.head(Bk.Term.App{q, f, u})) == False{} : Bool} -> {m == Some{0n} : Maybe<&2, Nat>},
    _ => _ => {==}, {==},
    _ => h0 => Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, n => Nv.Arity.app(n), Nv.Term.arity(f), Some{0n}, ih(h0)))(h)

def ar.zero(t: Bk.Term, h: {El.Term.takes(El.Term.head(t)) == False{} : Bool}) -> {Nv.Term.arity(t) == Some{0n} : Maybe<&2, Nat>}:
  match t:
    case Bk.Term.App{q, +f, x}:
      ar.app(q, f, x, h0 => ar.zero(f, h0), h)
    case Bk.Term.Lam{q, b}:
      K.ft({Nv.Term.arity(Bk.Term.Lam{q, b}) == Some{0n} : Maybe<&2, Nat>}, h)
    case Bk.Term.Prj{b}:
      K.ft({Nv.Term.arity(Bk.Term.Prj{b}) == Some{0n} : Maybe<&2, Nat>}, h)
    case Bk.Term.Mat{k, a, b}:
      K.ft({Nv.Term.arity(Bk.Term.Mat{k, a, b}) == Some{0n} : Maybe<&2, Nat>}, h)
    case Bk.Term.Efq{}:
      K.ft({Nv.Term.arity(Bk.Term.Efq{}) == Some{0n} : Maybe<&2, Nat>}, h)
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def nl.if(b: Bool, r: W.WR, h: {is_leaf(r) == False{} : Bool}) -> {is_leaf(W.WP.if(b, r)) == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def nl.pick(b: Bool, r: W.WR, s: W.WR, h: {is_leaf(r) == False{} : Bool}, g: {is_leaf(s) == False{} : Bool}) -> {is_leaf(W.WP.pick(b, r, s)) == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      g

def nl.app(+b: Bool, -r: W.WR, +f: Bk.Term, -u: Bk.Term, -e: List<&2, Bk.Term>, -ys: List<&2, El.Arg>, +l: Nat,
  eb: {El.Term.takes(El.Term.head(f)) == b : Bool}, h: {is_leaf(r) == False{} : Bool}, hf: {few(Nv.Arity.app(Nv.Term.arity(f)), l) == True{} : Bool}) ->
  {is_leaf(W.WP.app(b, r, u, e, ys)) == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      lt0({True{} == False{} : Bool}, l, (%ar.zero(f, eb) : {few(Nv.Arity.app(_), l) == True{} : Bool}; hf : {few(Some{0n}, l) == True{} : Bool}))

def nl.c_app.G(+xs: List<&2, El.Arg>, p: Sigma<Maybe<&2, Nat>, _ => W.WR>) -> Type:
  match p:
    case Tuple{m, w}:
      {few(m, alen(xs)) == True{} : Bool} -> {is_leaf(w) == False{} : Bool}

def NlP(+u: Bk.Term, e: List<&2, Bk.Term>, xs: List<&2, El.Arg>) -> Sigma<Maybe<&2, Nat>, _ => W.WR>:
  Tuple{Nv.Term.arity(u), W.WP(u, e, xs)}

def NlG(u: Bk.Term, r: @+e: List<&2, Bk.Term> -> @+xs: List<&2, El.Arg> -> Sigma<Maybe<&2, Nat>, _ => W.WR>) -> Type:
  @+e: List<&2, Bk.Term> -> @+xs: List<&2, El.Arg> -> nl.c_app.G(xs, r(e, xs))

def nl.lam(+p: Bk.Quan, +f: Bk.Term, ih: NlG(f, +e => +xs => NlP(f, e, xs)), +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, h: {few(Nv.Term.arity(Bk.Term.Lam{p, f}), alen(xs)) == True{} : Bool}) ->
  {is_leaf(W.WP(Bk.Term.Lam{p, f}, e, xs)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      nl.if(El.Quan.binds(p, q, x), W.WP(f, Con{x, e}, rest), ih(Con{x, e}, rest, few.lam(Nv.Term.arity(f), alen(rest), h)))

def nl.prj.x(+g: Bk.Term, ih: NlG(g, +e => +xs => NlP(g, e, xs)), +e: List<&2, Bk.Term>, +q: Bk.Quan, x: Bk.Term, +rest: List<&2, El.Arg>, h: {few(Nv.Term.arity(Bk.Term.Prj{g}), 1n+alen(rest)) == True{} : Bool}) ->
  {is_leaf(W.WP(Bk.Term.Prj{g}, e, Con{El.Arg{q, x}, rest})) == False{} : Bool}:
  Vt.term.at.f(10n, W.WR, x, u => W.WP(Bk.Term.Prj{g}, e, Con{El.Arg{q, u}, rest}), _ => W.WR.none{}, _ => w => {is_leaf(w) == False{} : Bool},
    _ => {==}, {==},
    +r => +a => +b => nl.if(El.Quan.live(q), W.WP(g, e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}),
      ih(e, Con{El.Arg{El.Quan.fld(r, q), a}, Con{El.Arg{q, b}, rest}}, few.prj(Nv.Term.arity(g), alen(rest), h))))

def nl.prj(+g: Bk.Term, ih: NlG(g, +e => +xs => NlP(g, e, xs)), +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, h: {few(Nv.Term.arity(Bk.Term.Prj{g}), alen(xs)) == True{} : Bool}) ->
  {is_leaf(W.WP(Bk.Term.Prj{g}, e, xs)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      nl.prj.x(g, ih, e, q, x, rest, h)

def nl.mat.x(+k: List<&2, Word(8n)>, +a: Bk.Term, +m: Bk.Term, iha: NlG(a, +e => +xs => NlP(a, e, xs)), ihm: NlG(m, +e => +xs => NlP(m, e, xs)),
  +e: List<&2, Bk.Term>, +q: Bk.Quan, x: Bk.Term, +rest: List<&2, El.Arg>, +h: {few(Nv.Arity.mat(Nv.Term.arity(a), Nv.Term.arity(m)), 1n+alen(rest)) == True{} : Bool}) ->
  {is_leaf(W.WP(Bk.Term.Mat{k, a, m}, e, Con{El.Arg{q, x}, rest})) == False{} : Bool}:
  Vt.term.at.f(13n, W.WR, x, u => W.WP(Bk.Term.Mat{k, a, m}, e, Con{El.Arg{q, u}, rest}), _ => W.WR.none{}, _ => w => {is_leaf(w) == False{} : Bool},
    _ => {==}, {==},
    +j => nl.if(El.Quan.live(q), W.WP.pick(Sd.Name.is_eq(j, k), W.WP(a, e, rest), W.WP(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest})),
      nl.pick(Sd.Name.is_eq(j, k), W.WP(a, e, rest), W.WP(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}),
        iha(e, rest, few.hit(Nv.Term.arity(a), Nv.Term.arity(m), alen(rest), h)),
        ihm(e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}, few.miss(Nv.Term.arity(a), Nv.Term.arity(m), alen(rest), h)))))

def nl.mat(+k: List<&2, Word(8n)>, +a: Bk.Term, +m: Bk.Term, iha: NlG(a, +e => +xs => NlP(a, e, xs)), ihm: NlG(m, +e => +xs => NlP(m, e, xs)),
  +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +h: {few(Nv.Term.arity(Bk.Term.Mat{k, a, m}), alen(xs)) == True{} : Bool}) ->
  {is_leaf(W.WP(Bk.Term.Mat{k, a, m}, e, xs)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      nl.mat.x(k, a, m, iha, ihm, e, q, x, rest, h)

def nl.c_app(+q: Bk.Quan, +f: Bk.Term, x: Bk.Term, ih: NlG(f, +e => +xs => NlP(f, e, xs)), +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, h: {few(Nv.Term.arity(Bk.Term.App{q, f, x}), alen(xs)) == True{} : Bool}) ->
  {is_leaf(W.WP(Bk.Term.App{q, f, x}, e, xs)) == False{} : Bool}:
  Vt.term.at.f(0n, Sigma<Maybe<&2, Nat>, _ => W.WR>, x,
    u => NlP(Bk.Term.App{q, f, u}, e, xs), u => Tuple{Some{0n}, W.WP.end(False{}, Bk.Term.App{q, f, u}, e, xs)},
    _ => nl.c_app.G(xs),
    +u => h0 => lt0({is_leaf(W.WP.end(False{}, Bk.Term.App{q, f, u}, e, xs)) == False{} : Bool}, alen(xs), h0), {==},
    +v => +hf => nl.app(El.Term.takes(El.Term.head(f)), W.WP(f, e, Con{El.Arg{q, El.Env.sub(e, v)}, xs}), f, Bk.Term.App{q, f, Bk.Term.Var{v}}, e, xs, alen(xs), {==},
      ih(e, Con{El.Arg{q, El.Env.sub(e, v)}, xs}, few.app(Nv.Term.arity(f), alen(xs), hf)), hf))(h)

def nl.efq(xs: List<&2, El.Arg>, -e: List<&2, Bk.Term>, -h: {True{} == True{} : Bool}) -> {is_leaf(W.WP(Bk.Term.Efq{}, e, xs)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def no_leaf(+t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>, h: {few(Nv.Term.arity(t), alen(xs)) == True{} : Bool}) -> {is_leaf(W.WP(t, e, xs)) == False{} : Bool}:
  Vt.term.walk_ind(
    ~(@+e0: List<&2, Bk.Term> -> @+xs0: List<&2, El.Arg> -> Sigma<Maybe<&2, Nat>, _ => W.WR>),
    ~(u => +e0 => +xs0 => NlP(u, e0, xs0)),
    ~(u => +e0 => +xs0 => Tuple{Some{0n}, W.WP.end(False{}, u, e0, xs0)}),
    ~NlG,
    ~(+u => +e0 => +xs0 => h0 => lt0({is_leaf(W.WP.end(False{}, u, e0, xs0)) == False{} : Bool}, alen(xs0), h0)),
    ~{==},
    ~(+p => +f => ih => +e0 => +xs0 => h0 => nl.lam(p, f, ih, e0, xs0, h0)),
    ~(+q => +f => +x => ih => +e0 => +xs0 => h0 => nl.c_app(q, f, x, ih, e0, xs0, h0)),
    ~(+g => ih => +e0 => +xs0 => h0 => nl.prj(g, ih, e0, xs0, h0)),
    ~(+k => +a => +m => iha => ihm => +e0 => +xs0 => +h0 => nl.mat(k, a, m, iha, ihm, e0, xs0, h0)),
    ~(+e0 => +xs0 => h0 => nl.efq(xs0, e0, h0)),
    t, e, xs, h)

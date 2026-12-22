# flat: shapes that know more
# ===========================
#
# A code that fits an environment of some shapes fits one whose shapes know more too.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Drive/proofs/tab_kit.bend as B
import ../../Drive/proofs/tab_nat.bend as W
import ./specs.bend as Ps
import ./run_kind.bend as K

# Shapes
# ------

# the shape s says all that w says
def Le(w: K.Sh, s: K.Sh) -> Data:
  match w s:
    case K.Sh.term{} K.Sh.term{}:
      Unit
    case K.Sh.term{} K.Sh.lab{_}:
      Unit
    case K.Sh.term{} K.Sh.bad{}:
      Unit
    case K.Sh.lab{j} K.Sh.lab{k}:
      {j == k : List<&2, Word(8n)>}
    case K.Sh.bad{} K.Sh.bad{}:
      Unit
    case K.Sh.nil{} K.Sh.nil{}:
      Unit
    case K.Sh.list{n} K.Sh.nil{}:
      {n == 0n : Nat}
    case K.Sh.list{n} K.Sh.list{m}:
      W.Le(n, m)
    case K.Sh.list{n} K.Sh.con{a, b}:
      K.P2(K.True(K.Sh.is_term(Some{a})), Le(K.Sh.list{Ps.Nat.less(n)}, b))
    case K.Sh.con{a, b} K.Sh.con{c, d}:
      K.P2(Le(a, c), Le(b, d))
    case _ _:
      Empty

# each pair of shapes that Le allows, for any property P
def le.use(-P: K.Sh -> K.Sh -> Type, w: K.Sh, s: K.Sh, h: Le(w, s), tt: P(K.Sh.term{}, K.Sh.term{}), tl: @+k: List<&2, Word(8n)> -> P(K.Sh.term{}, K.Sh.lab{k}), tb: P(K.Sh.term{}, K.Sh.bad{}),
  ll: @+k: List<&2, Word(8n)> -> P(K.Sh.lab{k}, K.Sh.lab{k}), bb: P(K.Sh.bad{}, K.Sh.bad{}), nn: P(K.Sh.nil{}, K.Sh.nil{}), ln: P(K.Sh.list{0n}, K.Sh.nil{}),
  lL: @+n: Nat -> @+m: Nat -> @l: W.Le(n, m) -> P(K.Sh.list{n}, K.Sh.list{m}),
  lc: @+n: Nat -> @+a: K.Sh -> @+b: K.Sh -> @i: K.True(K.Sh.is_term(Some{a})) -> @l: Le(K.Sh.list{Ps.Nat.less(n)}, b) -> P(K.Sh.list{n}, K.Sh.con{a, b}),
  cc: @+a: K.Sh -> @+b: K.Sh -> @+c: K.Sh -> @+d: K.Sh -> @l: Le(a, c) -> @m: Le(b, d) -> P(K.Sh.con{a, b}, K.Sh.con{c, d})) -> P(w, s):
  match w s:
    case K.Sh.term{} K.Sh.term{}:
      tt
    case K.Sh.term{} K.Sh.lab{+j}:
      tl(j)
    case K.Sh.term{} K.Sh.bad{}:
      tb
    case K.Sh.term{} K.Sh.nil{}:
      Empty.absurd(P(K.Sh.term{}, K.Sh.nil{}), h)
    case K.Sh.term{} K.Sh.list{+m}:
      Empty.absurd(P(K.Sh.term{}, K.Sh.list{m}), h)
    case K.Sh.term{} K.Sh.con{+c, +d}:
      Empty.absurd(P(K.Sh.term{}, K.Sh.con{c, d}), h)
    case K.Sh.lab{+k} K.Sh.term{}:
      Empty.absurd(P(K.Sh.lab{k}, K.Sh.term{}), h)
    case K.Sh.lab{+k} K.Sh.lab{+j}:
      %h : P(K.Sh.lab{k}, K.Sh.lab{_})
      ll(k)
    case K.Sh.lab{+k} K.Sh.bad{}:
      Empty.absurd(P(K.Sh.lab{k}, K.Sh.bad{}), h)
    case K.Sh.lab{+k} K.Sh.nil{}:
      Empty.absurd(P(K.Sh.lab{k}, K.Sh.nil{}), h)
    case K.Sh.lab{+k} K.Sh.list{+m}:
      Empty.absurd(P(K.Sh.lab{k}, K.Sh.list{m}), h)
    case K.Sh.lab{+k} K.Sh.con{+c, +d}:
      Empty.absurd(P(K.Sh.lab{k}, K.Sh.con{c, d}), h)
    case K.Sh.bad{} K.Sh.term{}:
      Empty.absurd(P(K.Sh.bad{}, K.Sh.term{}), h)
    case K.Sh.bad{} K.Sh.lab{+j}:
      Empty.absurd(P(K.Sh.bad{}, K.Sh.lab{j}), h)
    case K.Sh.bad{} K.Sh.bad{}:
      bb
    case K.Sh.bad{} K.Sh.nil{}:
      Empty.absurd(P(K.Sh.bad{}, K.Sh.nil{}), h)
    case K.Sh.bad{} K.Sh.list{+m}:
      Empty.absurd(P(K.Sh.bad{}, K.Sh.list{m}), h)
    case K.Sh.bad{} K.Sh.con{+c, +d}:
      Empty.absurd(P(K.Sh.bad{}, K.Sh.con{c, d}), h)
    case K.Sh.nil{} K.Sh.term{}:
      Empty.absurd(P(K.Sh.nil{}, K.Sh.term{}), h)
    case K.Sh.nil{} K.Sh.lab{+j}:
      Empty.absurd(P(K.Sh.nil{}, K.Sh.lab{j}), h)
    case K.Sh.nil{} K.Sh.bad{}:
      Empty.absurd(P(K.Sh.nil{}, K.Sh.bad{}), h)
    case K.Sh.nil{} K.Sh.nil{}:
      nn
    case K.Sh.nil{} K.Sh.list{+m}:
      Empty.absurd(P(K.Sh.nil{}, K.Sh.list{m}), h)
    case K.Sh.nil{} K.Sh.con{+c, +d}:
      Empty.absurd(P(K.Sh.nil{}, K.Sh.con{c, d}), h)
    case K.Sh.list{+n} K.Sh.term{}:
      Empty.absurd(P(K.Sh.list{n}, K.Sh.term{}), h)
    case K.Sh.list{+n} K.Sh.lab{+j}:
      Empty.absurd(P(K.Sh.list{n}, K.Sh.lab{j}), h)
    case K.Sh.list{+n} K.Sh.bad{}:
      Empty.absurd(P(K.Sh.list{n}, K.Sh.bad{}), h)
    case K.Sh.list{+n} K.Sh.nil{}:
      %Equal.sym(Nat, n, 0n, h) : P(K.Sh.list{_}, K.Sh.nil{})
      ln
    case K.Sh.list{+n} K.Sh.list{+m}:
      lL(n, m, h)
    case K.Sh.list{+n} K.Sh.con{+c, +d}:
      (i, l) = h
      lc(n, c, d, i, l)
    case K.Sh.con{+a, +b} K.Sh.term{}:
      Empty.absurd(P(K.Sh.con{a, b}, K.Sh.term{}), h)
    case K.Sh.con{+a, +b} K.Sh.lab{+j}:
      Empty.absurd(P(K.Sh.con{a, b}, K.Sh.lab{j}), h)
    case K.Sh.con{+a, +b} K.Sh.bad{}:
      Empty.absurd(P(K.Sh.con{a, b}, K.Sh.bad{}), h)
    case K.Sh.con{+a, +b} K.Sh.nil{}:
      Empty.absurd(P(K.Sh.con{a, b}, K.Sh.nil{}), h)
    case K.Sh.con{+a, +b} K.Sh.list{+m}:
      Empty.absurd(P(K.Sh.con{a, b}, K.Sh.list{m}), h)
    case K.Sh.con{+a, +b} K.Sh.con{+c, +d}:
      (l, m) = h
      cc(a, b, c, d, l, m)

# the same for what may be none
def MLe(w: Maybe<&2, K.Sh>, s: Maybe<&2, K.Sh>) -> Data:
  match w s:
    case None{} _:
      Unit
    case Some{x} Some{y}:
      Le(x, y)
    case Some{_} None{}:
      Empty

def Les(ws: List<&2, K.Sh>, ss: List<&2, K.Sh>) -> Data:
  match ws ss:
    case Nil{} Nil{}:
      Unit
    case Con{w, ws2} Con{s, ss2}:
      K.P2(Le(w, s), Les(ws2, ss2))
    case _ _:
      Empty

def MLes(ws: Maybe<&2, List<&2, K.Sh>>, ss: Maybe<&2, List<&2, K.Sh>>) -> Data:
  match ws ss:
    case None{} _:
      Unit
    case Some{x} Some{y}:
      Les(x, y)
    case Some{_} None{}:
      Empty

def le.refl(s: K.Sh) -> Le(s, s):
  match s:
    case K.Sh.term{}:
      Unit{}
    case K.Sh.lab{_}:
      {==}
    case K.Sh.bad{}:
      Unit{}
    case K.Sh.nil{}:
      Unit{}
    case K.Sh.list{n}:
      W.le.refl(n)
    case K.Sh.con{a, b}:
      (le.refl(a), le.refl(b))

def mle.refl(s: Maybe<&2, K.Sh>) -> MLe(s, s):
  match s:
    case None{}:
      Unit{}
    case Some{x}:
      le.refl(x)

def les.refl(ss: List<&2, K.Sh>) -> Les(ss, ss):
  match ss:
    case Nil{}:
      Unit{}
    case Con{s, rest}:
      (le.refl(s), les.refl(rest))

def nat.no(-G: Type, -n: Nat, e: {1n+n == 0n : Nat}) -> G:
  B.ft(G, Equal.cong(Nat, Bool, m => Nat.is_lt(0n, m), 1n+n, 0n, e))

# Tests of shapes
# ---------------

def term.le(mw: Maybe<&2, K.Sh>, ms: Maybe<&2, K.Sh>, h: MLe(mw, ms), t: K.True(K.Sh.is_term(mw))) -> K.True(K.Sh.is_term(ms)):
  match mw ms:
    case None{} +ms0:
      B.ff(K.True(K.Sh.is_term(ms0)), t)
    case Some{w} None{}:
      Empty.absurd(K.True(K.Sh.is_term(None{})), h)
    case Some{+w} Some{+s}:
      {le.use(x => y => K.True(K.Sh.is_term(Some{x})) -> K.True(K.Sh.is_term(Some{y})), w, s, h, e => e, k => e => {==}, e => {==}, k => e => e, e => e,
        e => e, e => e, n => m => l => e => e, n => a => b => i => l => e => B.ff(K.True(K.Sh.is_term(Some{K.Sh.con{a, b}})), e), a => b => c => d => l => m => e => e) : K.True(K.Sh.is_term(Some{w})) -> K.True(K.Sh.is_term(Some{s}))}(t)

def list.le(mw: Maybe<&2, K.Sh>, ms: Maybe<&2, K.Sh>, h: MLe(mw, ms), t: K.True(K.Sh.is_list(mw))) -> K.True(K.Sh.is_list(ms)):
  match mw ms:
    case None{} +ms0:
      B.ff(K.True(K.Sh.is_list(ms0)), t)
    case Some{w} None{}:
      Empty.absurd(K.True(K.Sh.is_list(None{})), h)
    case Some{+w} Some{+s}:
      {le.use(x => y => K.True(K.Sh.is_list(Some{x})) -> K.True(K.Sh.is_list(Some{y})), w, s, h, e => e, k => e => e, e => e, k => e => e, e => e,
        e => e, e => {==}, n => m => l => e => {==}, n => a => b => i => l => e => {==}, a => b => c => d => l => m => e => {==}) : K.True(K.Sh.is_list(Some{w})) -> K.True(K.Sh.is_list(Some{s}))}(t)

def full.list(n: Nat, m: Nat, l: W.Le(n, m), e: K.True(K.Sh.is_full(Some{K.Sh.list{n}}))) -> K.True(K.Sh.is_full(Some{K.Sh.list{m}})):
  match n m:
    case 0n +m0:
      B.ff(K.True(K.Sh.is_full(Some{K.Sh.list{m0}})), e)
    case 1n+_ 0n:
      B.ff(K.True(K.Sh.is_full(Some{K.Sh.list{0n}})), l)
    case 1n+_ 1n+_:
      {==}

def full.le(mw: Maybe<&2, K.Sh>, ms: Maybe<&2, K.Sh>, h: MLe(mw, ms), t: K.True(K.Sh.is_full(mw))) -> K.True(K.Sh.is_full(ms)):
  match mw ms:
    case None{} +ms0:
      B.ff(K.True(K.Sh.is_full(ms0)), t)
    case Some{w} None{}:
      Empty.absurd(K.True(K.Sh.is_full(None{})), h)
    case Some{+w} Some{+s}:
      {le.use(x => y => K.True(K.Sh.is_full(Some{x})) -> K.True(K.Sh.is_full(Some{y})), w, s, h, e => e, k => e => e, e => e, k => e => e, e => e,
        e => e, e => e, n => m => l => e => full.list(n, m, l, e), n => a => b => i => l => e => {==}, a => b => c => d => l => m => e => {==}) : K.True(K.Sh.is_full(Some{w})) -> K.True(K.Sh.is_full(Some{s}))}(t)

def gives.le(g: Bool, +mw: Maybe<&2, K.Sh>, +ms: Maybe<&2, K.Sh>, h: MLe(mw, ms), t: K.True(K.Sh.gives(mw, g))) -> K.True(K.Sh.gives(ms, g)):
  match g:
    case True{}:
      full.le(mw, ms, h, t)
    case False{}:
      term.le(mw, ms, h, t)

# Environments
# ------------

def at.le(ws: List<&2, K.Sh>, ss: List<&2, K.Sh>, i: Nat, h: Les(ws, ss)) -> MLe(K.Shs.at(ws, i), K.Shs.at(ss, i)):
  match ws ss i:
    case Nil{} Nil{} _:
      Unit{}
    case Nil{} Con{_, _} _:
      Unit{}
    case Con{+w, +ws2} Nil{} +j:
      Empty.absurd(MLe(K.Shs.at(Con{w, ws2}, j), None{}), h)
    case Con{_, _} Con{_, _} 0n:
      (l, _) = h
      l
    case Con{_, ws2} Con{_, ss2} 1n+p:
      (_, l) = h
      at.le(ws2, ss2, p, l)

def atom.le(a: Cd.Atom, +kd: List<&2, Cd.Def>, +ws: List<&2, K.Sh>, +ss: List<&2, K.Sh>, h: Les(ws, ss)) -> MLe(K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss)):
  match a:
    case Cd.Atom.loc{i}:
      at.le(ws, ss, i, h)
    case Cd.Atom.lab{_}:
      {==}
    case Cd.Atom.rfl{}:
      Unit{}
    case Cd.Atom.opq{}:
      Unit{}
    case Cd.Atom.nil{}:
      Unit{}
    case Cd.Atom.glo{+k}:
      mle.refl(K.Sh.when(K.Def.is_fun(Cd.Def.find(kd, k))))
    case Cd.Atom.bad{}:
      Unit{}

def append.le(ws: List<&2, K.Sh>, ss: List<&2, K.Sh>, +vs: List<&2, K.Sh>, +us: List<&2, K.Sh>, h: Les(ws, ss), g: Les(vs, us)) -> Les(K.Shs.append(ws, vs), K.Shs.append(ss, us)):
  match ws ss:
    case Nil{} Nil{}:
      g
    case Nil{} Con{+s, +ss2}:
      Empty.absurd(Les(vs, K.Shs.append(Con{s, ss2}, us)), h)
    case Con{+w, +ws2} Nil{}:
      Empty.absurd(Les(K.Shs.append(Con{w, ws2}, vs), us), h)
    case Con{_, ws2} Con{_, ss2}:
      (l, m) = h
      (l, append.le(ws2, ss2, vs, us, m, g))

def length.le(ws: List<&2, K.Sh>, ss: List<&2, K.Sh>, h: Les(ws, ss)) -> {K.Shs.length(ws) == K.Shs.length(ss) : Nat}:
  match ws ss:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+s, +ss2}:
      Empty.absurd({0n == K.Shs.length(Con{s, ss2}) : Nat}, h)
    case Con{+w, +ws2} Nil{}:
      Empty.absurd({K.Shs.length(Con{w, ws2}) == 0n : Nat}, h)
    case Con{_, +ws2} Con{_, +ss2}:
      (_, m) = h
      Equal.cong(Nat, Nat, n => 1n+n, K.Shs.length(ws2), K.Shs.length(ss2), length.le(ws2, ss2, m))

def terms.le(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +ws: List<&2, K.Sh>, +ss: List<&2, K.Sh>, +h: Les(ws, ss), +t: K.True(K.Atoms.are_terms(as, kd, ws))) -> K.True(K.Atoms.are_terms(as, kd, ss)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      B.and.i(K.Sh.is_term(K.Atom.sh(a, kd, ss)), K.Atoms.are_terms(rest, kd, ss),
        term.le(K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss), atom.le(a, kd, ws, ss, h), B.and.l(K.Sh.is_term(K.Atom.sh(a, kd, ws)), K.Atoms.are_terms(rest, kd, ws), t)),
        terms.le(rest, kd, ws, ss, h, B.and.r(K.Sh.is_term(K.Atom.sh(a, kd, ws)), K.Atoms.are_terms(rest, kd, ws), t)))

# Captured values
# ---------------

def size.less(n: Nat, +m: Nat, h: W.Le(Ps.Nat.less(n), m)) -> W.Le(n, 1n+m):
  match n:
    case 0n:
      W.le.zero(1n+m)
    case 1n+_:
      h

# a list has as many values as is known of it
def size.le(b: K.Sh, +n: Nat, h: Le(K.Sh.list{n}, b)) -> W.Le(n, K.Sh.size(b)):
  match b:
    case K.Sh.term{}:
      Empty.absurd(W.Le(n, 0n), h)
    case K.Sh.lab{_}:
      Empty.absurd(W.Le(n, 0n), h)
    case K.Sh.bad{}:
      Empty.absurd(W.Le(n, 0n), h)
    case K.Sh.nil{}:
      W.le.eq(n, 0n, h)
    case K.Sh.list{_}:
      h
    case K.Sh.con{_, +c}:
      (_, l) = h
      size.less(n, K.Sh.size(c), size.le(c, Ps.Nat.less(n), l))

def held.list(n: Nat, m: Nat, l: W.Le(n, m)) -> MLe(K.Sh.held(Some{K.Sh.list{n}}), K.Sh.held(Some{K.Sh.list{m}})):
  match n m:
    case 0n _:
      Unit{}
    case 1n+(+n0) 0n:
      B.ff(MLe(Some{K.Sh.list{1n+n0}}, None{}), l)
    case 1n+_ 1n+_:
      l

def held.nil(n: Nat, e: {n == 0n : Nat}) -> MLe(K.Sh.held(Some{K.Sh.list{n}}), Some{K.Sh.nil{}}):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      nat.no(MLe(Some{K.Sh.list{1n+p}}, Some{K.Sh.nil{}}), p, e)

def held.con(n: Nat, +b: K.Sh, l: Le(K.Sh.list{Ps.Nat.less(n)}, b)) -> MLe(K.Sh.held(Some{K.Sh.list{n}}), Some{K.Sh.list{1n+K.Sh.size(b)}}):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      size.le(b, p, l)

def con.size(a: K.Sh, +b: K.Sh, h: Le(a, b)) -> W.Le(K.Sh.size(a), K.Sh.size(b)):
  match a:
    case K.Sh.term{}:
      W.le.zero(K.Sh.size(b))
    case K.Sh.lab{_}:
      W.le.zero(K.Sh.size(b))
    case K.Sh.bad{}:
      W.le.zero(K.Sh.size(b))
    case K.Sh.nil{}:
      W.le.zero(K.Sh.size(b))
    case K.Sh.list{+n}:
      size.le(b, n, h)
    case K.Sh.con{+a0, +x}:
      match b:
        case K.Sh.con{_, +y}:
          (_, l) = h
          con.size(x, y, l)
        case K.Sh.term{}:
          Empty.absurd(W.Le(1n+K.Sh.size(x), 0n), h)
        case K.Sh.lab{_}:
          Empty.absurd(W.Le(1n+K.Sh.size(x), 0n), h)
        case K.Sh.bad{}:
          Empty.absurd(W.Le(1n+K.Sh.size(x), 0n), h)
        case K.Sh.nil{}:
          Empty.absurd(W.Le(1n+K.Sh.size(x), 0n), h)
        case K.Sh.list{+m}:
          Empty.absurd(W.Le(1n+K.Sh.size(x), m), h)

def held.one(mw: Maybe<&2, K.Sh>, ms: Maybe<&2, K.Sh>, h: MLe(mw, ms)) -> MLe(K.Sh.held(mw), K.Sh.held(ms)):
  match mw ms:
    case None{} _:
      Unit{}
    case Some{+w} None{}:
      Empty.absurd(MLe(K.Sh.held(Some{w}), None{}), h)
    case Some{+w} Some{+s}:
      le.use(x => y => MLe(K.Sh.held(Some{x}), K.Sh.held(Some{y})), w, s, h, Unit{}, k => Unit{}, Unit{}, k => {==}, Unit{},
        Unit{}, Unit{}, n => m => l => held.list(n, m, l), n => a => b => i => l => held.con(n, b, l), a => b => c => d => l => m => con.size(b, d, m))

def con.le(mw: Maybe<&2, K.Sh>, ms: Maybe<&2, K.Sh>, ws: Maybe<&2, List<&2, K.Sh>>, ss: Maybe<&2, List<&2, K.Sh>>, h: MLe(mw, ms), g: MLes(ws, ss)) -> MLes(K.Shs.con(mw, ws), K.Shs.con(ms, ss)):
  match mw ms ws ss:
    case None{} _ _ _:
      Unit{}
    case Some{_} _ None{} _:
      Unit{}
    case Some{+w} None{} Some{+x} +ss0:
      Empty.absurd(MLes(Some{Con{w, x}}, K.Shs.con(None{}, ss0)), h)
    case Some{+w} Some{+s} Some{+x} None{}:
      Empty.absurd(MLes(Some{Con{w, x}}, None{}), g)
    case Some{_} Some{_} Some{_} Some{_}:
      (h, g)

def held.les(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +ws: List<&2, K.Sh>, +ss: List<&2, K.Sh>, +h: Les(ws, ss)) -> MLes(K.Atoms.held(as, kd, ws), K.Atoms.held(as, kd, ss)):
  match as:
    case Nil{}:
      Unit{}
    case Con{+a, +rest}:
      con.le(K.Sh.held(K.Atom.sh(a, kd, ws)), K.Sh.held(K.Atom.sh(a, kd, ss)), K.Atoms.held(rest, kd, ws), K.Atoms.held(rest, kd, ss),
        held.one(K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss), atom.le(a, kd, ws, ss, h)), held.les(rest, kd, ws, ss, h))

def shs.les(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +ws: List<&2, K.Sh>, +ss: List<&2, K.Sh>, +h: Les(ws, ss)) -> MLes(K.Atoms.shs(as, kd, ws), K.Atoms.shs(as, kd, ss)):
  match as:
    case Nil{}:
      Unit{}
    case Con{+a, +rest}:
      con.le(K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss), K.Atoms.shs(rest, kd, ws), K.Atoms.shs(rest, kd, ss), atom.le(a, kd, ws, ss, h), shs.les(rest, kd, ws, ss, h))

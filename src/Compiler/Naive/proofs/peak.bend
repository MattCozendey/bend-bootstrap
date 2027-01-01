# Naive: paths of K with a bound on their words
# =============================================

import Base
import ../../Code/impl.bend as Cd
import ../spec.bend as Sp
import ./kit.bend as K
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/lin.bend as L
import ./size.bend as Sz

# w words are at most half of B
def Hw(-w: Nat, -B: Nat) -> Data:
  L.Le(Nat.mul(2n, w), B)

# s goes to t in one step or more, and holds at most B / 2 words where a block ends
def KB(-kd: List<&2, Cd.Def>, -s: Cd.Step, -t: Cd.Step, -B: Nat) -> Data:
  Sigma<&2, &2, Nat, w => K.P2(K.KE(kd, s, t, w), Hw(w, B))>

type Mx<-a: Nat, -b: Nat> is Data:
  Mx.l{e: {a == Nat.max(a, b) : Nat}}
  Mx.r{e: {b == Nat.max(a, b) : Nat}}

def mx.s(-a: Nat, -b: Nat, h: Mx<a, b>) -> Mx<1n+a, 1n+b>:
  match h:
    case Mx.l{e}:
      Mx.l{Sz.suc(a, Nat.max(a, b), e)}
    case Mx.r{e}:
      Mx.r{Sz.suc(b, Nat.max(a, b), e)}

def mx(a: Nat, b: Nat) -> Mx<a, b>:
  match a b:
    case 0n _:
      Mx.r{{==}}
    case 1n+_ 0n:
      Mx.l{{==}}
    case 1n++p 1n++q:
      mx.s(p, q, mx(p, q))

def hw.mx(-v: Nat, -w: Nat, -B: Nat, m: Mx<v, w>, hv: Hw(v, B), hw: Hw(w, B)) -> Hw(Nat.max(v, w), B):
  match m:
    case Mx.l{e}:
      %e : Hw(_, B)
      hv
    case Mx.r{e}:
      %e : Hw(_, B)
      hw

def hw.max(+v: Nat, +w: Nat, -B: Nat, hv: Hw(v, B), hw: Hw(w, B)) -> Hw(Nat.max(v, w), B):
  hw.mx(v, w, B, mx(v, w), hv, hw)

def hw.zero(B: Nat) -> Hw(0n, B):
  Kt.le.of_zero(B)

def hw.mono(+w: Nat, +B: Nat, +C: Nat, h: Hw(w, B), l: L.Le(B, C)) -> Hw(w, C):
  Sz.le.trans(Nat.mul(2n, w), B, C, h, l)

def kb.pre(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, -B: Nat, p: K.KR(kd, a, b), q: KB(kd, b, c, B)) -> KB(kd, a, c, B):
  (+w, k, h) = q
  (w, K.ke.pre(kd, a, b, c, w, p, k), h)

def kb.trans(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, -B: Nat, p: KB(kd, a, b, B), q: KB(kd, b, c, B)) -> KB(kd, a, c, B):
  (+w, k, h) = p
  (+v, l, g) = q
  (Nat.max(v, w), K.ke.trans(kd, a, b, c, w, v, k, K.ke.kp(kd, b, c, v, l)), hw.max(v, w, B, g, h))

def kb.mono(-kd: List<&2, Cd.Def>, -a: Cd.Step, -c: Cd.Step, +B: Nat, +C: Nat, l: L.Le(B, C), p: KB(kd, a, c, B)) -> KB(kd, a, c, C):
  (+w, k, h) = p
  (w, k, hw.mono(w, B, C, h, l))

# the path ends its block with the value v
def kb.kv(-kd: List<&2, Cd.Def>, -s: Cd.Step, +v: Cd.Val, +fs: List<&2, Cd.Frame>, -B: Nat, k: K.KV(kd, s, v, fs), h: Hw(K.rw(v, fs), B)) -> KB(kd, s, Cd.Step.ret(v, fs), B):
  (K.rw(v, fs), k, h)

# The states on the way
# ---------------------

# the same as KB, or no step
def KZ(-kd: List<&2, Cd.Def>, -s: Cd.Step, -t: Cd.Step, -B: Nat) -> Data:
  Sigma<&2, &2, Nat, w => K.P2(K.KP(kd, s, t, w), Hw(w, B))>

def kz.pre(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, -B: Nat, +w: Nat, p: K.KE(kd, a, b, w), hw: Hw(w, B), q: KZ(kd, b, c, B)) -> KZ(kd, a, c, B):
  (+v, l, g) = q
  (Nat.max(v, w), K.kp.trans(kd, a, b, c, w, v, K.ke.kp(kd, a, b, w, p), l), hw.max(v, w, B, g, hw))

def mx.l(a: Nat, b: Nat) -> L.Le(a, Nat.max(a, b)):
  match a b:
    case 0n _:
      Kt.le.of_zero(b)
    case 1n++p 0n:
      Sz.le.refl(1n+p)
    case 1n+p 1n+q:
      mx.l(p, q)

def mx.r(a: Nat, b: Nat) -> L.Le(b, Nat.max(a, b)):
  match a b:
    case 0n +b0:
      Sz.le.refl(b0)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      mx.r(p, q)

def at.w(p: K.At) -> Nat:
  match p:
    case K.At{_, w}:
      w

# the end of a block counts
def add.le(p: K.At, +n: Nat, -t: Cd.Step, -W: Nat, e: {K.At.add(Some{n}, p) == K.At{t, W} : K.At}) -> L.Le(n, W):
  match p:
    case K.At{+s, +v}:
      %Equal.cong(K.At, Nat, z => at.w(z), K.At{s, Nat.max(v, n)}, K.At{t, W}, e) : L.Le(n, _)
      mx.r(v, n)

def max.le(p: K.At, +n: Nat, -t: Cd.Step, -W: Nat, e: {K.At.max(n, p) == K.At{t, W} : K.At}) -> L.Le(at.w(p), W):
  match p:
    case K.At{+s, +v}:
      %Equal.cong(K.At, Nat, z => at.w(z), K.At{s, Nat.max(v, n)}, K.At{t, W}, Equal.trans(K.At, K.At{s, Nat.max(v, n)}, K.At.max(n, K.At{s, v}), K.At{t, W}, Equal.sym(K.At, K.At.max(n, K.At{s, v}), K.At{s, Nat.max(v, n)}, K.at.max.at(n, s, v)), e)) : L.Le(v, _)
      mx.l(v, n)

def at.eta(p: K.At) -> {p == K.At{K.At.step(p), at.w(p)} : K.At}:
  match p:
    case K.At{_, _}:
      {==}

def on.le(p: K.At, +r: Nat, +kd: List<&2, Cd.Def>, +x: Cd.State, -t: Cd.Step, +W: Nat, +w: Nat, +e1: {K.At.step(p) == Cd.Step.next{x} : Cd.Step}, +e: {K.path.on(p, 1n+r, kd) == K.At{t, W} : K.At}, +ew: {Sp.State.words(kd, x) == Some{w} : Maybe<&2, Nat>}) -> L.Le(w, W):
  match p:
    case K.At{+s1, +w0}:
      +q = K.At.add(Some{w}, K.path(r, kd, Cd.State.step(kd, x)))
      +f = {(%ew : {K.At.max(w0, K.At.add(_, K.path(r, kd, Cd.State.step(kd, x)))) == K.At{t, W} : K.At}; (%e1 : {K.At.max(w0, K.path(1n+r, kd, _)) == K.At{t, W} : K.At}; e : {K.At.max(w0, K.path(1n+r, kd, Cd.Step.next{x})) == K.At{t, W} : K.At}) : {K.At.max(w0, q) == K.At{t, W} : K.At}) : {K.At.max(w0, q) == K.At{t, W} : K.At}}
      Sz.le.trans(w, at.w(q), W, add.le(K.path(r, kd, Cd.State.step(kd, x)), w, K.At.step(q), at.w(q), at.eta(q)), max.le(q, w0, t, W, f))

def peak(+n: Nat, +r: Nat, +kd: List<&2, Cd.Def>, +s: Cd.Step, +x: Cd.State, -t: Cd.Step, +W: Nat, +w: Nat, er: {Cd.State.run(n, kd, s) == Cd.Step.next{x} : Cd.Step}, ew: {Sp.State.words(kd, x) == Some{w} : Maybe<&2, Nat>}, e: {K.path(Nat.add(n, 1n+r), kd, s) == K.At{t, W} : K.At}) -> L.Le(w, W):
  on.le(K.path(n, kd, s), r, kd, x, t, W, w, Equal.trans(Cd.Step, K.At.step(K.path(n, kd, s)), Cd.State.run(n, kd, s), Cd.Step.next{x}, K.path.run(n, kd, s), er),
    Equal.trans(K.At, K.path.on(K.path(n, kd, s), 1n+r, kd), K.path(Nat.add(n, 1n+r), kd, s), K.At{t, W}, Equal.sym(K.At, K.path(Nat.add(n, 1n+r), kd, s), K.path.on(K.path(n, kd, s), 1n+r, kd), K.path.add(n, 1n+r, kd, s)), e), ew)

type Cn<-n: Nat, -j: Nat> is Data:
  Cn.lt{r: Nat, e: {Nat.add(n, 1n+r) == j : Nat}}
  Cn.ge{r: Nat, e: {Nat.add(j, r) == n : Nat}}

def cn.s(-n: Nat, -j: Nat, h: Cn<n, j>) -> Cn<1n+n, 1n+j>:
  match h:
    case Cn.lt{+r, e}:
      Cn.lt{r, Sz.suc(Nat.add(n, 1n+r), j, e)}
    case Cn.ge{+r, e}:
      Cn.ge{r, Sz.suc(Nat.add(j, r), n, e)}

def cn(n: Nat, j: Nat) -> Cn<n, j>:
  match n j:
    case +n0 0n:
      Cn.ge{n0, {==}}
    case 0n 1n++q:
      Cn.lt{q, {==}}
    case 1n++p 1n++q:
      cn.s(p, q, cn(p, q))

def is_next(t: Cd.Step) -> Bool:
  match t:
    case Cd.Step.next{_}:
      True{}
    case _:
      False{}

# each state on the way of a path within the bound B
def at(+n: Nat, +r: Nat, +kd: List<&2, Cd.Def>, +s: Cd.Step, +x: Cd.State, -t: Cd.Step, +W: Nat, +w: Nat, +B: Nat, +j: Nat, +e: {Nat.add(n, 1n+r) == j : Nat}, +ej: {K.path(j, kd, s) == K.At{t, W} : K.At}, hW: Hw(W, B), +er: {Cd.State.run(n, kd, s) == Cd.Step.next{x} : Cd.Step}, +ew: {Sp.State.words(kd, x) == Some{w} : Maybe<&2, Nat>}) -> Hw(w, B):
  Sz.le.trans(Nat.mul(2n, w), Nat.mul(2n, W), B, L.le([w, W], [L.W{2n, L.V{0n}, L.V{1n}}], L.M{2n, L.V{0n}}, L.M{2n, L.V{1n}}, (peak(n, r, kd, s, x, t, W, w, er, ew, (%Equal.sym(Nat, Nat.add(n, 1n+r), j, e) : {K.path(_, kd, s) == K.At{t, W} : K.At}; ej : {K.path(Nat.add(n, 1n+r), kd, s) == K.At{t, W} : K.At})), {==})), hW)

def way.of(+kd: List<&2, Cd.Def>, +s: Cd.Step, +v: Cd.Val, +B: Nat, +W: Nat, +j: Nat, +ej: {K.path(j, kd, s) == K.At{Cd.Step.done{v}, W} : K.At}, hW: Hw(W, B), +n: Nat, +x: Cd.State, +w: Nat, +er: {Cd.State.run(n, kd, s) == Cd.Step.next{x} : Cd.Step}, +ew: {Sp.State.words(kd, x) == Some{w} : Maybe<&2, Nat>}, c: Cn<n, j>) -> Hw(w, B):
  match c:
    case Cn.lt{+r, e}:
      at(n, r, kd, s, x, Cd.Step.done{v}, W, w, B, j, e, ej, hW, er, ew)
    case Cn.ge{+r, e}:
      K.ff(Hw(w, B), Equal.cong(Cd.Step, Bool, z => is_next(z), Cd.Step.done{v}, Cd.Step.next{x}, Equal.trans(Cd.Step, Cd.Step.done{v}, Cd.State.run(n, kd, s), Cd.Step.next{x},
        (%e : {Cd.Step.done{v} == Cd.State.run(_, kd, s) : Cd.Step}; Equal.sym(Cd.Step, Cd.State.run(Nat.add(j, r), kd, s), Cd.Step.done{v}, Equal.trans(Cd.Step, Cd.State.run(Nat.add(j, r), kd, s), Cd.State.run(r, kd, Cd.State.run(j, kd, s)), Cd.Step.done{v}, K.run_add(j, r, kd, s),
          (%Equal.sym(Cd.Step, Cd.State.run(j, kd, s), Cd.Step.done{v}, K.run.of(j, kd, s, Cd.Step.done{v}, W, ej)) : {Cd.State.run(r, kd, _) == Cd.Step.done{v} : Cd.Step}; K.run_done(r, kd, v) : {Cd.State.run(r, kd, Cd.State.run(j, kd, s)) == Cd.Step.done{v} : Cd.Step})))
          : {Cd.Step.done{v} == Cd.State.run(n, kd, s) : Cd.Step}), er)))

# a run that ends with the value v within the bound B holds it at the end of each block
def way(+kd: List<&2, Cd.Def>, +s: Cd.Step, +v: Cd.Val, +B: Nat, +h: KZ(kd, s, Cd.Step.done{v}, B), +n: Nat, +x: Cd.State, +w: Nat, +er: {Cd.State.run(n, kd, s) == Cd.Step.next{x} : Cd.Step}, +ew: {Sp.State.words(kd, x) == Some{w} : Maybe<&2, Nat>}) -> Hw(w, B):
  (+W, (+j, +ej), hW) = h
  way.of(kd, s, v, B, W, j, ej, hW, n, x, w, er, ew, cn(n, j))

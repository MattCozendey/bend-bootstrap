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

def mx(a: Nat, b: Nat) -> Mx<a, b>:
  match a b:
    case 0n _:
      Mx.r{{==}}
    case 1n+_ 0n:
      Mx.l{{==}}
    case 1n++p 1n++q:
      {\{Mx.l: e => Mx.l{Sz.suc(p, Nat.max(p, q), e)}; \{Mx.r: e => Mx.r{Sz.suc(q, Nat.max(p, q), e)}; \{}}} : @h2: Mx<p, q> -> Mx<1n+p, 1n+q>}(mx(p, q))

def hw.max(+v: Nat, +w: Nat, -B: Nat, hv: Hw(v, B), hw: Hw(w, B)) -> Hw(Nat.max(v, w), B):
  {\{Mx.l: e => (%e : Hw(_, B); hv); \{Mx.r: e => (%e : Hw(_, B); hw); \{}}} : @m2: Mx<v, w> -> Hw(Nat.max(v, w), B)}(mx(v, w))

def hw.zero(B: Nat) -> Hw(0n, B):
  Kt.le.of_zero(B)

def kb.pre(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, -B: Nat, p: K.KR(kd, a, b), q: KB(kd, b, c, B)) -> KB(kd, a, c, B):
  (+w, k, h) = q
  (w, K.ke.pre(kd, a, b, c, w, p, k), h)

def kb.trans(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, -B: Nat, p: KB(kd, a, b, B), q: KB(kd, b, c, B)) -> KB(kd, a, c, B):
  (+w, k, h) = p
  (+v, l, g) = q
  (Nat.max(v, w), K.ke.trans(kd, a, b, c, w, v, k, K.ke.kp(kd, b, c, v, l)), hw.max(v, w, B, g, h))

def kb.mono(-kd: List<&2, Cd.Def>, -a: Cd.Step, -c: Cd.Step, +B: Nat, +C: Nat, l: L.Le(B, C), p: KB(kd, a, c, B)) -> KB(kd, a, c, C):
  (+w, k, h) = p
  (w, k, Sz.le.trans(Nat.mul(2n, w), B, C, h, l))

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

type Cn<-n: Nat, -j: Nat> is Data:
  Cn.lt{r: Nat, e: {Nat.add(n, 1n+r) == j : Nat}}
  Cn.ge{r: Nat, e: {Nat.add(j, r) == n : Nat}}

def cn(n: Nat, j: Nat) -> Cn<n, j>:
  match n j:
    case +n0 0n:
      Cn.ge{n0, {==}}
    case 0n 1n++q:
      Cn.lt{q, {==}}
    case 1n++p 1n++q:
      {\{Cn.lt: +r => e => Cn.lt{r, Sz.suc(Nat.add(p, 1n+r), q, e)}; \{Cn.ge: +r => e => Cn.ge{r, Sz.suc(Nat.add(q, r), p, e)}; \{}}} : @h2: Cn<p, q> -> Cn<1n+p, 1n+q>}(cn(p, q))

def is_next(t: Cd.Step) -> Bool:
  match t:
    case Cd.Step.next{_}:
      True{}
    case _:
      False{}

# a run that ends with the value v within the bound B holds it at the end of each block
def way(+kd: List<&2, Cd.Def>, +s: Cd.Step, +v: Cd.Val, +B: Nat, +h: KZ(kd, s, Cd.Step.done{v}, B), +n: Nat, +x: Cd.State, +w: Nat, +er: {Cd.State.run(n, kd, s) == Cd.Step.next{x} : Cd.Step}, +ew: {Sp.State.words(kd, x) == Some{w} : Maybe<&2, Nat>}) -> Hw(w, B):
  (+W, (+j, +ej), hW) = h
  {\{Cn.lt: +r => e => Sz.le.trans(Nat.mul(2n, w), Nat.mul(2n, W), B, L.le([w, W], [L.W{2n, L.V{0n}, L.V{1n}}], L.M{2n, L.V{0n}}, L.M{2n, L.V{1n}}, ({\{K.At: _ => +w0 => +e12 => +e4 => (+q = K.At.add(Some{w}, K.path(r, kd, Cd.State.step(kd, x))); +f = {(%ew : {K.At.max(w0, K.At.add(_, K.path(r, kd, Cd.State.step(kd, x)))) == K.At{Cd.Step.done{v}, W} : K.At}; (%e12 : {K.At.max(w0, K.path(1n+r, kd, _)) == K.At{Cd.Step.done{v}, W} : K.At}; e4 : {K.At.max(w0, K.path(1n+r, kd, Cd.Step.next{x})) == K.At{Cd.Step.done{v}, W} : K.At}) : {K.At.max(w0, q) == K.At{Cd.Step.done{v}, W} : K.At}) : {K.At.max(w0, q) == K.At{Cd.Step.done{v}, W} : K.At}}; Sz.le.trans(w, at.w(q), W, {\{K.At: +s3 => +v3 => e2 => (%Equal.cong(K.At, Nat, z3 => at.w(z3), K.At{s3, Nat.max(v3, w)}, K.At{K.At.step(q), at.w(q)}, e2) : L.Le(w, _); mx.r(v3, w)); \{}} : @p2: K.At -> @e2: {K.At.add(Some{w}, p2) == K.At{K.At.step(q), at.w(q)} : K.At} -> L.Le(w, at.w(q))}(K.path(r, kd, Cd.State.step(kd, x)), {\{K.At: _ => _ => {==}; \{}} : @p4: K.At -> {p4 == K.At{K.At.step(p4), at.w(p4)} : K.At}}(q)), {\{K.At: +s2 => +v2 => e3 => (%Equal.cong(K.At, Nat, z2 => at.w(z2), K.At{s2, Nat.max(v2, w0)}, K.At{Cd.Step.done{v}, W}, Equal.trans(K.At, K.At{s2, Nat.max(v2, w0)}, K.At.max(w0, K.At{s2, v2}), K.At{Cd.Step.done{v}, W}, Equal.sym(K.At, K.At.max(w0, K.At{s2, v2}), K.At{s2, Nat.max(v2, w0)}, K.at.max.at(w0, s2, v2)), e3)) : L.Le(v2, _); mx.l(v2, w0)); \{}} : @p3: K.At -> @e3: {K.At.max(w0, p3) == K.At{Cd.Step.done{v}, W} : K.At} -> L.Le(at.w(p3), W)}(q, f))); \{}} : @p5: K.At -> @+e12: {K.At.step(p5) == Cd.Step.next{x} : Cd.Step} -> @+e4: {K.path.on(p5, 1n+r, kd) == K.At{Cd.Step.done{v}, W} : K.At} -> L.Le(w, W)}(K.path(n, kd, s), Equal.trans(Cd.Step, K.At.step(K.path(n, kd, s)), Cd.State.run(n, kd, s), Cd.Step.next{x}, K.path.run(n, kd, s), er), Equal.trans(K.At, K.path.on(K.path(n, kd, s), 1n+r, kd), K.path(Nat.add(n, 1n+r), kd, s), K.At{Cd.Step.done{v}, W}, Equal.sym(K.At, K.path(Nat.add(n, 1n+r), kd, s), K.path.on(K.path(n, kd, s), 1n+r, kd), K.path.add(n, 1n+r, kd, s)), (%Equal.sym(Nat, Nat.add(n, 1n+r), j, e) : {K.path(_, kd, s) == K.At{Cd.Step.done{v}, W} : K.At}; ej : {K.path(Nat.add(n, 1n+r), kd, s) == K.At{Cd.Step.done{v}, W} : K.At}))), {==})), hW); \{Cn.ge: +r => e => K.ff(Hw(w, B), Equal.cong(Cd.Step, Bool, z => is_next(z), Cd.Step.done{v}, Cd.Step.next{x}, Equal.trans(Cd.Step, Cd.Step.done{v}, Cd.State.run(n, kd, s), Cd.Step.next{x}, (%e : {Cd.Step.done{v} == Cd.State.run(_, kd, s) : Cd.Step}; Equal.sym(Cd.Step, Cd.State.run(Nat.add(j, r), kd, s), Cd.Step.done{v}, Equal.trans(Cd.Step, Cd.State.run(Nat.add(j, r), kd, s), Cd.State.run(r, kd, Cd.State.run(j, kd, s)), Cd.Step.done{v}, K.run_add(j, r, kd, s), (%Equal.sym(Cd.Step, Cd.State.run(j, kd, s), Cd.Step.done{v}, K.run.of(j, kd, s, Cd.Step.done{v}, W, ej)) : {Cd.State.run(r, kd, _) == Cd.Step.done{v} : Cd.Step}; K.run_done(r, kd, v) : {Cd.State.run(r, kd, Cd.State.run(j, kd, s)) == Cd.Step.done{v} : Cd.Step}))) : {Cd.Step.done{v} == Cd.State.run(n, kd, s) : Cd.Step}), er))); \{}}} : @c2: Cn<n, j> -> Hw(w, B)}(cn(n, j))

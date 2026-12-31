# flat: a code that fits some shapes fits shapes that know more
# =============================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Drive/proofs/tab_kit.bend as B
import ../../Drive/proofs/tab_nat.bend as W
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_less.bend as L

# Pairs and choices
# -----------------

def both(-H: Data, -M: Data, -H2: Data, -M2: Data, a: K.P2(H, M), f: H -> H2, g: M -> M2) -> K.P2(H2, M2):
  (x, y) = a
  (f(x), g(y))

def left(-H: Data, -M: Data, -H2: Data, a: K.P2(H, M), f: H -> H2) -> H2:
  (x, _) = a
  f(x)

def right(-H: Data, -M: Data, -M2: Data, a: K.P2(H, M), g: M -> M2) -> M2:
  (_, y) = a
  g(y)

def three(-A: Data, -H: Data, -M: Data, -H2: Data, -M2: Data, a: K.P3(A, H, M), f: H -> H2, g: M -> M2) -> K.P3(A, H2, M2):
  (z, (x, y)) = a
  (z, (f(x), g(y)))

def four(-A: Data, -D: Data, -H: Data, -M: Data, -H2: Data, -M2: Data, a: K.P4(A, H, D, M), f: H -> H2, g: M -> M2) -> K.P4(A, H2, D, M2):
  (z, (x, (w, y))) = a
  (z, (f(x), (w, g(y))))

def one(b: Bool, -H: Data, -M: Data, -H2: Data, -M2: Data, a: K.P2(H, M), f: H -> H2, g: M -> M2) -> K.Data.if(b, H2, M2):
  match b:
    case True{}:
      left(H, M, H2, a, f)
    case False{}:
      right(H, M, M2, a, g)

def if.le(b: Bool, -H: Data, -M: Data, -H2: Data, -M2: Data, a: K.Data.if(b, H, M), f: H -> H2, g: M -> M2) -> K.Data.if(b, H2, M2):
  match b:
    case True{}:
      f(a)
    case False{}:
      g(a)

# What follows an instruction
# ---------------------------

def with.le(mv: Maybe<&2, List<&2, K.Sh>>, mu: Maybe<&2, List<&2, K.Sh>>, r: L.MLes(mv, mu), -F: List<&2, K.Sh> -> Data, -G: List<&2, K.Sh> -> Data, h: K.With(mv, F),
  f: @+vs: List<&2, K.Sh> -> @+us: List<&2, K.Sh> -> @r: L.Les(vs, us) -> F(vs) -> G(us)) -> K.With(mu, G):
  match mv mu:
    case None{} +mu0:
      Empty.absurd(K.With(mu0, G), h)
    case Some{+vs} None{}:
      Empty.absurd(K.With(None{}, G), r)
    case Some{+vs} Some{+us}:
      f(vs, us, r, h)

def apart.le(mw: Maybe<&2, K.Sh>, ms: Maybe<&2, K.Sh>, r: L.MLe(mw, ms), -A: Data, -D: Data, h: K.Apart(mw, A), f: A -> D) -> K.Apart(ms, D):
  match mw ms:
    case None{} +ms0:
      Empty.absurd(K.Apart(ms0, D), h)
    case Some{+w} None{}:
      Empty.absurd(K.Apart(None{}, D), r)
    case Some{+w} Some{+s}:
      {L.le.use(x => y => K.Apart(Some{x}, A) -> (A -> D) -> K.Apart(Some{y}, D), w, s, r, a => e => e(a), k => a => e => e(a), a => e => Unit{}, k => a => e => e(a), a => e => Unit{},
        a => e => a, a => e => a, n => m => l => a => e => a, n => x => y => i => l => a => e => a, x => y => u => v => l => m => a => e => a) : K.Apart(Some{w}, A) -> (A -> D) -> K.Apart(Some{s}, D)}(h, f)

def mat.le(mw: Maybe<&2, K.Sh>, ms: Maybe<&2, K.Sh>, r: L.MLe(mw, ms), +k: List<&2, Word(8n)>, -H: Data, -M: Data, -H2: Data, -M2: Data, h: K.Mat(mw, k, H, M), f: H -> H2, g: M -> M2) -> K.Mat(ms, k, H2, M2):
  match mw ms:
    case None{} +ms0:
      Empty.absurd(K.Mat(ms0, k, H2, M2), h)
    case Some{+w} None{}:
      Empty.absurd(K.Mat(None{}, k, H2, M2), r)
    case Some{+w} Some{+s}:
      {L.le.use(x => y => K.Mat(Some{x}, k, H, M) -> (H -> H2) -> (M -> M2) -> K.Mat(Some{y}, k, H2, M2), w, s, r, a => e => o => both(H, M, H2, M2, a, e, o),
        j => a => e => o => one(Sd.Name.is_eq(j, k), H, M, H2, M2, a, e, o), a => e => o => Unit{}, j => a => e => o => if.le(Sd.Name.is_eq(j, k), H, M, H2, M2, a, e, o), a => e => o => Unit{},
        a => e => o => a, a => e => o => a, n => m => l => a => e => o => a, n => x => y => i => l => a => e => o => a, x => y => u => v => l => m => a => e => o => a) :
        K.Mat(Some{w}, k, H, M) -> (H -> H2) -> (M -> M2) -> K.Mat(Some{s}, k, H2, M2)}(h, f, g)

# s is not the empty list
def NotNil(s: Maybe<&2, K.Sh>) -> Data:
  match s:
    case Some{K.Sh.nil{}}:
      Empty
    case _:
      Unit

def more.le(mw: Maybe<&2, K.Sh>, ms: Maybe<&2, K.Sh>, r: L.MLe(mw, ms), -H: Data, -M: Data, -H2: Data, -M2: Data, h: K.More(mw, H, M), f: NotNil(ms) -> H -> H2, g: M -> M2) -> K.More(ms, H2, M2):
  match mw ms:
    case None{} +ms0:
      Empty.absurd(K.More(ms0, H2, M2), h)
    case Some{+w} None{}:
      Empty.absurd(K.More(None{}, H2, M2), r)
    case Some{+w} Some{+s}:
      {L.le.use(x => y => K.More(Some{x}, H, M) -> (NotNil(Some{y}) -> H -> H2) -> (M -> M2) -> K.More(Some{y}, H2, M2), w, s, r, a => e => o => a, k => a => e => o => a, a => e => o => a, k => a => e => o => a, a => e => o => a,
        a => e => o => o(a), a => e => o => right(H, M, M2, a, o), n => m => l => a => e => o => both(H, M, H2, M2, a, e(Unit{}), o), n => x => y => i => l => a => e => o => left(H, M, H2, a, e(Unit{})),
        x => y => u => v => l => m => a => e => o => e(Unit{}, a)) : K.More(Some{w}, H, M) -> (NotNil(Some{s}) -> H -> H2) -> (M -> M2) -> K.More(Some{s}, H2, M2)}(h, f, g)

def less.le(n: Nat, m: Nat, h: W.Le(n, m)) -> W.Le(Ps.Nat.less(n), Ps.Nat.less(m)):
  match n m:
    case 0n +m0:
      W.le.zero(Ps.Nat.less(m0))
    case 1n+(+p) 0n:
      B.ff(W.Le(p, 0n), h)
    case 1n+_ 1n+_:
      h

# the value of a term is what is known of each one
def any.term(s: K.Sh, h: K.True(K.Sh.is_term(Some{s}))) -> L.Le(K.Sh.term{}, s):
  match s:
    case K.Sh.term{}:
      Unit{}
    case K.Sh.lab{_}:
      Unit{}
    case K.Sh.bad{}:
      Unit{}
    case K.Sh.nil{}:
      B.ff(Empty, h)
    case K.Sh.list{_}:
      B.ff(Empty, h)
    case K.Sh.con{_, _}:
      B.ff(Empty, h)

def open.le(mw: Maybe<&2, K.Sh>, ms: Maybe<&2, K.Sh>, r: L.MLe(mw, ms), -F: List<&2, K.Sh> -> Data, -G: List<&2, K.Sh> -> Data, h: K.Open(mw, F),
  f: @+vs: List<&2, K.Sh> -> @+us: List<&2, K.Sh> -> @r: L.Les(vs, us) -> F(vs) -> G(us)) -> K.Open(ms, G):
  match mw ms:
    case None{} +ms0:
      Empty.absurd(K.Open(ms0, G), h)
    case Some{+w} None{}:
      Empty.absurd(K.Open(None{}, G), r)
    case Some{+w} Some{+s}:
      +T = {K.Sh.term{} : K.Sh}
      +Z = {K.Sh.list{0n} : K.Sh}
      {L.le.use(x => y => K.Open(Some{x}, F) -> (@+vs: List<&2, K.Sh> -> @+us: List<&2, K.Sh> -> @r: L.Les(vs, us) -> F(vs) -> G(us)) -> K.Open(Some{y}, G), w, s, r, a => e => a, k => a => e => a, a => e => a, k => a => e => a, a => e => a,
        a => e => e([T, Z], [T, Z], (Unit{}, ({==}, Unit{})), a), a => e => e([T, Z], [T, Z], (Unit{}, ({==}, Unit{})), a),
        n => m => l => a => e => e([T, K.Sh.list{Ps.Nat.less(n)}], [T, K.Sh.list{Ps.Nat.less(m)}], (Unit{}, (less.le(n, m, l), Unit{})), a),
        n => x => y => i => l => a => e => e([T, K.Sh.list{Ps.Nat.less(n)}], [x, y], (any.term(x, i), (l, Unit{})), a),
        x => y => u => v => l => m => a => e => e([x, y], [u, v], (l, (m, Unit{})), a)) :
        K.Open(Some{w}, F) -> (@+vs: List<&2, K.Sh> -> @+us: List<&2, K.Sh> -> @r: L.Les(vs, us) -> F(vs) -> G(us)) -> K.Open(Some{s}, G)}(h, f)

def made.le(ma: Maybe<&2, K.Sh>, mb: Maybe<&2, K.Sh>, na: Maybe<&2, K.Sh>, nb: Maybe<&2, K.Sh>, +ra: L.MLe(ma, na), +rb: L.MLe(mb, nb), -F: K.Sh -> Data, -G: K.Sh -> Data, h: K.Made(ma, mb, F),
  f: @+w: K.Sh -> @+s: K.Sh -> @r: L.Le(w, s) -> F(w) -> G(s)) -> K.Made(na, nb, G):
  match ma mb na nb:
    case None{} _ +na0 +nb0:
      Empty.absurd(K.Made(na0, nb0, G), h)
    case Some{_} None{} +na0 +nb0:
      Empty.absurd(K.Made(na0, nb0, G), h)
    case Some{+x} Some{+y} None{} +nb0:
      Empty.absurd(K.Made(None{}, nb0, G), ra)
    case Some{+x} Some{+y} Some{+u} None{}:
      Empty.absurd(K.Made(Some{u}, None{}, G), rb)
    case Some{+x} Some{+y} Some{+u} Some{+v}:
      (t, (l, a)) = h
      (L.term.le(Some{x}, Some{u}, ra, t), (L.list.le(Some{y}, Some{v}, rb, l), f(K.Sh.con{x, y}, K.Sh.con{u, v}, (ra, rb), a)))

# A list that has a value
# -----------------------

def fill.list(n: Nat, m: Nat, h: W.Le(n, m)) -> L.Le(K.Sh.fill(K.Sh.list{n}), K.Sh.fill(K.Sh.list{m})):
  match n m:
    case 0n 0n:
      {==}
    case 0n 1n+(+p):
      W.le.zero(p)
    case 1n+(+p) 0n:
      B.ff(W.Le(1n+p, 1n), h)
    case 1n+_ 1n+_:
      h

def fill.con(n: Nat, -a: K.Sh, -b: K.Sh, i: K.True(K.Sh.is_term(Some{a})), l: L.Le(K.Sh.list{Ps.Nat.less(n)}, b)) -> L.Le(K.Sh.fill(K.Sh.list{n}), K.Sh.con{a, b}):
  match n:
    case 0n:
      (i, l)
    case 1n+_:
      (i, l)

def fill.one(+w: K.Sh, +s: K.Sh, h: L.Le(w, s), g: NotNil(Some{s})) -> L.Le(K.Sh.fill(w), K.Sh.fill(s)):
  {L.le.use(x => y => NotNil(Some{y}) -> L.Le(K.Sh.fill(x), K.Sh.fill(y)), w, s, h, e => Unit{}, k => e => Unit{}, e => Unit{}, k => e => {==}, e => Unit{}, e => Unit{},
    e => Empty.absurd({1n == 0n : Nat}, e), n => m => l => e => fill.list(n, m, l), n => a => b => i => l => e => fill.con(n, a, b, i, l), a => b => c => d => l => m => e => (l, m)) :
    NotNil(Some{s}) -> L.Le(K.Sh.fill(w), K.Sh.fill(s))}(g)

def fill.le(ws: List<&2, K.Sh>, ss: List<&2, K.Sh>, i: Nat, h: L.Les(ws, ss), g: NotNil(K.Shs.at(ss, i))) -> L.Les(K.Shs.fill(ws, i), K.Shs.fill(ss, i)):
  match ws ss i:
    case Nil{} Nil{} _:
      Unit{}
    case Nil{} Con{+s, +ss2} +j:
      Empty.absurd(L.Les(Nil{}, K.Shs.fill(Con{s, ss2}, j)), h)
    case Con{+w, +ws2} Nil{} +j:
      Empty.absurd(L.Les(K.Shs.fill(Con{w, ws2}, j), Nil{}), h)
    case Con{+w, _} Con{+s, _} 0n:
      (l, m) = h
      (fill.one(w, s, l, g), m)
    case Con{_, ws2} Con{_, ss2} 1n+p:
      (l, m) = h
      (l, fill.le(ws2, ss2, p, m, g))

def atom.fill(a: Cd.Atom, -kd: List<&2, Cd.Def>, +ws: List<&2, K.Sh>, +ss: List<&2, K.Sh>, h: L.Les(ws, ss), g: NotNil(K.Atom.sh(a, kd, ss))) -> L.Les(K.Atom.fill(ws, a), K.Atom.fill(ss, a)):
  match a:
    case Cd.Atom.loc{i}:
      fill.le(ws, ss, i, h, g)
    case Cd.Atom.lab{_}:
      h
    case Cd.Atom.rfl{}:
      h
    case Cd.Atom.opq{}:
      h
    case Cd.Atom.nil{}:
      h
    case Cd.Atom.glo{_}:
      h
    case Cd.Atom.bad{}:
      h

# Codes
# -----

def last.le(+c: Cd.Code, +ws: List<&2, K.Sh>, +ss: List<&2, K.Sh>, h: L.Les(ws, ss), k: K.Last(c, K.Shs.length(ws))) -> K.Last(c, K.Shs.length(ss)):
  %L.length.le(ws, ss, h) : K.Last(c, _)
  k

# LEMMA: the code c fits the shapes ss when it fits ws, of which ss say all
def mono(c: Cd.Code, +kd: List<&2, Cd.Def>, +ws: List<&2, K.Sh>, +ss: List<&2, K.Sh>, +g: Bool, +h: L.Les(ws, ss), k: K.Kd(c, kd, ws, g)) -> K.Kd(c, kd, ss, g):
  match c:
    case Cd.Code.ret{+a}:
      L.gives.le(g, K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss), L.atom.le(a, kd, ws, ss, h), k)
    case Cd.Code.lit{_}:
      k
    case Cd.Code.eval{+a}:
      (z, t) = k
      (z, L.term.le(K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss), L.atom.le(a, kd, ws, ss, h), t))
    case Cd.Code.app{_, +f, +x}:
      (z, (t, u)) = k
      (z, (L.term.le(K.Atom.sh(f, kd, ws), K.Atom.sh(f, kd, ss), L.atom.le(f, kd, ws, ss, h), t), L.term.le(K.Atom.sh(x, kd, ws), K.Atom.sh(x, kd, ss), L.atom.le(x, kd, ws, ss, h), u)))
    case Cd.Code.apply{_, +f, +p}:
      (z, (t, u)) = k
      (z, (L.term.le(K.Atom.sh(f, kd, ws), K.Atom.sh(f, kd, ss), L.atom.le(f, kd, ws, ss, h), t), L.list.le(K.Atom.sh(p, kd, ws), K.Atom.sh(p, kd, ss), L.atom.le(p, kd, ws, ss, h), u)))
    case Cd.Code.call{+j, Nil{}}:
      Empty.absurd(K.Kd(Cd.Code.call{j, Nil{}}, kd, ss, g), k)
    case Cd.Code.call{_, Con{+a, +as}}:
      (z, t) = k
      (z, L.terms.le(Con{a, as}, kd, ws, ss, h, t))
    case Cd.Code.jump{_}:
      k
    case Cd.Code.min{+a, +b}:
      (z, (t, u)) = k
      (z, (L.term.le(K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss), L.atom.le(a, kd, ws, ss, h), t), L.term.le(K.Atom.sh(b, kd, ws), K.Atom.sh(b, kd, ss), L.atom.le(b, kd, ws, ss, h), u)))
    case Cd.Code.push{+f, +as, +c2}:
      (lw, k0) = k
      +w = Ps.Code.gives(c2)
      (lw, with.le(K.Atoms.held(as, kd, ws), K.Atoms.held(as, kd, ss), L.held.les(as, kd, ws, ss, h),
        vs => K.P3({Ps.Code.gives(f) == g : Bool}, K.Kd(c2, kd, ws, w), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.first(w)]), g)),
        vs => K.P3({Ps.Code.gives(f) == g : Bool}, K.Kd(c2, kd, ss, w), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.first(w)]), g)), k0,
        vs => us => r => a => three({Ps.Code.gives(f) == g : Bool}, K.Kd(c2, kd, ws, w), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.first(w)]), g), K.Kd(c2, kd, ss, w), K.Kd(f, kd, K.Shs.append(us, [K.Sh.first(w)]), g), a, x => mono(c2, kd, ws, ss, w, h, x),
          x => mono(f, kd, K.Shs.append(vs, [K.Sh.first(w)]), K.Shs.append(us, [K.Sh.first(w)]), g, L.append.le(vs, us, [K.Sh.first(w)], [K.Sh.first(w)], r, L.les.refl([K.Sh.first(w)])), x))))
    case Cd.Code.clo{_, +f, +as, +c2}:
      with.le(K.Atoms.held(as, kd, ws), K.Atoms.held(as, kd, ss), L.held.les(as, kd, ws, ss, h),
        vs => K.P4(K.False(g), K.Last(c2, K.Shs.length(ws)), K.False(Ps.Code.gives(f)), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.term{}]), False{})),
        vs => K.P4(K.False(g), K.Last(c2, K.Shs.length(ss)), K.False(Ps.Code.gives(f)), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.term{}]), False{})), k,
        vs => us => r => a => four(K.False(g), K.False(Ps.Code.gives(f)), K.Last(c2, K.Shs.length(ws)), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.term{}]), False{}), K.Last(c2, K.Shs.length(ss)), K.Kd(f, kd, K.Shs.append(us, [K.Sh.term{}]), False{}), a,
          x => last.le(c2, ws, ss, h, x), x => mono(f, kd, K.Shs.append(vs, [K.Sh.term{}]), K.Shs.append(us, [K.Sh.term{}]), False{}, L.append.le(vs, us, [K.Sh.term{}], [K.Sh.term{}], r, (Unit{}, Unit{})), x)))
    case Cd.Code.exp{+f, +as, +c2}:
      with.le(K.Atoms.held(as, kd, ws), K.Atoms.held(as, kd, ss), L.held.les(as, kd, ws, ss, h),
        vs => K.P4(K.False(g), K.Last(c2, K.Shs.length(ws)), K.False(Ps.Code.gives(f)), K.Kd(f, kd, vs, False{})),
        vs => K.P4(K.False(g), K.Last(c2, K.Shs.length(ss)), K.False(Ps.Code.gives(f)), K.Kd(f, kd, vs, False{})), k,
        vs => us => r => a => four(K.False(g), K.False(Ps.Code.gives(f)), K.Last(c2, K.Shs.length(ws)), K.Kd(f, kd, vs, False{}), K.Last(c2, K.Shs.length(ss)), K.Kd(f, kd, us, False{}), a,
          x => last.le(c2, ws, ss, h, x), x => mono(f, kd, vs, us, False{}, r, x)))
    case Cd.Code.tup{_, +a, +b, +c2}:
      (t, (u, x)) = k
      (L.term.le(K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss), L.atom.le(a, kd, ws, ss, h), t), (L.term.le(K.Atom.sh(b, kd, ws), K.Atom.sh(b, kd, ss), L.atom.le(b, kd, ws, ss, h), u), mono(c2, kd, K.Shs.append(ws, [K.Sh.term{}]), K.Shs.append(ss, [K.Sh.term{}]), g, L.append.le(ws, ss, [K.Sh.term{}], [K.Sh.term{}], h, (Unit{}, Unit{})), x)))
    case Cd.Code.con{+a, +b, +c2}:
      made.le(K.Atom.sh(a, kd, ws), K.Atom.sh(b, kd, ws), K.Atom.sh(a, kd, ss), K.Atom.sh(b, kd, ss), L.atom.le(a, kd, ws, ss, h), L.atom.le(b, kd, ws, ss, h),
        s => K.Kd(c2, kd, K.Shs.append(ws, [s]), g), s => K.Kd(c2, kd, K.Shs.append(ss, [s]), g), k, w => s => r => x => mono(c2, kd, K.Shs.append(ws, [w]), K.Shs.append(ss, [s]), g, L.append.le(ws, ss, [w], [s], h, (r, Unit{})), x))
    case Cd.Code.pap{_, _, +a, +c2}:
      (y, (z, (t, x))) = k
      (last.le(c2, ws, ss, h, y), (z, (L.full.le(K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss), L.atom.le(a, kd, ws, ss, h), t), mono(c2, kd, K.Shs.append(ws, [K.Sh.term{}]), K.Shs.append(ss, [K.Sh.term{}]), g, L.append.le(ws, ss, [K.Sh.term{}], [K.Sh.term{}], h, (Unit{}, Unit{})), x))))
    case Cd.Code.open{+a, +c2}:
      open.le(K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss), L.atom.le(a, kd, ws, ss, h), vs => K.Kd(c2, kd, K.Shs.append(ws, vs), g), vs => K.Kd(c2, kd, K.Shs.append(ss, vs), g), k,
        vs => us => r => x => mono(c2, kd, K.Shs.append(ws, vs), K.Shs.append(ss, us), g, L.append.le(ws, ss, vs, us, h, r), x))
    case Cd.Code.split{_, +a, +c2}:
      apart.le(K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss), L.atom.le(a, kd, ws, ss, h), K.Kd(c2, kd, K.Shs.append(ws, K.Shs.terms(2n)), g), K.Kd(c2, kd, K.Shs.append(ss, K.Shs.terms(2n)), g), k,
        x => mono(c2, kd, K.Shs.append(ws, K.Shs.terms(2n)), K.Shs.append(ss, K.Shs.terms(2n)), g, L.append.le(ws, ss, K.Shs.terms(2n), K.Shs.terms(2n), h, L.les.refl(K.Shs.terms(2n))), x))
    case Cd.Code.unpair{+a, +c2}:
      apart.le(K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss), L.atom.le(a, kd, ws, ss, h), K.Kd(c2, kd, K.Shs.append(ws, K.Shs.terms(3n)), g), K.Kd(c2, kd, K.Shs.append(ss, K.Shs.terms(3n)), g), k,
        x => mono(c2, kd, K.Shs.append(ws, K.Shs.terms(3n)), K.Shs.append(ss, K.Shs.terms(3n)), g, L.append.le(ws, ss, K.Shs.terms(3n), K.Shs.terms(3n), h, L.les.refl(K.Shs.terms(3n))), x))
    case Cd.Code.data{+a, +c2}:
      apart.le(K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss), L.atom.le(a, kd, ws, ss, h), K.Kd(c2, kd, ws, g), K.Kd(c2, kd, ss, g), k, x => mono(c2, kd, ws, ss, g, h, x))
    case Cd.Code.rfl{+a, +c2}:
      apart.le(K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss), L.atom.le(a, kd, ws, ss, h), K.Kd(c2, kd, ws, g), K.Kd(c2, kd, ss, g), k, x => mono(c2, kd, ws, ss, g, h, x))
    case Cd.Code.case{+a, _, +n, +c2, +c3}:
      (few, k2) = k
      (few, apart.le(K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss), L.atom.le(a, kd, ws, ss, h), K.P2(K.Kd(c2, kd, K.Shs.append(ws, K.Shs.terms(n)), g), K.Kd(c3, kd, ws, g)), K.P2(K.Kd(c2, kd, K.Shs.append(ss, K.Shs.terms(n)), g), K.Kd(c3, kd, ss, g)), k2,
        x => both(K.Kd(c2, kd, K.Shs.append(ws, K.Shs.terms(n)), g), K.Kd(c3, kd, ws, g), K.Kd(c2, kd, K.Shs.append(ss, K.Shs.terms(n)), g), K.Kd(c3, kd, ss, g), x,
          y => mono(c2, kd, K.Shs.append(ws, K.Shs.terms(n)), K.Shs.append(ss, K.Shs.terms(n)), g, L.append.le(ws, ss, K.Shs.terms(n), K.Shs.terms(n), h, L.les.refl(K.Shs.terms(n))), y), y => mono(c3, kd, ws, ss, g, h, y))))
    case Cd.Code.mat{+a, +j, +c2, +c3}:
      mat.le(K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss), L.atom.le(a, kd, ws, ss, h), j, K.Kd(c2, kd, ws, g), K.Kd(c3, kd, ws, g), K.Kd(c2, kd, ss, g), K.Kd(c3, kd, ss, g), k, x => mono(c2, kd, ws, ss, g, h, x), x => mono(c3, kd, ws, ss, g, h, x))
    case Cd.Code.more{+a, +c2, +c3}:
      more.le(K.Atom.sh(a, kd, ws), K.Atom.sh(a, kd, ss), L.atom.le(a, kd, ws, ss, h), K.Kd(c2, kd, K.Atom.fill(ws, a), g), K.Kd(c3, kd, ws, g), K.Kd(c2, kd, K.Atom.fill(ss, a), g), K.Kd(c3, kd, ss, g), k,
        n => x => mono(c2, kd, K.Atom.fill(ws, a), K.Atom.fill(ss, a), g, atom.fill(a, kd, ws, ss, h, n), x), x => mono(c3, kd, ws, ss, g, h, x))
    case Cd.Code.cut{+as, +c2}:
      with.le(K.Atoms.shs(as, kd, ws), K.Atoms.shs(as, kd, ss), L.shs.les(as, kd, ws, ss, h), vs => K.Kd(c2, kd, vs, g), vs => K.Kd(c2, kd, vs, g), k, vs => us => r => x => mono(c2, kd, vs, us, g, r, x))
    case Cd.Code.stuck{}:
      Unit{}

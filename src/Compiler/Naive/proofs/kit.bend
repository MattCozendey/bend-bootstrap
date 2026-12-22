# Naive: the tools of the proofs
# ==============================

import Base
import ../../Code/impl.bend as Cd
import ../spec.bend as Sp

# Pairs
# -----

def P2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def p2.fst(-A: Data, -B: Data, p: P2(A, B)) -> A:
  (x, _) = p
  x

def p2.snd(-A: Data, -B: Data, p: P2(A, B)) -> B:
  (_, y) = p
  y

# Booleans
# --------

def is_t(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def is_f(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def ff(-G: Type, e: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, False{}, True{}, e) : is_t(_); Unit{} : Empty))

def ft(-G: Type, e: {True{} == False{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, True{}, False{}, e) : is_f(_); Unit{} : Empty))

def and.l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and.r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      ff({b == True{} : Bool}, h)

def and.i(a: Bool, -b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      g
    case False{}:
      h

# Numbers
# -------

def add_succ(+a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 1n+b), 1n+Nat.add(p, b), add_succ(p, b))

def add_zero(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 0n), p, add_zero(p))

def max.assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.max(Nat.max(a, b), c) == Nat.max(a, Nat.max(b, c)) : Nat}:
  match a b c:
    case 0n _ _:
      {==}
    case 1n+_ 0n _:
      {==}
    case 1n+_ 1n+_ 0n:
      {==}
    case 1n+p 1n+q 1n+r:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.max(Nat.max(p, q), r), Nat.max(p, Nat.max(q, r)), max.assoc(p, q, r))

# Paths of the code machine
# -------------------------

# where a run stands, and the most words that it held at the end of a block
type At is Data:
  At{s: Cd.Step, w: Nat}

def At.step(p: At) -> Cd.Step:
  match p:
    case At{s, _}:
      s

def At.max(w: Nat, p: At) -> At:
  match w p:
    case 0n p0:
      p0
    case 1n+m At{s, v}:
      At{s, Nat.max(v, 1n+m)}

def At.add(w: Maybe<&2, Nat>, p: At) -> At:
  match w p:
    case None{} p0:
      p0
    case Some{n} At{s, v}:
      At{s, Nat.max(v, n)}

def path(n: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step) -> At:
  match n s:
    case 1n+m Cd.Step.next{+t}:
      At.add(Sp.State.words(kd, t), path(m, kd, Cd.State.step(kd, t)))
    case _ s2:
      At{s2, 0n}

def path.on(p: At, b: Nat, +kd: List<&2, Cd.Def>) -> At:
  match p:
    case At{s, w}:
      At.max(w, path(b, kd, s))

def path.done(b: Nat, -kd: List<&2, Cd.Def>, +v: Cd.Val) -> {At{Cd.Step.done{v}, 0n} == path(b, kd, Cd.Step.done{v}) : At}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def path.stuck(b: Nat, -kd: List<&2, Cd.Def>) -> {At{Cd.Step.stuck{}, 0n} == path(b, kd, Cd.Step.stuck{}) : At}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def path.wrong(b: Nat, -kd: List<&2, Cd.Def>) -> {At{Cd.Step.wrong{}, 0n} == path(b, kd, Cd.Step.wrong{}) : At}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def max.zero(v: Nat) -> {Nat.max(v, 0n) == v : Nat}:
  match v:
    case 0n:
      {==}
    case 1n+_:
      {==}

def at.max.at(w: Nat, -s: Cd.Step, +v: Nat) -> {At.max(w, At{s, v}) == At{s, Nat.max(v, w)} : At}:
  match w:
    case 0n:
      %Equal.sym(Nat, Nat.max(v, 0n), v, max.zero(v)) : {At{s, v} == At{s, _} : At}
      {==}
    case 1n+_:
      {==}

def at.add.max(+n: Nat, +v: Nat, p: At) -> {At.add(Some{n}, At.max(v, p)) == At.max(Nat.max(v, n), p) : At}:
  match p:
    case At{+x, +y}:
      %Equal.sym(At, At.max(v, At{x, y}), At{x, Nat.max(y, v)}, at.max.at(v, x, y)) : {At.add(Some{n}, _) == At.max(Nat.max(v, n), At{x, y}) : At}
      %Equal.sym(At, At.max(Nat.max(v, n), At{x, y}), At{x, Nat.max(y, Nat.max(v, n))}, at.max.at(Nat.max(v, n), x, y)) : {At{x, Nat.max(Nat.max(y, v), n)} == _ : At}
      Equal.cong(Nat, At, k => At{x, k}, Nat.max(Nat.max(y, v), n), Nat.max(y, Nat.max(v, n)), max.assoc(y, v, n))

def at.add.on(w: Maybe<&2, Nat>, p: At, +b: Nat, +kd: List<&2, Cd.Def>) -> {At.add(w, path.on(p, b, kd)) == path.on(At.add(w, p), b, kd) : At}:
  match w p:
    case None{} _:
      {==}
    case Some{+n} At{+s, +v}:
      at.add.max(n, v, path(b, kd, s))

def path.add(a: Nat, +b: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step) -> {path(Nat.add(a, b), kd, s) == path.on(path(a, kd, s), b, kd) : At}:
  match a s:
    case 0n _:
      {==}
    case 1n+ +p Cd.Step.next{+t}:
      %Equal.sym(At, path(Nat.add(p, b), kd, Cd.State.step(kd, t)), path.on(path(p, kd, Cd.State.step(kd, t)), b, kd), path.add(p, b, kd, Cd.State.step(kd, t))) :
        {At.add(Sp.State.words(kd, t), _) == path.on(At.add(Sp.State.words(kd, t), path(p, kd, Cd.State.step(kd, t))), b, kd) : At}
      at.add.on(Sp.State.words(kd, t), path(p, kd, Cd.State.step(kd, t)), b, kd)
    case 1n+p Cd.Step.done{+v}:
      path.done(b, kd, v)
    case 1n+p Cd.Step.stuck{}:
      path.stuck(b, kd)
    case 1n+p Cd.Step.wrong{}:
      path.wrong(b, kd)

# a path, then one of j steps
def path.then(+i: Nat, +j: Nat, +kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, +w: Nat, -c: Cd.Step, +v: Nat, e: {path(i, kd, a) == At{b, w} : At}, g: {path(j, kd, b) == At{c, v} : At}) ->
  {path(Nat.add(i, j), kd, a) == At{c, Nat.max(v, w)} : At}:
  Equal.trans(At, path(Nat.add(i, j), kd, a), path.on(path(i, kd, a), j, kd), At{c, Nat.max(v, w)}, path.add(i, j, kd, a),
    (%Equal.sym(At, path(i, kd, a), At{b, w}, e) : {path.on(_, j, kd) == At{c, Nat.max(v, w)} : At};
      (%Equal.sym(At, path(j, kd, b), At{c, v}, g) : {At.max(w, _) == At{c, Nat.max(v, w)} : At}; at.max.at(w, c, v)
        : {path.on(At{b, w}, j, kd) == At{c, Nat.max(v, w)} : At})
      : {path.on(path(i, kd, a), j, kd) == At{c, Nat.max(v, w)} : At}))

# one step in the middle of a block
def one(-kd: List<&2, Cd.Def>, +t: Cd.State, -u: Cd.Step, e: {Cd.State.run(1n, kd, Cd.Step.next{t}) == u : Cd.Step}, m: {Sp.State.words(kd, t) == None{} : Maybe<&2, Nat>}) ->
  {path(1n, kd, Cd.Step.next{t}) == At{u, 0n} : At}:
  %Equal.sym(Maybe<&2, Nat>, Sp.State.words(kd, t), None{}, m) : {At.add(_, At{Cd.State.step(kd, t), 0n}) == At{u, 0n} : At}
  Equal.cong(Cd.Step, At, x => At{x, 0n}, Cd.State.step(kd, t), u, e)

# s goes to t in some number of steps, and holds at most w words where a block
# ends
def KP(-kd: List<&2, Cd.Def>, -s: Cd.Step, -t: Cd.Step, -w: Nat) -> Data:
  Sigma<&2, &2, Nat, j => {path(j, kd, s) == At{t, w} : At}>

# the same, in one step or more
def KE(-kd: List<&2, Cd.Def>, -s: Cd.Step, -t: Cd.Step, -w: Nat) -> Data:
  Sigma<&2, &2, Nat, j => {path(1n+j, kd, s) == At{t, w} : At}>

# the same, and no block ends on the way
def KR(-kd: List<&2, Cd.Def>, -s: Cd.Step, -t: Cd.Step) -> Data:
  KP(kd, s, t, 0n)

def KR1(-kd: List<&2, Cd.Def>, -s: Cd.Step, -t: Cd.Step) -> Data:
  KE(kd, s, t, 0n)

# the words that a block holds when it ends with the value v
def rw(v: Cd.Val, fs: List<&2, Cd.Frame>) -> Nat:
  Nat.add(Sp.Val.words(v, False{}), Sp.Frames.words(fs))

# the same, with two values
def rw2(a: Cd.Val, b: Cd.Val, fs: List<&2, Cd.Frame>) -> Nat:
  Nat.add(Nat.add(Sp.Val.words(a, False{}), Sp.Val.words(b, False{})), Sp.Frames.words(fs))

# s ends its block with the value v
def KV(-kd: List<&2, Cd.Def>, -s: Cd.Step, -v: Cd.Val, -fs: List<&2, Cd.Frame>) -> Data:
  KE(kd, s, Cd.Step.ret(v, fs), rw(v, fs))

def kr.trans(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, p: KR(kd, a, b), q: KR(kd, b, c)) -> KR(kd, a, c):
  (+i, e) = p
  (+j, g) = q
  (Nat.add(i, j), path.then(i, j, kd, a, b, 0n, c, 0n, e, g))

def kr.refl(-kd: List<&2, Cd.Def>, -a: Cd.Step) -> KR(kd, a, a):
  (0n, {==})

def kr.of1(-kd: List<&2, Cd.Def>, -a: Cd.Step, -b: Cd.Step, p: KR1(kd, a, b)) -> KR(kd, a, b):
  (j, e) = p
  (1n+j, e)

# a step or more, then the rest
def kr.trans1(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, p: KR1(kd, a, b), q: KR(kd, b, c)) -> KR1(kd, a, c):
  (+i, e) = p
  (+j, g) = q
  (Nat.add(i, j), path.then(1n+i, j, kd, a, b, 0n, c, 0n, e, g))

def kp.trans(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, +w: Nat, +v: Nat, p: KP(kd, a, b, w), q: KP(kd, b, c, v)) -> KP(kd, a, c, Nat.max(v, w)):
  (+i, e) = p
  (+j, g) = q
  (Nat.add(i, j), path.then(i, j, kd, a, b, w, c, v, e, g))

def ke.trans(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, +w: Nat, +v: Nat, p: KE(kd, a, b, w), q: KP(kd, b, c, v)) -> KE(kd, a, c, Nat.max(v, w)):
  (+i, e) = p
  (+j, g) = q
  (Nat.add(i, j), path.then(1n+i, j, kd, a, b, w, c, v, e, g))

def kp.ke(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, +w: Nat, +v: Nat, p: KP(kd, a, b, w), q: KE(kd, b, c, v)) -> KE(kd, a, c, Nat.max(v, w)):
  (+i, e) = p
  (+j, g) = q
  (Nat.add(i, j), (%add_succ(i, j) : {path(_, kd, a) == At{c, Nat.max(v, w)} : At}; path.then(i, 1n+j, kd, a, b, w, c, v, e, g) : {path(1n+Nat.add(i, j), kd, a) == At{c, Nat.max(v, w)} : At}))

# no step
def kr.at(-kd: List<&2, Cd.Def>, -a: Cd.Step, -b: Cd.Step, e: {a == b : Cd.Step}) -> KR(kd, a, b):
  (0n, Equal.cong(Cd.Step, At, z => At{z, 0n}, a, b, e))

def ke.kp(-kd: List<&2, Cd.Def>, -a: Cd.Step, -b: Cd.Step, -w: Nat, p: KE(kd, a, b, w)) -> KP(kd, a, b, w):
  (j, e) = p
  (1n+j, e)

# a path to the end of a block, after one to its start
def ke.pre(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, +w: Nat, p: KR(kd, a, b), q: KE(kd, b, c, w)) -> KE(kd, a, c, w):
  (+i, e) = p
  (+j, g) = q
  (Nat.add(i, j),
    (%add_succ(i, j) : {path(_, kd, a) == At{c, w} : At};
      (%max.zero(w) : {path(Nat.add(i, 1n+j), kd, a) == At{c, _} : At};
        path.then(i, 1n+j, kd, a, b, 0n, c, w, e, g) : {path(Nat.add(i, 1n+j), kd, a) == At{c, w} : At})
      : {path(1n+Nat.add(i, j), kd, a) == At{c, w} : At}))

# the same for some number of words
def KX(-kd: List<&2, Cd.Def>, -s: Cd.Step, -t: Cd.Step) -> Data:
  Sigma<&2, &2, Nat, w => KE(kd, s, t, w)>

def KY(-kd: List<&2, Cd.Def>, -s: Cd.Step, -t: Cd.Step) -> Data:
  Sigma<&2, &2, Nat, w => KP(kd, s, t, w)>

def ke.ky(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, +w: Nat, p: KE(kd, a, b, w), q: KY(kd, b, c)) -> KY(kd, a, c):
  (+v, k) = q
  (Nat.max(v, w), kp.trans(kd, a, b, c, w, v, ke.kp(kd, a, b, w, p), k))

def kx.pre(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, p: KR(kd, a, b), q: KX(kd, b, c)) -> KX(kd, a, c):
  (+w, k) = q
  (w, ke.pre(kd, a, b, c, w, p, k))

def kx.trans(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, p: KX(kd, a, b), q: KX(kd, b, c)) -> KX(kd, a, c):
  (+w, k) = p
  (+v, l) = q
  (Nat.max(v, w), ke.trans(kd, a, b, c, w, v, k, ke.kp(kd, b, c, v, l)))

# some steps, then a step or more
def kr.trans2(+kd: List<&2, Cd.Def>, +a: Cd.Step, -b: Cd.Step, -c: Cd.Step, p: KR(kd, a, b), q: KR1(kd, b, c)) -> KR1(kd, a, c):
  ke.pre(kd, a, b, c, 0n, p, q)

def ke.eq(-kd: List<&2, Cd.Def>, -a: Cd.Step, -b: Cd.Step, -c: Cd.Step, -w: Nat, e: {b == c : Cd.Step}, p: KE(kd, a, b, w)) -> KE(kd, a, c, w):
  %e : KE(kd, a, _, w)
  p

# The machine's own run
# ---------------------

def at.add.step(w: Maybe<&2, Nat>, p: At) -> {At.step(p) == At.step(At.add(w, p)) : Cd.Step}:
  match w p:
    case None{} _:
      {==}
    case Some{_} At{_, _}:
      {==}

def path.run(n: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step) -> {At.step(path(n, kd, s)) == Cd.State.run(n, kd, s) : Cd.Step}:
  match n s:
    case 0n _:
      {==}
    case 1n+ +p Cd.Step.next{+t}:
      %at.add.step(Sp.State.words(kd, t), path(p, kd, Cd.State.step(kd, t))) : {_ == Cd.State.run(p, kd, Cd.State.step(kd, t)) : Cd.Step}
      path.run(p, kd, Cd.State.step(kd, t))
    case 1n+_ Cd.Step.done{_}:
      {==}
    case 1n+_ Cd.Step.stuck{}:
      {==}
    case 1n+_ Cd.Step.wrong{}:
      {==}

# a path is a run
def run.of(+n: Nat, +kd: List<&2, Cd.Def>, +s: Cd.Step, -t: Cd.Step, -w: Nat, e: {path(n, kd, s) == At{t, w} : At}) -> {Cd.State.run(n, kd, s) == t : Cd.Step}:
  %path.run(n, kd, s) : {_ == t : Cd.Step}
  Equal.cong(At, Cd.Step, p => At.step(p), path(n, kd, s), At{t, w}, e)

def run_done(b: Nat, +kd: List<&2, Cd.Def>, +v: Cd.Val) -> {Cd.State.run(b, kd, Cd.Step.done{v}) == Cd.Step.done{v} : Cd.Step}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def run_stuck(b: Nat, +kd: List<&2, Cd.Def>) -> {Cd.State.run(b, kd, Cd.Step.stuck{}) == Cd.Step.stuck{} : Cd.Step}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def run_wrong(b: Nat, +kd: List<&2, Cd.Def>) -> {Cd.State.run(b, kd, Cd.Step.wrong{}) == Cd.Step.wrong{} : Cd.Step}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def run_add(a: Nat, +b: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step) -> {Cd.State.run(Nat.add(a, b), kd, s) == Cd.State.run(b, kd, Cd.State.run(a, kd, s)) : Cd.Step}:
  match a s:
    case 0n _:
      {==}
    case 1n+p Cd.Step.next{+t}:
      run_add(p, b, kd, Cd.State.step(kd, t))
    case 1n+p Cd.Step.done{+v}:
      Equal.sym(Cd.Step, Cd.State.run(b, kd, Cd.Step.done{v}), Cd.Step.done{v}, run_done(b, kd, v))
    case 1n+p Cd.Step.stuck{}:
      Equal.sym(Cd.Step, Cd.State.run(b, kd, Cd.Step.stuck{}), Cd.Step.stuck{}, run_stuck(b, kd))
    case 1n+p Cd.Step.wrong{}:
      Equal.sym(Cd.Step, Cd.State.run(b, kd, Cd.Step.wrong{}), Cd.Step.wrong{}, run_wrong(b, kd))

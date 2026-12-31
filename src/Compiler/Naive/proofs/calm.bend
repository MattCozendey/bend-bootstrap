# Naive: stretches of a run where a frame that waits stays
# ========================================================
#
# calm: in the first n steps no frame gets a value. A path that holds no words is calm (stays.kr): at the end of a block over a frame the machine holds some.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/proofs/fate.bend as F
import ../spec.bend as Sp
import ./kit.bend as K

def MF() -> Data:
  Maybe<&2, List<&2, Cd.Frame>>

def Frames.are_none(fs: List<&2, Cd.Frame>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# the instruction can give a value to the first frame, and there is one
def is_nilv(v: Maybe<&2, Cd.Val>) -> Bool:
  match v:
    case Some{Cd.Val.nil{}}:
      True{}
    case _:
      False{}

# an apply gives its function to the frame only when there is no argument
def State.pops(+kd: List<&2, Cd.Def>, t: Cd.State) -> Bool:
  match t:
    case Cd.State{c, +e, fs}:
      match c:
        case Cd.Code.ret{_}:
          Bool.not(Frames.are_none(fs))
        case Cd.Code.lit{v}:
          Bool.not(F.is_pair(v)) && Bool.not(Frames.are_none(fs))
        case Cd.Code.eval{_}:
          Bool.not(Frames.are_none(fs))
        case Cd.Code.apply{_, _, p}:
          is_nilv(Cd.Atom.val(kd, e, p)) && Bool.not(Frames.are_none(fs))
        case Cd.Code.min{_, _}:
          Bool.not(Frames.are_none(fs))
        case _:
          False{}

# no frame gets a value in the first n steps
def calm(n: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step) -> Bool:
  match n s:
    case 1n+(+m) Cd.Step.next{+t}:
      Bool.not(State.pops(kd, t)) && calm(m, kd, Cd.State.step(kd, t))
    case _ _:
      True{}

# s goes to t, and no frame gets a value on the way
def Stays(-kd: List<&2, Cd.Def>, -s: Cd.Step, -t: Cd.Step) -> Data:
  Sigma<&2, &2, Nat, j => K.P2({calm(j, kd, s) == True{} : Bool}, {Cd.State.run(j, kd, s) == t : Cd.Step})>

# the same, but for the last step. fs: the frames before it
def Last(-kd: List<&2, Cd.Def>, -s: Cd.Step, -t: Cd.Step, -fs: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Nat, j => K.P2({calm(j, kd, s) == True{} : Bool}, K.P2({K.Step.after(kd, Cd.State.run(j, kd, s)) == Some{fs} : Maybe<&2, List<&2, Cd.Frame>>}, {Cd.State.run(1n+j, kd, s) == t : Cd.Step}))>

def At.words(p: K.At) -> Nat:
  match p:
    case K.At{_, w}:
      w

def is_zero(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

def words.or(w: Maybe<&2, Nat>) -> Nat:
  match w:
    case Some{n}:
      n
    case None{}:
      0n

def max.no(-X: Type, m: Nat, -p: Nat, e: {Nat.max(m, 1n+p) == 0n : Nat}) -> X:
  match m:
    case 0n:
      K.ft(X, Equal.cong(Nat, Bool, z => Bool.not(is_zero(z)), 1n+p, 0n, e))
    case 1n+(+q):
      K.ft(X, Equal.cong(Nat, Bool, z => Bool.not(is_zero(z)), 1n+Nat.max(q, p), 0n, e))

def add.zero.l(+m: Nat, n: Nat, e: {Nat.max(m, n) == 0n : Nat}) -> {is_zero(n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      max.no({is_zero(1n+p) == True{} : Bool}, m, p, e)

def max.zero.l(m: Nat, n: Nat, e: {Nat.max(m, n) == 0n : Nat}) -> {m == 0n : Nat}:
  match m n:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      e
    case 1n+(+p) 1n+(+q):
      K.ft({1n+p == 0n : Nat}, Equal.cong(Nat, Bool, z => Bool.not(is_zero(z)), 1n+Nat.max(p, q), 0n, e))

# the words of a state, when none are held from it on
def zero.now(w: Maybe<&2, Nat>, p: K.At, e: {At.words(K.At.add(w, p)) == 0n : Nat}) -> {is_zero(words.or(w)) == True{} : Bool}:
  match w p:
    case None{} _:
      {==}
    case Some{+n} K.At{_, +v}:
      add.zero.l(v, n, e)

def zero.next(w: Maybe<&2, Nat>, p: K.At, e: {At.words(K.At.add(w, p)) == 0n : Nat}) -> {At.words(p) == 0n : Nat}:
  match w p:
    case None{} _:
      e
    case Some{+n} K.At{_, +v}:
      max.zero.l(v, n, e)

def none.of(a: Nat, fs: List<&2, Cd.Frame>, e: {is_zero(Nat.add(a, Sp.Frames.words(fs))) == True{} : Bool}) -> {Bool.not(Bool.not(Frames.are_none(fs))) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{Cd.Frame{+f, +vs}, +rest}:
      +x = {1n+Nat.add(Sp.Val.words(vs, True{}), Sp.Frames.words(rest)) : Nat}
      K.ff({Bool.not(Bool.not(Frames.are_none(Con{Cd.Frame{f, vs}, rest}))) == True{} : Bool}, (%K.add_succ(a, x) : {is_zero(_) == True{} : Bool}; e))

# an end of a block with no words has no frames
def not.and(a: Bool, -b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {Bool.not(a && b) == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def calm.at(t: Cd.State, +kd: List<&2, Cd.Def>, e: {is_zero(words.or(Sp.State.words(kd, t))) == True{} : Bool}) -> {Bool.not(State.pops(kd, t)) == True{} : Bool}:
  match t:
    case Cd.State{Cd.Code.ret{+a}, +en, +fs}:
      none.of(Sp.Maybe.words(Cd.Atom.val(kd, en, a)), fs, e)
    case Cd.State{Cd.Code.lit{+v}, _, +fs}:
      not.and(Bool.not(F.is_pair(v)), Bool.not(Frames.are_none(fs)), none.of(Sp.Val.words(v, False{}), fs, e))
    case Cd.State{Cd.Code.eval{+a}, +en, +fs}:
      none.of(Sp.Maybe.words(Cd.Atom.val(kd, en, a)), fs, e)
    case Cd.State{Cd.Code.apply{_, +f, +p}, +en, +fs}:
      not.and(is_nilv(Cd.Atom.val(kd, en, p)), Bool.not(Frames.are_none(fs)), none.of(Nat.add(Sp.Maybe.words(Cd.Atom.val(kd, en, f)), Sp.Maybe.words(Cd.Atom.val(kd, en, p))), fs, e))
    case Cd.State{Cd.Code.min{+a, +b}, +en, +fs}:
      none.of(Nat.add(Sp.Maybe.words(Cd.Atom.val(kd, en, a)), Sp.Maybe.words(Cd.Atom.val(kd, en, b))), fs, e)
    case Cd.State{Cd.Code.app{_, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.call{_, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.jump{_}, _, _}:
      {==}
    case Cd.State{Cd.Code.push{_, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.tup{_, _, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.con{_, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.clo{_, _, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.exp{_, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.pap{_, _, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.open{_, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.split{_, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.unpair{_, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.data{_, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.mat{_, _, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.case{_, _, _, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.rfl{_, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.cut{_, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.more{_, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.stuck{}, _, _}:
      {==}

def both(a: Bool, b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {(a && b) == True{} : Bool}:
  match a:
    case True{}:
      g
    case False{}:
      h

def both.l(a: Bool, -b: Bool, h: {(a && b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def both.r(a: Bool, -b: Bool, h: {(a && b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b == True{} : Bool}, h)

# FACT: a path with no words is calm
def calm.path(j: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +e: {At.words(K.path(j, kd, s)) == 0n : Nat}) -> {calm(j, kd, s) == True{} : Bool}:
  match j s:
    case 0n _:
      {==}
    case 1n+(+m) Cd.Step.next{+t}:
      +p = K.path(m, kd, Cd.State.step(kd, t))
      both(Bool.not(State.pops(kd, t)), calm(m, kd, Cd.State.step(kd, t)), calm.at(t, kd, zero.now(Sp.State.words(kd, t), p, e)), calm.path(m, kd, Cd.State.step(kd, t), zero.next(Sp.State.words(kd, t), p, e)))
    case 1n+_ Cd.Step.done{_}:
      {==}
    case 1n+_ Cd.Step.stuck{}:
      {==}
    case 1n+_ Cd.Step.wrong{}:
      {==}

def calm.done(j: Nat, -kd: List<&2, Cd.Def>, -v: Cd.Val) -> {calm(j, kd, Cd.Step.done{v}) == True{} : Bool}:
  match j:
    case 0n:
      {==}
    case 1n+_:
      {==}

def calm.stuck(j: Nat, -kd: List<&2, Cd.Def>) -> {calm(j, kd, Cd.Step.stuck{}) == True{} : Bool}:
  match j:
    case 0n:
      {==}
    case 1n+_:
      {==}

def calm.wrong(j: Nat, -kd: List<&2, Cd.Def>) -> {calm(j, kd, Cd.Step.wrong{}) == True{} : Bool}:
  match j:
    case 0n:
      {==}
    case 1n+_:
      {==}

# one stretch after the other
def calm.add(i: Nat, +j: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +h: {calm(i, kd, s) == True{} : Bool}, g: {calm(j, kd, Cd.State.run(i, kd, s)) == True{} : Bool}) -> {calm(Nat.add(i, j), kd, s) == True{} : Bool}:
  match i s:
    case 0n _:
      g
    case 1n+(+p) Cd.Step.next{+t}:
      +u = Cd.State.step(kd, t)
      both(Bool.not(State.pops(kd, t)), calm(Nat.add(p, j), kd, u), both.l(Bool.not(State.pops(kd, t)), calm(p, kd, u), h), calm.add(p, j, kd, u, both.r(Bool.not(State.pops(kd, t)), calm(p, kd, u), h), g))
    case 1n+_ Cd.Step.done{_}:
      {==}
    case 1n+_ Cd.Step.stuck{}:
      {==}
    case 1n+_ Cd.Step.wrong{}:
      {==}

def stays.kr(+kd: List<&2, Cd.Def>, +s: Cd.Step, -t: Cd.Step, h: K.KR(kd, s, t)) -> Stays(kd, s, t):
  (+j, +e) = h
  (j, (calm.path(j, kd, s, Equal.cong(K.At, Nat, z => At.words(z), K.path(j, kd, s), K.At{t, 0n}, e)), K.run.of(j, kd, s, t, 0n, e)))

def stays.trans(+kd: List<&2, Cd.Def>, +a: Cd.Step, +b: Cd.Step, -c: Cd.Step, h: Stays(kd, a, b), g: Stays(kd, b, c)) -> Stays(kd, a, c):
  (+i, (h1, +e)) = h
  (+j, (g1, e2)) = g
  (Nat.add(i, j), (calm.add(i, j, kd, a, h1, (%Equal.sym(Cd.Step, Cd.State.run(i, kd, a), b, e) : {calm(j, kd, _) == True{} : Bool}; g1)),
    (%Equal.sym(Cd.Step, Cd.State.run(Nat.add(i, j), kd, a), Cd.State.run(j, kd, Cd.State.run(i, kd, a)), K.run_add(i, j, kd, a)) : {_ == c : Cd.Step};
      (%Equal.sym(Cd.Step, Cd.State.run(i, kd, a), b, e) : {Cd.State.run(j, kd, _) == c : Cd.Step}; e2))))

def last.trans(+kd: List<&2, Cd.Def>, +a: Cd.Step, +b: Cd.Step, -c: Cd.Step, -fs: List<&2, Cd.Frame>, h: Stays(kd, a, b), g: Last(kd, b, c, fs)) -> Last(kd, a, c, fs):
  (+i, (h1, +e)) = h
  (+j, (g1, (g2, e2))) = g
  (Nat.add(i, j), (calm.add(i, j, kd, a, h1, (%Equal.sym(Cd.Step, Cd.State.run(i, kd, a), b, e) : {calm(j, kd, _) == True{} : Bool}; g1)),
    ((%Equal.sym(Cd.Step, Cd.State.run(Nat.add(i, j), kd, a), Cd.State.run(j, kd, Cd.State.run(i, kd, a)), K.run_add(i, j, kd, a)) : {K.Step.after(kd, _) == Some{fs} : MF()};
      (%Equal.sym(Cd.Step, Cd.State.run(i, kd, a), b, e) : {K.Step.after(kd, Cd.State.run(j, kd, _)) == Some{fs} : MF()}; g2)),
    (%K.add_succ(i, j) : {Cd.State.run(_, kd, a) == c : Cd.Step};
      (%Equal.sym(Cd.Step, Cd.State.run(Nat.add(i, 1n+j), kd, a), Cd.State.run(1n+j, kd, Cd.State.run(i, kd, a)), K.run_add(i, 1n+j, kd, a)) : {_ == c : Cd.Step};
        (%Equal.sym(Cd.Step, Cd.State.run(i, kd, a), b, e) : {Cd.State.run(1n+j, kd, _) == c : Cd.Step}; e2))))))

def last.cons(+kd: List<&2, Cd.Def>, +t: Cd.State, -fs: List<&2, Cd.Frame>, z: {is_zero(words.or(Sp.State.words(kd, t))) == True{} : Bool}, r: Last(kd, Cd.State.step(kd, t), Cd.Step.stuck{}, fs)) -> Last(kd, Cd.Step.next{t}, Cd.Step.stuck{}, fs):
  (+j, (h1, (h2, h3))) = r
  (1n+j, (both(Bool.not(State.pops(kd, t)), calm(j, kd, Cd.State.step(kd, t)), calm.at(t, kd, z), h1), (h2, h3)))

def last.next(u: Cd.Step, +m: Nat, +kd: List<&2, Cd.Def>, +t: Cd.State, +fs: List<&2, Cd.Frame>, +eu: {Cd.State.step(kd, t) == u : Cd.Step}, z: {is_zero(words.or(Sp.State.words(kd, t))) == True{} : Bool}, h: {K.halt.of(u, K.State.after(kd, t), K.halt(m, kd, Cd.State.step(kd, t))) == Some{fs} : MF()},
  ih: {K.halt(m, kd, Cd.State.step(kd, t)) == Some{fs} : MF()} -> Last(kd, Cd.State.step(kd, t), Cd.Step.stuck{}, fs)) -> Last(kd, Cd.Step.next{t}, Cd.Step.stuck{}, fs):
  match u:
    case Cd.Step.stuck{}:
      (0n, ({==}, (h, eu)))
    case Cd.Step.next{_}:
      last.cons(kd, t, fs, z, ih(h))
    case Cd.Step.done{_}:
      last.cons(kd, t, fs, z, ih(h))
    case Cd.Step.wrong{}:
      last.cons(kd, t, fs, z, ih(h))

# a run that gets stuck with no words
def last.halt(j: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +fs: List<&2, Cd.Frame>, +e: {At.words(K.path(j, kd, s)) == 0n : Nat}, h: {K.halt(j, kd, s) == Some{fs} : MF()}) -> Last(kd, s, Cd.Step.stuck{}, fs):
  match j s:
    case 0n _:
      K.halt.no(Last(kd, s, Cd.Step.stuck{}, fs), fs, h)
    case 1n+(+m) Cd.Step.next{+t}:
      last.next(Cd.State.step(kd, t), m, kd, t, fs, {==}, zero.now(Sp.State.words(kd, t), K.path(m, kd, Cd.State.step(kd, t)), e), h, h2 => last.halt(m, kd, Cd.State.step(kd, t), fs, zero.next(Sp.State.words(kd, t), K.path(m, kd, Cd.State.step(kd, t)), e), h2))
    case 1n+_ Cd.Step.done{_}:
      K.halt.no(Last(kd, s, Cd.Step.stuck{}, fs), fs, h)
    case 1n+_ Cd.Step.stuck{}:
      K.halt.no(Last(kd, s, Cd.Step.stuck{}, fs), fs, h)
    case 1n+_ Cd.Step.wrong{}:
      K.halt.no(Last(kd, s, Cd.Step.stuck{}, fs), fs, h)

# a step or more
def Goes(-kd: List<&2, Cd.Def>, -s: Cd.Step, -t: Cd.Step) -> Data:
  Sigma<&2, &2, Nat, j => K.P2({calm(1n+j, kd, s) == True{} : Bool}, {Cd.State.run(1n+j, kd, s) == t : Cd.Step})>

def goes.kr(+kd: List<&2, Cd.Def>, +s: Cd.Step, -t: Cd.Step, h: K.KR1(kd, s, t)) -> Goes(kd, s, t):
  (+j, +e) = h
  (j, (calm.path(1n+j, kd, s, Equal.cong(K.At, Nat, z => At.words(z), K.path(1n+j, kd, s), K.At{t, 0n}, e)), K.run.of(1n+j, kd, s, t, 0n, e)))

def goes.stays(-kd: List<&2, Cd.Def>, -s: Cd.Step, -t: Cd.Step, h: Goes(kd, s, t)) -> Stays(kd, s, t):
  (+j, h1) = h
  (1n+j, h1)

def goes.trans(+kd: List<&2, Cd.Def>, +a: Cd.Step, +b: Cd.Step, -c: Cd.Step, h: Goes(kd, a, b), g: Stays(kd, b, c)) -> Goes(kd, a, c):
  (+i, (h1, +e)) = h
  (+j, (g1, e2)) = g
  (Nat.add(i, j), (calm.add(1n+i, j, kd, a, h1, (%Equal.sym(Cd.Step, Cd.State.run(1n+i, kd, a), b, e) : {calm(j, kd, _) == True{} : Bool}; g1)),
    (%Equal.sym(Cd.Step, Cd.State.run(Nat.add(1n+i, j), kd, a), Cd.State.run(j, kd, Cd.State.run(1n+i, kd, a)), K.run_add(1n+i, j, kd, a)) : {_ == c : Cd.Step};
      (%Equal.sym(Cd.Step, Cd.State.run(1n+i, kd, a), b, e) : {Cd.State.run(j, kd, _) == c : Cd.Step}; e2))))

# s ends its block with the value v, over the frames fs
def Kv(-kd: List<&2, Cd.Def>, -s: Cd.Step, -v: Cd.Val, -fs: List<&2, Cd.Frame>) -> Data:
  K.P2(K.KV(kd, s, v, fs), Last(kd, s, Cd.Step.ret(v, fs), fs))

def kv.path(-kd: List<&2, Cd.Def>, -s: Cd.Step, -v: Cd.Val, -fs: List<&2, Cd.Frame>, h: Kv(kd, s, v, fs)) -> K.KV(kd, s, v, fs):
  (a, _) = h
  a

def kv.last(-kd: List<&2, Cd.Def>, -s: Cd.Step, -v: Cd.Val, -fs: List<&2, Cd.Frame>, h: Kv(kd, s, v, fs)) -> Last(kd, s, Cd.Step.ret(v, fs), fs):
  (_, b) = h
  b

def kv.pre(+kd: List<&2, Cd.Def>, +a: Cd.Step, +b: Cd.Step, +v: Cd.Val, +fs: List<&2, Cd.Frame>, +p: K.KR(kd, a, b), q: Kv(kd, b, v, fs)) -> Kv(kd, a, v, fs):
  (x, y) = q
  (K.ke.pre(kd, a, b, Cd.Step.ret(v, fs), K.rw(v, fs), p, x), last.trans(kd, a, b, Cd.Step.ret(v, fs), fs, stays.kr(kd, a, b, p), y))

def last.kh(+kd: List<&2, Cd.Def>, +s: Cd.Step, +fs: List<&2, Cd.Frame>, h: K.KH(kd, s, fs)) -> Last(kd, s, Cd.Step.stuck{}, fs):
  (+j, (e, g)) = h
  last.halt(j, kd, s, fs, Equal.cong(K.At, Nat, z => At.words(z), K.path(j, kd, s), K.At{Cd.Step.stuck{}, 0n}, e), g)

def stays.goes(+kd: List<&2, Cd.Def>, +a: Cd.Step, +b: Cd.Step, -c: Cd.Step, h: Stays(kd, a, b), g: Goes(kd, b, c)) -> Goes(kd, a, c):
  (+i, (h1, +e)) = h
  (+j, (g1, e2)) = g
  (Nat.add(i, j), (%K.add_succ(i, j) : K.P2({calm(_, kd, a) == True{} : Bool}, {Cd.State.run(_, kd, a) == c : Cd.Step});
    (calm.add(i, 1n+j, kd, a, h1, (%Equal.sym(Cd.Step, Cd.State.run(i, kd, a), b, e) : {calm(1n+j, kd, _) == True{} : Bool}; g1)),
      (%Equal.sym(Cd.Step, Cd.State.run(Nat.add(i, 1n+j), kd, a), Cd.State.run(1n+j, kd, Cd.State.run(i, kd, a)), K.run_add(i, 1n+j, kd, a)) : {_ == c : Cd.Step};
        (%Equal.sym(Cd.Step, Cd.State.run(i, kd, a), b, e) : {Cd.State.run(1n+j, kd, _) == c : Cd.Step}; e2)))))

# A frame that waits stays
# ------------------------

def pops.nil(v: Maybe<&2, Cd.Val>, h: {Bool.not(is_nilv(v) && True{}) == True{} : Bool}) -> {F.some.nilv(v) == False{} : Bool}:
  match v:
    case Some{Cd.Val.nil{}}:
      K.ff({F.some.nilv(Some{Cd.Val.nil{}}) == False{} : Bool}, h)
    case Some{Cd.Val.con{_, _}}:
      {==}
    case Some{Cd.Val.lab{_}}:
      {==}
    case Some{Cd.Val.rfl{}}:
      {==}
    case Some{Cd.Val.opq{}}:
      {==}
    case Some{Cd.Val.tup{_, _, _}}:
      {==}
    case Some{Cd.Val.fun{_, _, _}}:
      {==}
    case Some{Cd.Val.exp{_, _}}:
      {==}
    case Some{Cd.Val.pap{_, _, _}}:
      {==}
    case None{}:
      {==}

def pops.lit(b: Bool, h: {Bool.not(Bool.not(b) && True{}) == True{} : Bool}) -> {Bool.not(b) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({True{} == False{} : Bool}, h)

# the instruction gives no value to the frame g
def gives.no(c: Cd.Code, +kd: List<&2, Cd.Def>, +e: Cd.Val, -g: Cd.Frame, -fs: List<&2, Cd.Frame>, h: {Bool.not(State.pops(kd, Cd.State{c, e, Con{g, fs}})) == True{} : Bool}) -> {F.Code.gives(kd, e, c) == False{} : Bool}:
  match c:
    case Cd.Code.ret{+a}:
      K.ff({F.Code.gives(kd, e, Cd.Code.ret{a}) == False{} : Bool}, h)
    case Cd.Code.lit{+a}:
      pops.lit(F.is_pair(a), h)
    case Cd.Code.eval{+a}:
      K.ff({F.Code.gives(kd, e, Cd.Code.eval{a}) == False{} : Bool}, h)
    case Cd.Code.min{+a, +b}:
      K.ff({F.Code.gives(kd, e, Cd.Code.min{a, b}) == False{} : Bool}, h)
    case Cd.Code.apply{+t, +f, +p}:
      pops.nil(Cd.Atom.val(kd, e, p), h)
    case Cd.Code.app{_, _, _}:
      {==}
    case Cd.Code.call{_, _}:
      {==}
    case Cd.Code.jump{_}:
      {==}
    case Cd.Code.push{_, _, _}:
      {==}
    case Cd.Code.tup{_, _, _, _}:
      {==}
    case Cd.Code.con{_, _, _}:
      {==}
    case Cd.Code.clo{_, _, _, _}:
      {==}
    case Cd.Code.exp{_, _, _}:
      {==}
    case Cd.Code.pap{_, _, _, _}:
      {==}
    case Cd.Code.open{_, _}:
      {==}
    case Cd.Code.split{_, _, _}:
      {==}
    case Cd.Code.unpair{_, _}:
      {==}
    case Cd.Code.data{_, _}:
      {==}
    case Cd.Code.mat{_, _, _, _}:
      {==}
    case Cd.Code.case{_, _, _, _, _}:
      {==}
    case Cd.Code.rfl{_, _}:
      {==}
    case Cd.Code.cut{_, _}:
      {==}
    case Cd.Code.more{_, _, _}:
      {==}
    case Cd.Code.stuck{}:
      {==}

# u is a state where f still waits over rest, or the end of the run
type Keep<-u: Cd.Step, -f: Cd.Frame, -rest: List<&2, Cd.Frame>> is Data:
  Keep.on{c: Cd.Code, e: Cd.Val, top: List<&2, Cd.Frame>, q: {u == F.On(c, e, top, f, rest) : Cd.Step}}
  Keep.stuck{q: {u == Cd.Step.stuck{} : Cd.Step}}
  Keep.wrong{q: {u == Cd.Step.wrong{} : Cd.Step}}

def Kept(-kd: List<&2, Cd.Def>, -j: Nat, -s: Cd.Step, -f: Cd.Frame, -rest: List<&2, Cd.Frame>) -> Data:
  Keep<Cd.State.run(j, kd, s), f, rest>

def keep.eq(-kd: List<&2, Cd.Def>, -j: Nat, -s: Cd.Step, -t: Cd.Step, -f: Cd.Frame, -rest: List<&2, Cd.Frame>, e: {s == t : Cd.Step}, r: Kept(kd, j, t, f, rest)) -> Kept(kd, j, s, f, rest):
  %Equal.sym(Cd.Step, s, t, e) : Kept(kd, j, _, f, rest)
  r

def More(+kd: List<&2, Cd.Def>, +j: Nat, +f: Cd.Frame, +rest: List<&2, Cd.Frame>) -> Type:
  @+c: Cd.Code -> @+e: Cd.Val -> @+top: List<&2, Cd.Frame> -> @h: {calm(j, kd, F.On(c, e, top, f, rest)) == True{} : Bool} -> Kept(kd, j, F.On(c, e, top, f, rest), f, rest)

def keep.ret(top: List<&2, Cd.Frame>, -s: Cd.Step, +v: Cd.Val, +c: Cd.Code, +e: Cd.Val, +kd: List<&2, Cd.Def>, +j: Nat, +f: Cd.Frame, +rest: List<&2, Cd.Frame>,
  h: {Bool.not(State.pops(kd, Cd.State{c, e, List.append(&2, Cd.Frame, top, Con{f, rest})})) == True{} : Bool}, hj: {calm(j, kd, s) == True{} : Bool}, +q: {s == Cd.Step.ret(v, List.append(&2, Cd.Frame, top, Con{f, rest})) : Cd.Step}, z: {F.Code.gives(kd, e, c) == True{} : Bool}, ih: More(kd, j, f, rest)) -> Kept(kd, j, s, f, rest):
  match top:
    case Nil{}:
      K.ff(Kept(kd, j, s, f, rest), Equal.trans(Bool, False{}, F.Code.gives(kd, e, c), True{}, Equal.sym(Bool, F.Code.gives(kd, e, c), False{}, gives.no(c, kd, e, f, rest, h)), z))
    case Con{Cd.Frame{+a, +b}, +more}:
      keep.eq(kd, j, s, F.On(a, Cd.Val.snoc(b, v), more, f, rest), f, rest, q, ih(a, Cd.Val.snoc(b, v), more, (%q : {calm(j, kd, _) == True{} : Bool}; hj)))

def keep.of(+top: List<&2, Cd.Frame>, +s: Cd.Step, +c: Cd.Code, +e: Cd.Val, +kd: List<&2, Cd.Def>, +j: Nat, +f: Cd.Frame, +rest: List<&2, Cd.Frame>,
  h: {Bool.not(State.pops(kd, Cd.State{c, e, List.append(&2, Cd.Frame, top, Con{f, rest})})) == True{} : Bool}, hj: {calm(j, kd, s) == True{} : Bool}, m: F.Move<s, List.append(&2, Cd.Frame, top, Con{f, rest}), F.Code.gives(kd, e, c)>, ih: More(kd, j, f, rest)) -> Kept(kd, j, s, f, rest):
  match m:
    case F.Move.on{+c2, +e2, +gs, +q}:
      +q2 = {(%F.app.app(gs, top, Con{f, rest}) : {s == Cd.Step.next{Cd.State{c2, e2, _}} : Cd.Step}; q) : {s == F.On(c2, e2, List.append(&2, Cd.Frame, gs, top), f, rest) : Cd.Step}}
      keep.eq(kd, j, s, F.On(c2, e2, List.append(&2, Cd.Frame, gs, top), f, rest), f, rest, q2, ih(c2, e2, List.append(&2, Cd.Frame, gs, top), (%q2 : {calm(j, kd, _) == True{} : Bool}; hj)))
    case F.Move.ret{+v, +q, z}:
      keep.ret(top, s, v, c, e, kd, j, f, rest, h, hj, q, z, ih)
    case F.Move.stuck{q}:
      keep.eq(kd, j, s, Cd.Step.stuck{}, f, rest, q, Keep.stuck{F.run.stuck(j, kd)})
    case F.Move.wrong{q}:
      keep.eq(kd, j, s, Cd.Step.wrong{}, f, rest, q, Keep.wrong{F.run.wrong(j, kd)})

# FACT
def keep(j: Nat, +kd: List<&2, Cd.Def>, +f: Cd.Frame, +rest: List<&2, Cd.Frame>, +c: Cd.Code, +e: Cd.Val, +top: List<&2, Cd.Frame>, +h: {calm(j, kd, F.On(c, e, top, f, rest)) == True{} : Bool}) -> Kept(kd, j, F.On(c, e, top, f, rest), f, rest):
  match j:
    case 0n:
      Keep.on{c, e, top, {==}}
    case 1n+(+i):
      +t = {Cd.State{c, e, List.append(&2, Cd.Frame, top, Con{f, rest})} : Cd.State}
      +u = Cd.State.step(kd, t)
      keep.of(top, u, c, e, kd, i, f, rest, both.l(Bool.not(State.pops(kd, t)), calm(i, kd, u), h), both.r(Bool.not(State.pops(kd, t)), calm(i, kd, u), h), F.move(kd, c, e, List.append(&2, Cd.Frame, top, Con{f, rest})),
        +c2 => +e2 => +top2 => h2 => keep(i, kd, f, rest, c2, e2, top2, h2))

# A run that gets stuck
# ---------------------

def next.no(-X: Type, +t: Cd.State, +s: Cd.Step, e: {Cd.Step.next{t} == s : Cd.Step}, h: {F.is_next(s) == False{} : Bool}) -> X:
  K.ft(X, (%Equal.sym(Cd.Step, Cd.Step.next{t}, s, e) : {F.is_next(_) == False{} : Bool}; h))

def calm.cons(+kd: List<&2, Cd.Def>, +t: Cd.State, -fs: List<&2, Cd.Frame>, z: {Bool.not(State.pops(kd, t)) == True{} : Bool}, r: Last(kd, Cd.State.step(kd, t), Cd.Step.stuck{}, fs)) -> Last(kd, Cd.Step.next{t}, Cd.Step.stuck{}, fs):
  (+j, (h1, (h2, h3))) = r
  (1n+j, (both(Bool.not(State.pops(kd, t)), calm(j, kd, Cd.State.step(kd, t)), z, h1), (h2, h3)))

def calm.next(u: Cd.Step, +m: Nat, +kd: List<&2, Cd.Def>, +t: Cd.State, -fs: List<&2, Cd.Frame>, +eu: {Cd.State.step(kd, t) == u : Cd.Step}, z: {Bool.not(State.pops(kd, t)) == True{} : Bool}, h: {K.halt.of(u, K.State.after(kd, t), K.halt(m, kd, Cd.State.step(kd, t))) == Some{fs} : MF()},
  ih: {K.halt(m, kd, Cd.State.step(kd, t)) == Some{fs} : MF()} -> Last(kd, Cd.State.step(kd, t), Cd.Step.stuck{}, fs)) -> Last(kd, Cd.Step.next{t}, Cd.Step.stuck{}, fs):
  match u:
    case Cd.Step.stuck{}:
      (0n, ({==}, (h, eu)))
    case Cd.Step.next{_}:
      calm.cons(kd, t, fs, z, ih(h))
    case Cd.Step.done{_}:
      calm.cons(kd, t, fs, z, ih(h))
    case Cd.Step.wrong{}:
      calm.cons(kd, t, fs, z, ih(h))

# a calm run that gets stuck
def last.calm(j: Nat, i: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +fs: List<&2, Cd.Frame>, h: {K.halt(j, kd, s) == Some{fs} : MF()}, +c: {calm(i, kd, s) == True{} : Bool}, r: {Cd.State.run(i, kd, s) == Cd.Step.stuck{} : Cd.Step}) -> Last(kd, s, Cd.Step.stuck{}, fs):
  match j i s:
    case 0n _ _:
      K.halt.no(Last(kd, s, Cd.Step.stuck{}, fs), fs, h)
    case 1n+_ 0n Cd.Step.next{+t}:
      next.no(Last(kd, Cd.Step.next{t}, Cd.Step.stuck{}, fs), t, Cd.Step.stuck{}, r, {==})
    case 1n+(+m) 1n+(+p) Cd.Step.next{+t}:
      +u = Cd.State.step(kd, t)
      calm.next(u, m, kd, t, fs, {==}, both.l(Bool.not(State.pops(kd, t)), calm(p, kd, u), c), h, h2 => last.calm(m, p, kd, u, fs, h2, both.r(Bool.not(State.pops(kd, t)), calm(p, kd, u), c), r))
    case 1n+_ _ Cd.Step.done{_}:
      K.halt.no(Last(kd, s, Cd.Step.stuck{}, fs), fs, h)
    case 1n+_ _ Cd.Step.stuck{}:
      K.halt.no(Last(kd, s, Cd.Step.stuck{}, fs), fs, h)
    case 1n+_ _ Cd.Step.wrong{}:
      K.halt.no(Last(kd, s, Cd.Step.stuck{}, fs), fs, h)

# the end of a calm stretch
def calm.drop(n: Nat, +i: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +h: {calm(Nat.add(n, i), kd, s) == True{} : Bool}) -> {calm(i, kd, Cd.State.run(n, kd, s)) == True{} : Bool}:
  match n s:
    case 0n _:
      h
    case 1n+(+p) Cd.Step.next{+t}:
      +u = Cd.State.step(kd, t)
      calm.drop(p, i, kd, u, both.r(Bool.not(State.pops(kd, t)), calm(Nat.add(p, i), kd, u), h))
    case 1n+_ Cd.Step.done{+v}:
      calm.done(i, kd, v)
    case 1n+_ Cd.Step.stuck{}:
      calm.stuck(i, kd)
    case 1n+_ Cd.Step.wrong{}:
      calm.wrong(i, kd)

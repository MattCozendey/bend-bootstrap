# The words of control that a code writes, path by path
# =====================================================
#
# ./known_control.bend, with the lists of ends of ./known_paths.bend: after a test the code goes on once for each end that says another thing of the variables js. A test also says what its variables are behind it. Of a read nothing is asked. LAW code.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as G
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Link/proofs/turn_mem.bend as Tm
import ./bulk_slide.bend as Bs
import ./together.bend as T
import ./run.bend as R
import ./known.bend as Kn
import ./known_facts.bend as Kf
import ./known_law.bend as Kl
import ./known_mine.bend as Km
import ./lets.bend as Le
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/u32.bend as U
import ./boots_given.bend as Bv
import ./known_control.bend as Kc
import ./known_paths.bend as Kp
import ./known_touches.bend as Kt
import ../../../../Shared/proofs/word.bend as Wo
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/turn_border.bend as Tb

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What a test says
# ----------------

def Be(v: Kl.Vars(), +j: U32, +n: U32) -> Kl.Vars():
  Kc.Vars.meet(v, j, Kn.Fact.one{Nil{}, [n]})

def Zero.op(o: Sh.Bin, +A: Kl.Vars(), +v: Kl.Vars()) -> Kl.Vars():
  match o:
    case Sh.Bin.add{}:
      v
    case Sh.Bin.sub{}:
      v
    case Sh.Bin.mul{}:
      v
    case Sh.Bin.div{}:
      v
    case Sh.Bin.mod{}:
      v
    case Sh.Bin.and{}:
      v
    case Sh.Bin.or{}:
      A
    case Sh.Bin.xor{}:
      v
    case Sh.Bin.shl{}:
      v
    case Sh.Bin.shr{}:
      v
    case Sh.Bin.eq{}:
      v
    case Sh.Bin.ne{}:
      v
    case Sh.Bin.lt{}:
      v
    case Sh.Bin.ge{}:
      v

# the variables when the test is 0
def Zero(t: Sh.Exp, +v: Kl.Vars()) -> Kl.Vars():
  match t:
    case Sh.Exp.k{_}:
      v
    case Sh.Exp.var{+j}:
      Be(v, j, 0)
    case Sh.Exp.at{_, _}:
      v
    case Sh.Exp.op{o, +x, +y}:
      Zero.op(o, Zero(x, Zero(y, v)), v)
    case Sh.Exp.ones{_}:
      v
    case Sh.Exp.pick{_, _, _}:
      v
    case Sh.Exp.lane{}:
      v

def Eq.by(y: Sh.Exp, +x: Sh.Exp, +v: Kl.Vars()) -> Kl.Vars():
  match y:
    case Sh.Exp.k{+n}:
      Bool.pick(Kl.Vars(), U32.is_eq(n, 0), Zero(x, v), v)
    case Sh.Exp.var{_}:
      v
    case Sh.Exp.at{_, _}:
      v
    case Sh.Exp.op{_, _, _}:
      v
    case Sh.Exp.ones{_}:
      v
    case Sh.Exp.pick{_, _, _}:
      v
    case Sh.Exp.lane{}:
      v

def Eq.op(o: Sh.Bin, +A: Kl.Vars(), +v: Kl.Vars()) -> Kl.Vars():
  match o:
    case Sh.Bin.add{}:
      v
    case Sh.Bin.sub{}:
      v
    case Sh.Bin.mul{}:
      v
    case Sh.Bin.div{}:
      v
    case Sh.Bin.mod{}:
      v
    case Sh.Bin.and{}:
      v
    case Sh.Bin.or{}:
      v
    case Sh.Bin.xor{}:
      v
    case Sh.Bin.shl{}:
      v
    case Sh.Bin.shr{}:
      v
    case Sh.Bin.eq{}:
      A
    case Sh.Bin.ne{}:
      v
    case Sh.Bin.lt{}:
      v
    case Sh.Bin.ge{}:
      v

def Eqs(t: Sh.Exp, +v: Kl.Vars()) -> Kl.Vars():
  match t:
    case Sh.Exp.k{_}:
      v
    case Sh.Exp.var{_}:
      v
    case Sh.Exp.at{_, _}:
      v
    case Sh.Exp.op{o, +x, +y}:
      Eq.op(o, Eq.by(y, x, v), v)
    case Sh.Exp.ones{_}:
      v
    case Sh.Exp.pick{_, _, _}:
      v
    case Sh.Exp.lane{}:
      v

def Vars.by(yes: Bool, +t: Sh.Exp, +v: Kl.Vars()) -> Kl.Vars():
  match yes:
    case True{}:
      Kc.Refine(t, Eqs(t, v))
    case False{}:
      Zero(t, v)

def Env.by(+yes: Bool, +t: Sh.Exp, env: Kn.Env) -> Kn.Env:
  match env:
    case Kn.Env{+v, c}:
      Kn.Env{Vars.by(yes, t, v), c}

def Refs(ps: Kp.Envs(), +yes: Bool, +t: Sh.Exp) -> Kp.Envs():
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Con{Env.by(yes, t, p), Refs(rest, yes, t)}

# the ends in which the test t is yes, or not
def Arm(+ps: Kp.Envs(), +t: Sh.Exp, +yes: Bool, +nz: Kn.Side) -> Kp.Envs():
  Refs(Kp.Where(ps, t, yes, nz), yes, t)

# Twice a sum
# -----------

def Doubles(ds: Us(), +f: U32) -> Us():
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, rest}:
      Con{U32.add(f, U32.add(d, d)), Doubles(rest, f)}

def Twice.to(f: Kn.Fact, +ds: Us()) -> Kn.Fact:
  match f:
    case Kn.Fact.none{}:
      Kn.Fact.none{}
    case Kn.Fact.one{rs, Nil{}}:
      Kn.Fact.none{}
    case Kn.Fact.one{rs, Con{+f, Nil{}}}:
      Kn.Fact.one{rs, Doubles(ds, f)}
    case Kn.Fact.one{rs, Con{f, Con{_, _}}}:
      Kn.Fact.none{}

# a rule for twice the symbols is one for twice each sum of them
def Twice(f: Kn.Fact, +nz: Kn.Side) -> Kn.Fact:
  match f:
    case Kn.Fact.none{}:
      Kn.Fact.none{}
    case Kn.Fact.one{+ks, +ds}:
      Twice.to(Kn.Rules.at(Kn.Side.rules(nz), 8, ks, 0, Nil{}, 1), ds)

def Twice.by(y: Sh.Exp, +f: Kn.Fact) -> Kn.Fact:
  match y:
    case Sh.Exp.k{+n}:
      Bool.pick(Kn.Fact, U32.is_eq(n, 1), f, Kn.Fact.none{})
    case Sh.Exp.var{_}:
      Kn.Fact.none{}
    case Sh.Exp.at{_, _}:
      Kn.Fact.none{}
    case Sh.Exp.op{_, _, _}:
      Kn.Fact.none{}
    case Sh.Exp.ones{_}:
      Kn.Fact.none{}
    case Sh.Exp.pick{_, _, _}:
      Kn.Fact.none{}
    case Sh.Exp.lane{}:
      Kn.Fact.none{}

def Twice.op(o: Sh.Bin, +f: Kn.Fact) -> Kn.Fact:
  match o:
    case Sh.Bin.add{}:
      Kn.Fact.none{}
    case Sh.Bin.sub{}:
      Kn.Fact.none{}
    case Sh.Bin.mul{}:
      Kn.Fact.none{}
    case Sh.Bin.div{}:
      Kn.Fact.none{}
    case Sh.Bin.mod{}:
      Kn.Fact.none{}
    case Sh.Bin.and{}:
      Kn.Fact.none{}
    case Sh.Bin.or{}:
      Kn.Fact.none{}
    case Sh.Bin.xor{}:
      Kn.Fact.none{}
    case Sh.Bin.shl{}:
      f
    case Sh.Bin.shr{}:
      Kn.Fact.none{}
    case Sh.Bin.eq{}:
      Kn.Fact.none{}
    case Sh.Bin.ne{}:
      Kn.Fact.none{}
    case Sh.Bin.lt{}:
      Kn.Fact.none{}
    case Sh.Bin.ge{}:
      Kn.Fact.none{}

def Exp.twice(e: Sh.Exp, +env: Kn.Env, +nz: Kn.Side) -> Kn.Fact:
  match e:
    case Sh.Exp.k{_}:
      Kn.Fact.none{}
    case Sh.Exp.var{_}:
      Kn.Fact.none{}
    case Sh.Exp.at{_, _}:
      Kn.Fact.none{}
    case Sh.Exp.op{o, +x, +y}:
      Twice.op(o, Twice.by(y, Twice(Kn.Exp.known(x, env, nz), nz)))
    case Sh.Exp.ones{_}:
      Kn.Fact.none{}
    case Sh.Exp.pick{_, _, _}:
      Kn.Fact.none{}
    case Sh.Exp.lane{}:
      Kn.Fact.none{}

def Exp.known(+e: Sh.Exp, +env: Kn.Env, +nz: Kn.Side) -> Kn.Fact:
  Kn.Fact.first(Exp.twice(e, env, nz), Kn.Exp.known(e, env, nz))

def Sets(ps: Kp.Envs(), +i: U32, +e: Sh.Exp, +nz: Kn.Side) -> Kp.Envs():
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      Con{Kn.Env.set(p, i, Exp.known(e, p, nz)), Sets(rest, i, e, nz)}

# The code
# --------

def All.fair(ps: Kp.Envs(), +b: U32, +at: Sh.Exp, +nz: Kn.Side, +zs: Km.Zones()) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{+p, rest}:
      Bool.and(Km.At.fair(True{}, b, Exp.known(at, p, nz), zs), All.fair(rest, b, at, nz, zs))

# j: the number of the one switch that c may have
def Code.roads(c: Sh.Code, +k: U32, +i: U32, +ps: Kp.Envs(), +fs: List<&2, Kn.Far>, +nz: Kn.Side, +js: Us(), +j: U32, +zs: Km.Zones()) -> Kp.Ends():
  match c:
    case Sh.Code.end{}:
      Some{ps}
    case Sh.Code.set{+v, +e, +d}:
      Code.roads(d, k, i, Sets(ps, v, e, nz), fs, nz, js, j, zs)
    case Sh.Code.put{+b, +at, +e, +d}:
      Bool.pick(Kp.Ends(), U32.is_eq(b, 3), None{}, Bool.pick(Kp.Ends(), All.fair(ps, b, at, nz, zs), Code.roads(d, k, i, Kp.Puts(ps, b, at, e, fs, nz), fs, nz, js, j, zs), None{}))
    case Sh.Code.if{+t, +a, +b, +d}:
      +as = Arm(ps, t, True{}, nz)
      +bs = Arm(ps, t, False{}, nz)
      Maybe.bind(&2, Kp.Envs(), Kp.Envs(), Bool.pick(Kp.Ends(), Kp.Is.nil(as), Some{Nil{}}, Code.roads(a, k, i, as, fs, nz, js, j, zs)), +xs =>
        Maybe.bind(&2, Kp.Envs(), Kp.Envs(), Bool.pick(Kp.Ends(), Kp.Is.nil(bs), Some{Nil{}}, Code.roads(b, k, i, bs, fs, nz, js, j, zs)), ys => Code.roads(d, k, i, Kp.Merge(js, xs, ys), fs, nz, js, j, zs)))
    case Sh.Code.switch{+e, +cs, +d}:
      Bool.pick(Kp.Ends(), Kp.All.exact(ps, e, j, nz), Maybe.bind(&2, Kp.Envs(), Kp.Envs(), Code.roads(cs, j, 0, ps, fs, nz, js, j, zs), xs => Code.roads(d, k, i, xs, fs, nz, js, j, zs)), None{})
    case Sh.Code.case{+a, +rest}:
      Bool.pick(Kp.Ends(), U32.is_eq(i, k), Code.roads(a, k, i, ps, fs, nz, js, j, zs), Code.roads(rest, k, U32.inc(i), ps, fs, nz, js, j, zs))

# What a test says holds
# ----------------------

def or.up(+p: Nat, +s: Word(p), +t: Word(p), h: K.P2({s == Word.zero(p) : Word(p)}, {t == Word.zero(p) : Word(p)})) -> K.P2({WCon{False{}, s} == Word.zero(1n+p) : Word(1n+p)}, {WCon{False{}, t} == Word.zero(1n+p) : Word(1n+p)}):
  match h:
    case Tuple{+x, +y}:
      (Wo.con.eq(p, False{}, s, Word.zero(p), x), Wo.con.eq(p, False{}, t, Word.zero(p), y))

def Tail(n: Nat, w: Word(1n+n)) -> Word(n):
  match w:
    case WCon{_, t}:
      t

def Head(n: Nat, w: Word(1n+n)) -> Bool:
  match w:
    case WCon{b, _}:
      b

def or.word(n: Nat, a: Word(n), b: Word(n), h: {Word.or(n, a, b) == Word.zero(n) : Word(n)}) -> K.P2({a == Word.zero(n) : Word(n)}, {b == Word.zero(n) : Word(n)}):
  match n a b:
    case 0n WNil{} WNil{}:
      ({==}, {==})
    case 1n++p WCon{False{}, +s} WCon{False{}, +t}:
      or.up(p, s, t, or.word(p, s, t, Equal.cong(Word(1n+p), Word(p), w => Tail(p, w), WCon{False{}, Word.or(p, s, t)}, WCon{False{}, Word.zero(p)}, h)))
    case 1n++p WCon{True{}, +s} WCon{+c, +t}:
      K.ft(K.P2({WCon{True{}, s} == Word.zero(1n+p) : Word(1n+p)}, {WCon{c, t} == Word.zero(1n+p) : Word(1n+p)}), Equal.cong(Word(1n+p), Bool, w => Head(p, w), WCon{True{}, Word.or(p, s, t)}, WCon{False{}, Word.zero(p)}, h))
    case 1n++p WCon{False{}, +s} WCon{True{}, +t}:
      K.ft(K.P2({WCon{False{}, s} == Word.zero(1n+p) : Word(1n+p)}, {WCon{True{}, t} == Word.zero(1n+p) : Word(1n+p)}), Equal.cong(Word(1n+p), Bool, w => Head(p, w), WCon{True{}, Word.or(p, s, t)}, WCon{False{}, Word.zero(p)}, h))

def or.u32(+a: Word(32n), +b: Word(32n), h: K.P2({a == Word.zero(32n) : Word(32n)}, {b == Word.zero(32n) : Word(32n)})) -> K.P2({U32{a} == 0 : U32}, {U32{b} == 0 : U32}):
  match h:
    case Tuple{+p, +q}:
      (Equal.cong(Word(32n), U32, w => U32{w}, a, Word.zero(32n), p), Equal.cong(Word(32n), U32, w => U32{w}, b, Word.zero(32n), q))

def word.of(x: U32) -> Word(32n):
  match x:
    case U32{w}:
      w

def or.zero(x: U32, y: U32, h: {U32.or(x, y) == 0 : U32}) -> K.P2({x == 0 : U32}, {y == 0 : U32}):
  match x y:
    case U32{+a} U32{+b}:
      or.u32(a, b, or.word(32n, a, b, Equal.cong(U32, Word(32n), z => word.of(z), U32{Word.or(32n, a, b)}, U32{Word.zero(32n)}, h)))

def be(+v: Kl.Vars(), +j: U32, +n: U32, +vs: Us(), +ss: Us(), +e: {Me.At(U32, vs, j, 0) == Some{n} : Maybe<&2, U32>}, h: Kn.Vars.hold(v, vs, ss)) -> Kn.Vars.hold(Be(v, j, n), vs, ss):
  Kc.meet(v, j, Kn.Fact.one{Nil{}, [n]}, vs, ss, n, e, Inl{Equal.sym(U32, U32.add(0, n), n, G.zero.l(n))}, h)

def ors.some(+x: U32, +y: U32, -P: Data, h: K.P2({x == 0 : U32}, {y == 0 : U32}), go: @+p: {Some{x} == Some{0} : Maybe<&2, U32>} -> @+q: {Some{y} == Some{0} : Maybe<&2, U32>} -> P) -> P:
  match h:
    case Tuple{+p, +q}:
      go(Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, x, 0, p))(Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, y, 0, q))

def ors(a: Maybe<&2, U32>, b: Maybe<&2, U32>, -P: Data, +e: {Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, y => Me.Bin.eval(Sh.Bin.or{}, x, y))) == Some{0} : Maybe<&2, U32>}, go: @+p: {a == Some{0} : Maybe<&2, U32>} -> @+q: {b == Some{0} : Maybe<&2, U32>} -> P) -> P:
  match a b:
    case Some{+x} Some{+y}:
      ors.some(x, y, P, or.zero(x, y, K.some.inj(U32, U32.or(x, y), 0, e)), go)
    case Some{_} None{}:
      K.none.some(U32, P, 0, e)
    case None{} _:
      K.none.some(U32, P, 0, e)

def zero.op(o: Sh.Bin, +A: Kl.Vars(), +v: Kl.Vars(), +a: Maybe<&2, U32>, +b: Maybe<&2, U32>, +vs: Us(), +ss: Us(), +e: {Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, y => Me.Bin.eval(o, x, y))) == Some{0} : Maybe<&2, U32>}, h: Kn.Vars.hold(v, vs, ss), f: @+e: {Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, y => Me.Bin.eval(Sh.Bin.or{}, x, y))) == Some{0} : Maybe<&2, U32>} -> Kn.Vars.hold(A, vs, ss)) -> Kn.Vars.hold(Zero.op(o, A, v), vs, ss):
  match o:
    case Sh.Bin.add{}:
      h
    case Sh.Bin.sub{}:
      h
    case Sh.Bin.mul{}:
      h
    case Sh.Bin.div{}:
      h
    case Sh.Bin.mod{}:
      h
    case Sh.Bin.and{}:
      h
    case Sh.Bin.or{}:
      f(e)
    case Sh.Bin.xor{}:
      h
    case Sh.Bin.shl{}:
      h
    case Sh.Bin.shr{}:
      h
    case Sh.Bin.eq{}:
      h
    case Sh.Bin.ne{}:
      h
    case Sh.Bin.lt{}:
      h
    case Sh.Bin.ge{}:
      h

def zero(t: Sh.Exp, +v: Kl.Vars(), +vs: Us(), +m: Mm.Buffers, +ss: Us(), +e: {Me.Exp.eval(t, 0, vs, m) == Some{0} : Maybe<&2, U32>}, +h: Kn.Vars.hold(v, vs, ss)) -> Kn.Vars.hold(Zero(t, v), vs, ss):
  match t:
    case Sh.Exp.k{_}:
      h
    case Sh.Exp.var{+j}:
      be(v, j, 0, vs, ss, e, h)
    case Sh.Exp.at{_, _}:
      h
    case Sh.Exp.op{+o, +x, +y}:
      zero.op(o, Zero(x, Zero(y, v)), v, Me.Exp.eval(x, 0, vs, m), Me.Exp.eval(y, 0, vs, m), vs, ss, e, h,
        +e2 => ors(Me.Exp.eval(x, 0, vs, m), Me.Exp.eval(y, 0, vs, m), Kn.Vars.hold(Zero(x, Zero(y, v)), vs, ss), e2, +p => +q => zero(x, Zero(y, v), vs, m, ss, p, zero(y, v, vs, m, ss, q, h))))
    case Sh.Exp.ones{_}:
      h
    case Sh.Exp.pick{_, _, _}:
      h
    case Sh.Exp.lane{}:
      h

def eq.zero(a: Maybe<&2, U32>, +n: U32, +u: U32, +q: Yes(U32.is_eq(n, 0)), +e: {Maybe.bind(&2, U32, U32, a, +x => Me.Bin.eval(Sh.Bin.eq{}, x, n)) == Some{u} : Maybe<&2, U32>}, +o: {U32.is_ne(u, 0) == True{} : Bool}) -> {a == Some{0} : Maybe<&2, U32>}:
  match a:
    case None{}:
      K.none.some(U32, {None{} == Some{0} : Maybe<&2, U32>}, u, e)
    case Some{+x}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, x, 0, Equal.trans(U32, x, n, 0, Q.eq.of(x, n, Kc.bit.ne(U32.is_eq(x, n), (%Equal.sym(U32, Me.Bit(U32.is_eq(x, n)), u, K.some.inj(U32, Me.Bit(U32.is_eq(x, n)), u, e)) : {U32.is_ne(_, 0) == True{} : Bool}; o))), Q.eq.of(n, 0, q)))

def eq.if(z: Bool, +x: Sh.Exp, +n: U32, +v: Kl.Vars(), +vs: Us(), +m: Mm.Buffers, +ss: Us(), +u: U32, +q: {U32.is_eq(n, 0) == z : Bool}, +e: {Maybe.bind(&2, U32, U32, Me.Exp.eval(x, 0, vs, m), +x => Me.Bin.eval(Sh.Bin.eq{}, x, n)) == Some{u} : Maybe<&2, U32>}, +o: {U32.is_ne(u, 0) == True{} : Bool}, +h: Kn.Vars.hold(v, vs, ss)) -> Kn.Vars.hold(Bool.pick(Kl.Vars(), z, Zero(x, v), v), vs, ss):
  match z:
    case True{}:
      zero(x, v, vs, m, ss, eq.zero(Me.Exp.eval(x, 0, vs, m), n, u, q, e, o), h)
    case False{}:
      h

def eq.by(y: Sh.Exp, +x: Sh.Exp, +v: Kl.Vars(), +vs: Us(), +m: Mm.Buffers, +ss: Us(), +u: U32, +e: {Maybe.bind(&2, U32, U32, Me.Exp.eval(x, 0, vs, m), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, 0, vs, m), b => Me.Bin.eval(Sh.Bin.eq{}, a, b))) == Some{u} : Maybe<&2, U32>}, +o: {U32.is_ne(u, 0) == True{} : Bool}, +h: Kn.Vars.hold(v, vs, ss)) -> Kn.Vars.hold(Eq.by(y, x, v), vs, ss):
  match y:
    case Sh.Exp.k{+n}:
      eq.if(U32.is_eq(n, 0), x, n, v, vs, m, ss, u, {==}, e, o, h)
    case Sh.Exp.var{_}:
      h
    case Sh.Exp.at{_, _}:
      h
    case Sh.Exp.op{_, _, _}:
      h
    case Sh.Exp.ones{_}:
      h
    case Sh.Exp.pick{_, _, _}:
      h
    case Sh.Exp.lane{}:
      h

def eq.op(p: Sh.Bin, +A: Kl.Vars(), +v: Kl.Vars(), +a: Maybe<&2, U32>, +b: Maybe<&2, U32>, +vs: Us(), +ss: Us(), +u: U32, +e: {Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, y => Me.Bin.eval(p, x, y))) == Some{u} : Maybe<&2, U32>}, h: Kn.Vars.hold(v, vs, ss), f: @+e: {Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, y => Me.Bin.eval(Sh.Bin.eq{}, x, y))) == Some{u} : Maybe<&2, U32>} -> Kn.Vars.hold(A, vs, ss)) -> Kn.Vars.hold(Eq.op(p, A, v), vs, ss):
  match p:
    case Sh.Bin.add{}:
      h
    case Sh.Bin.sub{}:
      h
    case Sh.Bin.mul{}:
      h
    case Sh.Bin.div{}:
      h
    case Sh.Bin.mod{}:
      h
    case Sh.Bin.and{}:
      h
    case Sh.Bin.or{}:
      h
    case Sh.Bin.xor{}:
      h
    case Sh.Bin.shl{}:
      h
    case Sh.Bin.shr{}:
      h
    case Sh.Bin.eq{}:
      f(e)
    case Sh.Bin.ne{}:
      h
    case Sh.Bin.lt{}:
      h
    case Sh.Bin.ge{}:
      h

def eqs(t: Sh.Exp, +v: Kl.Vars(), +vs: Us(), +m: Mm.Buffers, +ss: Us(), +u: U32, +e: {Me.Exp.eval(t, 0, vs, m) == Some{u} : Maybe<&2, U32>}, +o: {U32.is_ne(u, 0) == True{} : Bool}, +h: Kn.Vars.hold(v, vs, ss)) -> Kn.Vars.hold(Eqs(t, v), vs, ss):
  match t:
    case Sh.Exp.k{_}:
      h
    case Sh.Exp.var{_}:
      h
    case Sh.Exp.at{_, _}:
      h
    case Sh.Exp.op{+p, +x, +y}:
      eq.op(p, Eq.by(y, x, v), v, Me.Exp.eval(x, 0, vs, m), Me.Exp.eval(y, 0, vs, m), vs, ss, u, e, h, +e2 => eq.by(y, x, v, vs, m, ss, u, e2, o, h))
    case Sh.Exp.ones{_}:
      h
    case Sh.Exp.pick{_, _, _}:
      h
    case Sh.Exp.lane{}:
      h

def not.off(b: Bool, h: {Bool.not(b) == False{} : Bool}) -> Yes(b):
  match b:
    case True{}:
      {==}
    case False{}:
      K.ft(Yes(False{}), h)

def is.zero(+x: U32, +q: {U32.is_ne(x, 0) == False{} : Bool}) -> {x == 0 : U32}:
  Q.eq.of(x, 0, not.off(U32.is_eq(x, 0), q))

def vars.by(yes: Bool, +t: Sh.Exp, +v: Kl.Vars(), +vs: Us(), +m: Mm.Buffers, +ss: Us(), +x: U32, +e: {Me.Exp.eval(t, 0, vs, m) == Some{x} : Maybe<&2, U32>}, +q: {U32.is_ne(x, 0) == yes : Bool}, +h: Kn.Vars.hold(v, vs, ss)) -> Kn.Vars.hold(Vars.by(yes, t, v), vs, ss):
  match yes:
    case True{}:
      Kc.refine(t, Eqs(t, v), 0, vs, m, ss, x, e, q, eqs(t, v, vs, m, ss, x, e, q, h))
    case False{}:
      zero(t, v, vs, m, ss, (%is.zero(x, q) : {Me.Exp.eval(t, 0, vs, m) == Some{_} : Maybe<&2, U32>}; e), h)

def env.by(p: Kn.Env, +yes: Bool, +t: Sh.Exp, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +x: U32, +e: {Me.Exp.eval(t, 0, vs, m) == Some{x} : Maybe<&2, U32>}, +q: {U32.is_ne(x, 0) == yes : Bool}, h: Kn.Env.holds(p, vs, m, ss)) -> Kn.Env.holds(Env.by(yes, t, p), vs, m, ss):
  match p h:
    case Kn.Env{+v, +c} Tuple{+a, b}:
      (vars.by(yes, t, v, vs, m, ss, x, e, q, a), b)

def refs(ps: Kp.Envs(), +yes: Bool, +t: Sh.Exp, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +x: U32, +e: {Me.Exp.eval(t, 0, vs, m) == Some{x} : Maybe<&2, U32>}, +q: {U32.is_ne(x, 0) == yes : Bool}, h: Kp.Any(ps, vs, m, ss)) -> Kp.Any(Refs(ps, yes, t), vs, m, ss):
  match ps h:
    case Nil{} no:
      Empty.absurd(Empty, no)
    case Con{+p, _} Inl{a}:
      Inl{env.by(p, yes, t, vs, m, ss, x, e, q, a)}
    case Con{_, +rest} Inr{b}:
      Inr{refs(rest, yes, t, vs, m, ss, x, e, q, b)}

def arms(+ps: Kp.Envs(), +t: Sh.Exp, +yes: Bool, +nz: Kn.Side, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +x: U32, +e: {Me.Exp.eval(t, 0, vs, m) == Some{x} : Maybe<&2, U32>}, +q: {U32.is_ne(x, 0) == yes : Bool}, +z: Kn.Side.holds(nz, m, ss), h: Kp.Any(ps, vs, m, ss)) -> Kp.Any(Arm(ps, t, yes, nz), vs, m, ss):
  refs(Kp.Where(ps, t, yes, nz), yes, t, vs, m, ss, x, e, q, Kp.any.where(ps, t, yes, nz, vs, m, ss, x, e, q, z, h))

# Twice a sum
# -----------

def shl.one(+x: U32) -> {Me.Bin.eval(Sh.Bin.shl{}, x, 1) == Some{U32.add(x, x)} : Maybe<&2, U32>}:
  %Tb.twice(x) : {Me.Bin.eval(Sh.Bin.shl{}, x, 1) == Some{_} : Maybe<&2, U32>}
  {==}

def sums(+s: U32, +t: U32, +f: U32, +d: U32, +x: U32, +e: {U32.add(s, s) == U32.add(t, f) : U32}, +p: {x == U32.add(s, d) : U32}) -> {U32.add(x, x) == U32.add(t, U32.add(f, U32.add(d, d))) : U32}:
  %Equal.sym(U32, x, U32.add(s, d), p) : {U32.add(_, _) == U32.add(t, U32.add(f, U32.add(d, d))) : U32}
  Equal.trans(U32, U32.add(U32.add(s, d), U32.add(s, d)), U32.add(U32.add(s, s), U32.add(d, d)), U32.add(t, U32.add(f, U32.add(d, d))),
    Gr.eq(Nil{}, [s, d], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{0n}}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{1n}}}, {==}),
    (%Equal.sym(U32, U32.add(s, s), U32.add(t, f), e) : {U32.add(_, U32.add(d, d)) == U32.add(t, U32.add(f, U32.add(d, d))) : U32}; Gr.eq(Nil{}, [t, f, d], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{2n}, Gr.G.v{2n}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.a{Gr.G.v{2n}, Gr.G.v{2n}}}}, {==})))

def doubles(ds: Us(), +f: U32, +s: U32, +t: U32, +x: U32, +e: {U32.add(s, s) == U32.add(t, f) : U32}, h: Kn.Has(ds, x, s)) -> Kn.Has(Doubles(ds, f), U32.add(x, x), t):
  match ds h:
    case Nil{} no:
      Empty.absurd(Empty, no)
    case Con{+d, _} Inl{p}:
      Inl{sums(s, t, f, d, x, e, p)}
    case Con{_, +rest} Inr{r}:
      Inr{doubles(rest, f, s, t, x, e, r)}

def twice.some(a: Maybe<&2, U32>, +f: Kn.Fact, +ss: Us(), +r: U32, +e: {Maybe.bind(&2, U32, U32, a, +x => Me.Bin.eval(Sh.Bin.shl{}, x, 1)) == Some{r} : Maybe<&2, U32>}, h: @+x: U32 -> @+p: {a == Some{x} : Maybe<&2, U32>} -> Kn.Is(f, U32.add(x, x), ss)) -> Kn.Is(f, r, ss):
  match a:
    case None{}:
      K.none.some(U32, Kn.Is(f, r, ss), r, e)
    case Some{+x}:
      %K.some.inj(U32, U32.add(x, x), r, Equal.trans(Maybe<&2, U32>, Some{U32.add(x, x)}, Me.Bin.eval(Sh.Bin.shl{}, x, 1), Some{r}, Equal.sym(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shl{}, x, 1), Some{U32.add(x, x)}, shl.one(x)), e)) : Kn.Is(f, _, ss)
      h(x)({==})

def twice.if(b: Bool, +n: U32, +f: Kn.Fact, +a: Maybe<&2, U32>, +ss: Us(), +r: U32, +q: {U32.is_eq(n, 1) == b : Bool}, +e: {Maybe.bind(&2, U32, U32, a, +x => Me.Bin.eval(Sh.Bin.shl{}, x, n)) == Some{r} : Maybe<&2, U32>}, h: @+x: U32 -> @+p: {a == Some{x} : Maybe<&2, U32>} -> Kn.Is(f, U32.add(x, x), ss)) -> Kn.Is(Bool.pick(Kn.Fact, b, f, Kn.Fact.none{}), r, ss):
  match b:
    case True{}:
      twice.some(a, f, ss, r, (%Q.eq.of(n, 1, q) : {Maybe.bind(&2, U32, U32, a, +x => Me.Bin.eval(Sh.Bin.shl{}, x, _)) == Some{r} : Maybe<&2, U32>}; e), h)
    case False{}:
      Unit{}

def side.rules(nz: Kn.Side, +m: Mm.Buffers, +ss: Us(), h: Kn.Side.holds(nz, m, ss)) -> Kn.Rules.hold(Kn.Side.rules(nz), ss):
  match nz h:
    case Kn.Side{_, _, _} Tuple{_, Tuple{z, _}}:
      z

def twice.to(f: Kn.Fact, +ds: Us(), +s: U32, +x: U32, +ss: Us(), g: Kn.Is(f, U32.add(s, s), ss), h: Kn.Has(ds, x, s)) -> Kn.Is(Twice.to(f, ds), U32.add(x, x), ss):
  match f g:
    case Kn.Fact.none{} _:
      Unit{}
    case Kn.Fact.one{+rs, Nil{}} _:
      Unit{}
    case Kn.Fact.one{+rs, Con{+d, Nil{}}} +g:
      doubles(ds, d, s, Kn.Sum(rs, ss), x, Kf.one(U32.add(s, s), d, Kn.Sum(rs, ss), g), h)
    case Kn.Fact.one{+rs, Con{_, Con{_, _}}} _:
      Unit{}

def twice(f: Kn.Fact, +nz: Kn.Side, +m: Mm.Buffers, +x: U32, +ss: Us(), +z: Kn.Side.holds(nz, m, ss), h: Kn.Is(f, x, ss)) -> Kn.Is(Twice(f, nz), U32.add(x, x), ss):
  match f:
    case Kn.Fact.none{}:
      Unit{}
    case Kn.Fact.one{+ks, +ds}:
      +s = Kn.Sum(ks, ss)
      twice.to(Kn.Rules.at(Kn.Side.rules(nz), 8, ks, 0, Nil{}, 1), ds, s, x, ss,
        Kf.rule.at(Kn.Side.rules(nz), Sh.Bin.shl{}, ks, 0, Nil{}, 1, s, 1, U32.add(s, s), ss, Gr.eq(Nil{}, [s], Gr.G.v{0n}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, {==}), {==}, shl.one(s), side.rules(nz, m, ss, z)), h)

def twice.by(y: Sh.Exp, +f: Kn.Fact, +a: Maybe<&2, U32>, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +r: U32, +e: {Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, 0, vs, m), b => Me.Bin.eval(Sh.Bin.shl{}, x, b))) == Some{r} : Maybe<&2, U32>}, h: @+x: U32 -> @+p: {a == Some{x} : Maybe<&2, U32>} -> Kn.Is(f, U32.add(x, x), ss)) -> Kn.Is(Twice.by(y, f), r, ss):
  match y:
    case Sh.Exp.k{+n}:
      twice.if(U32.is_eq(n, 1), n, f, a, ss, r, {==}, e, h)
    case Sh.Exp.var{_}:
      Unit{}
    case Sh.Exp.at{_, _}:
      Unit{}
    case Sh.Exp.op{_, _, _}:
      Unit{}
    case Sh.Exp.ones{_}:
      Unit{}
    case Sh.Exp.pick{_, _, _}:
      Unit{}
    case Sh.Exp.lane{}:
      Unit{}

def twice.op(o: Sh.Bin, +f: Kn.Fact, +a: Maybe<&2, U32>, +b: Maybe<&2, U32>, +ss: Us(), +r: U32, +e: {Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, y => Me.Bin.eval(o, x, y))) == Some{r} : Maybe<&2, U32>}, h: @+e: {Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, y => Me.Bin.eval(Sh.Bin.shl{}, x, y))) == Some{r} : Maybe<&2, U32>} -> Kn.Is(f, r, ss)) -> Kn.Is(Twice.op(o, f), r, ss):
  match o:
    case Sh.Bin.add{}:
      Unit{}
    case Sh.Bin.sub{}:
      Unit{}
    case Sh.Bin.mul{}:
      Unit{}
    case Sh.Bin.div{}:
      Unit{}
    case Sh.Bin.mod{}:
      Unit{}
    case Sh.Bin.and{}:
      Unit{}
    case Sh.Bin.or{}:
      Unit{}
    case Sh.Bin.xor{}:
      Unit{}
    case Sh.Bin.shl{}:
      h(e)
    case Sh.Bin.shr{}:
      Unit{}
    case Sh.Bin.eq{}:
      Unit{}
    case Sh.Bin.ne{}:
      Unit{}
    case Sh.Bin.lt{}:
      Unit{}
    case Sh.Bin.ge{}:
      Unit{}

def exp.twice(e: Sh.Exp, +p: Kn.Env, +nz: Kn.Side, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +r: U32, +g: {Me.Exp.eval(e, 0, vs, m) == Some{r} : Maybe<&2, U32>}, +z: Kn.Side.holds(nz, m, ss), +h: Kn.Env.holds(p, vs, m, ss)) -> Kn.Is(Exp.twice(e, p, nz), r, ss):
  match e:
    case Sh.Exp.k{_}:
      Unit{}
    case Sh.Exp.var{_}:
      Unit{}
    case Sh.Exp.at{_, _}:
      Unit{}
    case Sh.Exp.op{+o, +x, +y}:
      +f = Twice(Kn.Exp.known(x, p, nz), nz)
      twice.op(o, Twice.by(y, f), Me.Exp.eval(x, 0, vs, m), Me.Exp.eval(y, 0, vs, m), ss, r, g,
        +e2 => twice.by(y, f, Me.Exp.eval(x, 0, vs, m), vs, m, ss, r, e2, +a => +q => twice(Kn.Exp.known(x, p, nz), nz, m, a, ss, z, Kp.env.exp(p, x, nz, vs, m, ss, a, q, z, h))))
    case Sh.Exp.ones{_}:
      Unit{}
    case Sh.Exp.pick{_, _, _}:
      Unit{}
    case Sh.Exp.lane{}:
      Unit{}

def known(+e: Sh.Exp, +p: Kn.Env, +nz: Kn.Side, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +r: U32, +g: {Me.Exp.eval(e, 0, vs, m) == Some{r} : Maybe<&2, U32>}, +z: Kn.Side.holds(nz, m, ss), +h: Kn.Env.holds(p, vs, m, ss)) -> Kn.Is(Exp.known(e, p, nz), r, ss):
  Kf.first(Exp.twice(e, p, nz), Kn.Exp.known(e, p, nz), r, ss, exp.twice(e, p, nz, vs, m, ss, r, g, z, h), Kp.env.exp(p, e, nz, vs, m, ss, r, g, z, h))

def any.set(ps: Kp.Envs(), +i: U32, +e: Sh.Exp, +nz: Kn.Side, +vs: Us(), +m: Mm.Buffers, +ss: Us(), +x: U32, +g: {Me.Exp.eval(e, 0, vs, m) == Some{x} : Maybe<&2, U32>}, +z: Kn.Side.holds(nz, m, ss), h: Kp.Any(ps, vs, m, ss)) -> Kp.Any(Sets(ps, i, e, nz), Me.With(U32, vs, i, 0, x), m, ss):
  match ps h:
    case Nil{} no:
      Empty.absurd(Empty, no)
    case Con{+p, _} Inl{+a}:
      Inl{Kp.env.set(p, i, Exp.known(e, p, nz), vs, m, ss, x, known(e, p, nz, vs, m, ss, x, g, z, a), a)}
    case Con{_, +rest} Inr{b}:
      Inr{any.set(rest, i, e, nz, vs, m, ss, x, g, z, b)}

# The touches and the ends
# ------------------------

def Done(+ts: T.Touches(), +qs: Kp.Envs(), +m: Mm.Buffers, +s: Me.St, +zs: Km.Zones(), +ss: Us()) -> Data:
  K.P2(Kc.All(ts, zs, ss), Kp.After(qs, m, s, ss))

def write(ps: Kp.Envs(), +b: U32, +at: Sh.Exp, +nz: Kn.Side, +zs: Km.Zones(), +vs: Us(), +m: Mm.Buffers, +ss: Us(), +j: U32, +q: Yes(All.fair(ps, b, at, nz, zs)), +g: {Me.Exp.eval(at, 0, vs, m) == Some{j} : Maybe<&2, U32>}, +z: Kn.Side.holds(nz, m, ss), h: Kp.Any(ps, vs, m, ss)) -> Kc.Touch.fair(zs, ss, T.Touch{True{}, b, j}):
  match ps h:
    case Nil{} no:
      Empty.absurd(Kc.Touch.fair(zs, ss, T.Touch{True{}, b, j}), no)
    case Con{+p, +rest} Inl{+a}:
      Km.at.fair(b, Exp.known(at, p, nz), zs, ss, True{}, j, K.and.l(Km.At.fair(True{}, b, Exp.known(at, p, nz), zs), All.fair(rest, b, at, nz, zs), q), known(at, p, nz, vs, m, ss, j, g, z, a))
    case Con{+p, +rest} Inr{r}:
      write(rest, b, at, nz, zs, vs, m, ss, j, K.and.r(Km.At.fair(True{}, b, Exp.known(at, p, nz), zs), All.fair(rest, b, at, nz, zs), q), g, z, r)

def left(+A: T.Touches(), +xs: Kp.Envs(), +ys: Kp.Envs(), +js: Us(), +m: Mm.Buffers, +s: Me.St, +zs: Km.Zones(), +ss: Us(), h: Done(A, xs, m, s, zs, ss)) -> Done(A, Kp.Merge(js, xs, ys), m, s, zs, ss):
  match h:
    case Tuple{a, k}:
      (a, Kp.after.l(s, xs, ys, js, m, ss, k))

def right(+A: T.Touches(), +xs: Kp.Envs(), +ys: Kp.Envs(), +js: Us(), +m: Mm.Buffers, +s: Me.St, +zs: Km.Zones(), +ss: Us(), h: Done(A, ys, m, s, zs, ss)) -> Done(A, Kp.Merge(js, xs, ys), m, s, zs, ss):
  match h:
    case Tuple{a, k}:
      (a, Kp.after.r(s, xs, ys, js, m, ss, k))

# one of two codes ran, and touched this
def arm.of(b: Bool, +x: U32, +A: T.Touches(), +B: T.Touches(), +ra: R.End(), +rb: R.End(), +xs: Kp.Envs(), +ys: Kp.Envs(), +js: Us(), +m: Mm.Buffers, +s: Me.St, +zs: Km.Zones(), +ss: Us(), +e: {U32.is_ne(x, 0) == b : Bool}, h: {Bool.pick(R.End(), b, ra, rb) == Some{s} : R.End()},
  f: @+q: {U32.is_ne(x, 0) == True{} : Bool} -> @+r: {ra == Some{s} : R.End()} -> Done(A, xs, m, s, zs, ss), g: @+q: {U32.is_ne(x, 0) == False{} : Bool} -> @+r: {rb == Some{s} : R.End()} -> Done(B, ys, m, s, zs, ss)) -> Done(Bool.pick(T.Touches(), b, A, B), Kp.Merge(js, xs, ys), m, s, zs, ss):
  match b:
    case True{}:
      left(A, xs, ys, js, m, s, zs, ss, f(e)(h))
    case False{}:
      right(B, xs, ys, js, m, s, zs, ss, g(e)(h))

def both(xs: T.Touches(), -ys: T.Touches(), +zs: Km.Zones(), +ss: Us(), h: Kc.All(xs, zs, ss), g: Kc.All(ys, zs, ss)) -> Kc.All(T.Both(xs, ys), zs, ss):
  match xs h:
    case Nil{} _:
      g
    case Con{_, +rest} Tuple{x, more}:
      (x, both(rest, ys, zs, ss, more, g))

def behind(+A: T.Touches(), +r: R.End(), -f: Us() -> Mm.Buffers -> T.Touches(), +qs: Kp.Envs(), +m: Mm.Buffers, +us: Us(), +cs: Mm.Buffers, +s: Me.St, +zs: Km.Zones(), +ss: Us(), +e: {r == Some{Me.St{us, cs}} : R.End()}, a: Kc.All(A, zs, ss), c: Tm.Same(m, cs, 3), h: Done(f(us)(cs), qs, cs, s, zs, ss)) -> Done(T.Both(A, T.After(r, f)), qs, m, s, zs, ss):
  match h:
    case Tuple{+t, +k}:
      (both(A, T.After(r, f), zs, ss, a, (%Equal.sym(R.End(), r, Some{Me.St{us, cs}}, e) : Kc.All(T.After(_, f), zs, ss); t)), Kp.after.then(s, qs, m, cs, ss, c, k))

# a part, and the code behind it
def seq(+A: T.Touches(), +r: R.End(), -f: Us() -> Mm.Buffers -> T.Touches(), +xs: Kp.Envs(), +qs: Kp.Envs(), +m: Mm.Buffers, +us: Us(), +cs: Mm.Buffers, +s: Me.St, +nz: Kn.Side, +zs: Km.Zones(), +ss: Us(), +e: {r == Some{Me.St{us, cs}} : R.End()}, +z: Kn.Side.holds(nz, m, ss), h: Done(A, xs, m, Me.St{us, cs}, zs, ss),
  go: @+a: Kp.Any(xs, us, cs, ss) -> @+z: Kn.Side.holds(nz, cs, ss) -> Done(f(us)(cs), qs, cs, s, zs, ss)) -> Done(T.Both(A, T.After(r, f)), qs, m, s, zs, ss):
  match h:
    case Tuple{+a, Tuple{+b, +c}}:
      behind(A, r, f, qs, m, us, cs, s, zs, ss, e, a, c, go(b)(Kl.side.same(nz, m, cs, ss, c, z)))

# an expression before it
def first(+e: Sh.Exp, +vs: Us(), +m: Mm.Buffers, -f: U32 -> T.Touches(), +x: U32, +qs: Kp.Envs(), +s: Me.St, +zs: Km.Zones(), +ss: Us(), +p: {Me.Exp.eval(e, 0, vs, m) == Some{x} : Maybe<&2, U32>}, h: Done(f(x), qs, m, s, zs, ss)) -> Done(T.Both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(e, 0, vs, m), f)), qs, m, s, zs, ss):
  (a, b) = h
  (both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(e, 0, vs, m), f), zs, ss, Kc.exp(e, 0, vs, m, zs, ss), (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, 0, vs, m), Some{x}, p) : Kc.All(T.Next(_, f), zs, ss); a)), b)

def case.of(b: Bool, +A: T.Touches(), +B: T.Touches(), +ra: R.End(), +rb: R.End(), +ka: Kp.Ends(), +kb: Kp.Ends(), +qs: Kp.Envs(), +m: Mm.Buffers, +s: Me.St, +zs: Km.Zones(), +ss: Us(), h: {Bool.pick(R.End(), b, ra, rb) == Some{s} : R.End()}, g: {Bool.pick(Kp.Ends(), b, ka, kb) == Some{qs} : Kp.Ends()}, f: @+h: {ra == Some{s} : R.End()} -> @+g: {ka == Some{qs} : Kp.Ends()} -> Done(A, qs, m, s, zs, ss), k: @+h: {rb == Some{s} : R.End()} -> @+g: {kb == Some{qs} : Kp.Ends()} -> Done(B, qs, m, s, zs, ss)) -> Done(Bool.pick(T.Touches(), b, A, B), qs, m, s, zs, ss):
  match b:
    case True{}:
      f(h)(g)
    case False{}:
      k(h)(g)

# a write, and the code behind it
def put(+b: U32, +at: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: Us(), +m: Mm.Buffers, +j: U32, +x: U32, +y: Mm.Buffers, +qs: Kp.Envs(), +s: Me.St, +zs: Km.Zones(), +ss: Us(), +p: {Me.Exp.eval(at, 0, vs, m) == Some{j} : Maybe<&2, U32>}, +p2: {Me.Exp.eval(e, 0, vs, m) == Some{x} : Maybe<&2, U32>}, +p3: {Me.Write(m, b, j, x) == Some{y} : Maybe<&2, Mm.Buffers>}, +e3: Tm.Same(m, y, 3),
  w: Kc.Touch.fair(zs, ss, T.Touch{True{}, b, j}), h: Done(T.Code.touches(d, 0, k, i, vs, y), qs, y, s, zs, ss)) -> Done(T.Code.touches(Sh.Code.put{b, at, e, d}, 0, k, i, vs, m), qs, m, s, zs, ss):
  (+ts, +r) = h
  +N3 = T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))
  +n3 = {(%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, 0, vs, m), Some{x}, p2) : Kc.All(T.Next(_, x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), zs, ss); %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(m, b, j, x), Some{y}, p3) : Kc.All(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, _), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), zs, ss); ts) : Kc.All(N3, zs, ss)}
  (both(T.Exp.touches(at, 0, vs, m), T.Both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(at, 0, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))})), zs, ss, Kc.exp(at, 0, vs, m, zs, ss),
    both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(at, 0, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}), zs, ss, Kc.exp(e, 0, vs, m, zs, ss), (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(at, 0, vs, m), Some{j}, p) : Kc.All(T.Next(_, +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}), zs, ss); (w, n3)))),
    Kp.after.then(s, qs, m, y, ss, e3, r))

# LAW: when the run of c ends, each word of control that it wrote is in one of the zones, and one of the ends that Code.roads says holds
def code(c: Sh.Code, +k: U32, +i: U32, +ps: Kp.Envs(), +fs: List<&2, Kn.Far>, +nz: Kn.Side, +js: Us(), +sw: U32, +zs: Km.Zones(), +vs: Us(), +m: Mm.Buffers, +ss: Us(), +s: Me.St, +qs: Kp.Envs(), +h: {Me.Code.run(c, 0, k, i, vs, m) == Some{s} : R.End()}, +g: {Code.roads(c, k, i, ps, fs, nz, js, sw, zs) == Some{qs} : Kp.Ends()},
  +a: Kp.Any(ps, vs, m, ss), +o: Kn.Fars.hold(fs, ss), +z: Kn.Side.holds(nz, m, ss)) -> Done(T.Code.touches(c, 0, k, i, vs, m), qs, m, s, zs, ss):
  match c:
    case Sh.Code.end{}:
      (Unit{}, (%K.some.inj(Me.St, Me.St{vs, m}, s, h) : Kp.After(qs, m, _, ss); ((%K.some.inj(Kp.Envs(), ps, qs, g) : Kp.Any(_, vs, m, ss); a), Tm.same.id(m, 3))))
    case Sh.Code.set{+j, +e, +d}:
      X.given(U32, Me.St, Done(T.Code.touches(Sh.Code.set{j, e, d}, 0, k, i, vs, m), qs, m, s, zs, ss), Me.Exp.eval(e, 0, vs, m), x => Me.Code.run(d, 0, k, i, Me.With(U32, vs, j, 0, x), m), s, h,
        +x => +p => +q => first(e, vs, m, x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, j, 0, x), m), x, qs, s, zs, ss, p, code(d, k, i, Sets(ps, j, e, nz), fs, nz, js, sw, zs, Me.With(U32, vs, j, 0, x), m, ss, s, qs, q, g, any.set(ps, j, e, nz, vs, m, ss, x, p, z, a), o, z)))
    case Sh.Code.put{+b, +at, +e, +d}:
      X.given(U32, Me.St, Done(T.Code.touches(Sh.Code.put{b, at, e, d}, 0, k, i, vs, m), qs, m, s, zs, ss), Me.Exp.eval(at, 0, vs, m), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), y => Me.Code.run(d, 0, k, i, vs, y))), s, h,
        +j => +p => +q => X.given(U32, Me.St, Done(T.Code.touches(Sh.Code.put{b, at, e, d}, 0, k, i, vs, m), qs, m, s, zs, ss), Me.Exp.eval(e, 0, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), y => Me.Code.run(d, 0, k, i, vs, y)), s, q,
          +x => +p2 => +q2 => X.given(Mm.Buffers, Me.St, Done(T.Code.touches(Sh.Code.put{b, at, e, d}, 0, k, i, vs, m), qs, m, s, zs, ss), Me.Write(m, b, j, x), y => Me.Code.run(d, 0, k, i, vs, y), s, q2,
            +y => +p3 => +q3 => Kp.put.if(U32.is_eq(b, 3), b, Bool.pick(Kp.Ends(), All.fair(ps, b, at, nz, zs), Code.roads(d, k, i, Kp.Puts(ps, b, at, e, fs, nz), fs, nz, js, sw, zs), None{}), qs, Done(T.Code.touches(Sh.Code.put{b, at, e, d}, 0, k, i, vs, m), qs, m, s, zs, ss), {==}, g,
              +ne => +g1 => Kp.when(All.fair(ps, b, at, nz, zs), Code.roads(d, k, i, Kp.Puts(ps, b, at, e, fs, nz), fs, nz, js, sw, zs), qs, Done(T.Code.touches(Sh.Code.put{b, at, e, d}, 0, k, i, vs, m), qs, m, s, zs, ss), g1,
                +fa => +g2 => (+e3 = Tm.same.write(m, b, j, x, y, 3, Bs.eq.flip(U32.is_eq(3, b), b, 3, {==}, ne), p3);
                  put(b, at, e, d, k, i, vs, m, j, x, y, qs, s, zs, ss, p, p2, p3, e3, write(ps, b, at, nz, zs, vs, m, ss, j, fa, p, z, a),
                    code(d, k, i, Kp.Puts(ps, b, at, e, fs, nz), fs, nz, js, sw, zs, vs, y, ss, s, qs, q3, g2, Kp.any.put(ps, b, at, e, fs, nz, vs, m, y, ss, j, x, p, p2, p3, o, z, a), o, Kl.side.same(nz, m, y, ss, e3, z)))))))))
    case Sh.Code.if{+t, +c1, +c2, +d}:
      X.given(U32, Me.St, Done(T.Code.touches(Sh.Code.if{t, c1, c2, d}, 0, k, i, vs, m), qs, m, s, zs, ss), Me.Exp.eval(t, 0, vs, m), x => Me.St.then(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(c1, 0, k, i, vs, m), Me.Code.run(c2, 0, k, i, vs, m)), us => cs => Me.Code.run(d, 0, k, i, us, cs)), s, h,
        +x => +p => +q => C.ran(Done(T.Code.touches(Sh.Code.if{t, c1, c2, d}, 0, k, i, vs, m), qs, m, s, zs, ss), Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(c1, 0, k, i, vs, m), Me.Code.run(c2, 0, k, i, vs, m)), us => cs => Me.Code.run(d, 0, k, i, us, cs), s, q,
          +us => +cs => +p2 => +q2 => X.given(Kp.Envs(), Kp.Envs(), Done(T.Code.touches(Sh.Code.if{t, c1, c2, d}, 0, k, i, vs, m), qs, m, s, zs, ss), Bool.pick(Kp.Ends(), Kp.Is.nil(Arm(ps, t, True{}, nz)), Some{Nil{}}, Code.roads(c1, k, i, Arm(ps, t, True{}, nz), fs, nz, js, sw, zs)), +xs => Maybe.bind(&2, Kp.Envs(), Kp.Envs(), Bool.pick(Kp.Ends(), Kp.Is.nil(Arm(ps, t, False{}, nz)), Some{Nil{}}, Code.roads(c2, k, i, Arm(ps, t, False{}, nz), fs, nz, js, sw, zs)), ys => Code.roads(d, k, i, Kp.Merge(js, xs, ys), fs, nz, js, sw, zs)), qs, g,
            +xs => +g1 => +g2 => X.given(Kp.Envs(), Kp.Envs(), Done(T.Code.touches(Sh.Code.if{t, c1, c2, d}, 0, k, i, vs, m), qs, m, s, zs, ss), Bool.pick(Kp.Ends(), Kp.Is.nil(Arm(ps, t, False{}, nz)), Some{Nil{}}, Code.roads(c2, k, i, Arm(ps, t, False{}, nz), fs, nz, js, sw, zs)), ys => Code.roads(d, k, i, Kp.Merge(js, xs, ys), fs, nz, js, sw, zs), qs, g2,
              +ys => +g3 => +g4 => first(t, vs, m, +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(c1, 0, k, i, vs, m), T.Code.touches(c2, 0, k, i, vs, m)), T.After(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(c1, 0, k, i, vs, m), Me.Code.run(c2, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), x, qs, s, zs, ss, p,
                seq(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(c1, 0, k, i, vs, m), T.Code.touches(c2, 0, k, i, vs, m)), Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(c1, 0, k, i, vs, m), Me.Code.run(c2, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs), Kp.Merge(js, xs, ys), qs, m, us, cs, s, nz, zs, ss, p2, z,
                  arm.of(U32.is_ne(x, 0), x, T.Code.touches(c1, 0, k, i, vs, m), T.Code.touches(c2, 0, k, i, vs, m), Me.Code.run(c1, 0, k, i, vs, m), Me.Code.run(c2, 0, k, i, vs, m), xs, ys, js, m, Me.St{us, cs}, zs, ss, {==}, p2,
                    +e => +r => Kp.arm(Arm(ps, t, True{}, nz), Code.roads(c1, k, i, Arm(ps, t, True{}, nz), fs, nz, js, sw, zs), xs, Done(T.Code.touches(c1, 0, k, i, vs, m), xs, m, Me.St{us, cs}, zs, ss), vs, m, ss, arms(ps, t, True{}, nz, vs, m, ss, x, p, e, z, a), g1, +a1 => +g5 => code(c1, k, i, Arm(ps, t, True{}, nz), fs, nz, js, sw, zs, vs, m, ss, Me.St{us, cs}, xs, r, g5, a1, o, z)),
                    +e => +r => Kp.arm(Arm(ps, t, False{}, nz), Code.roads(c2, k, i, Arm(ps, t, False{}, nz), fs, nz, js, sw, zs), ys, Done(T.Code.touches(c2, 0, k, i, vs, m), ys, m, Me.St{us, cs}, zs, ss), vs, m, ss, arms(ps, t, False{}, nz, vs, m, ss, x, p, e, z, a), g3, +a1 => +g5 => code(c2, k, i, Arm(ps, t, False{}, nz), fs, nz, js, sw, zs, vs, m, ss, Me.St{us, cs}, ys, r, g5, a1, o, z))),
                  +a2 => +z2 => code(d, k, i, Kp.Merge(js, xs, ys), fs, nz, js, sw, zs, us, cs, ss, s, qs, q2, g4, a2, o, z2)))))))
    case Sh.Code.switch{+e, +c1, +d}:
      Kp.when(Kp.All.exact(ps, e, sw, nz), Maybe.bind(&2, Kp.Envs(), Kp.Envs(), Code.roads(c1, sw, 0, ps, fs, nz, js, sw, zs), xs => Code.roads(d, k, i, xs, fs, nz, js, sw, zs)), qs, Done(T.Code.touches(Sh.Code.switch{e, c1, d}, 0, k, i, vs, m), qs, m, s, zs, ss), g, +ex => +g1 =>
        X.given(U32, Me.St, Done(T.Code.touches(Sh.Code.switch{e, c1, d}, 0, k, i, vs, m), qs, m, s, zs, ss), Me.Exp.eval(e, 0, vs, m), x => Me.St.then(Me.Code.run(c1, 0, x, 0, vs, m), us => cs => Me.Code.run(d, 0, k, i, us, cs)), s, h,
          +x => +p => +q => C.ran(Done(T.Code.touches(Sh.Code.switch{e, c1, d}, 0, k, i, vs, m), qs, m, s, zs, ss), Me.Code.run(c1, 0, x, 0, vs, m), us => cs => Me.Code.run(d, 0, k, i, us, cs), s, q,
            +us => +cs => +p2 => +q2 => X.given(Kp.Envs(), Kp.Envs(), Done(T.Code.touches(Sh.Code.switch{e, c1, d}, 0, k, i, vs, m), qs, m, s, zs, ss), Code.roads(c1, sw, 0, ps, fs, nz, js, sw, zs), xs => Code.roads(d, k, i, xs, fs, nz, js, sw, zs), qs, g1,
              +xs => +g2 => +g3 => first(e, vs, m, +x => T.Both(T.Code.touches(c1, 0, x, 0, vs, m), T.After(Me.Code.run(c1, 0, x, 0, vs, m), ws => ds => T.Code.touches(d, 0, k, i, ws, ds))), x, qs, s, zs, ss, p,
                seq(T.Code.touches(c1, 0, x, 0, vs, m), Me.Code.run(c1, 0, x, 0, vs, m), ws => ds => T.Code.touches(d, 0, k, i, ws, ds), xs, qs, m, us, cs, s, nz, zs, ss, p2, z,
                  (%Kp.any.exact(ps, e, sw, nz, vs, m, ss, x, p, z, ex, a) : Done(T.Code.touches(c1, 0, _, 0, vs, m), xs, m, Me.St{us, cs}, zs, ss);
                    code(c1, sw, 0, ps, fs, nz, js, sw, zs, vs, m, ss, Me.St{us, cs}, xs, (%Equal.sym(U32, sw, x, Kp.any.exact(ps, e, sw, nz, vs, m, ss, x, p, z, ex, a)) : {Me.Code.run(c1, 0, _, 0, vs, m) == Some{Me.St{us, cs}} : R.End()}; p2), g2, a, o, z)),
                  +a2 => +z2 => code(d, k, i, xs, fs, nz, js, sw, zs, us, cs, ss, s, qs, q2, g3, a2, o, z2)))))))
    case Sh.Code.case{+c1, +rest}:
      case.of(U32.is_eq(i, k), T.Code.touches(c1, 0, k, i, vs, m), T.Code.touches(rest, 0, k, U32.inc(i), vs, m), Me.Code.run(c1, 0, k, i, vs, m), Me.Code.run(rest, 0, k, U32.inc(i), vs, m), Code.roads(c1, k, i, ps, fs, nz, js, sw, zs), Code.roads(rest, k, U32.inc(i), ps, fs, nz, js, sw, zs), qs, m, s, zs, ss, h, g,
        +h1 => +g1 => code(c1, k, i, ps, fs, nz, js, sw, zs, vs, m, ss, s, qs, h1, g1, a, o, z), +h1 => +g1 => code(rest, k, U32.inc(i), ps, fs, nz, js, sw, zs, vs, m, ss, s, qs, h1, g1, a, o, z))

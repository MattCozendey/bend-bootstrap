# A run of the host, one dispatch after the other
# ===============================================
#
# X2 of handover/lemmas.txt, the part that knows nothing of the lanes. z is what does not change in a run. Inv says what holds of a place w of the run and of what the host does next. A step is a dispatch with all that the host does
# after it: at most b steps of Sv.Spirv.go and one more. After it the run has ended, and Good says how, or Inv holds of another place, or another proof knows the rest (Known). Left(k, w): at most k steps are left from w on.
#   safe    a run ends as Good says, or it is not done. It needs no Left, so it holds for a program that never ends too
#   ends    with Left(k, w) one number of steps is enough. It does not read what the driver decides later: b and k are all that is in it

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/outcome.bend as Oc
import ../../Model/impl.bend as Sv
import ../../Machine/proofs/host/fuel.bend as Fu

def Next() -> Data:
  Sv.Spirv.Next

def Host() -> Data:
  Sv.Spirv.Host

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# The words
# ---------

def Next.is_go(y: Next()) -> Bool:
  match y:
    case Sv.Spirv.Next.go{_}:
      True{}
    case Sv.Spirv.Next.end{_}:
      False{}

# with at most k steps left there was one more, and now one fewer is left
def Falls(~Z: Data, ~W: Data, ~Left: Z -> Nat -> W -> Data, +z: Z, +w: W, +w2: W) -> Type:
  @+k: Nat -> Left(z)(k)(w) -> Sigma<&2, &2, Nat, j => K.P2({k == 1n+j : Nat}, Left(z)(j)(w2))>

# for k steps after the first one
def Enough(+b: Nat, +k: Nat) -> Nat:
  Nat.mul(1n+k, 1n+b)

# A run that is not done says nothing
def Said(~Z: Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, o: Oc.Outcome) -> Type:
  match o:
    case Oc.Outcome.not_done{}:
      Unit
    case o0:
      Good(z)(o0)

# or all is known from here on, by another proof: any number of steps, and enough of them when at most k steps are left
def Known(~Z: Data, ~W: Data, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +h: Host(), +b: Nat, +w: W, +y: Next()) -> Type:
  (@+f: Nat -> Either<{Sv.Spirv.go(f, y, h) == Oc.Outcome.not_done{} : Oc.Outcome}, Good(z)(Sv.Spirv.go(f, y, h))>) & (@+k: Nat -> @+f: Nat -> Left(z)(k)(w) -> Good(z)(Sv.Spirv.go(Nat.add(Enough(b, k), f), y, h)))

# after a step
def After(~Z: Data, ~W: Data, ~Inv: Z -> Host() -> Nat -> W -> Next() -> Type, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +h: Host(), +b: Nat, +w: W, +y: Next()) -> Type:
  Sigma<Oc.Outcome, o => {y == Sv.Spirv.Next.end{o} : Next()} & Good(z)(o)> | (Sigma<W, w2 => {Next.is_go(y) == True{} : Bool} & Inv(z)(h)(b)(w2)(y) & Falls(~Z, ~W, ~Left, z, w, w2)> | Sigma<W, w2 => Known(~Z, ~W, ~Left, ~Good, z, h, b, w2, y) & Falls(~Z, ~W, ~Left, z, w, w2)>)

# x comes to y in one step more than u, and u is at most b
def Step(~Z: Data, ~W: Data, ~Inv: Z -> Host() -> Nat -> W -> Next() -> Type, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +h: Host(), +b: Nat, +w: W, +x: Next()) -> Type:
  Sigma<Nat, u => Sigma<Next(), y => Le(u, b) & (@+f: Nat -> {Sv.Spirv.go(Nat.add(u, 1n+f), x, h) == Sv.Spirv.go(f, y, h) : Oc.Outcome}) & After(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, w, y)>>

def Step.law(~Z: Data, ~W: Data, ~Inv: Z -> Host() -> Nat -> W -> Next() -> Type, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type) -> Type:
  @+z: Z -> @+h: Host() -> @+b: Nat -> @+w: W -> @+x: Next() -> Inv(z)(h)(b)(w)(x) -> Step(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, w, x)

# Any number of steps
# -------------------

def said.good(~Z: Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, o: Oc.Outcome, h: Good(z)(o)) -> Said(~Z, ~Good, z, o):
  match o:
    case Oc.Outcome.halt{a, b}:
      h
    case Oc.Outcome.yield{a}:
      h
    case Oc.Outcome.out_of_memory{}:
      h
    case Oc.Outcome.out_of_stack{}:
      h
    case Oc.Outcome.refused{}:
      h
    case Oc.Outcome.no_result{}:
      h
    case Oc.Outcome.unsupported{}:
      h
    case Oc.Outcome.trap{}:
      h
    case Oc.Outcome.not_done{}:
      Unit{}

def said.of(~Z: Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +o: Oc.Outcome, h: Either<{o == Oc.Outcome.not_done{} : Oc.Outcome}, Good(z)(o)>) -> Said(~Z, ~Good, z, o):
  match h:
    case Inl{+e}:
      %Equal.sym(Oc.Outcome, o, Oc.Outcome.not_done{}, e) : Said(~Z, ~Good, z, _)
      Unit{}
    case Inr{g}:
      said.good(~Z, ~Good, z, o, g)

# as many steps as are left of p, or it is not done
def safe.from(~Z: Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +f: Nat, +g: Nat, +p: Nat, +x: Next(), +y: Next(), +h: Host(), +e: {Sv.Spirv.go(Nat.add(f, g), x, h) == Sv.Spirv.go(p, y, h) : Oc.Outcome}, s: Said(~Z, ~Good, z, Sv.Spirv.go(p, y, h)),
  m: {Sv.Spirv.go(f, x, h) == Oc.Outcome.not_done{} : Oc.Outcome} | {Sv.Spirv.go(Nat.add(f, g), x, h) == Sv.Spirv.go(f, x, h) : Oc.Outcome}) -> Said(~Z, ~Good, z, Sv.Spirv.go(f, x, h)):
  match m:
    case Inl{+a}:
      %Equal.sym(Oc.Outcome, Sv.Spirv.go(f, x, h), Oc.Outcome.not_done{}, a) : Said(~Z, ~Good, z, _)
      Unit{}
    case Inr{+a}:
      %a : Said(~Z, ~Good, z, _)
      %Equal.sym(Oc.Outcome, Sv.Spirv.go(Nat.add(f, g), x, h), Sv.Spirv.go(p, y, h), e) : Said(~Z, ~Good, z, _)
      s

def safe.end(~Z: Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +h: Host(), +p: Nat, +y: Next(), +o: Oc.Outcome, +e: {y == Sv.Spirv.Next.end{o} : Next()}, g: Good(z)(o)) -> Good(z)(Sv.Spirv.go(p, y, h)):
  %Equal.sym(Next(), y, Sv.Spirv.Next.end{o}, e) : Good(z)(Sv.Spirv.go(p, _, h))
  %Equal.sym(Oc.Outcome, Sv.Spirv.go(p, Sv.Spirv.Next.end{o}, h), o, Fu.ended(p, o, h)) : Good(z)(_)
  g

def safe.after(~Z: Data, ~W: Data, ~Inv: Z -> Host() -> Nat -> W -> Next() -> Type, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +h: Host(), +b: Nat, +p: Nat, -w: W, +y: Next(), a: After(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, w, y), ih: @+w2: W -> Inv(z)(h)(b)(w2)(y) -> Said(~Z, ~Good, z, Sv.Spirv.go(p, y, h))) -> Said(~Z, ~Good, z, Sv.Spirv.go(p, y, h)):
  match a:
    case Inl{Tuple{+o, Tuple{+e, g}}}:
      said.good(~Z, ~Good, z, Sv.Spirv.go(p, y, h), safe.end(~Z, ~Good, z, h, p, y, o, e, g))
    case Inr{Inl{Tuple{+w2, Tuple{_, Tuple{i, _}}}}}:
      ih(w2)(i)
    case Inr{Inr{Tuple{_, Tuple{Tuple{kn, _}, _}}}}:
      said.of(~Z, ~Good, z, Sv.Spirv.go(p, y, h), kn(p))

def zero.go(~Z: Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, y: Next(), +h: Host(), e: {Next.is_go(y) == True{} : Bool}) -> Said(~Z, ~Good, z, Sv.Spirv.go(0n, y, h)):
  match y:
    case Sv.Spirv.Next.go{_}:
      Unit{}
    case Sv.Spirv.Next.end{+o}:
      K.ff(Said(~Z, ~Good, z, Sv.Spirv.go(0n, Sv.Spirv.Next.end{o}, h)), e)

# with no step left it is not done, or it has ended before
def zero.after(~Z: Data, ~W: Data, ~Inv: Z -> Host() -> Nat -> W -> Next() -> Type, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +h: Host(), +b: Nat, -w: W, +y: Next(), a: After(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, w, y)) -> Said(~Z, ~Good, z, Sv.Spirv.go(0n, y, h)):
  match a:
    case Inl{Tuple{+o, Tuple{+e, g}}}:
      said.good(~Z, ~Good, z, Sv.Spirv.go(0n, y, h), safe.end(~Z, ~Good, z, h, 0n, y, o, e, g))
    case Inr{Inl{Tuple{_, Tuple{e, _}}}}:
      zero.go(~Z, ~Good, z, y, h, e)
    case Inr{Inr{Tuple{_, Tuple{Tuple{kn, _}, _}}}}:
      said.of(~Z, ~Good, z, Sv.Spirv.go(0n, y, h), kn(0n))

def zero.step(~Z: Data, ~W: Data, ~Inv: Z -> Host() -> Nat -> W -> Next() -> Type, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +h: Host(), +b: Nat, -w: W, +x: Next(), s: Step(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, w, x)) -> Said(~Z, ~Good, z, Sv.Spirv.go(0n, x, h)):
  match s:
    case Tuple{+u, Tuple{+y, Tuple{_, Tuple{g, a}}}}:
      safe.from(~Z, ~Good, z, 0n, Nat.add(u, 1n), 0n, x, y, h, g(0n), zero.after(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, w, y, a), Fu.more(0n, Nat.add(u, 1n), x, h))

def next.step(~Z: Data, ~W: Data, ~Inv: Z -> Host() -> Nat -> W -> Next() -> Type, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +h: Host(), +b: Nat, +p: Nat, -w: W, +x: Next(), s: Step(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, w, x),
  ih: @+w2: W -> @+y: Next() -> Inv(z)(h)(b)(w2)(y) -> Said(~Z, ~Good, z, Sv.Spirv.go(p, y, h))) -> Said(~Z, ~Good, z, Sv.Spirv.go(1n+p, x, h)):
  match s:
    case Tuple{+u, Tuple{+y, Tuple{_, Tuple{g, a}}}}:
      safe.from(~Z, ~Good, z, 1n+p, u, p, x, y, h, (%K.add.comm(u, 1n+p) : {Sv.Spirv.go(_, x, h) == Sv.Spirv.go(p, y, h) : Oc.Outcome}; g(p)), safe.after(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, p, w, y, a, +w2 => i => ih(w2)(y)(i)), Fu.more(1n+p, u, x, h))

# LAW: after any number of steps
def safe(~Z: Data, ~W: Data, ~Inv: Z -> Host() -> Nat -> W -> Next() -> Type, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type, ~step: Step.law(~Z, ~W, ~Inv, ~Left, ~Good), +z: Z, +h: Host(), +b: Nat, f: Nat, +w: W, +x: Next(), i: Inv(z)(h)(b)(w)(x)) -> Said(~Z, ~Good, z, Sv.Spirv.go(f, x, h)):
  match f:
    case 0n:
      zero.step(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, w, x, step(z)(h)(b)(w)(x)(i))
    case 1n+(+p):
      next.step(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, p, w, x, step(z)(h)(b)(w)(x)(i), +w2 => +y => j => safe(~Z, ~W, ~Inv, ~Left, ~Good, ~step, z, h, b, p, w2, y, j))

# One number of steps is enough
# -----------------------------

# what is left after u steps and one more
def rest.is(+b: Nat, +k: Nat, +f: Nat, +u: Nat, +l: Le(u, b)) -> {Nat.add(Enough(b, k), f) == Nat.add(u, 1n+Nat.add(Nat.sub(b, u), Nat.add(Nat.mul(k, 1n+b), f))) : Nat}:
  +m = {Nat.mul(k, 1n+b) : Nat}
  +v = {Nat.sub(b, u) : Nat}
  +r = {Nat.add(m, f) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(1n+b, m), f), Nat.add(1n+b, r), K.add.assoc(1n+b, m, f)) : {_ == Nat.add(u, 1n+Nat.add(v, r)) : Nat}
  %Equal.sym(Nat, Nat.add(u, 1n+Nat.add(v, r)), 1n+Nat.add(u, Nat.add(v, r)), K.add.succ(u, Nat.add(v, r))) : {1n+Nat.add(b, r) == _ : Nat}
  %K.add.assoc(u, v, r) : {1n+Nat.add(b, r) == 1n+_ : Nat}
  %Equal.sym(Nat, Nat.add(u, v), b, K.le.sub(u, b, l)) : {1n+Nat.add(b, r) == 1n+Nat.add(_, r) : Nat}
  {==}

def Later(~Z: Data, ~W: Data, ~Inv: Z -> Host() -> Nat -> W -> Next() -> Type, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +h: Host(), +b: Nat, k: Nat) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+j:
      @+w: W -> @+y: Next() -> @+f: Nat -> Inv(z)(h)(b)(w)(y) -> Left(z)(j)(w) -> Good(z)(Sv.Spirv.go(Nat.add(Enough(b, j), f), y, h))

def later.use(~Z: Data, ~W: Data, ~Inv: Z -> Host() -> Nat -> W -> Next() -> Type, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +h: Host(), +b: Nat, +j: Nat, +w: W, +y: Next(), +f: Nat, i: Inv(z)(h)(b)(w)(y), l: Left(z)(j)(w), ih: Later(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, 1n+j)) ->
  Good(z)(Sv.Spirv.go(Nat.add(Enough(b, j), f), y, h)):
  ih(w)(y)(f)(i)(l)

def later.eq(~Z: Data, ~W: Data, ~Inv: Z -> Host() -> Nat -> W -> Next() -> Type, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +h: Host(), +b: Nat, +k: Nat, +j: Nat, +e: {k == 1n+j : Nat}, +w: W, +y: Next(), +v: Nat, +f: Nat, i: Inv(z)(h)(b)(w)(y), l: Left(z)(j)(w), ih: Later(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, k)) ->
  Good(z)(Sv.Spirv.go(Nat.add(v, Nat.add(Nat.mul(k, 1n+b), f)), y, h)):
  %Equal.sym(Nat, k, 1n+j, e) : Good(z)(Sv.Spirv.go(Nat.add(v, Nat.add(Nat.mul(_, 1n+b), f)), y, h))
  %Equal.sym(Nat, Nat.add(v, Nat.add(Enough(b, j), f)), Nat.add(Enough(b, j), Nat.add(v, f)), K.add.swap(Enough(b, j), v, f)) : Good(z)(Sv.Spirv.go(_, y, h))
  later.use(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, j, w, y, Nat.add(v, f), i, l, (%e : Later(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, _); ih))

def ends.left(~Z: Data, ~W: Data, ~Inv: Z -> Host() -> Nat -> W -> Next() -> Type, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +h: Host(), +b: Nat, +k: Nat, +v: Nat, +f: Nat, +w: W, +y: Next(), i: Inv(z)(h)(b)(w)(y), l: Sigma<&2, &2, Nat, j => K.P2({k == 1n+j : Nat}, Left(z)(j)(w))>, ih: Later(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, k)) ->
  Good(z)(Sv.Spirv.go(Nat.add(v, Nat.add(Nat.mul(k, 1n+b), f)), y, h)):
  match l:
    case Tuple{+j, Tuple{+e, m}}:
      later.eq(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, k, j, e, w, y, v, f, i, m, ih)

def known.left(~Z: Data, ~W: Data, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +h: Host(), +b: Nat, +k: Nat, +v: Nat, +f: Nat, +w: W, +y: Next(), kn: @+k2: Nat -> @+f2: Nat -> Left(z)(k2)(w) -> Good(z)(Sv.Spirv.go(Nat.add(Enough(b, k2), f2), y, h)), l: Sigma<&2, &2, Nat, j => K.P2({k == 1n+j : Nat}, Left(z)(j)(w))>) ->
  Good(z)(Sv.Spirv.go(Nat.add(v, Nat.add(Nat.mul(k, 1n+b), f)), y, h)):
  match l:
    case Tuple{+j, Tuple{+e, m}}:
      %Equal.sym(Nat, k, 1n+j, e) : Good(z)(Sv.Spirv.go(Nat.add(v, Nat.add(Nat.mul(_, 1n+b), f)), y, h))
      %Equal.sym(Nat, Nat.add(v, Nat.add(Enough(b, j), f)), Nat.add(Enough(b, j), Nat.add(v, f)), K.add.swap(Enough(b, j), v, f)) : Good(z)(Sv.Spirv.go(_, y, h))
      kn(j)(Nat.add(v, f))(m)

def ends.after(~Z: Data, ~W: Data, ~Inv: Z -> Host() -> Nat -> W -> Next() -> Type, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +h: Host(), +b: Nat, +k: Nat, +v: Nat, +f: Nat, -w: W, +y: Next(), a: After(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, w, y), l: Left(z)(k)(w), ih: Later(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, k)) ->
  Good(z)(Sv.Spirv.go(Nat.add(v, Nat.add(Nat.mul(k, 1n+b), f)), y, h)):
  match a:
    case Inl{Tuple{+o, Tuple{+e, g}}}:
      safe.end(~Z, ~Good, z, h, Nat.add(v, Nat.add(Nat.mul(k, 1n+b), f)), y, o, e, g)
    case Inr{Inl{Tuple{+w2, Tuple{_, Tuple{i, m}}}}}:
      ends.left(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, k, v, f, w2, y, i, m(k)(l), ih)
    case Inr{Inr{Tuple{+w2, Tuple{Tuple{_, kn}, m}}}}:
      known.left(~Z, ~W, ~Left, ~Good, z, h, b, k, v, f, w2, y, kn, m(k)(l))

def ends.step(~Z: Data, ~W: Data, ~Inv: Z -> Host() -> Nat -> W -> Next() -> Type, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type, +z: Z, +h: Host(), +b: Nat, +k: Nat, +f: Nat, -w: W, +x: Next(), s: Step(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, w, x), l: Left(z)(k)(w), ih: Later(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, k)) ->
  Good(z)(Sv.Spirv.go(Nat.add(Enough(b, k), f), x, h)):
  match s:
    case Tuple{+u, Tuple{+y, Tuple{+le, Tuple{g, a}}}}:
      +v = {Nat.sub(b, u) : Nat}
      +n = {Nat.add(v, Nat.add(Nat.mul(k, 1n+b), f)) : Nat}
      %Equal.sym(Nat, Nat.add(Enough(b, k), f), Nat.add(u, 1n+n), rest.is(b, k, f, u, le)) : Good(z)(Sv.Spirv.go(_, x, h))
      %Equal.sym(Oc.Outcome, Sv.Spirv.go(Nat.add(u, 1n+n), x, h), Sv.Spirv.go(n, y, h), g(n)) : Good(z)(_)
      ends.after(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, k, v, f, w, y, a, l, ih)

# LAW: with at most k steps left after the next one, so many steps of the host are enough, and more change nothing
def ends(~Z: Data, ~W: Data, ~Inv: Z -> Host() -> Nat -> W -> Next() -> Type, ~Left: Z -> Nat -> W -> Data, ~Good: Z -> Oc.Outcome -> Type, ~step: Step.law(~Z, ~W, ~Inv, ~Left, ~Good), +z: Z, +h: Host(), +b: Nat, k: Nat, +f: Nat, +w: W, +x: Next(), i: Inv(z)(h)(b)(w)(x), l: Left(z)(k)(w)) ->
  Good(z)(Sv.Spirv.go(Nat.add(Enough(b, k), f), x, h)):
  match k:
    case 0n:
      ends.step(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, 0n, f, w, x, step(z)(h)(b)(w)(x)(i), l, Unit{})
    case 1n+(+j):
      ends.step(~Z, ~W, ~Inv, ~Left, ~Good, z, h, b, 1n+j, f, w, x, step(z)(h)(b)(w)(x)(i), l, +w2 => +y => +g => i2 => l2 => ends(~Z, ~W, ~Inv, ~Left, ~Good, ~step, z, h, b, j, g, w2, y, i2, l2))

# A use with real types, so that our solver checks the templates above: a run that has ended
# -------------------------------------------------------------------------------------------

def real.inv(z: Unit, h: Host(), b: Nat, w: Unit, x: Next()) -> Type:
  match x:
    case Sv.Spirv.Next.end{Oc.Outcome.no_result{}}:
      Unit
    case _:
      Empty

def real.left(z: Unit, k: Nat, w: Unit) -> Data:
  Unit

def real.good(z: Unit, o: Oc.Outcome) -> Type:
  {o == Oc.Outcome.no_result{} : Oc.Outcome}

def real.go(+h: Host(), +f: Nat) -> {Sv.Spirv.go(1n+f, Sv.Spirv.Next.end{Oc.Outcome.no_result{}}, h) == Sv.Spirv.go(f, Sv.Spirv.Next.end{Oc.Outcome.no_result{}}, h) : Oc.Outcome}:
  Equal.sym(Oc.Outcome, Sv.Spirv.go(f, Sv.Spirv.Next.end{Oc.Outcome.no_result{}}, h), Oc.Outcome.no_result{}, Fu.ended(f, Oc.Outcome.no_result{}, h))

def real.at(+z: Unit, +h: Host(), +b: Nat, +w: Unit, x: Next(), i: real.inv(z, h, b, w, x)) -> Step(~Unit, ~Unit, ~real.inv, ~real.left, ~real.good, z, h, b, w, x):
  match x i:
    case Sv.Spirv.Next.end{Oc.Outcome.no_result{}} _:
      Tuple{0n, Tuple{Sv.Spirv.Next.end{Oc.Outcome.no_result{}}, Tuple{K.le.of_zero(b), Tuple{+f => real.go(h, f), Inl{Tuple{Oc.Outcome.no_result{}, Tuple{{==}, {==}}}}}}}}
    case Sv.Spirv.Next.end{Oc.Outcome.halt{+a, +c}} e:
      Empty.absurd(Step(~Unit, ~Unit, ~real.inv, ~real.left, ~real.good, z, h, b, w, Sv.Spirv.Next.end{Oc.Outcome.halt{a, c}}), e)
    case Sv.Spirv.Next.end{Oc.Outcome.yield{+a}} e:
      Empty.absurd(Step(~Unit, ~Unit, ~real.inv, ~real.left, ~real.good, z, h, b, w, Sv.Spirv.Next.end{Oc.Outcome.yield{a}}), e)
    case Sv.Spirv.Next.end{Oc.Outcome.out_of_memory{}} e:
      Empty.absurd(Step(~Unit, ~Unit, ~real.inv, ~real.left, ~real.good, z, h, b, w, Sv.Spirv.Next.end{Oc.Outcome.out_of_memory{}}), e)
    case Sv.Spirv.Next.end{Oc.Outcome.out_of_stack{}} e:
      Empty.absurd(Step(~Unit, ~Unit, ~real.inv, ~real.left, ~real.good, z, h, b, w, Sv.Spirv.Next.end{Oc.Outcome.out_of_stack{}}), e)
    case Sv.Spirv.Next.end{Oc.Outcome.refused{}} e:
      Empty.absurd(Step(~Unit, ~Unit, ~real.inv, ~real.left, ~real.good, z, h, b, w, Sv.Spirv.Next.end{Oc.Outcome.refused{}}), e)
    case Sv.Spirv.Next.end{Oc.Outcome.unsupported{}} e:
      Empty.absurd(Step(~Unit, ~Unit, ~real.inv, ~real.left, ~real.good, z, h, b, w, Sv.Spirv.Next.end{Oc.Outcome.unsupported{}}), e)
    case Sv.Spirv.Next.end{Oc.Outcome.trap{}} e:
      Empty.absurd(Step(~Unit, ~Unit, ~real.inv, ~real.left, ~real.good, z, h, b, w, Sv.Spirv.Next.end{Oc.Outcome.trap{}}), e)
    case Sv.Spirv.Next.end{Oc.Outcome.not_done{}} e:
      Empty.absurd(Step(~Unit, ~Unit, ~real.inv, ~real.left, ~real.good, z, h, b, w, Sv.Spirv.Next.end{Oc.Outcome.not_done{}}), e)
    case Sv.Spirv.Next.go{+t} e:
      Empty.absurd(Step(~Unit, ~Unit, ~real.inv, ~real.left, ~real.good, z, h, b, w, Sv.Spirv.Next.go{t}), e)

# the law of a step comes as the name of a def
def real.step(+z: Unit, +h: Host(), +b: Nat, +w: Unit, +x: Next(), i: real.inv(z, h, b, w, x)) -> Step(~Unit, ~Unit, ~real.inv, ~real.left, ~real.good, z, h, b, w, x):
  real.at(z, h, b, w, x, i)

def real.safe(+h: Host(), +f: Nat) -> Said(~Unit, ~real.good, Unit{}, Sv.Spirv.go(f, Sv.Spirv.Next.end{Oc.Outcome.no_result{}}, h)):
  safe(~Unit, ~Unit, ~real.inv, ~real.left, ~real.good, ~real.step, Unit{}, h, 0n, f, Unit{}, Sv.Spirv.Next.end{Oc.Outcome.no_result{}}, Unit{})

def real.ends(+h: Host(), +f: Nat) -> real.good(Unit{}, Sv.Spirv.go(Nat.add(Enough(0n, 0n), f), Sv.Spirv.Next.end{Oc.Outcome.no_result{}}, h)):
  ends(~Unit, ~Unit, ~real.inv, ~real.left, ~real.good, ~real.step, Unit{}, h, 0n, 0n, f, Unit{}, Sv.Spirv.Next.end{Oc.Outcome.no_result{}}, Unit{}, Unit{})

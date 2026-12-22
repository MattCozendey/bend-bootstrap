# flat: the code of a term costs at most the words of the term
# ============================================================
#
# With s the variables that a code needs, 4 for each of them (up to the last one) and the
# cost of the code are at most the words of the term and of the arguments that wait. The 4
# pay for the trims: two codes that need the variables a and b have two trims, and each
# takes 2 words for at most as many variables as the shorter one of a and b.
#
# The sums are proven by the solver of ../../Naive/proofs/lin.bend.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../shared/wasm/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/lin.bend as Li
import ./cost.bend as C
import ./asks.bend as A

def Me() -> Data:
  Maybe<&2, List<&2, Word(8n)>>

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

def Mask() -> Data:
  List<&2, Bool>

def Len(s: List<&2, Bool>) -> Nat:
  List.length(&2, Bool, s)

# Masks
# -----

def or.len(a: List<&2, Bool>, b: List<&2, Bool>) -> {Len(Nv.Mask.or(a, b)) == Nat.max(Len(a), Len(b)) : Nat}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{_, +xs} Con{_, +ys}:
      Equal.cong(Nat, Nat, n => 1n+n, Len(Nv.Mask.or(xs, ys)), Nat.max(Len(xs), Len(ys)), or.len(xs, ys))

def tail.len(a: List<&2, Bool>) -> Le(Len(Nv.Mask.tail(a)), Len(a)):
  match a:
    case Nil{}:
      {==}
    case Con{_, +xs}:
      A.le.more(1n, Len(xs))

def one.len(i: Nat) -> {Len(Nv.Mask.one(i)) == 1n+i : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, n => 1n+n, Len(Nv.Mask.one(p)), 1n+p, one.len(p))

def min.max(a: Nat, b: Nat) -> {Nat.add(Nat.min(a, b), Nat.max(a, b)) == Nat.add(a, b) : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      Equal.cong(Nat, Nat, n => 1n+n, p, Nat.add(p, 0n), Equal.sym(Nat, Nat.add(p, 0n), p, K.add.zero(p)))
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.min(p, q), 1n+Nat.max(p, q)), Nat.add(p, 1n+q),
        Equal.trans(Nat, Nat.add(Nat.min(p, q), 1n+Nat.max(p, q)), 1n+Nat.add(Nat.min(p, q), Nat.max(p, q)), Nat.add(p, 1n+q), K.add.succ(Nat.min(p, q), Nat.max(p, q)),
          Equal.trans(Nat, 1n+Nat.add(Nat.min(p, q), Nat.max(p, q)), 1n+Nat.add(p, q), Nat.add(p, 1n+q), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.min(p, q), Nat.max(p, q)), Nat.add(p, q), min.max(p, q)), Equal.sym(Nat, Nat.add(p, 1n+q), 1n+Nat.add(p, q), K.add.succ(p, q)))))

def min.sym(a: Nat, b: Nat) -> {Nat.min(a, b) == Nat.min(b, a) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, n => 1n+n, Nat.min(p, q), Nat.min(q, p), min.sym(p, q))

# Instructions
# ------------

# what the instructions ops ask for
def Ops.words(ops: List<&2, Nv.Op>) -> Nat:
  match ops:
    case Nil{}:
      0n
    case Con{Nv.Op.open{_}, rest}:
      Ops.words(rest)
    case Con{Nv.Op.con{_, _}, rest}:
      2n+Ops.words(rest)
    case Con{Nv.Op.unpair{_}, rest}:
      Nat.add(32n, Ops.words(rest))

def Words(o: Nv.Ops) -> Nat:
  match o:
    case Nv.Ops{ops, _, _}:
      Ops.words(ops)

def rebuild.words(xs: List<&2, Cd.Atom>, +b: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>) -> {Words(Nv.Ops.rebuild(xs, b, n, ops)) == Nat.add(Nat.mul(2n, List.length(&2, Cd.Atom, xs)), Ops.words(ops)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +k = List.length(&2, Cd.Atom, rest)
      +w = Ops.words(ops)
      Equal.trans(Nat, Words(Nv.Ops.rebuild(rest, Cd.Atom.loc{n}, 1n+n, Con{Nv.Op.con{x, b}, ops})), Nat.add(Nat.mul(2n, k), 2n+w), Nat.add(Nat.mul(2n, 1n+k), w), rebuild.words(rest, Cd.Atom.loc{n}, 1n+n, Con{Nv.Op.con{x, b}, ops}),
        Li.lineq([k, w], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, {==}))

# a trim that has nothing more to go
def trim.end(+xs: List<&2, Cd.Atom>, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +k: Nat) -> Le(Words(Nv.Ops.rebuild(xs, e, n, ops)), Nat.add(Nat.mul(2n, Nat.add(List.length(&2, Cd.Atom, xs), k)), Ops.words(ops))):
  %Equal.sym(Nat, Words(Nv.Ops.rebuild(xs, e, n, ops)), Nat.add(Nat.mul(2n, List.length(&2, Cd.Atom, xs)), Ops.words(ops)), rebuild.words(xs, e, n, ops)) : Le(_, Nat.add(Nat.mul(2n, Nat.add(List.length(&2, Cd.Atom, xs), k)), Ops.words(ops)))
  Li.lin([List.length(&2, Cd.Atom, xs), Ops.words(ops), k], Nil{}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{1n}}, {==}, {==})

# a trim takes 2 words for each entry before the last one that goes: r of them are to go
def trim.go(a: List<&2, Bool>, b: List<&2, Bool>, r: Nat, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +xs: List<&2, Cd.Atom>, g: {Nv.Mask.gone(a, b) == r : Nat}) ->
  Le(Words(Nv.Ops.trim.go(a, b, r, e, n, ops, xs)), Nat.add(Nat.mul(2n, Nat.add(List.length(&2, Cd.Atom, xs), Nat.min(Len(a), Len(b)))), Ops.words(ops))):
  match a b r:
    case Nil{} _ 0n:
      trim.end(xs, e, n, ops, 0n)
    case Nil{} _ 1n+_:
      trim.end(xs, Cd.Atom.nil{}, n, ops, 0n)
    case Con{True{}, +a2} +b0 0n:
      trim.end(xs, e, n, ops, Nat.min(1n+Len(a2), Len(b0)))
    case Con{True{}, +a2} Nil{} 1n+(+r2):
      K.zero.succ(Le(Words(Nv.Ops.trim.go(Con{True{}, a2}, Nil{}, 1n+r2, e, n, ops, xs)), Nat.add(Nat.mul(2n, Nat.add(List.length(&2, Cd.Atom, xs), Nat.min(1n+Len(a2), 0n))), Ops.words(ops))), r2, g)
    case Con{True{}, +a2} Con{_, +b2} 1n+(+r2):
      +k = List.length(&2, Cd.Atom, xs)
      +m = Nat.min(Len(a2), Len(b2))
      +x = Words(Nv.Ops.trim.go(a2, b2, 1n+r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}))
      Li.lin([x, k, m, Ops.words(ops)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, {==}, (trim.go(a2, b2, 1n+r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}, g), {==}))
    case Con{False{}, +a2} Nil{} 0n:
      trim.end(xs, e, n, ops, 0n)
    case Con{False{}, +a2} Nil{} 1n+(+r2):
      K.zero.succ(Le(Words(Nv.Ops.trim.go(Con{False{}, a2}, Nil{}, 1n+r2, e, n, ops, xs)), Nat.add(Nat.mul(2n, Nat.add(List.length(&2, Cd.Atom, xs), Nat.min(1n+Len(a2), 0n))), Ops.words(ops))), r2, g)
    case Con{False{}, +a2} Con{True{}, +b2} 0n:
      trim.end(xs, e, n, ops, 1n+Nat.min(Len(a2), Len(b2)))
    case Con{False{}, +a2} Con{False{}, +b2} 0n:
      trim.end(xs, e, n, ops, 1n+Nat.min(Len(a2), Len(b2)))
    case Con{False{}, +a2} Con{True{}, +b2} 1n+(+r2):
      +k = List.length(&2, Cd.Atom, xs)
      +m = Nat.min(Len(a2), Len(b2))
      +x = Words(Nv.Ops.trim.go(a2, b2, r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, xs))
      Li.lin([x, k, m, Ops.words(ops)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, {==}, (trim.go(a2, b2, r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, xs, K.succ.inj(Nv.Mask.gone(a2, b2), r2, g)), {==}))
    case Con{False{}, +a2} Con{False{}, +b2} 1n+(+r2):
      +k = List.length(&2, Cd.Atom, xs)
      +m = Nat.min(Len(a2), Len(b2))
      +x = Words(Nv.Ops.trim.go(a2, b2, 1n+r2, e, n, ops, xs))
      Li.lin([x, k, m, Ops.words(ops)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, {==}, (trim.go(a2, b2, 1n+r2, e, n, ops, xs, g), {==}))

# the words of one trim
def Trim(+a: List<&2, Bool>, +b: List<&2, Bool>, e: Cd.Atom, n: Nat) -> Nat:
  Words(Nv.Ops.trim(a, b, e, n, Nil{}))

def trim.min(+a: List<&2, Bool>, +b: List<&2, Bool>, +e: Cd.Atom, +n: Nat) -> Le(Trim(a, b, e, n), Nat.mul(2n, Nat.min(Len(a), Len(b)))):
  Li.lin([Trim(a, b, e, n), Nat.min(Len(a), Len(b))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{1n}}}, Li.Ex.k{0n}}}], Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}, {==}, (trim.go(a, b, Nv.Mask.gone(a, b), e, n, Nil{}, Nil{}, {==}), {==}))

# the variables of two codes, and the two trims between them. (s has no variable that a
# and b do not have)
def trims.le(+a: List<&2, Bool>, +b: List<&2, Bool>, +s: List<&2, Bool>, hs: Le(Len(s), Nat.max(Len(a), Len(b))), +e1: Cd.Atom, +n1: Nat, +e2: Cd.Atom, +n2: Nat) ->
  Le(Nat.add(Nat.mul(4n, Len(s)), Nat.add(Trim(a, b, e1, n1), Trim(b, a, e2, n2))), Nat.add(Nat.mul(4n, Len(a)), Nat.mul(4n, Len(b)))):
  +m = Nat.min(Len(a), Len(b))
  +x = Nat.max(Len(a), Len(b))
  +g = min.max(Len(a), Len(b))
  Li.lin([Len(s), x, Trim(a, b, e1, n1), m, Trim(b, a, e2, n2), Len(a), Len(b)], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Hy{4n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.mul{4n, Li.Ex.v{6n}}}, {==}, (hs, (trim.min(a, b, e1, n1), (%Equal.sym(Nat, Nat.min(Len(a), Len(b)), Nat.min(Len(b), Len(a)), min.sym(Len(a), Len(b))) : Le(Trim(b, a, e2, n2), Nat.mul(2n, _)); trim.min(b, a, e2, n2), (%g : Le(Nat.add(m, x), _); K.le.refl(Nat.add(m, x)), {==})))))

# or has no more variables than the longer one
def or.max(+a: List<&2, Bool>, +b: List<&2, Bool>) -> Le(Len(Nv.Mask.or(a, b)), Nat.max(Len(a), Len(b))):
  %or.len(a, b) : Le(Len(Nv.Mask.or(a, b)), _)
  K.le.refl(Len(Nv.Mask.or(a, b)))

def max.sym(a: Nat, b: Nat) -> {Nat.max(a, b) == Nat.max(b, a) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, n => 1n+n, Nat.max(p, q), Nat.max(q, p), max.sym(p, q))

def or.max2(+a: List<&2, Bool>, +b: List<&2, Bool>) -> Le(Len(Nv.Mask.or(a, b)), Nat.max(Len(b), Len(a))):
  %max.sym(Len(a), Len(b)) : Le(Len(Nv.Mask.or(a, b)), _)
  or.max(a, b)

# Codes
# -----

def Code.is_split(c: Cd.Code) -> Bool:
  match c:
    case Cd.Code.split{_, _, _}:
      True{}
    case _:
      False{}

def no_split(c: Cd.Code) -> Data:
  {Code.is_split(c) == False{} : Bool}

# the cost of an open looks at the code after it only when that is a split
def open.near(a: Cd.Atom, d: Cd.Code, h: no_split(d)) -> {C.Code.cost(Cd.Code.open{a, d}, True{}) == C.Code.cost(d, False{}) : Nat}:
  match d:
    case Cd.Code.split{+q, +a3, +d2}:
      K.ft({C.Code.cost(Cd.Code.open{a, Cd.Code.split{q, a3, d2}}, True{}) == C.Code.cost(Cd.Code.split{q, a3, d2}, False{}) : Nat}, h)
    case Cd.Code.ret{_}:
      {==}
    case Cd.Code.lit{_}:
      {==}
    case Cd.Code.eval{_}:
      {==}
    case Cd.Code.app{_, _, _}:
      {==}
    case Cd.Code.apply{_, _, _}:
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
    case Cd.Code.min{_, _}:
      {==}
    case Cd.Code.cut{_, _}:
      {==}
    case Cd.Code.more{_, _, _}:
      {==}
    case Cd.Code.stuck{}:
      {==}

# c costs at most k, also right after a cut
def Both(c: Cd.Code, +k: Nat) -> Data:
  K.P2(no_split(c), K.P2(Le(C.Code.cost(c, False{}), k), Le(C.Code.cost(c, True{}), k)))

def both.open(+a: Cd.Atom, +c: Cd.Code, +k: Nat, h: Both(c, k)) -> Both(Cd.Code.open{a, c}, k):
  (n, h2) = h
  (+x, _) = h2
  ({==}, (%Equal.sym(Nat, C.Code.cost(Cd.Code.open{a, c}, False{}), C.Code.cost(c, False{}), A.open.far(a, c)) : Le(_, k); x, %Equal.sym(Nat, C.Code.cost(Cd.Code.open{a, c}, True{}), C.Code.cost(c, False{}), open.near(a, c, n)) : Le(_, k); x))

def both.con(-a: Cd.Atom, -b: Cd.Atom, -c: Cd.Code, -k: Nat, h: Both(c, k)) -> Both(Cd.Code.con{a, b, c}, 2n+k):
  (_, h2) = h
  (+x, _) = h2
  ({==}, (x, x))

def both.unpair(-a: Cd.Atom, -c: Cd.Code, -k: Nat, h: Both(c, k)) -> Both(Cd.Code.unpair{a, c}, Nat.add(32n, k)):
  (_, h2) = h
  (+x, _) = h2
  ({==}, (x, x))

def both.more(-c: Cd.Code, +k: Nat, -m: Nat, h: Both(c, k), +g: {k == m : Nat}) -> Both(c, m):
  %g : Both(c, _)
  h

def ops.both(ops: List<&2, Nv.Op>, +c: Cd.Code, +k: Nat, h: Both(c, k)) -> Both(Nv.Ops.code(ops, c), Nat.add(Ops.words(ops), k)):
  match ops:
    case Nil{}:
      h
    case Con{Nv.Op.open{+a}, +rest}:
      ops.both(rest, Cd.Code.open{a, c}, k, both.open(a, c, k, h))
    case Con{Nv.Op.con{+a, +b}, +rest}:
      +w = Ops.words(rest)
      both.more(Nv.Ops.code(rest, Cd.Code.con{a, b, c}), Nat.add(w, 2n+k), Nat.add(2n+w, k), ops.both(rest, Cd.Code.con{a, b, c}, 2n+k, both.con(a, b, c, k, h)),
        Li.lineq([w, k], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}))
    case Con{Nv.Op.unpair{+a}, +rest}:
      +w = Ops.words(rest)
      both.more(Nv.Ops.code(rest, Cd.Code.unpair{a, c}), Nat.add(w, Nat.add(32n, k)), Nat.add(Nat.add(32n, w), k), ops.both(rest, Cd.Code.unpair{a, c}, Nat.add(32n, k), both.unpair(a, c, k, h)),
        Li.lineq([w, k], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{32n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}))

def ops.under(ops: List<&2, Nv.Op>, -c: Cd.Code, -most: Nat, h: A.Under(c, most)) -> A.Under(Nv.Ops.code(ops, c), most):
  match ops:
    case Nil{}:
      h
    case Con{Nv.Op.open{+a}, +rest}:
      ops.under(rest, Cd.Code.open{a, c}, most, h)
    case Con{Nv.Op.con{+a, +b}, +rest}:
      ops.under(rest, Cd.Code.con{a, b, c}, most, h)
    case Con{Nv.Op.unpair{+a}, +rest}:
      ops.under(rest, Cd.Code.unpair{a, c}, most, h)

def if.le(-c: Cd.Code, -k: Nat, b: Bool, x: Le(C.Code.cost(c, False{}), k), y: Le(C.Code.cost(c, True{}), k)) -> Le(C.Code.cost(c, b), k):
  match b:
    case True{}:
      y
    case False{}:
      x

# what b picks costs at most k, and it has good blocks
def any(-c: Cd.Code, -k: Nat, h: Both(c, k), b: Bool) -> Le(C.Code.cost(c, b), k):
  (_, h2) = h
  (x, y) = h2
  if.le(c, k, b, x, y)

# c after the cut that gives it its values
def enter.both(ds: List<&2, Nv.Pend>, me: Me(), +a: Cd.Atom, +p: Cd.Atom, +c: Cd.Code) -> Both(Nv.Code.enter(ds, me, a, p, c), C.Code.cost(c, C.Pend.near(ds, me))):
  match ds me:
    case Nil{} None{}:
      ({==}, (K.le.refl(C.Code.cost(c, False{})), K.le.refl(C.Code.cost(c, False{}))))
    case Nil{} Some{_}:
      ({==}, (K.le.refl(C.Code.cost(c, True{})), K.le.refl(C.Code.cost(c, True{}))))
    case Con{_, _} _:
      ({==}, (K.le.refl(C.Code.cost(c, True{})), K.le.refl(C.Code.cost(c, True{}))))

def enter.under(ds: List<&2, Nv.Pend>, me: Me(), -a: Cd.Atom, -p: Cd.Atom, -c: Cd.Code, -most: Nat, h: A.Under(c, most)) -> A.Under(Nv.Code.enter(ds, me, a, p, c), most):
  match ds me:
    case Nil{} None{}:
      h
    case Nil{} Some{_}:
      h
    case Con{_, _} _:
      h

def Near(ds: List<&2, Nv.Pend>, me: Me(), c: Cd.Code) -> Nat:
  C.Code.cost(c, C.Pend.near(ds, me))

def ops.enter(+me: Me(), o: Nv.Ops, +ds: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code) -> Both(Nv.Ops.enter(me, o, ds, p, c), Nat.add(Words(o), Near(ds, me, c))):
  match o:
    case Nv.Ops{+ops, +a, _}:
      ops.both(ops, Nv.Code.enter(ds, me, a, p, c), Near(ds, me, c), enter.both(ds, me, a, p, c))

def enter.u(+me: Me(), o: Nv.Ops, +ds: List<&2, Nv.Pend>, -p: Cd.Atom, -c: Cd.Code, -most: Nat, h: A.Under(c, most)) -> A.Under(Nv.Ops.enter(me, o, ds, p, c), most):
  match o:
    case Nv.Ops{+ops, +a, _}:
      ops.under(ops, Nv.Code.enter(ds, me, a, p, c), most, enter.under(ds, me, a, p, c, most, h))

# a trim, then c
def trim.both(+me: Me(), +a: List<&2, Bool>, +b: List<&2, Bool>, +e: Cd.Atom, +n: Nat, +ds: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code) -> Both(Nv.Code.trim(me, a, b, e, n, ds, p, c), Nat.add(Trim(a, b, e, n), Near(ds, me, c))):
  ops.enter(me, Nv.Ops.trim(a, b, e, n, Nil{}), ds, p, c)

def trim.under(+me: Me(), +a: List<&2, Bool>, +b: List<&2, Bool>, +e: Cd.Atom, +n: Nat, +ds: List<&2, Nv.Pend>, -p: Cd.Atom, -c: Cd.Code, -most: Nat, h: A.Under(c, most)) -> A.Under(Nv.Code.trim(me, a, b, e, n, ds, p, c), most):
  enter.u(me, Nv.Ops.trim(a, b, e, n, Nil{}), ds, p, c, most, h)

# Frames
# ------

# where the second trim of a frame starts
def Ops.level(o: Nv.Ops) -> Nat:
  match o:
    case Nv.Ops{_, _, n}:
      n

def wait.of(o: Nv.Ops, +a: List<&2, Bool>, +b: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code) ->
  Both(Nv.Code.wait.of(o, a, b, f, c), Nat.add(Words(o), Nat.add(3n, Nat.add(Trim(b, a, Nv.Atom.e(), Ops.level(o)), C.Code.cost(c, False{}))))):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      +t = Nv.Code.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c)
      +k = Nat.add(Trim(b, a, Nv.Atom.e(), n), C.Code.cost(c, False{}))
      +y = any(t, k, trim.both(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c), False{})
      ops.both(ops, Cd.Code.push{f, [x], t}, Nat.add(3n, k), ({==}, (y, y)))

# the variables of the frame f and of the code c, the trims, the frame, and c
def wait.le(+a: List<&2, Bool>, +b: List<&2, Bool>, +s: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code, +near: Bool, hs: Le(Len(s), Nat.max(Len(a), Len(b)))) ->
  Le(Nat.add(Nat.mul(4n, Len(s)), C.Code.cost(Nv.Code.wait(a, b, f, c), near)), Nat.add(Nat.add(Nat.mul(4n, Len(a)), Nat.mul(4n, Len(b))), Nat.add(3n, C.Code.cost(c, False{})))):
  +o = Nv.Ops.trim(a, b, Nv.Atom.e(), 1n, Nil{})
  +t1 = Trim(a, b, Nv.Atom.e(), 1n)
  +t2 = Trim(b, a, Nv.Atom.e(), Ops.level(o))
  +k = C.Code.cost(c, False{})
  Li.lin([Len(s), t1, t2, Len(a), Len(b), C.Code.cost(Nv.Code.wait(a, b, f, c), near), k], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.mul{4n, Li.Ex.v{4n}}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{6n}}}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.mul{4n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{6n}}}, {==}, (trims.le(a, b, s, hs, Nv.Atom.e(), 1n, Nv.Atom.e(), Ops.level(o)), (any(Nv.Code.wait(a, b, f, c), Nat.add(t1, Nat.add(3n, Nat.add(t2, k))), wait.of(o, a, b, f, c), near), {==})))

def wait.of.under(o: Nv.Ops, +a: List<&2, Bool>, +b: List<&2, Bool>, -f: Cd.Code, -c: Cd.Code, -most: Nat, x: Le(C.Code.cost(f, False{}), most), y: A.Under(f, most), z: A.Under(c, most)) -> A.Under(Nv.Code.wait.of(o, a, b, f, c), most):
  match o:
    case Nv.Ops{+ops, +e, +n}:
      ops.under(ops, Cd.Code.push{f, [e], Nv.Code.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c)}, most, (x, (y, trim.under(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c, most, z))))

def wait.under(+a: List<&2, Bool>, +b: List<&2, Bool>, -f: Cd.Code, -c: Cd.Code, -most: Nat, x: Le(C.Code.cost(f, False{}), most), y: A.Under(f, most), z: A.Under(c, most)) -> A.Under(Nv.Code.wait(a, b, f, c), most):
  wait.of.under(Nv.Ops.trim(a, b, Nv.Atom.e(), 1n, Nil{}), a, b, f, c, most, x, y, z)

# The code of a term
# ------------------

# 4 for each variable, and the cost of c
def Big(s: List<&2, Bool>, c: Cd.Code, near: Bool) -> Nat:
  Nat.add(Nat.mul(4n, Len(s)), C.Code.cost(c, near))

# the arguments of a spine
def Spine.le(p: Nv.Spine, W: Nat) -> Data:
  match p:
    case Nv.Spine.none{}:
      Ok(True{})
    case Nv.Spine.of{_, ds, _}:
      Le(Nat.mul(4n, Len(ds)), W)

# M: the words of the term and of the arguments that wait; W: those of the term alone; most:
# those that a block may ask for
def Fit(o: Nv.Out, +near: Bool, +M: Nat, +W: Nat, +most: Nat) -> Data:
  match o:
    case Nv.Out{+s, +c, +r, +a, p}:
      K.P2(Le(Big(s, c, near), M), K.P2(Le(Big(s, r, near), M), K.P2(Le(Big(s, a, False{}), W), K.P2(Spine.le(p, W), K.P2(A.Under(c, most), K.P2(A.Under(r, most), A.Under(a, most)))))))

def Pw(ds: List<&2, Nv.Pend>, me: Me()) -> Nat:
  C.Pend.words(ds, me)

# when the next argument is a pair in one entry: the code takes it as one, or it costs 22
# words less than it may
def Front(ds: List<&2, Nv.Pend>, o: Nv.Out, +M: Nat) -> Data:
  match ds o:
    case Con{Nv.Pend.two{_}, _} Nv.Out{+s, +c, _, _, _}:
      Ok(Bool.or(C.Code.is_front(c), Nat.is_le(Nat.add(22n, Big(s, c, True{})), M)))
    case _ _:
      Ok(True{})

def value.fit(+s: List<&2, Bool>, +c: Cd.Code, -near: Bool, -M: Nat, +W: Nat, -most: Nat, +h: Le(Big(s, c, near), M), h0: Le(Nat.mul(4n, Len(s)), W), +u: A.Under(c, most)) -> Fit(Nv.Out.value(s, c), near, M, W, most):
  (h, (h, (Li.lin([Len(s), W], [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{1n}, {==}, (h0, {==})), ({==}, (u, (u, {==}))))))

def run.fit(+s: List<&2, Bool>, +c: Cd.Code, +W: Nat, -most: Nat, h: Le(Big(s, c, False{}), W), +h2: Le(Nat.add(Nat.mul(4n, Len(s)), 2n), W), hb: Le(C.Code.cost(c, False{}), most), +u: A.Under(c, most)) -> Fit(Nv.Out.run(s, c), False{}, W, W, most):
  (h, (h2, (Li.lin([Len(s), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{1n}, {==}, (h2, {==})), ({==}, (u, ((hb, (u, {==})), {==}))))))

# Terms that take no argument
# ---------------------------

def leaf.of(o: Nv.Ops, +t: Bool, +c: Cd.Code) -> Both(Nv.Pend.leaf.of(o, t, c), Nat.add(Words(o), Nat.add(3n, C.Code.cost(c, False{})))):
  match o:
    case Nv.Ops{+ops, +p, _}:
      +k = C.Code.cost(c, False{})
      ops.both(ops, Cd.Code.push{Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [p], Cd.Code.cut{[Nv.Atom.e()], c}}, Nat.add(3n, k), ({==}, (K.le.refl(3n+k), K.le.refl(3n+k))))

def leaf.of.under(o: Nv.Ops, -t: Bool, -c: Cd.Code, +most: Nat, h: A.Under(c, most)) -> A.Under(Nv.Pend.leaf.of(o, t, c), most):
  match o:
    case Nv.Ops{+ops, +p, _}:
      ops.under(ops, Cd.Code.push{Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [p], Cd.Code.cut{[Nv.Atom.e()], c}}, most, (K.le.of_zero(most), ({==}, h)))

# the instructions that take a pair in one entry apart ask for 40 words
def args.words(ds: List<&2, Nv.Pend>, -p: Cd.Atom, -n: Nat, +ops: List<&2, Nv.Op>, me: Me()) -> Le(Nat.add(3n, Words(Nv.Pend.args.ops(ds, p, n, ops))), Nat.add(Pw(ds, me), Nat.add(3n, Ops.words(ops)))):
  match ds me:
    case Con{Nv.Pend.two{_}, _} _:
      Li.lin([Ops.words(ops)], Nil{}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.k{43n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}}, {==}, {==})
    case Con{Nv.Pend.arg{_}, _} _:
      Li.lin([Ops.words(ops)], Nil{}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{27n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}}, {==}, {==})
    case Con{Nv.Pend.field{_}, _} _:
      Li.lin([Ops.words(ops)], Nil{}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{27n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}}, {==}, {==})
    case Con{Nv.Pend.fields{_, _}, _} _:
      Li.lin([Ops.words(ops)], Nil{}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{27n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}}, {==}, {==})
    case Nil{} Some{_}:
      Li.lin([Ops.words(ops)], Nil{}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{27n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}}, {==}, {==})
    case Nil{} None{}:
      K.le.refl(3n+Ops.words(ops))

# c with the arguments that wait costs as much more as they bring
def leaf.cost(ds: List<&2, Nv.Pend>, me: Me(), +c: Cd.Code) -> Le(C.Code.cost(Nv.Pend.leaf(ds, me, c), C.Pend.near(ds, me)), Nat.add(Pw(ds, me), C.Code.cost(c, False{}))):
  match ds me:
    case Nil{} None{}:
      K.le.refl(C.Code.cost(c, False{}))
    case Nil{} Some{_}:
      A.le.more(27n, C.Code.cost(c, False{}))
    case Con{Nv.Pend.two{+t}, +rest} _:
      any(Nv.Pend.leaf(Con{Nv.Pend.two{t}, rest}, None{}, c), Nat.add(43n, C.Code.cost(c, False{})), leaf.of(Nv.Pend.args.ops(Con{Nv.Pend.two{t}, rest}, Nv.Atom.p(), 3n, Nil{}), Nv.Pend.is_raw(Con{Nv.Pend.two{t}, rest}), c), True{})
    case Con{Nv.Pend.arg{+t}, +rest} _:
      +ds1 = {Con{Nv.Pend.arg{t}, rest} : List<&2, Nv.Pend>}
      K.le.trans(C.Code.cost(Nv.Pend.leaf(ds1, None{}, c), True{}), 3n+C.Code.cost(c, False{}), 27n+C.Code.cost(c, False{}), any(Nv.Pend.leaf(ds1, None{}, c), 3n+C.Code.cost(c, False{}), leaf.of(Nv.Ops{Nil{}, Nv.Atom.p(), 3n}, Nv.Pend.is_raw(ds1), c), True{}), A.le.more(24n, C.Code.cost(c, False{})))
    case Con{Nv.Pend.field{+t}, +rest} _:
      +ds1 = {Con{Nv.Pend.field{t}, rest} : List<&2, Nv.Pend>}
      K.le.trans(C.Code.cost(Nv.Pend.leaf(ds1, None{}, c), True{}), 3n+C.Code.cost(c, False{}), 27n+C.Code.cost(c, False{}), any(Nv.Pend.leaf(ds1, None{}, c), 3n+C.Code.cost(c, False{}), leaf.of(Nv.Ops{Nil{}, Nv.Atom.p(), 3n}, Nv.Pend.is_raw(ds1), c), True{}), A.le.more(24n, C.Code.cost(c, False{})))
    case Con{Nv.Pend.fields{+i, +t}, +rest} _:
      +ds1 = {Con{Nv.Pend.fields{i, t}, rest} : List<&2, Nv.Pend>}
      K.le.trans(C.Code.cost(Nv.Pend.leaf(ds1, None{}, c), True{}), 3n+C.Code.cost(c, False{}), 27n+C.Code.cost(c, False{}), any(Nv.Pend.leaf(ds1, None{}, c), 3n+C.Code.cost(c, False{}), leaf.of(Nv.Ops{Nil{}, Nv.Atom.p(), 3n}, Nv.Pend.is_raw(ds1), c), True{}), A.le.more(24n, C.Code.cost(c, False{})))

def leaf.under(ds: List<&2, Nv.Pend>, me: Me(), -c: Cd.Code, +most: Nat, h: A.Under(c, most)) -> A.Under(Nv.Pend.leaf(ds, me, c), most):
  match ds me:
    case Nil{} None{}:
      h
    case Nil{} Some{_}:
      h
    case Con{+d, +rest} _:
      leaf.of.under(Nv.Pend.args.ops(Con{d, rest}, Nv.Atom.p(), 3n, Nil{}), Nv.Pend.is_raw(Con{d, rest}), c, most, h)

# a term with the words W whose code c takes no argument, with the arguments ds
def leaf.with(+ds: List<&2, Nv.Pend>, +me: Me(), o: Nv.Out, +W: Nat, +most: Nat, h: Fit(o, False{}, W, W, most)) -> Fit(Nv.Out.leaf.with(ds, me, o), C.Pend.near(ds, me), Nat.add(W, Pw(ds, me)), W, most):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (i0, h2) = h
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (u, _) = h5
      +i = i0
      +k = C.Code.cost(c, False{})
      +d = Nv.Pend.leaf(ds, me, c)
      value.fit(s, d, C.Pend.near(ds, me), Nat.add(W, Pw(ds, me)), W, most,
        Li.lin([Len(s), k, W, C.Code.cost(d, C.Pend.near(ds, me)), Pw(ds, me)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}, {==}, (i, (leaf.cost(ds, me, c), {==}))),
        Li.lin([Len(s), k, W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (i, {==})), leaf.under(ds, me, c, most, u))

# what is proven of the code o of a term with the words W and the arguments ds
def Res(+ds: List<&2, Nv.Pend>, +me: Me(), +o: Nv.Out, +W: Nat, +most: Nat) -> Data:
  K.P2(Fit(o, C.Pend.near(ds, me), Nat.add(W, Pw(ds, me)), W, most), Front(ds, o, Nat.add(W, Pw(ds, me))))

def plus.zero(o: Nv.Out, +W: Nat, -most: Nat, h: Fit(o, False{}, W, W, most)) -> Fit(o, False{}, Nat.add(W, 0n), W, most):
  %Equal.sym(Nat, Nat.add(W, 0n), W, K.add.zero(W)) : Fit(o, False{}, _, W, most)
  h

def out.leaf(ds: List<&2, Nv.Pend>, me: Me(), o: Nv.Out, +W: Nat, +most: Nat, h: Fit(o, False{}, W, W, most)) -> Fit(Nv.Out.leaf(ds, me, o), C.Pend.near(ds, me), Nat.add(W, Pw(ds, me)), W, most):
  match ds me:
    case Nil{} None{}:
      plus.zero(o, W, most, h)
    case Nil{} Some{+k}:
      leaf.with(Nil{}, Some{k}, o, W, most, h)
    case Con{+d, +rest} +me0:
      leaf.with(Con{d, rest}, me0, o, W, most, h)

def leaf.front(ds: List<&2, Nv.Pend>, me: Me(), o: Nv.Out, -M: Nat) -> Front(ds, Nv.Out.leaf(ds, me, o), M):
  match ds me o:
    case Nil{} None{} Nv.Out{_, _, _, _, _}:
      {==}
    case Nil{} Some{_} Nv.Out{_, _, _, _, _}:
      {==}
    case Con{Nv.Pend.two{_}, _} _ Nv.Out{_, _, _, _, _}:
      {==}
    case Con{Nv.Pend.arg{_}, _} _ Nv.Out{_, _, _, _, _}:
      {==}
    case Con{Nv.Pend.field{_}, _} _ Nv.Out{_, _, _, _, _}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} _ Nv.Out{_, _, _, _, _}:
      {==}

def leaf.res(+ds: List<&2, Nv.Pend>, +me: Me(), +o: Nv.Out, +W: Nat, +most: Nat, h: Fit(o, False{}, W, W, most)) -> Res(ds, me, Nv.Out.leaf(ds, me, o), W, most):
  (out.leaf(ds, me, o, W, most, h), leaf.front(ds, me, o, Nat.add(W, Pw(ds, me))))

# Functions
# ---------

# what both of two numbers have, the larger one has
def max.is(a: Nat, b: Nat, -P: Nat -> Data, x: P(a), y: P(b)) -> P(Nat.max(a, b)):
  match a b:
    case 0n _:
      y
    case 1n+_ 0n:
      x
    case 1n+(+p) 1n+(+q):
      max.is(p, q, n => P(1n+n), x, y)

def add.max(-k: Nat, a: Nat, b: Nat, -m: Nat, h: Le(Nat.add(k, a), m), g: Le(Nat.add(k, b), m)) -> Le(Nat.add(k, Nat.max(a, b)), m):
  max.is(a, b, n => Le(Nat.add(k, n), m), h, g)

# with no argument, the code of a function is that for one
def Alone(ds: List<&2, Nv.Pend>, s: List<&2, Bool>, c: Cd.Code, W: Nat) -> Data:
  match ds:
    case Nil{}:
      Le(Big(s, c, False{}), Nat.add(W, 27n))
    case Con{_, _}:
      Ok(True{})

def fun.fit(ds: List<&2, Nv.Pend>, me: Me(), +dead: Bool, +s: List<&2, Bool>, +c: Cd.Code, +W: Nat, +most: Nat, ht: Le(Big(s, c, True{}), Nat.add(W, Pw(Nv.Pend.some(ds), me))), hf: Alone(ds, s, c, W),
  +h2: Le(Nat.add(Nat.mul(4n, Len(s)), 2n), W), hb: Le(Nat.add(4n, C.Code.cost(c, True{})), most), u: A.Under(c, most)) -> Fit(Nv.Fun.out(ds, me, dead, s, c), C.Pend.near(ds, me), Nat.add(W, Pw(ds, me)), W, most):
  match ds me:
    case Nil{} None{}:
      value.fit(s, Cd.Code.clo{dead, Nv.Fun.code(dead, c), [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}, False{}, Nat.add(W, 0n), W, most, Li.lin([Len(s), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}, {==}, (h2, {==})), Li.lin([Len(s), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.v{1n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (h2, {==})), (hb, (u, {==})))
    case Nil{} Some{+k}:
      value.fit(s, Cd.Code.more{Nv.Atom.p(), c, Cd.Code.pap{k, dead, Nv.Atom.all(), Cd.Code.ret{Cd.Atom.loc{3n}}}}, True{}, Nat.add(W, 27n), W, most,
        add.max(Nat.mul(4n, Len(s)), C.Code.cost(c, False{}), 2n, Nat.add(W, 27n), hf, Li.lin([Len(s), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{27n}}, {==}, (h2, {==}))), Li.lin([Len(s), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.v{1n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (h2, {==})), (u, {==}))
    case Con{+d, +rest} +me0:
      value.fit(s, c, True{}, Nat.add(W, Pw(Con{d, rest}, me0)), W, most, ht, Li.lin([Len(s), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.v{1n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (h2, {==})), u)

def expect.le(dead: Bool, -a: Cd.Atom, +c: Cd.Code, +near: Bool) -> Le(C.Code.cost(Nv.Code.expect(dead, a, c), near), C.Code.cost(c, False{})):
  match dead:
    case True{}:
      A.max.le(C.Code.cost(c, False{}), 0n, C.Code.cost(c, False{}), K.le.refl(C.Code.cost(c, False{})), K.le.of_zero(C.Code.cost(c, False{})))
    case False{}:
      K.le.refl(C.Code.cost(c, False{}))

def expect.split(dead: Bool, -a: Cd.Atom, -c: Cd.Code) -> no_split(Nv.Code.expect(dead, a, c)):
  match dead:
    case True{}:
      {==}
    case False{}:
      {==}

def expect.under(dead: Bool, -a: Cd.Atom, -c: Cd.Code, -most: Nat, h: A.Under(c, most)) -> A.Under(Nv.Code.expect(dead, a, c), most):
  match dead:
    case True{}:
      (h, {==})
    case False{}:
      ({==}, h)

# Lam
# ---

def data.both(q: Bk.Quan, -x: Cd.Atom, -c: Cd.Code, -k: Nat, h: Both(c, k)) -> Both(Nv.Lam.data(q, x, c), k):
  match q:
    case Bk.Quan.Q0{}:
      h
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      (_, h2) = h
      (+x2, _) = h2
      ({==}, (x2, x2))

def data.under(q: Bk.Quan, -x: Cd.Atom, -c: Cd.Code, -most: Nat, h: A.Under(c, most)) -> A.Under(Nv.Lam.data(q, x, c), most):
  match q:
    case Bk.Quan.Q0{}:
      h
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def bind.words(has: Bool, -x: Cd.Atom, -e: Cd.Atom, -n: Nat) -> Le(Words(Nv.Ops.bind(has, x, e, n, Nil{})), 2n):
  match has:
    case True{}:
      {==}
    case False{}:
      {==}

def both.up(+c: Cd.Code, +k: Nat, +m: Nat, h: Both(c, k), +g: Le(k, m)) -> Both(c, m):
  (i, h2) = h
  (x, y) = h2
  (i, (K.le.trans(C.Code.cost(c, False{}), k, m, x, g), K.le.trans(C.Code.cost(c, True{}), k, m, y, g)))

# a variable takes a list
def bind.both(+me: Me(), +q: Bk.Quan, +s: List<&2, Bool>, +x: Cd.Atom, +n: Nat, +ds: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code) -> Both(Nv.Lam.bind(me, q, s, x, n, ds, p, c), Nat.add(2n, Near(ds, me, c))):
  +o = Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{})
  +d = Nv.Ops.enter(me, o, ds, p, c)
  +k = Near(ds, me, c)
  data.both(q, x, d, Nat.add(2n, k), both.up(d, Nat.add(Words(o), k), Nat.add(2n, k), ops.enter(me, o, ds, p, c), A.le.sum(Words(o), 2n, k, k, bind.words(Nv.Mask.head(s), x, Nv.Atom.e(), n), K.le.refl(k))))

def bind.under(+me: Me(), +q: Bk.Quan, +s: List<&2, Bool>, +x: Cd.Atom, +n: Nat, +ds: List<&2, Nv.Pend>, -p: Cd.Atom, -c: Cd.Code, -most: Nat, h: A.Under(c, most)) -> A.Under(Nv.Lam.bind(me, q, s, x, n, ds, p, c), most):
  +o = Nv.Ops.bind(Nv.Mask.head(s), x, Nv.Atom.e(), n, Nil{})
  data.under(q, x, Nv.Ops.enter(me, o, ds, p, c), most, enter.u(me, o, ds, p, c, most, h))

def twin.le(v: Bool, +k: Nat) -> Le(Nat.add(C.Twin.cost(v), k), 38n+k):
  match v:
    case True{}:
      A.le.more(32n, k)
    case False{}:
      K.le.refl(38n+k)

# a split and two lists cost 36, whatever comes next
def split.two(+a1: Cd.Atom, -q: Bool, +a3: Cd.Atom, -x1: Cd.Atom, -y1: Cd.Atom, -x2: Cd.Atom, -y2: Cd.Atom, d: Cd.Code) ->
  Le(C.Code.cost(Cd.Code.open{a1, Cd.Code.split{q, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, d}}}}, True{}), Nat.add(36n, C.Code.cost(d, False{}))):
  match d:
    case Cd.Code.con{+a5, _, Cd.Code.cut{Con{_, Con{+a9, Con{_, Nil{}}}}, +d2}}:
      twin.le(C.Atom.is_loc(a1, 1n) && C.Atom.is_loc(a3, 3n) && C.Atom.is_loc(a5, 5n) && C.Atom.is_loc(a9, 9n) && C.Code.is_front(d2), C.Code.cost(d2, True{}))
    case Cd.Code.ret{+za}:
      K.le.refl(36n+C.Code.cost(Cd.Code.ret{za}, False{}))
    case Cd.Code.lit{+zv}:
      K.le.refl(36n+C.Code.cost(Cd.Code.lit{zv}, False{}))
    case Cd.Code.eval{+za}:
      K.le.refl(36n+C.Code.cost(Cd.Code.eval{za}, False{}))
    case Cd.Code.app{+zd, +zf, +zx}:
      K.le.refl(36n+C.Code.cost(Cd.Code.app{zd, zf, zx}, False{}))
    case Cd.Code.apply{+zt, +zf, +zp}:
      K.le.refl(36n+C.Code.cost(Cd.Code.apply{zt, zf, zp}, False{}))
    case Cd.Code.call{+zk, +zas}:
      K.le.refl(36n+C.Code.cost(Cd.Code.call{zk, zas}, False{}))
    case Cd.Code.jump{+zk}:
      K.le.refl(36n+C.Code.cost(Cd.Code.jump{zk}, False{}))
    case Cd.Code.push{+zf, +zas, +zc}:
      K.le.refl(36n+C.Code.cost(Cd.Code.push{zf, zas, zc}, False{}))
    case Cd.Code.tup{+zq, +za, +zb, +zc}:
      K.le.refl(36n+C.Code.cost(Cd.Code.tup{zq, za, zb, zc}, False{}))
    case Cd.Code.clo{+zd, +zf, +zas, +zc}:
      K.le.refl(36n+C.Code.cost(Cd.Code.clo{zd, zf, zas, zc}, False{}))
    case Cd.Code.exp{+zf, +zas, +zc}:
      K.le.refl(36n+C.Code.cost(Cd.Code.exp{zf, zas, zc}, False{}))
    case Cd.Code.pap{+zk, +zd, +za, +zc}:
      K.le.refl(36n+C.Code.cost(Cd.Code.pap{zk, zd, za, zc}, False{}))
    case Cd.Code.open{+za, +zc}:
      K.le.refl(36n+C.Code.cost(Cd.Code.open{za, zc}, False{}))
    case Cd.Code.split{+zd, +za, +zc}:
      K.le.refl(36n+C.Code.cost(Cd.Code.split{zd, za, zc}, False{}))
    case Cd.Code.unpair{+za, +zc}:
      K.le.refl(36n+C.Code.cost(Cd.Code.unpair{za, zc}, False{}))
    case Cd.Code.data{+za, +zc}:
      K.le.refl(36n+C.Code.cost(Cd.Code.data{za, zc}, False{}))
    case Cd.Code.mat{+za, +zk, +zh, +zm}:
      K.le.refl(36n+C.Code.cost(Cd.Code.mat{za, zk, zh, zm}, False{}))
    case Cd.Code.case{+za, +zk, +zn, +zh, +zm}:
      K.le.refl(36n+C.Code.cost(Cd.Code.case{za, zk, zn, zh, zm}, False{}))
    case Cd.Code.rfl{+za, +zc}:
      K.le.refl(36n+C.Code.cost(Cd.Code.rfl{za, zc}, False{}))
    case Cd.Code.min{+za, +zb}:
      K.le.refl(36n+C.Code.cost(Cd.Code.min{za, zb}, False{}))
    case Cd.Code.cut{+zas, +zc}:
      K.le.refl(36n+C.Code.cost(Cd.Code.cut{zas, zc}, False{}))
    case Cd.Code.more{+za, +zh, +zm}:
      K.le.refl(36n+C.Code.cost(Cd.Code.more{za, zh, zm}, False{}))
    case Cd.Code.stuck{}:
      K.le.refl(36n+C.Code.cost(Cd.Code.stuck{}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.ret{+za}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.ret{za}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.lit{+zv}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.lit{zv}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.eval{+za}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.eval{za}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.app{+zd, +zf, +zx}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.app{zd, zf, zx}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.apply{+zt, +zf, +zp}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.apply{zt, zf, zp}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.call{+zk, +zas}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.call{zk, zas}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.jump{+zk}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.jump{zk}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.push{+zf, +zas, +zc}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.push{zf, zas, zc}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.tup{+zq, +za, +zb, +zc}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.tup{zq, za, zb, zc}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.con{+za, +zb, +zc}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.con{za, zb, zc}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.clo{+zd, +zf, +zas, +zc}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.clo{zd, zf, zas, zc}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.exp{+zf, +zas, +zc}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.exp{zf, zas, zc}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.pap{+zk, +zd, +za, +zc}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.pap{zk, zd, za, zc}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.open{+za, +zc}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.open{za, zc}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.split{+zd, +za, +zc}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.split{zd, za, zc}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.unpair{+za, +zc}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.unpair{za, zc}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.data{+za, +zc}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.data{za, zc}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.mat{+za, +zk, +zh, +zm}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.mat{za, zk, zh, zm}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.case{+za, +zk, +zn, +zh, +zm}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.case{za, zk, zn, zh, zm}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.rfl{+za, +zc}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.rfl{za, zc}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.min{+za, +zb}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.min{za, zb}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.more{+za, +zh, +zm}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.more{za, zh, zm}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.stuck{}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.stuck{}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.cut{Nil{}, +zc}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.cut{Nil{}, zc}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.cut{Con{+z1, Nil{}}, +zc}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.cut{Con{z1, Nil{}}, zc}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.cut{Con{+z1, Con{+z2, Nil{}}}, +zc}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.cut{Con{z1, Con{z2, Nil{}}}, zc}}, False{}))
    case Cd.Code.con{+w1, +w2, Cd.Code.cut{Con{+z1, Con{+z2, Con{+z3, Con{+z4, +z5}}}}, +zc}}:
      K.le.refl(36n+C.Code.cost(Cd.Code.con{w1, w2, Cd.Code.cut{Con{z1, Con{z2, Con{z3, Con{z4, z5}}}}, zc}}, False{}))

def expect.both(+dead: Bool, +a: Cd.Atom, +c: Cd.Code, +k: Nat, +h: Le(C.Code.cost(c, False{}), k)) -> Both(Nv.Code.expect(dead, a, c), k):
  +e = Nv.Code.expect(dead, a, c)
  +f = C.Code.cost(c, False{})
  (expect.split(dead, a, c), (K.le.trans(C.Code.cost(e, False{}), f, k, expect.le(dead, a, c, False{}), h), K.le.trans(C.Code.cost(e, True{}), f, k, expect.le(dead, a, c, True{}), h)))

def pw.le(ds: List<&2, Nv.Pend>, me: Me()) -> Le(Pw(ds, me), 43n):
  match ds me:
    case Con{Nv.Pend.two{_}, _} _:
      {==}
    case Con{Nv.Pend.arg{_}, _} _:
      {==}
    case Con{Nv.Pend.field{_}, _} _:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} _:
      {==}
    case Nil{} Some{_}:
      {==}
    case Nil{} None{}:
      {==}

# what a Lam asks for before the code of its body
def Lam.extra(ds: List<&2, Nv.Pend>) -> Nat:
  match ds:
    case Con{Nv.Pend.two{_}, _}:
      38n
    case _:
      2n

def lam.open(+a: Cd.Atom, +c: Cd.Code, +k: Nat, +near: Bool, h: Both(c, k)) -> Le(C.Code.cost(Cd.Code.open{a, c}, near), k):
  any(Cd.Code.open{a, c}, k, both.open(a, c, k, h), near)

def lam.two(near: Bool, +a1: Cd.Atom, +q: Bool, +a3: Cd.Atom, +x1: Cd.Atom, +y1: Cd.Atom, +x2: Cd.Atom, +y2: Cd.Atom, +d: Cd.Code) ->
  Le(C.Code.cost(Cd.Code.open{a1, Cd.Code.split{q, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, d}}}}, near), Nat.add(36n, C.Code.cost(d, False{}))):
  match near:
    case True{}:
      split.two(a1, q, a3, x1, y1, x2, y2, d)
    case False{}:
      +c = {Cd.Code.split{q, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, d}}} : Cd.Code}
      %Equal.sym(Nat, C.Code.cost(Cd.Code.open{a1, c}, False{}), C.Code.cost(c, False{}), A.open.far(a1, c)) : Le(_, Nat.add(36n, C.Code.cost(d, False{})))
      K.le.refl(36n+C.Code.cost(d, False{}))

def lam.cost(+me: Me(), +q: Bk.Quan, ds: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +near: Bool) -> Le(C.Code.cost(Nv.Lam.code(me, q, ds, s, c), near), Nat.add(Lam.extra(ds), Near(Nv.Lam.rest(ds), me, c))):
  match ds:
    case Con{Nv.Pend.arg{_}, +rest}:
      +k = Nat.add(2n, Near(rest, me, c))
      +d = Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c)
      +b = {Cd.Code.open{Cd.Atom.loc{4n}, d} : Cd.Code}
      lam.open(Nv.Atom.p(), Nv.Code.expect(Cd.Quan.is_dead(q), Cd.Atom.loc{3n}, b), k, near, expect.both(Cd.Quan.is_dead(q), Cd.Atom.loc{3n}, b, k, lam.open(Cd.Atom.loc{4n}, d, k, False{}, bind.both(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c))))
    case Con{Nv.Pend.two{+t}, +rest}:
      +ds2 = {Con{Nv.Pend.arg{t}, rest} : List<&2, Nv.Pend>}
      +k = Near(ds2, me, c)
      +d = Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, ds2, Cd.Atom.loc{8n}, c)
      +e = {Cd.Code.open{Nv.Atom.p(), Cd.Code.split{Cd.Quan.is_dead(q), Cd.Atom.loc{3n}, Cd.Code.con{Cd.Atom.loc{6n}, Cd.Atom.loc{4n}, Cd.Code.con{Nv.Atom.flag(False{}), Cd.Atom.loc{7n}, d}}}} : Cd.Code}
      Li.lin([C.Code.cost(e, near), C.Code.cost(d, False{}), k], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{36n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{38n}, Li.Ex.v{2n}}, {==}, (lam.two(near, Nv.Atom.p(), Cd.Quan.is_dead(q), Cd.Atom.loc{3n}, Cd.Atom.loc{6n}, Cd.Atom.loc{4n}, Nv.Atom.flag(False{}), Cd.Atom.loc{7n}, d), (any(d, Nat.add(2n, k), bind.both(me, q, s, Cd.Atom.loc{5n}, 9n, ds2, Cd.Atom.loc{8n}, c), False{}), {==})))
    case Con{Nv.Pend.field{_}, +rest}:
      lam.open(Nv.Atom.p(), Nv.Lam.bind(me, q, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c), Nat.add(2n, Near(rest, me, c)), near, bind.both(me, q, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c))
    case Con{Nv.Pend.fields{_, _}, +rest}:
      K.le.of_zero(Nat.add(2n, Near(rest, me, c)))
    case Nil{}:
      K.le.of_zero(Nat.add(2n, Near(Nil{}, me, c)))

def lam.pay(ds: List<&2, Nv.Pend>, +me: Me()) -> Le(Nat.add(Lam.extra(ds), Pw(Nv.Lam.rest(ds), me)), Nat.add(24n, Pw(ds, me))):
  match ds:
    case Con{Nv.Pend.two{_}, _}:
      {==}
    case Con{Nv.Pend.arg{_}, +rest}:
      K.le.trans(2n+Pw(rest, me), 45n, 51n, pw.le(rest, me), {==})
    case Con{Nv.Pend.field{_}, +rest}:
      K.le.trans(2n+Pw(rest, me), 45n, 51n, pw.le(rest, me), {==})
    case Con{Nv.Pend.fields{_, _}, +rest}:
      K.le.trans(2n+Pw(rest, me), 45n, 51n, pw.le(rest, me), {==})
    case Nil{}:
      A.le.more(22n, 2n+Pw(Nil{}, me))

def lam.under(+me: Me(), +q: Bk.Quan, ds: List<&2, Nv.Pend>, +s: List<&2, Bool>, -c: Cd.Code, -most: Nat, h: A.Under(c, most)) -> A.Under(Nv.Lam.code(me, q, ds, s, c), most):
  match ds:
    case Con{Nv.Pend.arg{_}, +rest}:
      expect.under(Cd.Quan.is_dead(q), Cd.Atom.loc{3n}, Cd.Code.open{Cd.Atom.loc{4n}, Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c)}, most, bind.under(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c, most, h))
    case Con{Nv.Pend.two{+t}, +rest}:
      bind.under(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c, most, h)
    case Con{Nv.Pend.field{_}, +rest}:
      bind.under(me, q, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c, most, h)
    case Con{Nv.Pend.fields{_, _}, _}:
      {==}
    case Nil{}:
      {==}

# the code of a Lam, right after a cut (near) or not
def lam.big(+me: Me(), +ds: List<&2, Nv.Pend>, +q: Bk.Quan, +s: List<&2, Bool>, +c: Cd.Code, +Wb: Nat, +i: Le(Big(s, c, C.Pend.near(Nv.Lam.rest(ds), me)), Nat.add(Wb, Pw(Nv.Lam.rest(ds), me))), +near: Bool) ->
  Le(Big(Nv.Mask.tail(s), Nv.Lam.code(me, q, ds, s, c), near), Nat.add(24n+Wb, Pw(ds, me))):
  +d = Nv.Lam.code(me, q, ds, s, c)
  +ds2 = Nv.Lam.rest(ds)
  Li.lin([Len(s), C.Code.cost(c, C.Pend.near(ds2, me)), Wb, Pw(ds2, me), Len(Nv.Mask.tail(s)), C.Code.cost(d, near), Lam.extra(ds), Pw(ds, me)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Hy{4n, Li.Ex.v{4n}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.v{7n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{24n}, Li.Ex.v{2n}}, Li.Ex.v{7n}}, {==}, (i, (tail.len(s), (lam.cost(me, q, ds, s, c, near), (lam.pay(ds, me), {==})))))

def lam.alone(+me: Me(), ds: List<&2, Nv.Pend>, +q: Bk.Quan, +s: List<&2, Bool>, +c: Cd.Code, +Wb: Nat, i: Le(Big(s, c, C.Pend.near(Nv.Lam.rest(Nv.Pend.some(ds)), me)), Nat.add(Wb, Pw(Nv.Lam.rest(Nv.Pend.some(ds)), me)))) ->
  Alone(ds, Nv.Mask.tail(s), Nv.Lam.code(me, q, Nv.Pend.some(ds), s, c), 24n+Wb):
  match ds:
    case Nil{}:
      lam.big(me, [Nv.Pend.arg{False{}}], q, s, c, Wb, i, False{})
    case Con{_, _}:
      {==}

def lam.front(+me: Me(), ds: List<&2, Nv.Pend>, -q: Bk.Quan, b: Nv.Out, -M: Nat) -> Front(ds, Nv.Lam.out(me, ds, q, b), M):
  match ds b:
    case Con{Nv.Pend.two{_}, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Con{Nv.Pend.field{_}, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Nil{} _:
      {==}

def lam.fit(+me: Me(), +ds: List<&2, Nv.Pend>, +q: Bk.Quan, b: Nv.Out, +Wb: Nat, +most: Nat, +hm: Le(Nat.add(128n, Nat.add(24n, Wb)), most),
  h: Fit(b, C.Pend.near(Nv.Lam.rest(Nv.Pend.some(ds)), me), Nat.add(Wb, Pw(Nv.Lam.rest(Nv.Pend.some(ds)), me)), Wb, most)) -> Fit(Nv.Lam.out(me, ds, q, b), C.Pend.near(ds, me), Nat.add(24n+Wb, Pw(ds, me)), 24n+Wb, most):
  match b:
    case Nv.Out{+s, +c, _, +a, _}:
      (i0, h2) = h
      (_, h3) = h2
      (j0, h4) = h3
      (_, h5) = h4
      (u, _) = h5
      +i = i0
      +j = j0
      +ds1 = Nv.Pend.some(ds)
      +d = Nv.Lam.code(me, q, ds1, s, c)
      +x = lam.big(me, ds1, q, s, c, Wb, i, True{})
      fun.fit(ds, me, Cd.Quan.is_dead(q), Nv.Mask.tail(s), d, 24n+Wb, most, x,
        lam.alone(me, ds, q, s, c, Wb, i),
        Li.lin([Len(Nv.Mask.tail(s)), Len(s), C.Code.cost(a, False{}), Wb], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.v{3n}}, {==}, (tail.len(s), (j, {==}))),
        Li.lin([Len(Nv.Mask.tail(s)), C.Code.cost(d, True{}), Wb, Pw(ds1, me), most], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{24n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{43n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.v{2n}}}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{1n}}, Li.Ex.v{4n}, {==}, (x, (pw.le(ds1, me), (hm, {==})))),
        lam.under(me, q, ds1, s, c, most, u))

# Prj
# ---

def prj.under(ds: List<&2, Nv.Pend>, -c: Cd.Code, -most: Nat, h: A.Under(c, most)) -> A.Under(Nv.Prj.code(ds, c), most):
  match ds:
    case Con{Nv.Pend.arg{_}, _}:
      ({==}, h)
    case Con{Nv.Pend.two{_}, _}:
      h
    case Con{Nv.Pend.fields{1n+_, _}, _}:
      h
    case Con{Nv.Pend.fields{0n, _}, _}:
      {==}
    case Con{Nv.Pend.field{_}, _}:
      {==}
    case Nil{}:
      {==}

# the split of a Prj is free when the next code takes its first component as a pair
def prj.two(v: Bool, +k: Nat, +c: Nat, +W: Nat, x: Le(Nat.add(k, c), Nat.add(W, 43n)), f: Ok(Bool.or(v, Nat.is_le(Nat.add(22n, Nat.add(k, c)), Nat.add(W, 43n))))) -> Le(Nat.add(k, Nat.add(C.Twin.cost(v), c)), Nat.add(Nat.add(16n, W), 43n)):
  match v:
    case True{}:
      Li.lin([k, c, W], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{43n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}, Li.Ex.k{43n}}, {==}, (x, {==}))
    case False{}:
      Li.lin([k, c, W], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{22n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{43n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{38n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}, Li.Ex.k{43n}}, {==}, (f, {==}))

# the code of a Prj right after a cut, from the code c of its term
def prj.near(+me: Me(), ds: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +r: Cd.Code, +a: Cd.Code, +p: Nv.Spine, +W: Nat, i: Le(Big(s, c, C.Pend.near(Nv.Prj.rest(ds), me)), Nat.add(W, Pw(Nv.Prj.rest(ds), me))),
  f: Front(Nv.Prj.rest(ds), Nv.Out{s, c, r, a, p}, Nat.add(W, Pw(Nv.Prj.rest(ds), me))), +j: Le(Nat.mul(4n, Len(s)), W)) -> Le(Big(s, Nv.Prj.code(ds, c), True{}), Nat.add(16n+W, Pw(ds, me))):
  match ds:
    case Con{Nv.Pend.arg{_}, _}:
      Li.lin([Len(s), C.Code.cost(c, True{}), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{43n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}, Li.Ex.k{27n}}, {==}, (i, {==}))
    case Con{Nv.Pend.two{_}, _}:
      prj.two(C.Code.is_front(c), Nat.mul(4n, Len(s)), C.Code.cost(c, True{}), W, i, f)
    case Con{Nv.Pend.fields{1n+_, _}, _}:
      Li.lin([Len(s), C.Code.cost(c, True{}), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{27n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}, Li.Ex.k{27n}}, {==}, (i, {==}))
    case Con{Nv.Pend.fields{0n, _}, _}:
      Li.lin([Len(s), W], [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{1n}}, Li.Ex.k{27n}}, {==}, (j, {==}))
    case Con{Nv.Pend.field{_}, _}:
      Li.lin([Len(s), W], [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{1n}}, Li.Ex.k{27n}}, {==}, (j, {==}))
    case Nil{}:
      Li.lin([Len(s), W, Pw(Nil{}, me)], [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, (j, {==}))

def prj.alone(+me: Me(), ds: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +W: Nat, i: Le(Big(s, c, C.Pend.near(Nv.Prj.rest(Nv.Pend.some(ds)), me)), Nat.add(W, Pw(Nv.Prj.rest(Nv.Pend.some(ds)), me)))) -> Alone(ds, s, Nv.Prj.code(Nv.Pend.some(ds), c), 16n+W):
  match ds:
    case Nil{}:
      Li.lin([Len(s), C.Code.cost(c, True{}), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{43n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}, Li.Ex.k{27n}}, {==}, (i, {==}))
    case Con{_, _}:
      {==}

def prj.front(+me: Me(), ds: List<&2, Nv.Pend>, b: Nv.Out, -M: Nat) -> Front(ds, Nv.Prj.out(me, ds, b), M):
  match ds b:
    case Con{Nv.Pend.two{_}, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Con{Nv.Pend.arg{_}, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Con{Nv.Pend.field{_}, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Nil{} _:
      {==}

def prj.fit(+me: Me(), +ds: List<&2, Nv.Pend>, b: Nv.Out, +W: Nat, +most: Nat, +hm: Le(Nat.add(128n, Nat.add(16n, W)), most), h: Fit(b, C.Pend.near(Nv.Prj.rest(Nv.Pend.some(ds)), me), Nat.add(W, Pw(Nv.Prj.rest(Nv.Pend.some(ds)), me)), W, most),
  f: Front(Nv.Prj.rest(Nv.Pend.some(ds)), b, Nat.add(W, Pw(Nv.Prj.rest(Nv.Pend.some(ds)), me)))) -> Fit(Nv.Prj.out(me, ds, b), C.Pend.near(ds, me), Nat.add(16n+W, Pw(ds, me)), 16n+W, most):
  match b:
    case Nv.Out{+s, +c, +r, +a, +p}:
      (i0, h2) = h
      (_, h3) = h2
      (j0, h4) = h3
      (_, h5) = h4
      (u, _) = h5
      +i = i0
      +j = j0
      +ds1 = Nv.Pend.some(ds)
      +d = Nv.Prj.code(ds1, c)
      +x = prj.near(me, ds1, s, c, r, a, p, W, i, f, Li.lin([Len(s), C.Code.cost(a, False{}), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (j, {==})))
      fun.fit(ds, me, False{}, s, d, 16n+W, most, x, prj.alone(me, ds, s, c, W, i),
        Li.lin([Len(s), C.Code.cost(a, False{}), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}, {==}, (j, {==})),
        Li.lin([Len(s), C.Code.cost(d, True{}), W, Pw(ds1, me), most], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{43n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{1n}}, Li.Ex.v{4n}, {==}, (x, (pw.le(ds1, me), (hm, {==})))),
        prj.under(ds1, c, most, u))

# Mat
# ---

# how a Mat takes the next argument of ds
def Mode.ok(o: Nv.Mode, ds: List<&2, Nv.Pend>) -> Data:
  match o ds:
    case Nv.Mode.one{} Con{Nv.Pend.arg{_}, _}:
      Ok(True{})
    case Nv.Mode.two{} Con{Nv.Pend.two{_}, _}:
      Ok(True{})
    case Nv.Mode.case{n} Con{Nv.Pend.two{_}, _}:
      Ok(Nat.is_lt(n, 16n))
    case Nv.Mode.unit{} Con{Nv.Pend.fields{_, _}, _}:
      Ok(True{})
    case Nv.Mode.none{} _:
      Ok(True{})
    case _ _:
      Ok(False{})

def mode.case(few: Bool, -n: Nat, -t: Bool, -rest: List<&2, Nv.Pend>, e: {Nat.is_lt(n, 16n) == few : Bool}) -> Mode.ok(Nv.Mat.mode.case(few, n), Con{Nv.Pend.two{t}, rest}):
  match few:
    case True{}:
      e
    case False{}:
      {==}

def mode.ok(ds: List<&2, Nv.Pend>, n: Maybe<&2, Nat>) -> Mode.ok(Nv.Mat.mode(ds, n), ds):
  match ds n:
    case Con{Nv.Pend.arg{_}, _} _:
      {==}
    case Con{Nv.Pend.two{+t}, +rest} Some{+m}:
      mode.case(Nat.is_lt(m, 16n), m, t, rest, {==})
    case Con{Nv.Pend.two{_}, _} None{}:
      {==}
    case Con{Nv.Pend.fields{0n, _}, _} _:
      {==}
    case Con{Nv.Pend.fields{1n+_, _}, _} _:
      {==}
    case Con{Nv.Pend.field{_}, _} _:
      {==}
    case Nil{} _:
      {==}

# the fields of a constructor
def from.len(n: Nat, +i: Nat, +xs: List<&2, Cd.Atom>) -> {List.length(&2, Cd.Atom, Nv.Atoms.from(n, i, xs)) == Nat.add(n, List.length(&2, Cd.Atom, xs)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, List.length(&2, Cd.Atom, Nv.Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs})), Nat.add(p, 1n+List.length(&2, Cd.Atom, xs)), 1n+Nat.add(p, List.length(&2, Cd.Atom, xs)), from.len(p, 1n+i, Con{Cd.Atom.loc{i}, xs}), K.add.succ(p, List.length(&2, Cd.Atom, xs)))

def fields.words(+n: Nat, +b: Cd.Atom, +m: Nat) -> {Words(Nv.Ops.rebuild(Nv.Atoms.from(n, 5n, Nil{}), b, m, Nil{})) == Nat.mul(2n, n) : Nat}:
  +xs = Nv.Atoms.from(n, 5n, Nil{})
  Equal.trans(Nat, Words(Nv.Ops.rebuild(xs, b, m, Nil{})), Nat.add(Nat.mul(2n, List.length(&2, Cd.Atom, xs)), 0n), Nat.mul(2n, n), rebuild.words(xs, b, m, Nil{}),
    %Equal.sym(Nat, List.length(&2, Cd.Atom, xs), Nat.add(n, 0n), from.len(n, 5n, Nil{})) : {Nat.add(Nat.mul(2n, _), 0n) == Nat.mul(2n, n) : Nat}
    Li.lineq([n], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.k{0n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}, {==}))

# the case of a constructor
def case.both(+me: Me(), o: Nv.Ops, +s: List<&2, Bool>, +s2: List<&2, Bool>, +ds: List<&2, Nv.Pend>, +c: Cd.Code) -> Both(Nv.Mat.case.code(me, o, s, s2, ds, c), Nat.add(Words(o), Nat.add(Trim(s, s2, Nv.Atom.e(), Ops.level(o)), Near(ds, me, c)))):
  match o:
    case Nv.Ops{+ops, +p, +n}:
      ops.both(ops, Nv.Code.trim(me, s, s2, Nv.Atom.e(), n, ds, p, c), Nat.add(Trim(s, s2, Nv.Atom.e(), n), Near(ds, me, c)), trim.both(me, s, s2, Nv.Atom.e(), n, ds, p, c))

def case.under(+me: Me(), o: Nv.Ops, +s: List<&2, Bool>, +s2: List<&2, Bool>, +ds: List<&2, Nv.Pend>, -c: Cd.Code, -most: Nat, h: A.Under(c, most)) -> A.Under(Nv.Mat.case.code(me, o, s, s2, ds, c), most):
  match o:
    case Nv.Ops{+ops, +p, +n}:
      ops.under(ops, Nv.Code.trim(me, s, s2, Nv.Atom.e(), n, ds, p, c), most, trim.under(me, s, s2, Nv.Atom.e(), n, ds, p, c, most, h))

def mat.under(+me: Me(), o: Nv.Mode, -k: List<&2, Word(8n)>, +ds: List<&2, Nv.Pend>, +sh: List<&2, Bool>, -ch: Cd.Code, +sm: List<&2, Bool>, -cm: Cd.Code, -most: Nat, h: A.Under(ch, most), m: A.Under(cm, most)) -> A.Under(Nv.Mat.code(me, o, k, ds, sh, ch, sm, cm), most):
  match o:
    case Nv.Mode.one{}:
      ({==}, (trim.under(me, sh, sm, Nv.Atom.e(), 7n, Nv.Mat.hit(Nv.Mode.one{}, ds), Cd.Atom.loc{6n}, ch, most, h), trim.under(me, sm, sh, Nv.Atom.e(), 7n, Nv.Mat.miss(Nv.Mode.one{}, ds), Nv.Atom.p(), cm, most, m)))
    case Nv.Mode.two{}:
      (trim.under(me, sh, sm, Nv.Atom.e(), 9n, Nv.Mat.hit(Nv.Mode.two{}, ds), Cd.Atom.loc{8n}, ch, most, h), trim.under(me, sm, sh, Nv.Atom.e(), 11n, Nv.Mat.miss(Nv.Mode.two{}, ds), Cd.Atom.loc{10n}, cm, most, m))
    case Nv.Mode.case{+n}:
      (case.under(me, Nv.Ops.rebuild(Nv.Atoms.from(n, 5n, Nil{}), Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{}), sh, sm, Nv.Mat.hit(Nv.Mode.case{n}, ds), ch, most, h), trim.under(me, sm, sh, Nv.Atom.e(), 5n, Nv.Mat.miss(Nv.Mode.case{n}, ds), Nv.Atom.p(), cm, most, m))
    case Nv.Mode.unit{}:
      enter.under(Nv.Mat.hit(Nv.Mode.unit{}, ds), me, Nv.Atom.e(), Nv.Atom.p(), ch, most, h)
    case Nv.Mode.none{}:
      {==}

# one of the two codes of a Mat, after its trim: x words more than the code
def branch(+a: List<&2, Bool>, +b: List<&2, Bool>, +e1: Cd.Atom, +n1: Nat, +s: List<&2, Bool>, +hs: Le(Len(s), Nat.max(Len(a), Len(b))), +c: Nat, +t: Nat, +x: Nat, +Wa: Nat, +Wb: Nat, +P: Nat, +R: Nat,
  i: Le(Nat.add(Nat.mul(4n, Len(a)), c), Nat.add(Wa, P)), j: Le(Nat.mul(4n, Len(b)), Wb), u: Le(t, Nat.add(x, Nat.add(Trim(a, b, e1, n1), c))), +y: Le(Nat.add(x, P), R)) -> Le(Nat.add(Nat.mul(4n, Len(s)), t), Nat.add(Nat.add(Wa, Wb), R)):
  Li.lin([Len(s), Trim(a, b, e1, n1), Trim(b, a, e1, n1), Len(a), Len(b), c, Wa, P, Wb, t, x, R], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.mul{4n, Li.Ex.v{4n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.v{8n}}, Li.Hy{1n, Li.Ex.v{9n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{5n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.v{7n}}, Li.Ex.v{11n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{9n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{8n}}, Li.Ex.v{11n}}, {==}, (trims.le(a, b, s, hs, e1, n1, e1, n1), (i, (j, (u, (y, {==}))))))

# both codes of a Mat after the same c0 words
def mat.fin(+k: Nat, +d: Nat, +c0: Nat, +t1: Nat, +t2: Nat, +W: Nat, +R: Nat, +P: Nat, h1: Le(Nat.add(k, t1), Nat.add(W, R)), h2: Le(Nat.add(k, t2), Nat.add(W, R)), hd: Le(d, Nat.add(c0, Nat.max(t1, t2))), hr: Le(Nat.add(c0, R), Nat.add(30n, P))) ->
  Le(Nat.add(k, d), Nat.add(Nat.add(30n, W), P)):
  +m = Nat.max(t1, t2)
  Li.lin([k, m, W, R, d, c0, P], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.v{6n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.v{2n}}, Li.Ex.v{6n}}, {==}, (add.max(k, t1, t2, Nat.add(W, R), h1, h2), (hd, (hr, {==}))))

def swap(+k: Nat, +a: Nat, +b: Nat, +R: Nat, h: Le(k, Nat.add(Nat.add(a, b), R))) -> Le(k, Nat.add(Nat.add(b, a), R)):
  Li.lin([k, a, b, R], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, {==}, (h, {==}))

def few.fields(+n: Nat, h: Ok(Nat.is_lt(n, 16n))) -> Le(Nat.add(Nat.mul(2n, n), 27n), 57n):
  Li.lin([n], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{15n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{27n}}, Li.Ex.k{57n}, {==}, (K.lt.le(n, 16n, h), {==}))

# the code of a Mat, of its codes ch and cm
def mat.big(+me: Me(), o: Nv.Mode, ds: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, +sh: List<&2, Bool>, +ch: Cd.Code, +sm: List<&2, Bool>, +cm: Cd.Code, +Wh: Nat, +Wm: Nat, +near: Bool, ok: Mode.ok(o, ds),
  i: Le(Big(sh, ch, C.Pend.near(Nv.Mat.hit(o, ds), me)), Nat.add(Wh, Pw(Nv.Mat.hit(o, ds), me))), j: Le(Big(sm, cm, C.Pend.near(Nv.Mat.miss(o, ds), me)), Nat.add(Wm, Pw(Nv.Mat.miss(o, ds), me))),
  +a: Le(Nat.mul(4n, Len(sh)), Wh), +b: Le(Nat.mul(4n, Len(sm)), Wm)) -> Le(Big(Nv.Mat.needs(o, sh, sm), Nv.Mat.code(me, o, k, ds, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(ds, me))):
  match o ds:
    case Nv.Mode.one{} Con{Nv.Pend.arg{+t}, +rest}:
      +ds1 = {Con{Nv.Pend.arg{t}, rest} : List<&2, Nv.Pend>}
      +s = Nv.Mask.or(sh, sm)
      +c1 = Nv.Code.trim(me, sh, sm, Nv.Atom.e(), 7n, rest, Cd.Atom.loc{6n}, ch)
      +c2 = Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 7n, ds1, Nv.Atom.p(), cm)
      +t1 = C.Code.cost(c1, False{})
      +t2 = C.Code.cost(c2, False{})
      +m = {Cd.Code.open{Cd.Atom.loc{4n}, Cd.Code.mat{Cd.Atom.loc{5n}, k, c1, c2}} : Cd.Code}
      +x = Nat.max(t1, t2)
      mat.fin(Nat.mul(4n, Len(s)), C.Code.cost(Cd.Code.open{Nv.Atom.p(), Nv.Code.expect(False{}, Cd.Atom.loc{3n}, m)}, near), 0n, t1, t2, Nat.add(Wh, Wm), 57n, 27n,
        branch(sh, sm, Nv.Atom.e(), 7n, s, or.max(sh, sm), Near(rest, me, ch), t1, 0n, Wh, Wm, Pw(rest, me), 57n, i, b, any(c1, Nat.add(Trim(sh, sm, Nv.Atom.e(), 7n), Near(rest, me, ch)), trim.both(me, sh, sm, Nv.Atom.e(), 7n, rest, Cd.Atom.loc{6n}, ch), False{}), K.le.trans(Pw(rest, me), 43n, 57n, pw.le(rest, me), {==})),
        swap(Nat.add(Nat.mul(4n, Len(s)), t2), Wm, Wh, 57n, branch(sm, sh, Nv.Atom.e(), 7n, s, or.max2(sh, sm), Near(ds1, me, cm), t2, 0n, Wm, Wh, 27n, 57n, j, a, any(c2, Nat.add(Trim(sm, sh, Nv.Atom.e(), 7n), Near(ds1, me, cm)), trim.both(me, sm, sh, Nv.Atom.e(), 7n, ds1, Nv.Atom.p(), cm), False{}), {==})),
        lam.open(Nv.Atom.p(), Nv.Code.expect(False{}, Cd.Atom.loc{3n}, m), x, near, expect.both(False{}, Cd.Atom.loc{3n}, m, x, K.le.refl(x))), {==})
    case Nv.Mode.two{} Con{Nv.Pend.two{+t}, +rest}:
      +hit = {Con{Nv.Pend.arg{t}, rest} : List<&2, Nv.Pend>}
      +miss = {Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}} : List<&2, Nv.Pend>}
      +s = Nv.Mask.or(sh, sm)
      +c1 = Nv.Code.trim(me, sh, sm, Nv.Atom.e(), 9n, hit, Cd.Atom.loc{8n}, ch)
      +c2 = Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 11n, miss, Cd.Atom.loc{10n}, cm)
      +t1 = C.Code.cost(c1, False{})
      +t2 = Nat.add(4n, C.Code.cost(c2, False{}))
      mat.fin(Nat.mul(4n, Len(s)), 36n+Nat.max(t1, t2), 36n, t1, t2, Nat.add(Wh, Wm), 37n, 43n,
        branch(sh, sm, Nv.Atom.e(), 9n, s, or.max(sh, sm), C.Code.cost(ch, True{}), t1, 0n, Wh, Wm, 27n, 37n, i, b, any(c1, Nat.add(Trim(sh, sm, Nv.Atom.e(), 9n), C.Code.cost(ch, True{})), trim.both(me, sh, sm, Nv.Atom.e(), 9n, hit, Cd.Atom.loc{8n}, ch), False{}), {==}),
        swap(Nat.add(Nat.mul(4n, Len(s)), t2), Wm, Wh, 37n, branch(sm, sh, Nv.Atom.e(), 11n, s, or.max2(sh, sm), C.Code.cost(cm, True{}), t2, 4n, Wm, Wh, 27n, 37n, j, a, any(c2, Nat.add(Trim(sm, sh, Nv.Atom.e(), 11n), C.Code.cost(cm, True{})), trim.both(me, sm, sh, Nv.Atom.e(), 11n, miss, Cd.Atom.loc{10n}, cm), False{}), {==})),
        K.le.refl(36n+Nat.max(t1, t2)), {==})
    case Nv.Mode.case{+n} Con{Nv.Pend.two{+t}, +rest}:
      +ds1 = {Con{Nv.Pend.two{t}, rest} : List<&2, Nv.Pend>}
      +hit = {Con{Nv.Pend.fields{n, t}, rest} : List<&2, Nv.Pend>}
      +s = Nv.Mask.or(sh, sm)
      +o1 = Nv.Ops.rebuild(Nv.Atoms.from(n, 5n, Nil{}), Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{})
      +c1 = Nv.Mat.case.code(me, o1, sh, sm, hit, ch)
      +c2 = Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 5n, ds1, Nv.Atom.p(), cm)
      +t1 = C.Code.cost(c1, False{})
      +t2 = C.Code.cost(c2, False{})
      mat.fin(Nat.mul(4n, Len(s)), 16n+Nat.max(t1, t2), 16n, t1, t2, Nat.add(Wh, Wm), 57n, 43n,
        branch(sh, sm, Nv.Atom.e(), Ops.level(o1), s, or.max(sh, sm), C.Code.cost(ch, True{}), t1, Nat.mul(2n, n), Wh, Wm, 27n, 57n, i, b,
          %fields.words(n, Cd.Atom.loc{4n}, Nat.add(5n, n)) : Le(t1, Nat.add(_, Nat.add(Trim(sh, sm, Nv.Atom.e(), Ops.level(o1)), C.Code.cost(ch, True{}))))
          any(c1, Nat.add(Words(o1), Nat.add(Trim(sh, sm, Nv.Atom.e(), Ops.level(o1)), C.Code.cost(ch, True{}))), case.both(me, o1, sh, sm, hit, ch), False{}), few.fields(n, ok)),
        swap(Nat.add(Nat.mul(4n, Len(s)), t2), Wm, Wh, 57n, branch(sm, sh, Nv.Atom.e(), 5n, s, or.max2(sh, sm), C.Code.cost(cm, True{}), t2, 0n, Wm, Wh, 43n, 57n, j, a, any(c2, Nat.add(Trim(sm, sh, Nv.Atom.e(), 5n), C.Code.cost(cm, True{})), trim.both(me, sm, sh, Nv.Atom.e(), 5n, ds1, Nv.Atom.p(), cm), False{}), {==})),
        K.le.refl(16n+Nat.max(t1, t2)), {==})
    case Nv.Mode.unit{} Con{Nv.Pend.fields{_, _}, +rest}:
      +c = Nv.Code.enter(rest, me, Nv.Atom.e(), Nv.Atom.p(), ch)
      Li.lin([Len(sh), Near(rest, me, ch), Wh, Pw(rest, me), C.Code.cost(c, near), Wm], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{43n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}, Li.Ex.k{27n}}, {==}, (i, (pw.le(rest, me), (any(c, Near(rest, me, ch), enter.both(rest, me, Nv.Atom.e(), Nv.Atom.p(), ch), near), {==}))))
    case Nv.Mode.none{} +ds0:
      K.le.of_zero(Nat.add(30n+Nat.add(Wh, Wm), Pw(ds0, me)))
    case Nv.Mode.one{} Nil{}:
      K.ff(Le(Big(Nv.Mat.needs(Nv.Mode.one{}, sh, sm), Nv.Mat.code(me, Nv.Mode.one{}, k, Nil{}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(Nil{}, me))), ok)
    case Nv.Mode.one{} Con{Nv.Pend.two{+t}, +rest}:
      K.ff(Le(Big(Nv.Mat.needs(Nv.Mode.one{}, sh, sm), Nv.Mat.code(me, Nv.Mode.one{}, k, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(Con{Nv.Pend.two{t}, rest}, me))), ok)
    case Nv.Mode.one{} Con{Nv.Pend.field{+t}, +rest}:
      K.ff(Le(Big(Nv.Mat.needs(Nv.Mode.one{}, sh, sm), Nv.Mat.code(me, Nv.Mode.one{}, k, Con{Nv.Pend.field{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(Con{Nv.Pend.field{t}, rest}, me))), ok)
    case Nv.Mode.one{} Con{Nv.Pend.fields{+i2, +t}, +rest}:
      K.ff(Le(Big(Nv.Mat.needs(Nv.Mode.one{}, sh, sm), Nv.Mat.code(me, Nv.Mode.one{}, k, Con{Nv.Pend.fields{i2, t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(Con{Nv.Pend.fields{i2, t}, rest}, me))), ok)
    case Nv.Mode.two{} Nil{}:
      K.ff(Le(Big(Nv.Mat.needs(Nv.Mode.two{}, sh, sm), Nv.Mat.code(me, Nv.Mode.two{}, k, Nil{}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(Nil{}, me))), ok)
    case Nv.Mode.two{} Con{Nv.Pend.arg{+t}, +rest}:
      K.ff(Le(Big(Nv.Mat.needs(Nv.Mode.two{}, sh, sm), Nv.Mat.code(me, Nv.Mode.two{}, k, Con{Nv.Pend.arg{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(Con{Nv.Pend.arg{t}, rest}, me))), ok)
    case Nv.Mode.two{} Con{Nv.Pend.field{+t}, +rest}:
      K.ff(Le(Big(Nv.Mat.needs(Nv.Mode.two{}, sh, sm), Nv.Mat.code(me, Nv.Mode.two{}, k, Con{Nv.Pend.field{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(Con{Nv.Pend.field{t}, rest}, me))), ok)
    case Nv.Mode.two{} Con{Nv.Pend.fields{+i2, +t}, +rest}:
      K.ff(Le(Big(Nv.Mat.needs(Nv.Mode.two{}, sh, sm), Nv.Mat.code(me, Nv.Mode.two{}, k, Con{Nv.Pend.fields{i2, t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(Con{Nv.Pend.fields{i2, t}, rest}, me))), ok)
    case Nv.Mode.case{+n} Nil{}:
      K.ff(Le(Big(Nv.Mat.needs(Nv.Mode.case{n}, sh, sm), Nv.Mat.code(me, Nv.Mode.case{n}, k, Nil{}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(Nil{}, me))), ok)
    case Nv.Mode.case{+n} Con{Nv.Pend.arg{+t}, +rest}:
      K.ff(Le(Big(Nv.Mat.needs(Nv.Mode.case{n}, sh, sm), Nv.Mat.code(me, Nv.Mode.case{n}, k, Con{Nv.Pend.arg{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(Con{Nv.Pend.arg{t}, rest}, me))), ok)
    case Nv.Mode.case{+n} Con{Nv.Pend.field{+t}, +rest}:
      K.ff(Le(Big(Nv.Mat.needs(Nv.Mode.case{n}, sh, sm), Nv.Mat.code(me, Nv.Mode.case{n}, k, Con{Nv.Pend.field{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(Con{Nv.Pend.field{t}, rest}, me))), ok)
    case Nv.Mode.case{+n} Con{Nv.Pend.fields{+i2, +t}, +rest}:
      K.ff(Le(Big(Nv.Mat.needs(Nv.Mode.case{n}, sh, sm), Nv.Mat.code(me, Nv.Mode.case{n}, k, Con{Nv.Pend.fields{i2, t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(Con{Nv.Pend.fields{i2, t}, rest}, me))), ok)
    case Nv.Mode.unit{} Nil{}:
      K.ff(Le(Big(Nv.Mat.needs(Nv.Mode.unit{}, sh, sm), Nv.Mat.code(me, Nv.Mode.unit{}, k, Nil{}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(Nil{}, me))), ok)
    case Nv.Mode.unit{} Con{Nv.Pend.arg{+t}, +rest}:
      K.ff(Le(Big(Nv.Mat.needs(Nv.Mode.unit{}, sh, sm), Nv.Mat.code(me, Nv.Mode.unit{}, k, Con{Nv.Pend.arg{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(Con{Nv.Pend.arg{t}, rest}, me))), ok)
    case Nv.Mode.unit{} Con{Nv.Pend.two{+t}, +rest}:
      K.ff(Le(Big(Nv.Mat.needs(Nv.Mode.unit{}, sh, sm), Nv.Mat.code(me, Nv.Mode.unit{}, k, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(Con{Nv.Pend.two{t}, rest}, me))), ok)
    case Nv.Mode.unit{} Con{Nv.Pend.field{+t}, +rest}:
      K.ff(Le(Big(Nv.Mat.needs(Nv.Mode.unit{}, sh, sm), Nv.Mat.code(me, Nv.Mode.unit{}, k, Con{Nv.Pend.field{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Pw(Con{Nv.Pend.field{t}, rest}, me))), ok)

def mat.alone(+me: Me(), ds: List<&2, Nv.Pend>, +o: Nv.Mode, +k: List<&2, Word(8n)>, +sh: List<&2, Bool>, +ch: Cd.Code, +sm: List<&2, Bool>, +cm: Cd.Code, +Wh: Nat, +Wm: Nat, ok: Mode.ok(o, Nv.Pend.some(ds)),
  i: Le(Big(sh, ch, C.Pend.near(Nv.Mat.hit(o, Nv.Pend.some(ds)), me)), Nat.add(Wh, Pw(Nv.Mat.hit(o, Nv.Pend.some(ds)), me))), j: Le(Big(sm, cm, C.Pend.near(Nv.Mat.miss(o, Nv.Pend.some(ds)), me)), Nat.add(Wm, Pw(Nv.Mat.miss(o, Nv.Pend.some(ds)), me))),
  a: Le(Nat.mul(4n, Len(sh)), Wh), b: Le(Nat.mul(4n, Len(sm)), Wm)) -> Alone(ds, Nv.Mat.needs(o, sh, sm), Nv.Mat.code(me, o, k, Nv.Pend.some(ds), sh, ch, sm, cm), 30n+Nat.add(Wh, Wm)):
  match ds:
    case Nil{}:
      mat.big(me, o, [Nv.Pend.arg{False{}}], k, sh, ch, sm, cm, Wh, Wm, False{}, ok, i, j, a, b)
    case Con{_, _}:
      {==}

def or.sum(+a: List<&2, Bool>, +b: List<&2, Bool>) -> Le(Len(Nv.Mask.or(a, b)), Nat.add(Len(a), Len(b))):
  +g = min.max(Len(a), Len(b))
  Li.lin([Len(Nv.Mask.or(a, b)), Nat.max(Len(a), Len(b)), Nat.min(Len(a), Len(b)), Len(a), Len(b)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, {==}, (or.max(a, b), (%g : Le(Nat.add(Nat.min(Len(a), Len(b)), Nat.max(Len(a), Len(b))), _); K.le.refl(Nat.add(Nat.min(Len(a), Len(b)), Nat.max(Len(a), Len(b)))), {==})))

def needs.len(o: Nv.Mode, +sh: List<&2, Bool>, +sm: List<&2, Bool>) -> Le(Len(Nv.Mat.needs(o, sh, sm)), Nat.add(Len(sh), Len(sm))):
  match o:
    case Nv.Mode.unit{}:
      K.le.add(Len(sh), Len(sm))
    case Nv.Mode.none{}:
      K.le.of_zero(Nat.add(Len(sh), Len(sm)))
    case Nv.Mode.one{}:
      or.sum(sh, sm)
    case Nv.Mode.two{}:
      or.sum(sh, sm)
    case Nv.Mode.case{_}:
      or.sum(sh, sm)

def mat.fit(+me: Me(), +ds: List<&2, Nv.Pend>, +o: Nv.Mode, +k: List<&2, Word(8n)>, a: Nv.Out, b: Nv.Out, +Wh: Nat, +Wm: Nat, +most: Nat, +hm: Le(Nat.add(128n, Nat.add(30n, Nat.add(Wh, Wm))), most), +ok: Mode.ok(o, Nv.Pend.some(ds)),
  h: Fit(a, C.Pend.near(Nv.Mat.hit(o, Nv.Pend.some(ds)), me), Nat.add(Wh, Pw(Nv.Mat.hit(o, Nv.Pend.some(ds)), me)), Wh, most), g: Fit(b, C.Pend.near(Nv.Mat.miss(o, Nv.Pend.some(ds)), me), Nat.add(Wm, Pw(Nv.Mat.miss(o, Nv.Pend.some(ds)), me)), Wm, most)) ->
  Fit(Nv.Mat.out(me, ds, o, k, a, b), C.Pend.near(ds, me), Nat.add(30n+Nat.add(Wh, Wm), Pw(ds, me)), 30n+Nat.add(Wh, Wm), most):
  match a b:
    case Nv.Out{+sh, +ch, _, +ah, _} Nv.Out{+sm, +cm, _, +am, _}:
      (i0, h2) = h
      (_, h3) = h2
      (a0, h4) = h3
      (_, h5) = h4
      (u, _) = h5
      (j0, g2) = g
      (_, g3) = g2
      (b0, g4) = g3
      (_, g5) = g4
      (v, _) = g5
      +i = i0
      +j = j0
      +x = Li.lin([Len(sh), C.Code.cost(ah, False{}), Wh], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (a0, {==}))
      +y = Li.lin([Len(sm), C.Code.cost(am, False{}), Wm], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (b0, {==}))
      +ds1 = Nv.Pend.some(ds)
      +s = Nv.Mat.needs(o, sh, sm)
      +c = Nv.Mat.code(me, o, k, ds1, sh, ch, sm, cm)
      +z = mat.big(me, o, ds1, k, sh, ch, sm, cm, Wh, Wm, True{}, ok, i, j, x, y)
      fun.fit(ds, me, False{}, s, c, 30n+Nat.add(Wh, Wm), most, z, mat.alone(me, ds, o, k, sh, ch, sm, cm, Wh, Wm, ok, i, j, x, y),
        Li.lin([Len(s), Len(sh), Len(sm), Wh, Wm], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==}, (needs.len(o, sh, sm), (x, (y, {==})))),
        Li.lin([Len(s), C.Code.cost(c, True{}), Wh, Wm, Pw(ds1, me), most], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{43n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{1n}}, Li.Ex.v{5n}, {==}, (z, (pw.le(ds1, me), (hm, {==})))),
        mat.under(me, o, k, ds1, sh, ch, sm, cm, most, u, v))

# Efq
# ---

def efq.alone(ds: List<&2, Nv.Pend>) -> Alone(ds, Nil{}, Cd.Code.stuck{}, 8n):
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def efq.fit(+me: Me(), +ds: List<&2, Nv.Pend>, +most: Nat, hm: Le(Nat.add(128n, 8n), most)) -> Fit(Nv.Fun.out(ds, me, False{}, Nil{}, Cd.Code.stuck{}), C.Pend.near(ds, me), Nat.add(8n, Pw(ds, me)), 8n, most):
  fun.fit(ds, me, False{}, Nil{}, Cd.Code.stuck{}, 8n, most, K.le.of_zero(Nat.add(8n, Pw(Nv.Pend.some(ds), me))), efq.alone(ds), {==}, Li.lin([most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.k{8n}}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{4n}, Li.Ex.k{0n}}, Li.Ex.v{0n}, {==}, (hm, {==})), {==})

def efq.front(+me: Me(), ds: List<&2, Nv.Pend>, -M: Nat) -> Front(ds, Nv.Fun.out(ds, me, False{}, Nil{}, Cd.Code.stuck{}), M):
  match ds:
    case Con{Nv.Pend.two{_}, _}:
      {==}
    case Con{Nv.Pend.arg{_}, _}:
      {==}
    case Con{Nv.Pend.field{_}, _}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _}:
      {==}
    case Nil{}:
      {==}

# An application to a variable
# ----------------------------

# what the pair in one entry asks for when it is taken apart
def Extra(ds: List<&2, Nv.Pend>) -> Nat:
  match ds:
    case Con{Nv.Pend.two{_}, _}:
      40n
    case _:
      0n

def extra.eq(ds: List<&2, Nv.Pend>, -p: Cd.Atom, -n: Nat, -ops: List<&2, Nv.Op>) -> {Words(Nv.Pend.args.ops(ds, p, n, ops)) == Nat.add(Extra(ds), Ops.words(ops)) : Nat}:
  match ds:
    case Con{Nv.Pend.two{_}, _}:
      {==}
    case Con{Nv.Pend.arg{_}, _}:
      {==}
    case Con{Nv.Pend.field{_}, _}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _}:
      {==}
    case Nil{}:
      {==}

def entry.words(p: Nat, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>) -> {Words(Nv.Ops.entry(p, e, n, ops)) == Ops.words(ops) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      entry.words(q, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops})

def arg.enter(+me: Me(), o: Nv.Ops, +dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, +x: Cd.Atom, +ds: List<&2, Nv.Pend>, +c: Cd.Code) ->
  Both(Nv.Call.arg.enter(me, o, dead, s, v, x, ds, c), Nat.add(Words(o), Nat.add(4n, Nat.add(Trim(s, v, Nv.Atom.e(), Nat.add(2n, Ops.level(o))), Near(ds, me, c))))):
  match o:
    case Nv.Ops{+ops, +p, +n}:
      +t = Nv.Code.trim(me, s, v, Nv.Atom.e(), 2n+n, ds, Cd.Atom.loc{1n+n}, c)
      +k = Nat.add(Trim(s, v, Nv.Atom.e(), 2n+n), Near(ds, me, c))
      +y = any(t, k, trim.both(me, s, v, Nv.Atom.e(), 2n+n, ds, Cd.Atom.loc{1n+n}, c), False{})
      ops.both(ops, Cd.Code.con{x, p, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, t}}, Nat.add(4n, k), ({==}, (y, y)))

def enter.un(+me: Me(), o: Nv.Ops, -dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, -x: Cd.Atom, +ds: List<&2, Nv.Pend>, -c: Cd.Code, -most: Nat, h: A.Under(c, most)) -> A.Under(Nv.Call.arg.enter(me, o, dead, s, v, x, ds, c), most):
  match o:
    case Nv.Ops{+ops, +p, +n}:
      ops.under(ops, Cd.Code.con{x, p, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{n}, Nv.Code.trim(me, s, v, Nv.Atom.e(), 2n+n, ds, Cd.Atom.loc{1n+n}, c)}}, most, trim.under(me, s, v, Nv.Atom.e(), 2n+n, ds, Cd.Atom.loc{1n+n}, c, most, h))

def found.un(+me: Me(), o: Nv.Ops, -dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, +t: Bool, +ds: List<&2, Nv.Pend>, -c: Cd.Code, -most: Nat, h: A.Under(c, most)) -> A.Under(Nv.Call.arg.found(me, o, dead, s, v, t, ds, c), most):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      enter.un(me, Nv.Pend.args.ops(ds, Nv.Atom.p(), n, ops), dead, s, v, x, Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}, c, most, h)

def arg.un(+me: Me(), v: Maybe<&2, Nat>, -dead: Bool, +s: List<&2, Bool>, +t: Bool, +ds: List<&2, Nv.Pend>, -c: Cd.Code, -most: Nat, h: A.Under(c, most)) -> A.Under(Nv.Call.arg.code(me, v, dead, s, t, ds, c), most):
  match v:
    case Some{+i}:
      found.un(me, Nv.Ops.entry(Nv.Mask.rank(s, i), Nv.Atom.e(), 3n, Nil{}), dead, s, Nv.Mask.one(i), t, ds, c, most, h)
    case None{}:
      found.un(me, Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n}, dead, s, Nil{}, t, ds, c, most, h)

def max.nil(a: Nat) -> Le(a, Nat.max(a, 0n)):
  A.max.l(a, 0n)

# the code of the application, after the instructions o that find the variable; m: the
# variable. s2: the variables of both
def found.big(+me: Me(), o: Nv.Ops, +dead: Bool, +s: List<&2, Bool>, +m: List<&2, Bool>, +s2: List<&2, Bool>, +t: Bool, +ds: List<&2, Nv.Pend>, +c: Cd.Code, +near: Bool, +e: {Words(o) == 0n : Nat}, hs: Le(Len(s2), Nat.max(Len(s), Len(m)))) ->
  Le(Nat.add(Nat.mul(4n, Len(s2)), C.Code.cost(Nv.Call.arg.found(me, o, dead, s, m, t, ds, c), near)), Nat.add(Nat.add(Extra(ds), 4n), Nat.add(Nat.add(Nat.mul(4n, Len(s)), Nat.mul(4n, Len(m))), C.Code.cost(c, True{})))):
  match o:
    case Nv.Ops{+ops, +x, +n}:
      +ds2 = {Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)} : List<&2, Nv.Pend>}
      +o2 = Nv.Pend.args.ops(ds, Nv.Atom.p(), n, ops)
      +d = Nv.Call.arg.enter(me, o2, dead, s, m, x, ds2, c)
      +l = Nat.add(2n, Ops.level(o2))
      +t1 = Trim(s, m, Nv.Atom.e(), l)
      +k = C.Code.cost(c, True{})
      Li.lin([Len(s2), t1, Trim(m, s, Nv.Atom.e(), l), Len(s), Len(m), C.Code.cost(d, near), Words(o2), k, Extra(ds)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.mul{4n, Li.Ex.v{4n}}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{7n}}}}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.k{0n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{8n}, Li.Ex.k{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.mul{4n, Li.Ex.v{4n}}}, Li.Ex.v{7n}}}, {==}, (trims.le(s, m, s2, hs, Nv.Atom.e(), l, Nv.Atom.e(), l), (any(d, Nat.add(Words(o2), Nat.add(4n, Nat.add(t1, k))), arg.enter(me, o2, dead, s, m, x, ds2, c), near), (%Equal.sym(Nat, Words(o2), Nat.add(Extra(ds), Ops.words(ops)), extra.eq(ds, Nv.Atom.p(), n, ops)) : Le(_, Nat.add(Extra(ds), 0n)); %Equal.sym(Nat, Ops.words(ops), 0n, e) : Le(Nat.add(Extra(ds), _), Nat.add(Extra(ds), 0n)); K.le.refl(Nat.add(Extra(ds), 0n)), {==}))))

# the words of the argument
def Arg.ok(v: Maybe<&2, Nat>, W: Nat) -> Data:
  match v:
    case Some{i}:
      Le(Nat.add(28n, Nat.mul(8n, i)), W)
    case None{}:
      Le(28n, W)

def arg.big(+me: Me(), v: Maybe<&2, Nat>, +dead: Bool, +s: List<&2, Bool>, +t: Bool, +ds: List<&2, Nv.Pend>, +c: Cd.Code, +near: Bool, +Wf: Nat, +Wx: Nat, +i: Le(Nat.add(Nat.mul(4n, Len(s)), C.Code.cost(c, True{})), Nat.add(Wf, 27n)), x: Arg.ok(v, Wx)) ->
  Le(Nat.add(Nat.mul(4n, Len(Nv.Call.arg.needs(v, s))), C.Code.cost(Nv.Call.arg.code(me, v, dead, s, t, ds, c), near)), Nat.add(Extra(ds), Nat.add(Nat.add(Wf, Wx), 7n))):
  match v:
    case Some{+j}:
      +m = Nv.Mask.one(j)
      +s2 = Nv.Mask.or(s, m)
      +o = Nv.Ops.entry(Nv.Mask.rank(s, j), Nv.Atom.e(), 3n, Nil{})
      +d = Nv.Call.arg.found(me, o, dead, s, m, t, ds, c)
      Li.lin([Len(s), C.Code.cost(c, True{}), Wf, j, Wx, Len(m), Len(s2), C.Code.cost(d, near), Extra(ds)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{27n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{8n, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, Li.Hy{4n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{6n}}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{8n}, Li.Ex.k{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{5n}}}, Li.Ex.v{1n}}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{6n}}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}, Li.Ex.k{7n}}}, {==}, (i, (x, (%Equal.sym(Nat, Len(m), 1n+j, one.len(j)) : Le(_, 1n+j); K.le.refl(1n+j), (found.big(me, o, dead, s, m, s2, t, ds, c, near, entry.words(Nv.Mask.rank(s, j), Nv.Atom.e(), 3n, Nil{}), or.max(s, m)), {==})))))
    case None{}:
      +o = {Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n} : Nv.Ops}
      +d = Nv.Call.arg.found(me, o, dead, s, Nil{}, t, ds, c)
      Li.lin([Len(s), C.Code.cost(c, True{}), Wf, Wx, C.Code.cost(d, near), Extra(ds)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{27n}}}, Li.Hy{1n, Li.Ex.k{28n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.k{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.k{0n}}}, Li.Ex.v{1n}}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.k{7n}}}, {==}, (i, (x, (found.big(me, o, dead, s, Nil{}, s, t, ds, c, near, {==}, max.nil(Len(s))), {==}))))

def extra.le(ds: List<&2, Nv.Pend>, me: Me()) -> Le(Nat.add(Extra(ds), 7n), Nat.add(28n, Pw(ds, me))):
  match ds me:
    case Con{Nv.Pend.two{_}, _} _:
      {==}
    case Con{Nv.Pend.arg{_}, _} _:
      {==}
    case Con{Nv.Pend.field{_}, _} _:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} _:
      {==}
    case Nil{} Some{_}:
      {==}
    case Nil{} None{}:
      {==}

# the code d of an application to a variable, which needs the variables s
def arg.out(ds: List<&2, Nv.Pend>, me: Me(), +s: List<&2, Bool>, +d: Cd.Code, +W: Nat, +most: Nat, hm: Le(Nat.add(128n, Nat.add(28n, W)), most), +h: Le(Nat.add(Nat.mul(4n, Len(s)), C.Code.cost(d, True{})), Nat.add(Extra(ds), Nat.add(W, 7n))), +u: A.Under(d, most)) ->
  Fit(Nv.Call.arg.out(ds, me, s, d), C.Pend.near(ds, me), Nat.add(28n+W, Pw(ds, me)), 28n+W, most):
  match ds me:
    case Nil{} None{}:
      +c = {Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.nil{}, Cd.Atom.nil{}], d} : Cd.Code}
      plus.zero(Nv.Out.run(s, c), 28n+W, most, run.fit(s, c, 28n+W, most, Li.lin([Len(s), C.Code.cost(d, True{}), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{7n}}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{2n}}, {==}, (h, {==})), Li.lin([Len(s), C.Code.cost(d, True{}), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{7n}}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{2n}}, {==}, (h, {==})),
        Li.lin([Len(s), C.Code.cost(d, True{}), W, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{7n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}], Li.Ex.v{1n}, Li.Ex.v{3n}, {==}, (h, (hm, {==}))), u))
    case Nil{} Some{+k}:
      value.fit(s, d, True{}, Nat.add(28n+W, 27n), 28n+W, most, Li.lin([Len(s), C.Code.cost(d, True{}), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{7n}}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{2n}}, Li.Ex.k{27n}}, {==}, (h, {==})), Li.lin([Len(s), C.Code.cost(d, True{}), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{7n}}}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{2n}}, {==}, (h, {==})), u)
    case Con{+e, +rest} +me0:
      ?con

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
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/lin.bend as Li
import ../../Flow/impl.bend as Fl
import ./cost.bend as C
import ./asks.bend as A

def Me() -> Data:
  Maybe<&2, List<&2, Word(8n)>>

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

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

def tail.len(a: List<&2, Bool>) -> {Nat.is_le(Len(Nv.Mask.tail(a)), Len(a)) == True{} : Bool}:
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
def trim.end(+xs: List<&2, Cd.Atom>, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +k: Nat) -> {Nat.is_le(Words(Nv.Ops.rebuild(xs, e, n, ops)), Nat.add(Nat.mul(2n, Nat.add(List.length(&2, Cd.Atom, xs), k)), Ops.words(ops))) == True{} : Bool}:
  %Equal.sym(Nat, Words(Nv.Ops.rebuild(xs, e, n, ops)), Nat.add(Nat.mul(2n, List.length(&2, Cd.Atom, xs)), Ops.words(ops)), rebuild.words(xs, e, n, ops)) : {Nat.is_le(_, Nat.add(Nat.mul(2n, Nat.add(List.length(&2, Cd.Atom, xs), k)), Ops.words(ops))) == True{} : Bool}
  Li.lin([List.length(&2, Cd.Atom, xs), Ops.words(ops), k], Nil{}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{1n}}, {==}, {==})

# a trim takes 2 words for each entry before the last one that goes: r of them are to go
def trim.go(a: List<&2, Bool>, b: List<&2, Bool>, r: Nat, +e: Cd.Atom, +n: Nat, +ops: List<&2, Nv.Op>, +xs: List<&2, Cd.Atom>, g: {Nv.Mask.gone(a, b) == r : Nat}) ->
  {Nat.is_le(Words(Nv.Ops.trim.go(a, b, r, e, n, ops, xs)), Nat.add(Nat.mul(2n, Nat.add(List.length(&2, Cd.Atom, xs), Nat.min(Len(a), Len(b)))), Ops.words(ops))) == True{} : Bool}:
  match a b r:
    case Nil{} _ 0n:
      trim.end(xs, e, n, ops, 0n)
    case Nil{} _ 1n+_:
      trim.end(xs, Cd.Atom.nil{}, n, ops, 0n)
    case Con{True{}, +a2} +b0 0n:
      trim.end(xs, e, n, ops, Nat.min(1n+Len(a2), Len(b0)))
    case Con{True{}, +a2} Nil{} 1n+(+r2):
      K.zero.succ({Nat.is_le(Words(Nv.Ops.trim.go(Con{True{}, a2}, Nil{}, 1n+r2, e, n, ops, xs)), Nat.add(Nat.mul(2n, Nat.add(List.length(&2, Cd.Atom, xs), Nat.min(1n+Len(a2), 0n))), Ops.words(ops))) == True{} : Bool}, r2, g)
    case Con{True{}, +a2} Con{_, +b2} 1n+(+r2):
      +k = List.length(&2, Cd.Atom, xs)
      +m = Nat.min(Len(a2), Len(b2))
      +x = Words(Nv.Ops.trim.go(a2, b2, 1n+r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}))
      Li.lin([x, k, m, Ops.words(ops)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, {==}, (trim.go(a2, b2, 1n+r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}, g), {==}))
    case Con{False{}, +a2} Nil{} 0n:
      trim.end(xs, e, n, ops, 0n)
    case Con{False{}, +a2} Nil{} 1n+(+r2):
      K.zero.succ({Nat.is_le(Words(Nv.Ops.trim.go(Con{False{}, a2}, Nil{}, 1n+r2, e, n, ops, xs)), Nat.add(Nat.mul(2n, Nat.add(List.length(&2, Cd.Atom, xs), Nat.min(1n+Len(a2), 0n))), Ops.words(ops))) == True{} : Bool}, r2, g)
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

def trim.min(+a: List<&2, Bool>, +b: List<&2, Bool>, +e: Cd.Atom, +n: Nat) -> {Nat.is_le(Trim(a, b, e, n), Nat.mul(2n, Nat.min(Len(a), Len(b)))) == True{} : Bool}:
  Li.lin([Trim(a, b, e, n), Nat.min(Len(a), Len(b))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{1n}}}, Li.Ex.k{0n}}}], Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}, {==}, (trim.go(a, b, Nv.Mask.gone(a, b), e, n, Nil{}, Nil{}, {==}), {==}))

# the variables of two codes, and the two trims between them. (s has no variable that a
# and b do not have)
def trims.le(+a: List<&2, Bool>, +b: List<&2, Bool>, +s: List<&2, Bool>, hs: {Nat.is_le(Len(s), Nat.max(Len(a), Len(b))) == True{} : Bool}, +e1: Cd.Atom, +n1: Nat, +e2: Cd.Atom, +n2: Nat) ->
  {Nat.is_le(Nat.add(Nat.mul(4n, Len(s)), Nat.add(Trim(a, b, e1, n1), Trim(b, a, e2, n2))), Nat.add(Nat.mul(4n, Len(a)), Nat.mul(4n, Len(b)))) == True{} : Bool}:
  +m = Nat.min(Len(a), Len(b))
  +x = Nat.max(Len(a), Len(b))
  +g = min.max(Len(a), Len(b))
  Li.lin([Len(s), x, Trim(a, b, e1, n1), m, Trim(b, a, e2, n2), Len(a), Len(b)], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Hy{4n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.mul{4n, Li.Ex.v{6n}}}, {==}, (hs, (trim.min(a, b, e1, n1), (%Equal.sym(Nat, Nat.min(Len(a), Len(b)), Nat.min(Len(b), Len(a)), min.sym(Len(a), Len(b))) : {Nat.is_le(Trim(b, a, e2, n2), Nat.mul(2n, _)) == True{} : Bool}; trim.min(b, a, e2, n2), (%g : {Nat.is_le(Nat.add(m, x), _) == True{} : Bool}; K.le.refl(Nat.add(m, x)), {==})))))

# or has no more variables than the longer one
def or.max(+a: List<&2, Bool>, +b: List<&2, Bool>) -> {Nat.is_le(Len(Nv.Mask.or(a, b)), Nat.max(Len(a), Len(b))) == True{} : Bool}:
  %or.len(a, b) : {Nat.is_le(Len(Nv.Mask.or(a, b)), _) == True{} : Bool}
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

def or.max2(+a: List<&2, Bool>, +b: List<&2, Bool>) -> {Nat.is_le(Len(Nv.Mask.or(a, b)), Nat.max(Len(b), Len(a))) == True{} : Bool}:
  %max.sym(Len(a), Len(b)) : {Nat.is_le(Len(Nv.Mask.or(a, b)), _) == True{} : Bool}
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
  K.P2(no_split(c), K.P2({Nat.is_le(C.Code.cost(c, False{}), k) == True{} : Bool}, {Nat.is_le(C.Code.cost(c, True{}), k) == True{} : Bool}))

def both.open(+a: Cd.Atom, +c: Cd.Code, +k: Nat, h: Both(c, k)) -> Both(Cd.Code.open{a, c}, k):
  (n, h2) = h
  (+x, _) = h2
  ({==}, (%Equal.sym(Nat, C.Code.cost(Cd.Code.open{a, c}, False{}), C.Code.cost(c, False{}), A.open.far(a, c)) : {Nat.is_le(_, k) == True{} : Bool}; x, %Equal.sym(Nat, C.Code.cost(Cd.Code.open{a, c}, True{}), C.Code.cost(c, False{}), open.near(a, c, n)) : {Nat.is_le(_, k) == True{} : Bool}; x))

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

def if.le(-c: Cd.Code, -k: Nat, b: Bool, x: {Nat.is_le(C.Code.cost(c, False{}), k) == True{} : Bool}, y: {Nat.is_le(C.Code.cost(c, True{}), k) == True{} : Bool}) -> {Nat.is_le(C.Code.cost(c, b), k) == True{} : Bool}:
  match b:
    case True{}:
      y
    case False{}:
      x

# what b picks costs at most k, and it has good blocks
def any(-c: Cd.Code, -k: Nat, h: Both(c, k), b: Bool) -> {Nat.is_le(C.Code.cost(c, b), k) == True{} : Bool}:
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
def wait.le(+a: List<&2, Bool>, +b: List<&2, Bool>, +s: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code, +near: Bool, hs: {Nat.is_le(Len(s), Nat.max(Len(a), Len(b))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(4n, Len(s)), C.Code.cost(Nv.Code.wait(a, b, f, c), near)), Nat.add(Nat.add(Nat.mul(4n, Len(a)), Nat.mul(4n, Len(b))), Nat.add(3n, C.Code.cost(c, False{})))) == True{} : Bool}:
  +o = Nv.Ops.trim(a, b, Nv.Atom.e(), 1n, Nil{})
  +t1 = Trim(a, b, Nv.Atom.e(), 1n)
  +t2 = Trim(b, a, Nv.Atom.e(), Ops.level(o))
  +k = C.Code.cost(c, False{})
  Li.lin([Len(s), t1, t2, Len(a), Len(b), C.Code.cost(Nv.Code.wait(a, b, f, c), near), k], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.mul{4n, Li.Ex.v{4n}}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{6n}}}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.mul{4n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{6n}}}, {==}, (trims.le(a, b, s, hs, Nv.Atom.e(), 1n, Nv.Atom.e(), Ops.level(o)), (any(Nv.Code.wait(a, b, f, c), Nat.add(t1, Nat.add(3n, Nat.add(t2, k))), wait.of(o, a, b, f, c), near), {==})))

def wait.of.under(o: Nv.Ops, +a: List<&2, Bool>, +b: List<&2, Bool>, -f: Cd.Code, -c: Cd.Code, -most: Nat, x: {Nat.is_le(C.Code.cost(f, False{}), most) == True{} : Bool}, y: A.Under(f, most), z: A.Under(c, most)) -> A.Under(Nv.Code.wait.of(o, a, b, f, c), most):
  match o:
    case Nv.Ops{+ops, +e, +n}:
      ops.under(ops, Cd.Code.push{f, [e], Nv.Code.trim(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c)}, most, (x, (y, trim.under(None{}, b, a, Nv.Atom.e(), n, Nil{}, Nv.Atom.p(), c, most, z))))

def wait.under(+a: List<&2, Bool>, +b: List<&2, Bool>, -f: Cd.Code, -c: Cd.Code, -most: Nat, x: {Nat.is_le(C.Code.cost(f, False{}), most) == True{} : Bool}, y: A.Under(f, most), z: A.Under(c, most)) -> A.Under(Nv.Code.wait(a, b, f, c), most):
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
      {Nat.is_le(Nat.mul(4n, Len(ds)), W) == True{} : Bool}

# M: the words of the term and of the arguments that wait; W: those of the term alone; most:
# those that a block may ask for
def Fit(o: Nv.Out, +near: Bool, +M: Nat, +W: Nat, +most: Nat) -> Data:
  match o:
    case Nv.Out{+s, +c, +r, +a, p}:
      K.P2({Nat.is_le(Big(s, c, near), M) == True{} : Bool}, K.P2({Nat.is_le(Big(s, r, near), M) == True{} : Bool}, K.P2({Nat.is_le(Big(s, a, False{}), W) == True{} : Bool}, K.P2(Spine.le(p, W), K.P2(A.Under(c, most), K.P2(A.Under(r, most), A.Under(a, most)))))))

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

def value.fit(+s: List<&2, Bool>, +c: Cd.Code, -near: Bool, -M: Nat, +W: Nat, -most: Nat, +h: {Nat.is_le(Big(s, c, near), M) == True{} : Bool}, h0: {Nat.is_le(Nat.mul(4n, Len(s)), W) == True{} : Bool}, +u: A.Under(c, most)) -> Fit(Nv.Out.value(s, c), near, M, W, most):
  (h, (h, (Li.lin([Len(s), W], [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.v{1n}, {==}, (h0, {==})), ({==}, (u, (u, {==}))))))

def run.fit(+s: List<&2, Bool>, +c: Cd.Code, +W: Nat, -most: Nat, h: {Nat.is_le(Big(s, c, False{}), W) == True{} : Bool}, +h2: {Nat.is_le(Nat.add(Nat.mul(4n, Len(s)), 2n), W) == True{} : Bool}, hb: {Nat.is_le(C.Code.cost(c, False{}), most) == True{} : Bool}, +u: A.Under(c, most)) -> Fit(Nv.Out.run(s, c), False{}, W, W, most):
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

# c with the arguments that wait costs as much more as they bring
def leaf.cost(ds: List<&2, Nv.Pend>, me: Me(), +c: Cd.Code) -> {Nat.is_le(C.Code.cost(Nv.Pend.leaf(ds, me, c), C.Pend.near(ds, me)), Nat.add(Pw(ds, me), C.Code.cost(c, False{}))) == True{} : Bool}:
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

def add.max(-k: Nat, a: Nat, b: Nat, -m: Nat, h: {Nat.is_le(Nat.add(k, a), m) == True{} : Bool}, g: {Nat.is_le(Nat.add(k, b), m) == True{} : Bool}) -> {Nat.is_le(Nat.add(k, Nat.max(a, b)), m) == True{} : Bool}:
  max.is(a, b, n => {Nat.is_le(Nat.add(k, n), m) == True{} : Bool}, h, g)

# with no argument, the code of a function is that for one
def Alone(ds: List<&2, Nv.Pend>, s: List<&2, Bool>, c: Cd.Code, W: Nat) -> Data:
  match ds:
    case Nil{}:
      {Nat.is_le(Big(s, c, False{}), Nat.add(W, 27n)) == True{} : Bool}
    case Con{_, _}:
      Ok(True{})

def fun.fit(ds: List<&2, Nv.Pend>, me: Me(), +dead: Bool, +s: List<&2, Bool>, +c: Cd.Code, +W: Nat, +most: Nat, ht: {Nat.is_le(Big(s, c, True{}), Nat.add(W, Pw(Nv.Pend.some(ds), me))) == True{} : Bool}, hf: Alone(ds, s, c, W),
  +h2: {Nat.is_le(Nat.add(Nat.mul(4n, Len(s)), 2n), W) == True{} : Bool}, hb: {Nat.is_le(Nat.add(4n, C.Code.cost(c, True{})), most) == True{} : Bool}, u: A.Under(c, most)) -> Fit(Nv.Fun.out(ds, me, dead, s, c), C.Pend.near(ds, me), Nat.add(W, Pw(ds, me)), W, most):
  match ds me:
    case Nil{} None{}:
      value.fit(s, Cd.Code.clo{dead, Nv.Fun.code(dead, c), [Nv.Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}, False{}, Nat.add(W, 0n), W, most, Li.lin([Len(s), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}, {==}, (h2, {==})), Li.lin([Len(s), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.v{1n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (h2, {==})), (hb, (u, {==})))
    case Nil{} Some{+k}:
      value.fit(s, Cd.Code.more{Nv.Atom.p(), c, Cd.Code.pap{k, dead, Nv.Atom.all(), Cd.Code.ret{Cd.Atom.loc{3n}}}}, True{}, Nat.add(W, 27n), W, most,
        add.max(Nat.mul(4n, Len(s)), C.Code.cost(c, False{}), 2n, Nat.add(W, 27n), hf, Li.lin([Len(s), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{27n}}, {==}, (h2, {==}))), Li.lin([Len(s), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.v{1n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (h2, {==})), (u, {==}))
    case Con{+d, +rest} +me0:
      value.fit(s, c, True{}, Nat.add(W, Pw(Con{d, rest}, me0)), W, most, ht, Li.lin([Len(s), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.v{1n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (h2, {==})), u)

def expect.le(dead: Bool, -a: Cd.Atom, +c: Cd.Code, +near: Bool) -> {Nat.is_le(C.Code.cost(Nv.Code.expect(dead, a, c), near), C.Code.cost(c, False{})) == True{} : Bool}:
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

def bind.words(has: Bool, -x: Cd.Atom, -e: Cd.Atom, -n: Nat) -> {Nat.is_le(Words(Nv.Ops.bind(has, x, e, n, Nil{})), 2n) == True{} : Bool}:
  match has:
    case True{}:
      {==}
    case False{}:
      {==}

def both.up(+c: Cd.Code, +k: Nat, +m: Nat, h: Both(c, k), +g: {Nat.is_le(k, m) == True{} : Bool}) -> Both(c, m):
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

def twin.le(v: Bool, +k: Nat) -> {Nat.is_le(Nat.add(C.Twin.cost(v), k), 38n+k) == True{} : Bool}:
  match v:
    case True{}:
      A.le.more(32n, k)
    case False{}:
      K.le.refl(38n+k)

# a split and two lists cost 36, whatever comes next
def split.two(+a1: Cd.Atom, -q: Bool, +a3: Cd.Atom, -x1: Cd.Atom, -y1: Cd.Atom, -x2: Cd.Atom, -y2: Cd.Atom, d: Cd.Code) ->
  {Nat.is_le(C.Code.cost(Cd.Code.open{a1, Cd.Code.split{q, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, d}}}}, True{}), Nat.add(36n, C.Code.cost(d, False{}))) == True{} : Bool}:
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

def expect.both(+dead: Bool, +a: Cd.Atom, +c: Cd.Code, +k: Nat, +h: {Nat.is_le(C.Code.cost(c, False{}), k) == True{} : Bool}) -> Both(Nv.Code.expect(dead, a, c), k):
  +e = Nv.Code.expect(dead, a, c)
  +f = C.Code.cost(c, False{})
  (expect.split(dead, a, c), (K.le.trans(C.Code.cost(e, False{}), f, k, expect.le(dead, a, c, False{}), h), K.le.trans(C.Code.cost(e, True{}), f, k, expect.le(dead, a, c, True{}), h)))

def pw.le(ds: List<&2, Nv.Pend>, me: Me()) -> {Nat.is_le(Pw(ds, me), 43n) == True{} : Bool}:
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

def lam.open(+a: Cd.Atom, +c: Cd.Code, +k: Nat, +near: Bool, h: Both(c, k)) -> {Nat.is_le(C.Code.cost(Cd.Code.open{a, c}, near), k) == True{} : Bool}:
  any(Cd.Code.open{a, c}, k, both.open(a, c, k, h), near)

def lam.two(near: Bool, +a1: Cd.Atom, +q: Bool, +a3: Cd.Atom, +x1: Cd.Atom, +y1: Cd.Atom, +x2: Cd.Atom, +y2: Cd.Atom, +d: Cd.Code) ->
  {Nat.is_le(C.Code.cost(Cd.Code.open{a1, Cd.Code.split{q, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, d}}}}, near), Nat.add(36n, C.Code.cost(d, False{}))) == True{} : Bool}:
  match near:
    case True{}:
      split.two(a1, q, a3, x1, y1, x2, y2, d)
    case False{}:
      +c = {Cd.Code.split{q, a3, Cd.Code.con{x1, y1, Cd.Code.con{x2, y2, d}}} : Cd.Code}
      %Equal.sym(Nat, C.Code.cost(Cd.Code.open{a1, c}, False{}), C.Code.cost(c, False{}), A.open.far(a1, c)) : {Nat.is_le(_, Nat.add(36n, C.Code.cost(d, False{}))) == True{} : Bool}
      K.le.refl(36n+C.Code.cost(d, False{}))

def lam.cost(+me: Me(), +q: Bk.Quan, ds: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +near: Bool) -> {Nat.is_le(C.Code.cost(Nv.Lam.code(me, q, ds, s, c), near), Nat.add(Lam.extra(ds), Near(Nv.Lam.rest(ds), me, c))) == True{} : Bool}:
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

def lam.pay(ds: List<&2, Nv.Pend>, +me: Me()) -> {Nat.is_le(Nat.add(Lam.extra(ds), Pw(Nv.Lam.rest(ds), me)), Nat.add(24n, Pw(ds, me))) == True{} : Bool}:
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
def lam.big(+me: Me(), +ds: List<&2, Nv.Pend>, +q: Bk.Quan, +s: List<&2, Bool>, +c: Cd.Code, +Wb: Nat, +i: {Nat.is_le(Big(s, c, C.Pend.near(Nv.Lam.rest(ds), me)), Nat.add(Wb, Pw(Nv.Lam.rest(ds), me))) == True{} : Bool}, +near: Bool) ->
  {Nat.is_le(Big(Nv.Mask.tail(s), Nv.Lam.code(me, q, ds, s, c), near), Nat.add(24n+Wb, Pw(ds, me))) == True{} : Bool}:
  +d = Nv.Lam.code(me, q, ds, s, c)
  +ds2 = Nv.Lam.rest(ds)
  Li.lin([Len(s), C.Code.cost(c, C.Pend.near(ds2, me)), Wb, Pw(ds2, me), Len(Nv.Mask.tail(s)), C.Code.cost(d, near), Lam.extra(ds), Pw(ds, me)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Hy{4n, Li.Ex.v{4n}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.v{7n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{24n}, Li.Ex.v{2n}}, Li.Ex.v{7n}}, {==}, (i, (tail.len(s), (lam.cost(me, q, ds, s, c, near), (lam.pay(ds, me), {==})))))

def lam.alone(+me: Me(), ds: List<&2, Nv.Pend>, +q: Bk.Quan, +s: List<&2, Bool>, +c: Cd.Code, +Wb: Nat, i: {Nat.is_le(Big(s, c, C.Pend.near(Nv.Lam.rest(Nv.Pend.some(ds)), me)), Nat.add(Wb, Pw(Nv.Lam.rest(Nv.Pend.some(ds)), me))) == True{} : Bool}) ->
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

def lam.fit(+me: Me(), +ds: List<&2, Nv.Pend>, +q: Bk.Quan, b: Nv.Out, +Wb: Nat, +most: Nat, +hm: {Nat.is_le(Nat.add(128n, Nat.add(24n, Wb)), most) == True{} : Bool},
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
def prj.two(v: Bool, +k: Nat, +c: Nat, +W: Nat, x: {Nat.is_le(Nat.add(k, c), Nat.add(W, 43n)) == True{} : Bool}, f: Ok(Bool.or(v, Nat.is_le(Nat.add(22n, Nat.add(k, c)), Nat.add(W, 43n))))) -> {Nat.is_le(Nat.add(k, Nat.add(C.Twin.cost(v), c)), Nat.add(Nat.add(16n, W), 43n)) == True{} : Bool}:
  match v:
    case True{}:
      Li.lin([k, c, W], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{43n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}, Li.Ex.k{43n}}, {==}, (x, {==}))
    case False{}:
      Li.lin([k, c, W], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{22n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{43n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{38n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}, Li.Ex.k{43n}}, {==}, (f, {==}))

# the code of a Prj right after a cut, from the code c of its term
def prj.near(+me: Me(), ds: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +r: Cd.Code, +a: Cd.Code, +p: Nv.Spine, +W: Nat, i: {Nat.is_le(Big(s, c, C.Pend.near(Nv.Prj.rest(ds), me)), Nat.add(W, Pw(Nv.Prj.rest(ds), me))) == True{} : Bool},
  f: Front(Nv.Prj.rest(ds), Nv.Out{s, c, r, a, p}, Nat.add(W, Pw(Nv.Prj.rest(ds), me))), +j: {Nat.is_le(Nat.mul(4n, Len(s)), W) == True{} : Bool}) -> {Nat.is_le(Big(s, Nv.Prj.code(ds, c), True{}), Nat.add(16n+W, Pw(ds, me))) == True{} : Bool}:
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

def prj.alone(+me: Me(), ds: List<&2, Nv.Pend>, +s: List<&2, Bool>, +c: Cd.Code, +W: Nat, i: {Nat.is_le(Big(s, c, C.Pend.near(Nv.Prj.rest(Nv.Pend.some(ds)), me)), Nat.add(W, Pw(Nv.Prj.rest(Nv.Pend.some(ds)), me))) == True{} : Bool}) -> Alone(ds, s, Nv.Prj.code(Nv.Pend.some(ds), c), 16n+W):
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

def prj.fit(+me: Me(), +ds: List<&2, Nv.Pend>, b: Nv.Out, +W: Nat, +most: Nat, +hm: {Nat.is_le(Nat.add(128n, Nat.add(16n, W)), most) == True{} : Bool}, h: Fit(b, C.Pend.near(Nv.Prj.rest(Nv.Pend.some(ds)), me), Nat.add(W, Pw(Nv.Prj.rest(Nv.Pend.some(ds)), me)), W, most),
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

# the words that a case takes from Lam.spare
def Case.spare(o: Nv.Mode) -> Nat:
  match o:
    case Nv.Mode.case{1n+_}:
      8n
    case _:
      0n

def Fields.spare(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case Some{n}:
      Case.spare(Nv.Mode.case{n})
    case None{}:
      0n

def lam.spare(d: Bool, m: Maybe<&2, Nat>) -> {Nat.is_le(Fields.spare(Nv.Mat.fields.lam(d, m)), 8n) == True{} : Bool}:
  match d m:
    case False{} Some{_}:
      {==}
    case False{} None{}:
      {==}
    case True{} _:
      {==}

def end.spare(b: Bool, +x: Nat) -> {Nat.is_le(Fields.spare(Nv.Mat.fields.end(b)), x) == True{} : Bool}:
  match b:
    case True{}:
      K.le.of_zero(x)
    case False{}:
      K.le.of_zero(x)

# a case that takes fields starts with a Lam
def fields.spare(h: Bk.Term) -> {Nat.is_le(Fields.spare(Nv.Mat.fields(h)), C.Lam.spare(h)) == True{} : Bool}:
  match h:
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
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{Bk.Term.Var{_}}:
      {==}
    case Bk.Term.Prj{Bk.Term.Ref{_}}:
      {==}
    case Bk.Term.Prj{Bk.Term.Ann{_, _}}:
      {==}
    case Bk.Term.Prj{Bk.Term.Let{_, _, _}}:
      {==}
    case Bk.Term.Prj{Bk.Term.Typ{_}}:
      {==}
    case Bk.Term.Prj{Bk.Term.Min{_, _}}:
      {==}
    case Bk.Term.Prj{Bk.Term.All{_, _, _}}:
      {==}
    case Bk.Term.Prj{Bk.Term.Lam{+q, +b}}:
      lam.spare(Cd.Quan.is_dead(q), Nv.Mat.fields(b))
    case Bk.Term.Prj{Bk.Term.App{_, _, _}}:
      {==}
    case Bk.Term.Prj{Bk.Term.Sig{_, _, _}}:
      {==}
    case Bk.Term.Prj{Bk.Term.Tup{_, _, _}}:
      {==}
    case Bk.Term.Prj{Bk.Term.Prj{+x}}:
      K.le.of_zero(C.Lam.spare(x))
    case Bk.Term.Prj{Bk.Term.Enu{_}}:
      {==}
    case Bk.Term.Prj{Bk.Term.Lab{_}}:
      {==}
    case Bk.Term.Prj{Bk.Term.Mat{_, _, _}}:
      {==}
    case Bk.Term.Prj{Bk.Term.Efq{}}:
      {==}
    case Bk.Term.Prj{Bk.Term.Eql{_, _, _}}:
      {==}
    case Bk.Term.Prj{Bk.Term.Rfl{}}:
      {==}
    case Bk.Term.Prj{Bk.Term.Rwt{_, _, _}}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.Var{_}}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.Ref{_}}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.Ann{_, _}}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.Let{_, _, _}}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.Typ{_}}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.Min{_, _}}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.All{_, _, _}}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.Lam{_, _}}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.App{_, _, _}}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.Sig{_, _, _}}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.Tup{_, _, _}}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.Prj{_}}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.Enu{_}}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.Lab{_}}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.Mat{_, _, _}}:
      {==}
    case Bk.Term.Mat{+k, _, Bk.Term.Efq{}}:
      end.spare(Sd.Name.is_eq(k, Cd.Name.unit()), 0n)
    case Bk.Term.Mat{_, _, Bk.Term.Eql{_, _, _}}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.Rfl{}}:
      {==}
    case Bk.Term.Mat{_, _, Bk.Term.Rwt{_, _, _}}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def case.spare(few: Bool, n: Nat, +x: Nat, h: {Nat.is_le(Case.spare(Nv.Mode.case{n}), x) == True{} : Bool}) -> {Nat.is_le(Case.spare(Nv.Mat.mode.case(few, n)), x) == True{} : Bool}:
  match few:
    case True{}:
      h
    case False{}:
      K.le.of_zero(x)

def two.spare(m: Maybe<&2, Nat>, +t: Bool, +rest: List<&2, Nv.Pend>, +x: Nat, h: {Nat.is_le(Fields.spare(m), x) == True{} : Bool}) -> {Nat.is_le(Case.spare(Nv.Mat.mode(Con{Nv.Pend.two{t}, rest}, m)), x) == True{} : Bool}:
  match m:
    case Some{+n}:
      case.spare(Nat.is_lt(n, 16n), n, x, h)
    case None{}:
      K.le.of_zero(x)

def mode.spare(ds: List<&2, Nv.Pend>, +h: Bk.Term) -> {Nat.is_le(Case.spare(Nv.Mat.mode(ds, Nv.Mat.fields(h))), C.Lam.spare(h)) == True{} : Bool}:
  match ds:
    case Con{Nv.Pend.two{+t}, +rest}:
      two.spare(Nv.Mat.fields(h), t, rest, C.Lam.spare(h), fields.spare(h))
    case Con{Nv.Pend.arg{_}, _}:
      K.le.of_zero(C.Lam.spare(h))
    case Con{Nv.Pend.fields{0n, _}, _}:
      K.le.of_zero(C.Lam.spare(h))
    case Con{Nv.Pend.fields{1n+_, _}, _}:
      K.le.of_zero(C.Lam.spare(h))
    case Con{Nv.Pend.field{_}, _}:
      K.le.of_zero(C.Lam.spare(h))
    case Nil{}:
      K.le.of_zero(C.Lam.spare(h))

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
def branch(+a: List<&2, Bool>, +b: List<&2, Bool>, +e1: Cd.Atom, +n1: Nat, +s: List<&2, Bool>, +hs: {Nat.is_le(Len(s), Nat.max(Len(a), Len(b))) == True{} : Bool}, +c: Nat, +t: Nat, +x: Nat, +Wa: Nat, +Wb: Nat, +P: Nat, +R: Nat,
  i: {Nat.is_le(Nat.add(Nat.mul(4n, Len(a)), c), Nat.add(Wa, P)) == True{} : Bool}, j: {Nat.is_le(Nat.mul(4n, Len(b)), Wb) == True{} : Bool}, u: {Nat.is_le(t, Nat.add(x, Nat.add(Trim(a, b, e1, n1), c))) == True{} : Bool}, +y: {Nat.is_le(Nat.add(x, P), R) == True{} : Bool}) -> {Nat.is_le(Nat.add(Nat.mul(4n, Len(s)), t), Nat.add(Nat.add(Wa, Wb), R)) == True{} : Bool}:
  Li.lin([Len(s), Trim(a, b, e1, n1), Trim(b, a, e1, n1), Len(a), Len(b), c, Wa, P, Wb, t, x, R], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.mul{4n, Li.Ex.v{4n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.v{8n}}, Li.Hy{1n, Li.Ex.v{9n}, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{5n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{10n}, Li.Ex.v{7n}}, Li.Ex.v{11n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{9n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{8n}}, Li.Ex.v{11n}}, {==}, (trims.le(a, b, s, hs, e1, n1, e1, n1), (i, (j, (u, (y, {==}))))))

# both codes of a Mat after the same c0 words
def mat.fin(+k: Nat, +d: Nat, +c0: Nat, +t1: Nat, +t2: Nat, +W: Nat, +R: Nat, +P: Nat, h1: {Nat.is_le(Nat.add(k, t1), Nat.add(W, R)) == True{} : Bool}, h2: {Nat.is_le(Nat.add(k, t2), Nat.add(W, R)) == True{} : Bool}, hd: {Nat.is_le(d, Nat.add(c0, Nat.max(t1, t2))) == True{} : Bool}, hr: {Nat.is_le(Nat.add(c0, R), Nat.add(30n, P)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(k, d), Nat.add(Nat.add(30n, W), P)) == True{} : Bool}:
  +m = Nat.max(t1, t2)
  Li.lin([k, m, W, R, d, c0, P], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.v{6n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.v{2n}}, Li.Ex.v{6n}}, {==}, (add.max(k, t1, t2, Nat.add(W, R), h1, h2), (hd, (hr, {==}))))

def swap(+k: Nat, +a: Nat, +b: Nat, +R: Nat, h: {Nat.is_le(k, Nat.add(Nat.add(a, b), R)) == True{} : Bool}) -> {Nat.is_le(k, Nat.add(Nat.add(b, a), R)) == True{} : Bool}:
  Li.lin([k, a, b, R], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, {==}, (h, {==}))

def few.lots(+n: Nat, h: Ok(Nat.is_lt(n, 16n))) -> {Nat.is_le(Nat.add(Nat.mul(2n, n), 27n), 57n) == True{} : Bool}:
  Li.lin([n], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{15n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{27n}}, Li.Ex.k{57n}, {==}, (K.lt.le(n, 16n, h), {==}))

def few.one(b: Bool) -> {Nat.is_le(Nat.add(Nat.add(Fl.Arm.room.if(b), 2n), 27n), 57n) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the fields of a case, and the room to open its constructor
def few.fields(n: Nat, +k: List<&2, Word(8n)>, h: Ok(Nat.is_lt(n, 16n))) -> {Nat.is_le(Nat.add(Nat.add(Fl.Arm.room(k, n), Nat.mul(2n, n)), 27n), Nat.add(Case.spare(Nv.Mode.case{n}), 49n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      few.one(Nm.Name.same(k, Fl.Name.leaf()))
    case 2n+(+p):
      few.lots(2n+p, h)

def few.miss(+e: Nat) -> {Nat.is_le(43n, Nat.add(e, 49n)) == True{} : Bool}:
  Li.lin([e], Nil{}, Li.Ex.k{43n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{49n}}, {==}, {==})

def few.both(+e: Nat) -> {Nat.is_le(Nat.add(24n, Nat.add(e, 49n)), Nat.add(30n, Nat.add(e, 43n))) == True{} : Bool}:
  Li.lin([e], Nil{}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{49n}}}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{43n}}}, {==}, {==})

def spare.in(+a: Nat, +h: Nat, +m: Nat, +p: Nat, +e: Nat, +x: Nat, hx: {Nat.is_le(e, x) == True{} : Bool}, i: {Nat.is_le(a, Nat.add(30n+Nat.add(h, m), Nat.add(e, p))) == True{} : Bool}) -> {Nat.is_le(a, Nat.add(30n+Nat.add(Nat.add(x, h), m), p)) == True{} : Bool}:
  Li.lin([a, h, m, p, e, x], [Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{3n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, {==}, (hx, (i, {==})))

# the code of a Mat, of its codes ch and cm
def mat.big(+me: Me(), o: Nv.Mode, ds: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, +sh: List<&2, Bool>, +ch: Cd.Code, +sm: List<&2, Bool>, +cm: Cd.Code, +Wh: Nat, +Wm: Nat, +near: Bool, ok: Mode.ok(o, ds),
  i: {Nat.is_le(Big(sh, ch, C.Pend.near(Nv.Mat.hit(o, ds), me)), Nat.add(Wh, Pw(Nv.Mat.hit(o, ds), me))) == True{} : Bool}, j: {Nat.is_le(Big(sm, cm, C.Pend.near(Nv.Mat.miss(o, ds), me)), Nat.add(Wm, Pw(Nv.Mat.miss(o, ds), me))) == True{} : Bool},
  +a: {Nat.is_le(Nat.mul(4n, Len(sh)), Wh) == True{} : Bool}, +b: {Nat.is_le(Nat.mul(4n, Len(sm)), Wm) == True{} : Bool}) -> {Nat.is_le(Big(Nv.Mat.needs(o, sh, sm), Nv.Mat.code(me, o, k, ds, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(o), Pw(ds, me)))) == True{} : Bool}:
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
      +x0 = Fl.Arm.room(k, n)
      +w = Nat.add(Words(o1), Nat.add(Trim(sh, sm, Nv.Atom.e(), Ops.level(o1)), C.Code.cost(ch, True{})))
      +t1 = Nat.add(x0, C.Code.cost(c1, False{}))
      +t2 = C.Code.cost(c2, False{})
      +e = Case.spare(Nv.Mode.case{n})
      mat.fin(Nat.mul(4n, Len(s)), 24n+Nat.max(t1, t2), 24n, t1, t2, Nat.add(Wh, Wm), Nat.add(e, 49n), Nat.add(e, 43n),
        branch(sh, sm, Nv.Atom.e(), Ops.level(o1), s, or.max(sh, sm), C.Code.cost(ch, True{}), t1, Nat.add(x0, Nat.mul(2n, n)), Wh, Wm, 27n, Nat.add(e, 49n), i, b,
          %fields.words(n, Cd.Atom.loc{4n}, Nat.add(5n, n)) : {Nat.is_le(t1, Nat.add(Nat.add(x0, _), Nat.add(Trim(sh, sm, Nv.Atom.e(), Ops.level(o1)), C.Code.cost(ch, True{})))) == True{} : Bool}
          %Equal.sym(Nat, Nat.add(Nat.add(x0, Words(o1)), Nat.add(Trim(sh, sm, Nv.Atom.e(), Ops.level(o1)), C.Code.cost(ch, True{}))), Nat.add(x0, w), K.add.assoc(x0, Words(o1), Nat.add(Trim(sh, sm, Nv.Atom.e(), Ops.level(o1)), C.Code.cost(ch, True{})))) : {Nat.is_le(t1, _) == True{} : Bool}
          K.le.mono(x0, C.Code.cost(c1, False{}), w, any(c1, w, case.both(me, o1, sh, sm, hit, ch), False{})), few.fields(n, k, ok)),
        swap(Nat.add(Nat.mul(4n, Len(s)), t2), Wm, Wh, Nat.add(e, 49n), branch(sm, sh, Nv.Atom.e(), 5n, s, or.max2(sh, sm), C.Code.cost(cm, True{}), t2, 0n, Wm, Wh, 43n, Nat.add(e, 49n), j, a, any(c2, Nat.add(Trim(sm, sh, Nv.Atom.e(), 5n), C.Code.cost(cm, True{})), trim.both(me, sm, sh, Nv.Atom.e(), 5n, ds1, Nv.Atom.p(), cm), False{}), few.miss(e))),
        K.le.refl(24n+Nat.max(t1, t2)), few.both(e))
    case Nv.Mode.unit{} Con{Nv.Pend.fields{_, _}, +rest}:
      +c = Nv.Code.enter(rest, me, Nv.Atom.e(), Nv.Atom.p(), ch)
      Li.lin([Len(sh), Near(rest, me, ch), Wh, Pw(rest, me), C.Code.cost(c, near), Wm], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{43n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}, Li.Ex.k{27n}}, {==}, (i, (pw.le(rest, me), (any(c, Near(rest, me, ch), enter.both(rest, me, Nv.Atom.e(), Nv.Atom.p(), ch), near), {==}))))
    case Nv.Mode.none{} +ds0:
      K.le.of_zero(Nat.add(30n+Nat.add(Wh, Wm), Pw(ds0, me)))
    case Nv.Mode.one{} Nil{}:
      K.ff({Nat.is_le(Big(Nv.Mat.needs(Nv.Mode.one{}, sh, sm), Nv.Mat.code(me, Nv.Mode.one{}, k, Nil{}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(Nv.Mode.one{}), Pw(Nil{}, me)))) == True{} : Bool}, ok)
    case Nv.Mode.one{} Con{Nv.Pend.two{+t}, +rest}:
      K.ff({Nat.is_le(Big(Nv.Mat.needs(Nv.Mode.one{}, sh, sm), Nv.Mat.code(me, Nv.Mode.one{}, k, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(Nv.Mode.one{}), Pw(Con{Nv.Pend.two{t}, rest}, me)))) == True{} : Bool}, ok)
    case Nv.Mode.one{} Con{Nv.Pend.field{+t}, +rest}:
      K.ff({Nat.is_le(Big(Nv.Mat.needs(Nv.Mode.one{}, sh, sm), Nv.Mat.code(me, Nv.Mode.one{}, k, Con{Nv.Pend.field{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(Nv.Mode.one{}), Pw(Con{Nv.Pend.field{t}, rest}, me)))) == True{} : Bool}, ok)
    case Nv.Mode.one{} Con{Nv.Pend.fields{+i2, +t}, +rest}:
      K.ff({Nat.is_le(Big(Nv.Mat.needs(Nv.Mode.one{}, sh, sm), Nv.Mat.code(me, Nv.Mode.one{}, k, Con{Nv.Pend.fields{i2, t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(Nv.Mode.one{}), Pw(Con{Nv.Pend.fields{i2, t}, rest}, me)))) == True{} : Bool}, ok)
    case Nv.Mode.two{} Nil{}:
      K.ff({Nat.is_le(Big(Nv.Mat.needs(Nv.Mode.two{}, sh, sm), Nv.Mat.code(me, Nv.Mode.two{}, k, Nil{}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(Nv.Mode.two{}), Pw(Nil{}, me)))) == True{} : Bool}, ok)
    case Nv.Mode.two{} Con{Nv.Pend.arg{+t}, +rest}:
      K.ff({Nat.is_le(Big(Nv.Mat.needs(Nv.Mode.two{}, sh, sm), Nv.Mat.code(me, Nv.Mode.two{}, k, Con{Nv.Pend.arg{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(Nv.Mode.two{}), Pw(Con{Nv.Pend.arg{t}, rest}, me)))) == True{} : Bool}, ok)
    case Nv.Mode.two{} Con{Nv.Pend.field{+t}, +rest}:
      K.ff({Nat.is_le(Big(Nv.Mat.needs(Nv.Mode.two{}, sh, sm), Nv.Mat.code(me, Nv.Mode.two{}, k, Con{Nv.Pend.field{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(Nv.Mode.two{}), Pw(Con{Nv.Pend.field{t}, rest}, me)))) == True{} : Bool}, ok)
    case Nv.Mode.two{} Con{Nv.Pend.fields{+i2, +t}, +rest}:
      K.ff({Nat.is_le(Big(Nv.Mat.needs(Nv.Mode.two{}, sh, sm), Nv.Mat.code(me, Nv.Mode.two{}, k, Con{Nv.Pend.fields{i2, t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(Nv.Mode.two{}), Pw(Con{Nv.Pend.fields{i2, t}, rest}, me)))) == True{} : Bool}, ok)
    case Nv.Mode.case{+n} Nil{}:
      K.ff({Nat.is_le(Big(Nv.Mat.needs(Nv.Mode.case{n}, sh, sm), Nv.Mat.code(me, Nv.Mode.case{n}, k, Nil{}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(Nv.Mode.case{n}), Pw(Nil{}, me)))) == True{} : Bool}, ok)
    case Nv.Mode.case{+n} Con{Nv.Pend.arg{+t}, +rest}:
      K.ff({Nat.is_le(Big(Nv.Mat.needs(Nv.Mode.case{n}, sh, sm), Nv.Mat.code(me, Nv.Mode.case{n}, k, Con{Nv.Pend.arg{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(Nv.Mode.case{n}), Pw(Con{Nv.Pend.arg{t}, rest}, me)))) == True{} : Bool}, ok)
    case Nv.Mode.case{+n} Con{Nv.Pend.field{+t}, +rest}:
      K.ff({Nat.is_le(Big(Nv.Mat.needs(Nv.Mode.case{n}, sh, sm), Nv.Mat.code(me, Nv.Mode.case{n}, k, Con{Nv.Pend.field{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(Nv.Mode.case{n}), Pw(Con{Nv.Pend.field{t}, rest}, me)))) == True{} : Bool}, ok)
    case Nv.Mode.case{+n} Con{Nv.Pend.fields{+i2, +t}, +rest}:
      K.ff({Nat.is_le(Big(Nv.Mat.needs(Nv.Mode.case{n}, sh, sm), Nv.Mat.code(me, Nv.Mode.case{n}, k, Con{Nv.Pend.fields{i2, t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(Nv.Mode.case{n}), Pw(Con{Nv.Pend.fields{i2, t}, rest}, me)))) == True{} : Bool}, ok)
    case Nv.Mode.unit{} Nil{}:
      K.ff({Nat.is_le(Big(Nv.Mat.needs(Nv.Mode.unit{}, sh, sm), Nv.Mat.code(me, Nv.Mode.unit{}, k, Nil{}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(Nv.Mode.unit{}), Pw(Nil{}, me)))) == True{} : Bool}, ok)
    case Nv.Mode.unit{} Con{Nv.Pend.arg{+t}, +rest}:
      K.ff({Nat.is_le(Big(Nv.Mat.needs(Nv.Mode.unit{}, sh, sm), Nv.Mat.code(me, Nv.Mode.unit{}, k, Con{Nv.Pend.arg{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(Nv.Mode.unit{}), Pw(Con{Nv.Pend.arg{t}, rest}, me)))) == True{} : Bool}, ok)
    case Nv.Mode.unit{} Con{Nv.Pend.two{+t}, +rest}:
      K.ff({Nat.is_le(Big(Nv.Mat.needs(Nv.Mode.unit{}, sh, sm), Nv.Mat.code(me, Nv.Mode.unit{}, k, Con{Nv.Pend.two{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(Nv.Mode.unit{}), Pw(Con{Nv.Pend.two{t}, rest}, me)))) == True{} : Bool}, ok)
    case Nv.Mode.unit{} Con{Nv.Pend.field{+t}, +rest}:
      K.ff({Nat.is_le(Big(Nv.Mat.needs(Nv.Mode.unit{}, sh, sm), Nv.Mat.code(me, Nv.Mode.unit{}, k, Con{Nv.Pend.field{t}, rest}, sh, ch, sm, cm), near), Nat.add(30n+Nat.add(Wh, Wm), Nat.add(Case.spare(Nv.Mode.unit{}), Pw(Con{Nv.Pend.field{t}, rest}, me)))) == True{} : Bool}, ok)

def mat.alone(+me: Me(), ds: List<&2, Nv.Pend>, +o: Nv.Mode, +k: List<&2, Word(8n)>, +sh: List<&2, Bool>, +ch: Cd.Code, +sm: List<&2, Bool>, +cm: Cd.Code, +Wh: Nat, +Wm: Nat, ok: Mode.ok(o, Nv.Pend.some(ds)),
  i: {Nat.is_le(Big(sh, ch, C.Pend.near(Nv.Mat.hit(o, Nv.Pend.some(ds)), me)), Nat.add(Wh, Pw(Nv.Mat.hit(o, Nv.Pend.some(ds)), me))) == True{} : Bool}, j: {Nat.is_le(Big(sm, cm, C.Pend.near(Nv.Mat.miss(o, Nv.Pend.some(ds)), me)), Nat.add(Wm, Pw(Nv.Mat.miss(o, Nv.Pend.some(ds)), me))) == True{} : Bool},
  a: {Nat.is_le(Nat.mul(4n, Len(sh)), Wh) == True{} : Bool}, b: {Nat.is_le(Nat.mul(4n, Len(sm)), Wm) == True{} : Bool}, +x: Nat, +hx: {Nat.is_le(Case.spare(o), x) == True{} : Bool}) -> Alone(ds, Nv.Mat.needs(o, sh, sm), Nv.Mat.code(me, o, k, Nv.Pend.some(ds), sh, ch, sm, cm), 30n+Nat.add(Nat.add(x, Wh), Wm)):
  match ds:
    case Nil{}:
      spare.in(Big(Nv.Mat.needs(o, sh, sm), Nv.Mat.code(me, o, k, [Nv.Pend.arg{False{}}], sh, ch, sm, cm), False{}), Wh, Wm, 27n, Case.spare(o), x, hx, mat.big(me, o, [Nv.Pend.arg{False{}}], k, sh, ch, sm, cm, Wh, Wm, False{}, ok, i, j, a, b))
    case Con{_, _}:
      {==}

def or.sum(+a: List<&2, Bool>, +b: List<&2, Bool>) -> {Nat.is_le(Len(Nv.Mask.or(a, b)), Nat.add(Len(a), Len(b))) == True{} : Bool}:
  +g = min.max(Len(a), Len(b))
  Li.lin([Len(Nv.Mask.or(a, b)), Nat.max(Len(a), Len(b)), Nat.min(Len(a), Len(b)), Len(a), Len(b)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, {==}, (or.max(a, b), (%g : {Nat.is_le(Nat.add(Nat.min(Len(a), Len(b)), Nat.max(Len(a), Len(b))), _) == True{} : Bool}; K.le.refl(Nat.add(Nat.min(Len(a), Len(b)), Nat.max(Len(a), Len(b)))), {==})))

def needs.len(o: Nv.Mode, +sh: List<&2, Bool>, +sm: List<&2, Bool>) -> {Nat.is_le(Len(Nv.Mat.needs(o, sh, sm)), Nat.add(Len(sh), Len(sm))) == True{} : Bool}:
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

def mat.fit(+x0: Nat, +me: Me(), +ds: List<&2, Nv.Pend>, +o: Nv.Mode, +k: List<&2, Word(8n)>, a: Nv.Out, b: Nv.Out, +Wh: Nat, +Wm: Nat, +most: Nat, +hm: {Nat.is_le(Nat.add(128n, Nat.add(30n, Nat.add(Nat.add(x0, Wh), Wm))), most) == True{} : Bool}, +ok: Mode.ok(o, Nv.Pend.some(ds)), +hx: {Nat.is_le(Case.spare(o), x0) == True{} : Bool},
  h: Fit(a, C.Pend.near(Nv.Mat.hit(o, Nv.Pend.some(ds)), me), Nat.add(Wh, Pw(Nv.Mat.hit(o, Nv.Pend.some(ds)), me)), Wh, most), g: Fit(b, C.Pend.near(Nv.Mat.miss(o, Nv.Pend.some(ds)), me), Nat.add(Wm, Pw(Nv.Mat.miss(o, Nv.Pend.some(ds)), me)), Wm, most)) ->
  Fit(Nv.Mat.out(me, ds, o, k, a, b), C.Pend.near(ds, me), Nat.add(30n+Nat.add(Nat.add(x0, Wh), Wm), Pw(ds, me)), 30n+Nat.add(Nat.add(x0, Wh), Wm), most):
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
      +z = spare.in(Big(s, c, True{}), Wh, Wm, Pw(ds1, me), Case.spare(o), x0, hx, mat.big(me, o, ds1, k, sh, ch, sm, cm, Wh, Wm, True{}, ok, i, j, x, y))
      fun.fit(ds, me, False{}, s, c, 30n+Nat.add(Nat.add(x0, Wh), Wm), most, z, mat.alone(me, ds, o, k, sh, ch, sm, cm, Wh, Wm, ok, i, j, x, y, x0, hx),
        Li.lin([Len(s), Len(sh), Len(sm), Wh, Wm, x0], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, {==}, (needs.len(o, sh, sm), (x, (y, {==})))),
        Li.lin([Len(s), C.Code.cost(c, True{}), Wh, Wm, Pw(ds1, me), most, x0], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{30n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{43n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{1n}}, Li.Ex.v{5n}, {==}, (z, (pw.le(ds1, me), (hm, {==})))),
        mat.under(me, o, k, ds1, sh, ch, sm, cm, most, u, v))

# Efq
# ---

def efq.alone(ds: List<&2, Nv.Pend>) -> Alone(ds, Nil{}, Cd.Code.stuck{}, 8n):
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def efq.fit(+me: Me(), +ds: List<&2, Nv.Pend>, +most: Nat, hm: {Nat.is_le(Nat.add(128n, 8n), most) == True{} : Bool}) -> Fit(Nv.Fun.out(ds, me, False{}, Nil{}, Cd.Code.stuck{}), C.Pend.near(ds, me), Nat.add(8n, Pw(ds, me)), 8n, most):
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

def max.nil(a: Nat) -> {Nat.is_le(a, Nat.max(a, 0n)) == True{} : Bool}:
  A.max.l(a, 0n)

# the code of the application, after the instructions o that find the variable; m: the
# variable. s2: the variables of both
def found.big(+me: Me(), o: Nv.Ops, +dead: Bool, +s: List<&2, Bool>, +m: List<&2, Bool>, +s2: List<&2, Bool>, +t: Bool, +ds: List<&2, Nv.Pend>, +c: Cd.Code, +near: Bool, +e: {Words(o) == 0n : Nat}, hs: {Nat.is_le(Len(s2), Nat.max(Len(s), Len(m))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(4n, Len(s2)), C.Code.cost(Nv.Call.arg.found(me, o, dead, s, m, t, ds, c), near)), Nat.add(Nat.add(Extra(ds), 4n), Nat.add(Nat.add(Nat.mul(4n, Len(s)), Nat.mul(4n, Len(m))), C.Code.cost(c, True{})))) == True{} : Bool}:
  match o:
    case Nv.Ops{+ops, +x, +n}:
      +ds2 = {Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)} : List<&2, Nv.Pend>}
      +o2 = Nv.Pend.args.ops(ds, Nv.Atom.p(), n, ops)
      +d = Nv.Call.arg.enter(me, o2, dead, s, m, x, ds2, c)
      +l = Nat.add(2n, Ops.level(o2))
      +t1 = Trim(s, m, Nv.Atom.e(), l)
      +k = C.Code.cost(c, True{})
      Li.lin([Len(s2), t1, Trim(m, s, Nv.Atom.e(), l), Len(s), Len(m), C.Code.cost(d, near), Words(o2), k, Extra(ds)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.mul{4n, Li.Ex.v{4n}}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{7n}}}}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.k{0n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{8n}, Li.Ex.k{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.mul{4n, Li.Ex.v{4n}}}, Li.Ex.v{7n}}}, {==}, (trims.le(s, m, s2, hs, Nv.Atom.e(), l, Nv.Atom.e(), l), (any(d, Nat.add(Words(o2), Nat.add(4n, Nat.add(t1, k))), arg.enter(me, o2, dead, s, m, x, ds2, c), near), (%Equal.sym(Nat, Words(o2), Nat.add(Extra(ds), Ops.words(ops)), extra.eq(ds, Nv.Atom.p(), n, ops)) : {Nat.is_le(_, Nat.add(Extra(ds), 0n)) == True{} : Bool}; %Equal.sym(Nat, Ops.words(ops), 0n, e) : {Nat.is_le(Nat.add(Extra(ds), _), Nat.add(Extra(ds), 0n)) == True{} : Bool}; K.le.refl(Nat.add(Extra(ds), 0n)), {==}))))

# the words of the argument
def Arg.ok(v: Maybe<&2, Nat>, W: Nat) -> Data:
  match v:
    case Some{i}:
      {Nat.is_le(Nat.add(28n, Nat.mul(8n, i)), W) == True{} : Bool}
    case None{}:
      {Nat.is_le(28n, W) == True{} : Bool}

def arg.big(+me: Me(), v: Maybe<&2, Nat>, +dead: Bool, +s: List<&2, Bool>, +t: Bool, +ds: List<&2, Nv.Pend>, +c: Cd.Code, +near: Bool, +Wf: Nat, +Wx: Nat, +i: {Nat.is_le(Nat.add(Nat.mul(4n, Len(s)), C.Code.cost(c, True{})), Nat.add(Wf, 27n)) == True{} : Bool}, x: Arg.ok(v, Wx)) ->
  {Nat.is_le(Nat.add(Nat.mul(4n, Len(Nv.Call.arg.needs(v, s))), C.Code.cost(Nv.Call.arg.code(me, v, dead, s, t, ds, c), near)), Nat.add(Extra(ds), Nat.add(Nat.add(Wf, Wx), 7n))) == True{} : Bool}:
  match v:
    case Some{+j}:
      +m = Nv.Mask.one(j)
      +s2 = Nv.Mask.or(s, m)
      +o = Nv.Ops.entry(Nv.Mask.rank(s, j), Nv.Atom.e(), 3n, Nil{})
      +d = Nv.Call.arg.found(me, o, dead, s, m, t, ds, c)
      Li.lin([Len(s), C.Code.cost(c, True{}), Wf, j, Wx, Len(m), Len(s2), C.Code.cost(d, near), Extra(ds)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{27n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{8n, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, Li.Hy{4n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{6n}}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{8n}, Li.Ex.k{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{5n}}}, Li.Ex.v{1n}}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{6n}}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}, Li.Ex.k{7n}}}, {==}, (i, (x, (%Equal.sym(Nat, Len(m), 1n+j, one.len(j)) : {Nat.is_le(_, 1n+j) == True{} : Bool}; K.le.refl(1n+j), (found.big(me, o, dead, s, m, s2, t, ds, c, near, entry.words(Nv.Mask.rank(s, j), Nv.Atom.e(), 3n, Nil{}), or.max(s, m)), {==})))))
    case None{}:
      +o = {Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n} : Nv.Ops}
      +d = Nv.Call.arg.found(me, o, dead, s, Nil{}, t, ds, c)
      Li.lin([Len(s), C.Code.cost(c, True{}), Wf, Wx, C.Code.cost(d, near), Extra(ds)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{27n}}}, Li.Hy{1n, Li.Ex.k{28n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.k{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.k{0n}}}, Li.Ex.v{1n}}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.k{7n}}}, {==}, (i, (x, (found.big(me, o, dead, s, Nil{}, s, t, ds, c, near, {==}, max.nil(Len(s))), {==}))))

def extra.le(ds: List<&2, Nv.Pend>, me: Me()) -> {Nat.is_le(Nat.add(Extra(ds), 7n), Nat.add(28n, Pw(ds, me))) == True{} : Bool}:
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
def arg.out(ds: List<&2, Nv.Pend>, me: Me(), +s: List<&2, Bool>, +d: Cd.Code, +W: Nat, +most: Nat, hm: {Nat.is_le(Nat.add(128n, Nat.add(28n, W)), most) == True{} : Bool}, +h: {Nat.is_le(Nat.add(Nat.mul(4n, Len(s)), C.Code.cost(d, True{})), Nat.add(Extra(ds), Nat.add(W, 7n))) == True{} : Bool}, +h0: {Nat.is_le(Nat.mul(4n, Len(s)), Nat.add(W, 7n)) == True{} : Bool}, +u: A.Under(d, most)) ->
  Fit(Nv.Call.arg.out(ds, me, s, d), C.Pend.near(ds, me), Nat.add(28n+W, Pw(ds, me)), 28n+W, most):
  match ds me:
    case Nil{} None{}:
      +c = {Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.nil{}, Cd.Atom.nil{}], d} : Cd.Code}
      plus.zero(Nv.Out.run(s, c), 28n+W, most, run.fit(s, c, 28n+W, most, Li.lin([Len(s), C.Code.cost(d, True{}), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{7n}}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{2n}}, {==}, (h, {==})), Li.lin([Len(s), C.Code.cost(d, True{}), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{7n}}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{2n}}, {==}, (h, {==})),
        Li.lin([Len(s), C.Code.cost(d, True{}), W, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{7n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}], Li.Ex.v{1n}, Li.Ex.v{3n}, {==}, (h, (hm, {==}))), u))
    case Nil{} Some{+k}:
      value.fit(s, d, True{}, Nat.add(28n+W, 27n), 28n+W, most, Li.lin([Len(s), C.Code.cost(d, True{}), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{7n}}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{2n}}, Li.Ex.k{27n}}, {==}, (h, {==})), Li.lin([Len(s), C.Code.cost(d, True{}), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{7n}}}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{2n}}, {==}, (h, {==})), u)
    case Con{+e, +rest} +me0:
      +ds1 = {Con{e, rest} : List<&2, Nv.Pend>}
      value.fit(s, d, True{}, Nat.add(28n+W, Pw(ds1, me0)), 28n+W, most,
        Li.lin([Len(s), C.Code.cost(d, True{}), Extra(ds1), W, Pw(ds1, me0)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{7n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{7n}}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{4n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, {==}, (h, (extra.le(ds1, me0), {==}))),
        Li.lin([Len(s), W], [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{7n}}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{1n}}, {==}, (h0, {==})), u)

def or.right(a: Bool, -b: Bool, h: Ok(b)) -> Ok(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def arg.front(ds: List<&2, Nv.Pend>, +me: Me(), +s: List<&2, Bool>, +d: Cd.Code, +W: Nat, h: {Nat.is_le(Nat.add(Nat.mul(4n, Len(s)), C.Code.cost(d, True{})), Nat.add(Extra(ds), Nat.add(W, 7n))) == True{} : Bool}) -> Front(ds, Nv.Call.arg.out(ds, me, s, d), Nat.add(28n+W, Pw(ds, me))):
  match ds:
    case Con{Nv.Pend.two{_}, _}:
      or.right(C.Code.is_front(d), Nat.is_le(Nat.add(22n, Big(s, d, True{})), Nat.add(28n+W, 43n)), Li.lin([Len(s), C.Code.cost(d, True{}), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{40n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{7n}}}}], Li.Ex.add{Li.Ex.k{22n}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{2n}}, Li.Ex.k{43n}}, {==}, (h, {==})))
    case Con{Nv.Pend.arg{_}, _}:
      {==}
    case Con{Nv.Pend.field{_}, _}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _}:
      {==}
    case Nil{}:
      {==}

# An application that runs both
# -----------------------------

def zero.plus(o: Nv.Out, +W: Nat, -most: Nat, h: Fit(o, False{}, Nat.add(W, 0n), W, most)) -> Fit(o, False{}, W, W, most):
  %K.add.zero(W) : Fit(o, False{}, _, W, most)
  h

# both codes of a term, one in a frame: f is the code of the frame, from the code x with
# the words Wx, and c the one that runs first
def pair.fit(+sx: List<&2, Bool>, +sc: List<&2, Bool>, +s: List<&2, Bool>, +hs: {Nat.is_le(Len(s), Nat.max(Len(sx), Len(sc))) == True{} : Bool}, +f: Cd.Code, +c: Cd.Code, +Wx: Nat, +Wc: Nat, +W: Nat, +most: Nat, +hw: {Nat.is_le(Nat.add(16n, Nat.add(Wx, Wc)), W) == True{} : Bool}, +hm: {Nat.is_le(Nat.add(128n, W), most) == True{} : Bool},
  +hx: {Nat.is_le(Nat.mul(4n, Len(sx)), Wx) == True{} : Bool}, +hc: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sc)), C.Code.cost(c, False{})), Wc) == True{} : Bool}, hf: {Nat.is_le(C.Code.cost(f, False{}), most) == True{} : Bool}, uf: A.Under(f, most), uc: A.Under(c, most)) -> Fit(Nv.Out.run(s, Nv.Code.wait(sx, sc, f, c)), False{}, W, W, most):
  +d = Nv.Code.wait(sx, sc, f, c)
  +k = C.Code.cost(c, False{})
  +x = Li.lin([Len(s), C.Code.cost(d, False{}), Len(sx), Len(sc), k, Wx, Wc, W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.mul{4n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{4n}}}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Ex.v{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{7n}, {==}, (wait.le(sx, sc, s, f, c, False{}, hs), (hx, (hc, (hw, {==})))))
  +g = min.max(Len(sx), Len(sc))
  run.fit(s, d, W, most, x,
    Li.lin([Len(s), Nat.max(Len(sx), Len(sc)), Nat.min(Len(sx), Len(sc)), Len(sx), Len(sc), Wx, k, Wc, W], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{4n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.v{6n}}, Li.Ex.v{7n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}}, Li.Ex.v{8n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.v{8n}, {==}, (hs, (%g : {Nat.is_le(Nat.add(Nat.min(Len(sx), Len(sc)), Nat.max(Len(sx), Len(sc))), _) == True{} : Bool}; K.le.refl(Nat.add(Nat.min(Len(sx), Len(sc)), Nat.max(Len(sx), Len(sc)))), (hx, (hc, (hw, {==})))))),
    Li.lin([Len(s), C.Code.cost(d, False{}), W, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.v{1n}, Li.Ex.v{3n}, {==}, (x, (hm, {==}))), wait.under(sx, sc, f, c, most, hf, uf, uc))

# a call with many arguments: 4 words for each of them in the block that calls
def call.cost(ds: List<&2, Bool>, +l: Cd.Atom, +n: Nat, +k: List<&2, Word(8n)>, +as: List<&2, Cd.Atom>) -> {C.Code.cost(Nv.Spine.call(ds, l, n, k, as), False{}) == Nat.add(Nat.mul(4n, Len(ds)), Nat.double(List.length(&2, Cd.Atom, as))) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      +as2 = {Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}} : List<&2, Cd.Atom>}
      +c = Nv.Spine.call(rest, Cd.Atom.loc{1n+n}, 2n+n, k, as2)
      +m = Nat.double(List.length(&2, Cd.Atom, as))
      Equal.trans(Nat, C.Code.cost(Cd.Code.open{l, c}, False{}), C.Code.cost(c, False{}), Nat.add(Nat.mul(4n, 1n+Len(rest)), m), A.open.far(l, c),
        Equal.trans(Nat, C.Code.cost(c, False{}), Nat.add(Nat.mul(4n, Len(rest)), Nat.add(4n, m)), Nat.add(Nat.mul(4n, 1n+Len(rest)), m), call.cost(rest, Cd.Atom.loc{1n+n}, 2n+n, k, as2),
          Li.lineq([Len(rest), m], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, {==})))

def call.under(ds: List<&2, Bool>, -l: Cd.Atom, +n: Nat, -k: List<&2, Word(8n)>, +as: List<&2, Cd.Atom>, -most: Nat) -> A.Under(Nv.Spine.call(ds, l, n, k, as), most):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      call.under(rest, Cd.Atom.loc{1n+n}, 2n+n, k, Con{Nv.Atom.flag(d), Con{Cd.Atom.loc{n}, as}}, most)

# the code of the arguments of a call
def args.big(ds: List<&2, Bool>, +sf: List<&2, Bool>, +a: Cd.Code, +sx: List<&2, Bool>, +x: Cd.Code, +Wf: Nat, +Wx: Nat, +ha: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sf)), C.Code.cost(a, False{})), Wf) == True{} : Bool}, +hx: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sx)), C.Code.cost(x, False{})), Wx) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.mul(4n, Len(Nv.Mask.or(sf, sx))), C.Code.cost(Nv.Spine.args(ds, sf, a, sx, x), False{})), Nat.add(Nat.add(Wf, Wx), 3n)) == True{} : Bool}:
  match ds:
    case Nil{}:
      Li.lin([Len(Nv.Mask.or(sf, sx)), Len(sf), Len(sx), C.Code.cost(a, False{}), Wf, C.Code.cost(x, False{}), Wx], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.v{5n}}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}, Li.Ex.k{3n}}, {==}, (or.sum(sf, sx), (ha, (hx, {==}))))
    case Con{_, _}:
      +f = Nv.Code.then(Nv.Spine.next(), x)
      +c = Nv.Code.wait(sx, sf, f, a)
      Li.lin([Len(Nv.Mask.or(sf, sx)), C.Code.cost(c, False{}), Len(sx), Len(sf), C.Code.cost(a, False{}), Wf, C.Code.cost(x, False{}), Wx], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.mul{4n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{4n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.v{6n}}, Li.Ex.v{7n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{7n}}, Li.Ex.k{3n}}, {==}, (wait.le(sx, sf, Nv.Mask.or(sf, sx), f, a, False{}, or.max2(sf, sx)), (ha, (hx, {==}))))

def args.under(ds: List<&2, Bool>, +sf: List<&2, Bool>, -a: Cd.Code, +sx: List<&2, Bool>, +x: Cd.Code, +most: Nat, +h2: {Nat.is_le(2n, most) == True{} : Bool}, hf: {Nat.is_le(3n+C.Code.cost(x, False{}), most) == True{} : Bool}, ua: A.Under(a, most), ux: A.Under(x, most)) -> A.Under(Nv.Spine.args(ds, sf, a, sx, x), most):
  match ds:
    case Nil{}:
      (h2, ({==}, ux))
    case Con{_, _}:
      wait.under(sx, sf, Nv.Code.then(Nv.Spine.next(), x), a, most, hf, (h2, ({==}, ux)), ua)

# the code of the call
def call.big(ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +d: Bool, +a: Cd.Code, +x: Cd.Code, +l: Nat, +M: Nat, ha: {Nat.is_le(Nat.add(l, C.Code.cost(a, False{})), M) == True{} : Bool}, hx: {Nat.is_le(Nat.add(l, C.Code.cost(x, False{})), M) == True{} : Bool}) -> {Nat.is_le(Nat.add(l, C.Code.cost(Nv.Spine.run(ds, k, d, a, x), False{})), 2n+M) == True{} : Bool}:
  match ds:
    case Nil{}:
      Li.lin([l, C.Code.cost(x, False{}), M], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, {==}, (hx, {==}))
    case Con{_, _}:
      Li.lin([l, C.Code.cost(a, False{}), M], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, {==}, (ha, {==}))

def run.under(ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +d: Bool, -a: Cd.Code, -x: Cd.Code, +most: Nat, h: {Nat.is_le(Nat.add(Nat.mul(4n, Nat.add(1n, Len(ds))), 0n), most) == True{} : Bool}, ua: A.Under(a, most), ux: A.Under(x, most)) -> A.Under(Nv.Spine.run(ds, k, d, a, x), most):
  match ds:
    case Nil{}:
      (h, ({==}, ux))
    case Con{+e, +rest}:
      +ds1 = {Con{d, Con{e, rest}} : List<&2, Bool>}
      (%Equal.sym(Nat, C.Code.cost(Nv.Spine.call(ds1, Nv.Atom.e(), 1n, k, Nil{}), False{}), Nat.add(Nat.mul(4n, Len(ds1)), 0n), call.cost(ds1, Nv.Atom.e(), 1n, k, Nil{})) : {Nat.is_le(_, most) == True{} : Bool}
        h, (call.under(ds1, Nv.Atom.e(), 1n, k, Nil{}, most), ua))

def spine.fit(+ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +r: Nat, +dead: Bool, +sf: List<&2, Bool>, +af: Cd.Code, +sx: List<&2, Bool>, +x: Cd.Code, +Wf: Nat, +Wx: Nat, +most: Nat, +hm: {Nat.is_le(Nat.add(128n, Nat.add(28n, Nat.add(Wf, Wx))), most) == True{} : Bool},
  +hs: {Nat.is_le(Nat.mul(4n, Len(ds)), Wf) == True{} : Bool}, +ha: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sf)), C.Code.cost(af, False{})), Wf) == True{} : Bool}, +hx: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sx)), C.Code.cost(x, False{})), Wx) == True{} : Bool}, ua: A.Under(af, most), +ux: A.Under(x, most)) ->
  Fit(Nv.Spine.out(ds, k, r, dead, Nv.Mask.or(sf, sx), Nv.Spine.args(ds, sf, af, sx, x), x), False{}, 28n+Nat.add(Wf, Wx), 28n+Nat.add(Wf, Wx), most):
  +s = Nv.Mask.or(sf, sx)
  +a = Nv.Spine.args(ds, sf, af, sx, x)
  +c = Nv.Spine.run(ds, k, dead, a, x)
  +y = args.big(ds, sf, af, sx, x, Wf, Wx, ha, hx)
  +l = Li.lin([Len(s), Len(sf), Len(sx), C.Code.cost(af, False{}), Wf, C.Code.cost(x, False{}), Wx], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.v{5n}}, Li.Ex.v{6n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}, {==}, (or.sum(sf, sx), (ha, (hx, {==}))))
  +z = call.big(ds, k, dead, a, x, Nat.mul(4n, Len(s)), Nat.add(Nat.add(Wf, Wx), 3n), y,
    Li.lin([Len(s), Len(sf), Len(sx), C.Code.cost(af, False{}), Wf, C.Code.cost(x, False{}), Wx], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.v{5n}}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{6n}}, Li.Ex.k{3n}}, {==}, (or.sum(sf, sx), (ha, (hx, {==})))))
  +hb = Li.lin([Len(sx), C.Code.cost(x, False{}), Wx, Wf, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}, Li.Ex.v{4n}, {==}, (hx, (hm, {==})))
  +u = args.under(ds, sf, af, sx, x, most, Li.lin([Wf, Wx, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.k{2n}, Li.Ex.v{2n}, {==}, (hm, {==})), hb, ua, ux)
  +v = run.under(ds, k, dead, a, x, most, Li.lin([Len(ds), Wf, Wx, most], [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.k{0n}}, Li.Ex.v{3n}, {==}, (hs, (hm, {==}))), u, ux)
  (Li.lin([Len(s), C.Code.cost(c, False{}), Wf, Wx], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.k{3n}}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, (z, {==})),
    (Li.lin([Len(s), Wf, Wx], [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, (l, {==})),
      (Li.lin([Len(s), C.Code.cost(a, False{}), Wf, Wx], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.k{3n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, (y, {==})),
        (Li.lin([Len(ds), Wf, Wx], [Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, (hs, {==})),
          (v, ((Li.lin([Len(s), C.Code.cost(c, False{}), Wf, Wx, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.k{3n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.v{4n}}], Li.Ex.v{1n}, Li.Ex.v{4n}, {==}, (z, (hm, {==}))), (v, {==})), u))))))

# an application whose function and argument run first
def app.pair(+dead: Bool, +sf: List<&2, Bool>, +cf: Cd.Code, +sx: List<&2, Bool>, +x: Cd.Code, +Wf: Nat, +Wx: Nat, +most: Nat, +hm: {Nat.is_le(Nat.add(128n, Nat.add(28n, Nat.add(Wf, Wx))), most) == True{} : Bool},
  +hf: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sf)), C.Code.cost(cf, False{})), Wf) == True{} : Bool}, +hx: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sx)), C.Code.cost(x, False{})), Wx) == True{} : Bool}, uf: A.Under(cf, most), ux: A.Under(x, most)) ->
  Fit(Nv.Out.run(Nv.Mask.or(sf, sx), Nv.Code.wait(sx, sf, Nv.Code.then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, x), cf)), False{}, 28n+Nat.add(Wf, Wx), 28n+Nat.add(Wf, Wx), most):
  pair.fit(sx, sf, Nv.Mask.or(sf, sx), or.max2(sf, sx), Nv.Code.then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, x), cf, Wx, Wf, 28n+Nat.add(Wf, Wx), most, Li.lin([Wx, Wf], Nil{}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}}, {==}, {==}), hm,
    Li.lin([Len(sx), C.Code.cost(x, False{}), Wx], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (hx, {==})), hf, Li.lin([Len(sx), C.Code.cost(x, False{}), Wx, Wf, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}, Li.Ex.v{4n}, {==}, (hx, (hm, {==}))),
    (K.le.of_zero(most), ({==}, ux)), uf)

def run.out(+dead: Bool, p: Nv.Spine, +sf: List<&2, Bool>, +cf: Cd.Code, +af: Cd.Code, +sx: List<&2, Bool>, +x: Cd.Code, +Wf: Nat, +Wx: Nat, +most: Nat, +hm: {Nat.is_le(Nat.add(128n, Nat.add(28n, Nat.add(Wf, Wx))), most) == True{} : Bool}, hp: Spine.le(p, Wf),
  hf: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sf)), C.Code.cost(cf, False{})), Wf) == True{} : Bool}, ha: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sf)), C.Code.cost(af, False{})), Wf) == True{} : Bool}, hx: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sx)), C.Code.cost(x, False{})), Wx) == True{} : Bool}, uf: A.Under(cf, most), ua: A.Under(af, most), ux: A.Under(x, most)) ->
  Fit(Nv.Call.run.out(dead, p, sf, cf, af, sx, x), False{}, 28n+Nat.add(Wf, Wx), 28n+Nat.add(Wf, Wx), most):
  match p:
    case Nv.Spine.of{+k, +ds, 1n+(+r)}:
      spine.fit(ds, k, r, dead, sf, af, sx, x, Wf, Wx, most, hm, hp, ha, hx, ua, ux)
    case Nv.Spine.of{_, _, 0n}:
      app.pair(dead, sf, cf, sx, x, Wf, Wx, most, hm, hf, hx, uf, ux)
    case Nv.Spine.none{}:
      app.pair(dead, sf, cf, sx, x, Wf, Wx, most, hm, hf, hx, uf, ux)

def Call.ok(o: Nv.Call, W: Nat) -> Data:
  match o:
    case Nv.Call.arg{v, _}:
      Arg.ok(v, W)
    case Nv.Call.run{}:
      Ok(True{})

def raw.ok(raw: Bool, v: Maybe<&2, Nat>, +W: Nat, h: Arg.ok(v, W)) -> Call.ok(Nv.Call.mode.raw(raw, v), W):
  match raw:
    case True{}:
      h
    case False{}:
      {==}

# the words of a variable
def VarW(i: Nat) -> Nat:
  Nat.add(28n, Nat.mul(8n, i))

def var.ok(+raw: Bool, +v: Nat, t: Maybe<&2, Bool>) -> Call.ok(Nv.Call.mode.var(raw, v, t), VarW(v)):
  match t:
    case Some{False{}}:
      K.le.refl(VarW(v))
    case Some{True{}}:
      raw.ok(raw, Some{v}, VarW(v), K.le.refl(VarW(v)))
    case None{}:
      raw.ok(raw, None{}, VarW(v), K.le.add(28n, Nat.mul(8n, v)))

# the argument of an application that does not run it is a variable
def mode.arg(takes: Bool, +raw: Bool, x: Bk.Term, +tn: List<&2, Bool>) -> Call.ok(Nv.Call.mode(takes, raw, x, tn), C.Term.words(x)):
  match takes x:
    case True{} Bk.Term.Var{+v}:
      var.ok(raw, v, List.get(&2, Bool, tn, v))
    case False{} _:
      {==}
    case True{} Bk.Term.Ref{_}:
      {==}
    case True{} Bk.Term.Ann{_, _}:
      {==}
    case True{} Bk.Term.Let{_, _, _}:
      {==}
    case True{} Bk.Term.Typ{_}:
      {==}
    case True{} Bk.Term.Min{_, _}:
      {==}
    case True{} Bk.Term.All{_, _, _}:
      {==}
    case True{} Bk.Term.Lam{_, _}:
      {==}
    case True{} Bk.Term.App{_, _, _}:
      {==}
    case True{} Bk.Term.Sig{_, _, _}:
      {==}
    case True{} Bk.Term.Tup{_, _, _}:
      {==}
    case True{} Bk.Term.Prj{_}:
      {==}
    case True{} Bk.Term.Enu{_}:
      {==}
    case True{} Bk.Term.Lab{_}:
      {==}
    case True{} Bk.Term.Mat{_, _, _}:
      {==}
    case True{} Bk.Term.Efq{}:
      {==}
    case True{} Bk.Term.Eql{_, _, _}:
      {==}
    case True{} Bk.Term.Rfl{}:
      {==}
    case True{} Bk.Term.Rwt{_, _, _}:
      {==}

def pick.le(raw: Bool, -s: List<&2, Bool>, -c: Cd.Code, -r: Cd.Code, -W: Nat, h: {Nat.is_le(Big(s, c, False{}), W) == True{} : Bool}, g: {Nat.is_le(Big(s, r, False{}), W) == True{} : Bool}) -> {Nat.is_le(Big(s, Nv.Code.pick(raw, c, r), False{}), W) == True{} : Bool}:
  match raw:
    case True{}:
      g
    case False{}:
      h

def pick.under(raw: Bool, -c: Cd.Code, -r: Cd.Code, -most: Nat, h: A.Under(c, most), g: A.Under(r, most)) -> A.Under(Nv.Code.pick(raw, c, r), most):
  match raw:
    case True{}:
      g
    case False{}:
      h

def app.res(+me: Me(), o: Nv.Call, +dead: Bool, +ds: List<&2, Nv.Pend>, f: Nv.Out, x: Nv.Out, +Wf: Nat, +Wx: Nat, +most: Nat, +hm: {Nat.is_le(Nat.add(128n, Nat.add(28n, Nat.add(Wf, Wx))), most) == True{} : Bool}, ok: Call.ok(o, Wx),
  h: Fit(f, C.Pend.near(Nv.Call.args(o, ds), Nv.Call.in_tree(o, me)), Nat.add(Wf, Pw(Nv.Call.args(o, ds), Nv.Call.in_tree(o, me))), Wf, most), g: Fit(x, False{}, Nat.add(Wx, 0n), Wx, most)) ->
  Res(ds, me, Nv.App.out(me, o, dead, ds, f, x), 28n+Nat.add(Wf, Wx), most):
  match o f x:
    case Nv.Call.arg{+v, +t} Nv.Out{+s, +c, _, _, _} _:
      (i0, h2) = h
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (u, _) = h5
      +i = i0
      +k = ok
      +d = Nv.Call.arg.code(me, v, dead, s, t, ds, c)
      +s2 = Nv.Call.arg.needs(v, s)
      +y = arg.big(me, v, dead, s, t, ds, c, True{}, Wf, Wx, i, k)
      +z = Li.lin([Len(s2), C.Code.cost(Nv.Call.arg.code(me, v, dead, s, t, Nil{}, c), True{}), Wf, Wx], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.k{7n}}}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.k{7n}}, {==}, (arg.big(me, v, dead, s, t, Nil{}, c, True{}, Wf, Wx, i, k), {==}))
      (arg.out(ds, me, s2, d, Nat.add(Wf, Wx), most, hm, y, z, arg.un(me, v, dead, s, t, ds, c, most, u)), arg.front(ds, me, s2, d, Nat.add(Wf, Wx), y))
    case Nv.Call.run{} Nv.Out{+sf, +cf, _, +af, +p} Nv.Out{+sx, +cx, +rx, _, _}:
      (f1, h2) = h
      (_, h3) = h2
      (f3, h4) = h3
      (fp, h5) = h4
      (uc, h6) = h5
      (_, ua) = h6
      (x1, g2) = g
      (x2, g3) = g2
      (_, g4) = g3
      (_, g5) = g4
      (vc, g6) = g5
      (vr, _) = g6
      +y = Nv.Code.pick(dead, cx, rx)
      +W = Nat.add(28n, Nat.add(Wf, Wx))
      leaf.res(ds, me, Nv.Call.run.out(dead, p, sf, cf, af, sx, y), W, most, run.out(dead, p, sf, cf, af, sx, y, Wf, Wx, most, hm, fp,
        Li.lin([Len(sf), C.Code.cost(cf, False{}), Wf], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (f1, {==})), f3,
        pick.le(dead, sx, cx, rx, Wx, Li.lin([Len(sx), C.Code.cost(cx, False{}), Wx], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (x1, {==})), Li.lin([Len(sx), C.Code.cost(rx, False{}), Wx], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (x2, {==}))),
        uc, ua, pick.under(dead, cx, rx, most, vc, vr)))

# Other terms
# -----------

def one.le(+i: Nat) -> {Nat.is_le(Nat.add(Nat.mul(4n, Len(Nv.Mask.one(i))), 0n), Nat.add(28n, Nat.mul(8n, i))) == True{} : Bool}:
  Li.lin([Len(Nv.Mask.one(i)), i], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.mul{8n, Li.Ex.v{1n}}}, {==}, (%Equal.sym(Nat, Len(Nv.Mask.one(i)), 1n+i, one.len(i)) : {Nat.is_le(_, 1n+i) == True{} : Bool}; K.le.refl(1n+i), {==}))

def var.fit(+i: Nat, t: Maybe<&2, Bool>, -most: Nat) -> Fit(Nv.Var.out(i, t), False{}, VarW(i), VarW(i), most):
  match t:
    case Some{False{}}:
      +x = one.le(i)
      (x, (x, (x, ({==}, ({==}, ({==}, {==}))))))
    case Some{True{}}:
      +x = one.le(i)
      (x, (x, (x, ({==}, ({==}, ({==}, {==}))))))
    case None{}:
      +z = K.le.of_zero(VarW(i))
      (z, (z, (z, ({==}, ({==}, ({==}, {==}))))))

def ref.fit(-k: List<&2, Word(8n)>, g: Maybe<&2, Nv.Sig>, +most: Nat) -> Fit(Nv.Ref.out(k, g), False{}, 8n, 8n, most):
  match g:
    case Some{Nv.Sig.fun{_}}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))
    case Some{Nv.Sig.run{}}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ((K.le.of_zero(most), ({==}, {==})), {==}))))))
    case None{}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ((K.le.of_zero(most), ({==}, {==})), {==}))))))

def const.fit(-c: Cd.Code, -most: Nat, h: {Nat.is_le(C.Code.cost(c, False{}), 8n) == True{} : Bool}, +u: A.Under(c, most)) -> Fit(Nv.Out.value(Nil{}, c), False{}, 8n, 8n, most):
  +x = h
  (x, (x, ({==}, ({==}, (u, (u, {==}))))))

def ann.fit(x: Nv.Out, +W: Nat, +most: Nat, hm: {Nat.is_le(Nat.add(128n, Nat.add(16n, W)), most) == True{} : Bool}, h: Fit(x, False{}, W, W, most)) -> Fit(Nv.Ann.out(x), False{}, 16n+W, 16n+W, most):
  match x:
    case Nv.Out{+s, +c, _, _, _}:
      (i0, h2) = h
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (u, _) = h5
      +i = i0
      run.fit(s, c, 16n+W, most, Li.lin([Len(s), C.Code.cost(c, False{}), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}, {==}, (i, {==})), Li.lin([Len(s), C.Code.cost(c, False{}), W], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}, {==}, (i, {==})),
        Li.lin([Len(s), C.Code.cost(c, False{}), W, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}], Li.Ex.v{1n}, Li.Ex.v{3n}, {==}, (i, (hm, {==}))), u)

# a frame that binds the value that it waited for
def let.fit(+q: Bk.Quan, +sf: List<&2, Bool>, +cf: Cd.Code, +sv: List<&2, Bool>, +cv: Cd.Code, +Wv: Nat, +Wf: Nat, +most: Nat, +hm: {Nat.is_le(Nat.add(128n, Nat.add(16n, Nat.add(Wv, Wf))), most) == True{} : Bool}, +hf: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sf)), C.Code.cost(cf, False{})), Wf) == True{} : Bool}, hv: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sv)), C.Code.cost(cv, False{})), Wv) == True{} : Bool}, uf: A.Under(cf, most), uv: A.Under(cv, most)) ->
  Fit(Nv.Out.run(Nv.Mask.or(Nv.Mask.tail(sf), sv), Nv.Code.wait(Nv.Mask.tail(sf), sv, Nv.Lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), cv)), False{}, 16n+Nat.add(Wv, Wf), 16n+Nat.add(Wv, Wf), most):
  +s = Nv.Mask.tail(sf)
  +f = Nv.Lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf)
  +k = C.Code.cost(cf, False{})
  pair.fit(s, sv, Nv.Mask.or(s, sv), or.max(s, sv), f, cv, Wf, Wv, 16n+Nat.add(Wv, Wf), most, Li.lin([Wf, Wv], Nil{}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}}, {==}, {==}), hm, Li.lin([Len(s), Len(sf), k, Wf], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{3n}, {==}, (tail.len(sf), (hf, {==}))), hv,
    Li.lin([C.Code.cost(f, False{}), k, Len(sf), Wf, Wv, most], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{3n}}}}, Li.Ex.v{5n}}], Li.Ex.v{0n}, Li.Ex.v{5n}, {==}, (any(f, Nat.add(2n, k), bind.both(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf), False{}), (hf, (hm, {==})))),
    bind.under(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), cf, most, uf), uv)

def let.dead(has: Bool, +sf: List<&2, Bool>, +cf: Cd.Code, +sv: List<&2, Bool>, +rv: Cd.Code, +Wv: Nat, +Wf: Nat, +most: Nat, +hm: {Nat.is_le(Nat.add(128n, Nat.add(16n, Nat.add(Wv, Wf))), most) == True{} : Bool}, +hf: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sf)), C.Code.cost(cf, False{})), Wf) == True{} : Bool}, hv: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sv)), C.Code.cost(rv, False{})), Wv) == True{} : Bool}, uf: A.Under(cf, most), uv: A.Under(rv, most)) ->
  Fit(Nv.Let.dead(has, sf, cf, sv, rv), False{}, 16n+Nat.add(Wv, Wf), 16n+Nat.add(Wv, Wf), most):
  match has:
    case True{}:
      let.fit(Bk.Quan.Q0{}, sf, cf, sv, rv, Wv, Wf, most, hm, hf, hv, uf, uv)
    case False{}:
      +s = Nv.Mask.tail(sf)
      +t = tail.len(sf)
      run.fit(s, cf, 16n+Nat.add(Wv, Wf), most, Li.lin([Len(s), Len(sf), C.Code.cost(cf, False{}), Wf, Wv], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{3n}}}, {==}, (t, (hf, {==}))),
        Li.lin([Len(s), Len(sf), C.Code.cost(cf, False{}), Wf, Wv], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{3n}}}, {==}, (t, (hf, {==}))),
        Li.lin([Len(sf), C.Code.cost(cf, False{}), Wf, Wv, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}, Li.Ex.v{4n}}], Li.Ex.v{1n}, Li.Ex.v{4n}, {==}, (hf, (hm, {==}))), uf)

def let.out(q: Bk.Quan, v: Nv.Out, f: Nv.Out, +Wv: Nat, +Wf: Nat, +most: Nat, hm: {Nat.is_le(Nat.add(128n, Nat.add(16n, Nat.add(Wv, Wf))), most) == True{} : Bool}, h: Fit(v, False{}, Wv, Wv, most), g: Fit(f, False{}, Wf, Wf, most)) -> Fit(Nv.Let.out(q, v, f), False{}, 16n+Nat.add(Wv, Wf), 16n+Nat.add(Wv, Wf), most):
  match q v f:
    case Bk.Quan.Q0{} Nv.Out{+sv, _, +rv, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (_, h2) = h
      (i, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (_, h6) = h5
      (uv, _) = h6
      (j, g2) = g
      (_, g3) = g2
      (_, g4) = g3
      (_, g5) = g4
      (uf, _) = g5
      let.dead(Nv.Mask.head(sf), sf, cf, sv, rv, Wv, Wf, most, hm, j, i, uf, uv)
    case Bk.Quan.Q1{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (i, h2) = h
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (uv, _) = h5
      (j, g2) = g
      (_, g3) = g2
      (_, g4) = g3
      (_, g5) = g4
      (uf, _) = g5
      let.fit(Bk.Quan.Q1{}, sf, cf, sv, cv, Wv, Wf, most, hm, j, i, uf, uv)
    case Bk.Quan.Q2{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+sf, +cf, _, _, _}:
      (i, h2) = h
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (uv, _) = h5
      (j, g2) = g
      (_, g3) = g2
      (_, g4) = g3
      (_, g5) = g4
      (uf, _) = g5
      let.fit(Bk.Quan.Q2{}, sf, cf, sv, cv, Wv, Wf, most, hm, j, i, uf, uv)

# a constant is a pair of two constants, and 2 words more
def Const.le(m: Maybe<&2, Cd.Val>, k: Nat) -> Data:
  match m:
    case Some{v}:
      {Nat.is_le(Nat.double(C.Val.pairs(v)), k) == True{} : Bool}
    case None{}:
      Ok(True{})

def const.of(c: Cd.Code) -> Const.le(Nv.Code.const(c), C.Code.cost(c, False{})):
  match c:
    case Cd.Code.ret{Cd.Atom.lab{_}}:
      {==}
    case Cd.Code.ret{Cd.Atom.rfl{}}:
      {==}
    case Cd.Code.lit{+v}:
      K.le.refl(Nat.double(C.Val.pairs(v)))
    case Cd.Code.ret{Cd.Atom.loc{_}}:
      {==}
    case Cd.Code.ret{Cd.Atom.opq{}}:
      {==}
    case Cd.Code.ret{Cd.Atom.nil{}}:
      {==}
    case Cd.Code.ret{Cd.Atom.glo{_}}:
      {==}
    case Cd.Code.ret{Cd.Atom.bad{}}:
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
    case Cd.Code.min{_, _}:
      {==}
    case Cd.Code.cut{_, _}:
      {==}
    case Cd.Code.more{_, _, _}:
      {==}
    case Cd.Code.stuck{}:
      {==}

def const.up(m: Maybe<&2, Cd.Val>, +k: Nat, +n: Nat, h: Const.le(m, k), g: {Nat.is_le(k, n) == True{} : Bool}) -> Const.le(m, n):
  match m:
    case Some{+v}:
      K.le.trans(Nat.double(C.Val.pairs(v)), k, n, h, g)
    case None{}:
      {==}

def const.two(+a: Nat, +b: Nat, +ka: Nat, +kb: Nat, h: {Nat.is_le(Nat.double(a), ka) == True{} : Bool}, g: {Nat.is_le(Nat.double(b), kb) == True{} : Bool}) -> {Nat.is_le(Nat.double(1n+Nat.add(a, b)), 2n+Nat.add(ka, kb)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), A.double.add(a, b)) : {Nat.is_le(2n+_, 2n+Nat.add(ka, kb)) == True{} : Bool}
  A.le.sum(Nat.double(a), ka, Nat.double(b), kb, h, g)

def const.pair(q: Bk.Quan, a: Maybe<&2, Cd.Val>, b: Maybe<&2, Cd.Val>, +ka: Nat, +kb: Nat, h: Const.le(a, ka), g: Const.le(b, kb)) -> Const.le(Nv.Tup.const(q, a, b), 2n+Nat.add(ka, kb)):
  match q a b:
    case Bk.Quan.Q0{} None{} _:
      {==}
    case Bk.Quan.Q0{} Some{_} None{}:
      {==}
    case Bk.Quan.Q0{} Some{_} Some{_}:
      {==}
    case Bk.Quan.Q1{} Some{+x} Some{+y}:
      const.two(C.Val.pairs(x), C.Val.pairs(y), ka, kb, h, g)
    case Bk.Quan.Q1{} None{} _:
      {==}
    case Bk.Quan.Q1{} Some{_} None{}:
      {==}
    case Bk.Quan.Q2{} Some{+x} Some{+y}:
      const.two(C.Val.pairs(x), C.Val.pairs(y), ka, kb, h, g)
    case Bk.Quan.Q2{} None{} _:
      {==}
    case Bk.Quan.Q2{} Some{_} None{}:
      {==}

# a pair of two codes, one of them in a frame
def half(+sa: List<&2, Bool>, +sb: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code, +Wa: Nat, +Wb: Nat, hb: {Nat.is_le(Nat.mul(4n, Len(sb)), Wb) == True{} : Bool}, ha: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sa)), C.Code.cost(c, False{})), Wa) == True{} : Bool}) ->
  {Nat.is_le(Big(Nv.Mask.or(sa, sb), Nv.Code.wait(sb, sa, f, c), False{}), 16n+Nat.add(Wa, Wb)) == True{} : Bool}:
  +s = Nv.Mask.or(sa, sb)
  +d = Nv.Code.wait(sb, sa, f, c)
  Li.lin([Len(s), C.Code.cost(d, False{}), Len(sb), Len(sa), C.Code.cost(c, False{}), Wb, Wa], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.mul{4n, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{4n}}}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{5n}}}, {==}, (wait.le(sb, sa, s, f, c, False{}, or.max2(sa, sb)), (hb, (ha, {==}))))

def tup.of(v: Maybe<&2, Cd.Val>, +q: Bk.Quan, +sa: List<&2, Bool>, +ca: Cd.Code, +ra: Cd.Code, +sb: List<&2, Bool>, +cb: Cd.Code, +rb: Cd.Code, +Wa: Nat, +Wb: Nat, +most: Nat, +hm: {Nat.is_le(Nat.add(128n, Nat.add(16n, Nat.add(Wa, Wb))), most) == True{} : Bool}, w: Const.le(v, 2n+Nat.add(Wa, Wb)),
  h: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sa)), C.Code.cost(ca, False{})), Wa) == True{} : Bool}, +i: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sa)), C.Code.cost(ra, False{})), Wa) == True{} : Bool}, +j: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sb)), C.Code.cost(cb, False{})), Wb) == True{} : Bool}, +l: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sb)), C.Code.cost(rb, False{})), Wb) == True{} : Bool},
  uca: A.Under(ca, most), +ura: A.Under(ra, most), ucb: A.Under(cb, most), urb: A.Under(rb, most)) -> Fit(Nv.Tup.out.of(v, q, sa, ca, ra, sb, cb, rb), False{}, 16n+Nat.add(Wa, Wb), 16n+Nat.add(Wa, Wb), most):
  match v:
    case Some{+x}:
      value.fit(Nil{}, Cd.Code.lit{x}, False{}, 16n+Nat.add(Wa, Wb), 16n+Nat.add(Wa, Wb), most, Li.lin([Nat.double(C.Val.pairs(x)), Wa, Wb], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, (w, {==})), K.le.of_zero(16n+Nat.add(Wa, Wb)), {==})
    case None{}:
      +c = Nv.Code.pick(Cd.Quan.is_dead(q), ca, ra)
      +f = Cd.Code.pair_b(q)
      +y = Li.lin([Len(sb), C.Code.cost(cb, False{}), Wb], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (j, {==}))
      +two = Li.lin([Wa, Wb, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.k{2n}, Li.Ex.v{2n}, {==}, (hm, {==}))
      +s = Nv.Mask.or(sa, sb)
      (half(sa, sb, Nv.Code.then(f, cb), c, Wa, Wb, y, pick.le(Cd.Quan.is_dead(q), sa, ca, ra, Wa, h, i)), (half(sa, sb, Nv.Code.then(f, rb), ra, Wa, Wb, y, i),
        (Li.lin([Len(s), Len(sa), Len(sb), C.Code.cost(ra, False{}), Wa, Wb], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, {==}, (or.sum(sa, sb), (i, (y, {==})))), ({==},
          (wait.under(sb, sa, Nv.Code.then(f, cb), c, most, Li.lin([Len(sb), C.Code.cost(cb, False{}), Wb, Wa, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}, Li.Ex.v{4n}, {==}, (j, (hm, {==}))), (two, ({==}, ucb)), pick.under(Cd.Quan.is_dead(q), ca, ra, most, uca, ura)),
            (wait.under(sb, sa, Nv.Code.then(f, rb), ra, most, Li.lin([Len(sb), C.Code.cost(rb, False{}), Wb, Wa, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}, Li.Ex.v{4n}, {==}, (l, (hm, {==}))), (two, ({==}, urb)), ura), {==}))))))

def tup.out(+q: Bk.Quan, a: Nv.Out, b: Nv.Out, +Wa: Nat, +Wb: Nat, +most: Nat, +hm: {Nat.is_le(Nat.add(128n, Nat.add(16n, Nat.add(Wa, Wb))), most) == True{} : Bool}, h: Fit(a, False{}, Wa, Wa, most), g: Fit(b, False{}, Wb, Wb, most)) -> Fit(Nv.Tup.out(q, a, b), False{}, 16n+Nat.add(Wa, Wb), 16n+Nat.add(Wa, Wb), most):
  match a b:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      (h1, h2) = h
      (i0, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (uca, h6) = h5
      (ura, _) = h6
      (g1, g2) = g
      (l0, g3) = g2
      (_, g4) = g3
      (_, g5) = g4
      (ucb, g6) = g5
      (urb, _) = g6
      +i = i0
      +l = l0
      +x = Nv.Code.const(ra)
      +y = Nv.Code.const(rb)
      +ka = C.Code.cost(ra, False{})
      +kb = C.Code.cost(rb, False{})
      tup.of(Nv.Tup.const(q, x, y), q, sa, ca, ra, sb, cb, rb, Wa, Wb, most, hm, const.up(Nv.Tup.const(q, x, y), 2n+Nat.add(ka, kb), 2n+Nat.add(Wa, Wb), const.pair(q, x, y, ka, kb, const.of(ra), const.of(rb)),
        Li.lin([Len(sa), ka, Wa, Len(sb), kb, Wb], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}, {==}, (i, (l, {==})))), h1, i, g1, l, uca, ura, ucb, urb)

# two codes that run one after the other
def two.fit(+sa: List<&2, Bool>, +sb: List<&2, Bool>, +f: Cd.Code, +c: Cd.Code, +Wa: Nat, +Wb: Nat, +most: Nat, hm: {Nat.is_le(Nat.add(128n, Nat.add(16n, Nat.add(Wa, Wb))), most) == True{} : Bool}, ha: {Nat.is_le(Nat.add(Nat.mul(4n, Len(sa)), C.Code.cost(c, False{})), Wa) == True{} : Bool}, hb: {Nat.is_le(Nat.mul(4n, Len(sb)), Wb) == True{} : Bool},
  hf: {Nat.is_le(C.Code.cost(f, False{}), most) == True{} : Bool}, uf: A.Under(f, most), uc: A.Under(c, most)) -> Fit(Nv.Out.run(Nv.Mask.or(sa, sb), Nv.Code.wait(sb, sa, f, c)), False{}, 16n+Nat.add(Wa, Wb), 16n+Nat.add(Wa, Wb), most):
  pair.fit(sb, sa, Nv.Mask.or(sa, sb), or.max2(sa, sb), f, c, Wb, Wa, 16n+Nat.add(Wa, Wb), most, Li.lin([Wb, Wa], Nil{}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}}, {==}, {==}), hm, hb, ha, hf, uf, uc)

def rwt.out(a: Nv.Out, b: Nv.Out, +Wa: Nat, +Wb: Nat, +most: Nat, +hm: {Nat.is_le(Nat.add(128n, Nat.add(16n, Nat.add(Wa, Wb))), most) == True{} : Bool}, h: Fit(a, False{}, Wa, Wa, most), g: Fit(b, False{}, Wb, Wb, most)) -> Fit(Nv.Rwt.out(a, b), False{}, 16n+Nat.add(Wa, Wb), 16n+Nat.add(Wa, Wb), most):
  match a b:
    case Nv.Out{+sa, +ca, _, _, _} Nv.Out{+sb, +cb, _, _, _}:
      (h1, h2) = h
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (ua, _) = h5
      (g1, g2) = g
      (_, g3) = g2
      (_, g4) = g3
      (_, g5) = g4
      (ub, _) = g5
      +j = g1
      two.fit(sa, sb, Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], cb}}, ca, Wa, Wb, most, hm, h1, Li.lin([Len(sb), C.Code.cost(cb, False{}), Wb], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (j, {==})),
        Li.lin([Len(sb), C.Code.cost(cb, False{}), Wb, Wa, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}, Li.Ex.v{4n}}], Li.Ex.v{1n}, Li.Ex.v{4n}, {==}, (j, (hm, {==}))), ub, ua)

def min.out(a: Nv.Out, b: Nv.Out, +Wa: Nat, +Wb: Nat, +most: Nat, +hm: {Nat.is_le(Nat.add(128n, Nat.add(16n, Nat.add(Wa, Wb))), most) == True{} : Bool}, h: Fit(a, False{}, Wa, Wa, most), g: Fit(b, False{}, Wb, Wb, most)) -> Fit(Nv.Min.out(a, b), False{}, 16n+Nat.add(Wa, Wb), 16n+Nat.add(Wa, Wb), most):
  match a b:
    case Nv.Out{+sa, +ca, _, _, _} Nv.Out{+sb, +cb, _, _, _}:
      (h1, h2) = h
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (ua, _) = h5
      (g1, g2) = g
      (_, g3) = g2
      (_, g4) = g3
      (_, g5) = g4
      (ub, _) = g5
      +j = g1
      two.fit(sa, sb, Nv.Code.then(Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, cb), ca, Wa, Wb, most, hm, h1, Li.lin([Len(sb), C.Code.cost(cb, False{}), Wb], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (j, {==})),
        Li.lin([Len(sb), C.Code.cost(cb, False{}), Wb, Wa, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}, Li.Ex.v{4n}, {==}, (j, (hm, {==}))), (K.le.of_zero(most), ({==}, ub)), ua)

def mat.front(+me: Me(), ds: List<&2, Nv.Pend>, o: Nv.Mode, -k: List<&2, Word(8n)>, a: Nv.Out, b: Nv.Out, -M: Nat, ok: Mode.ok(o, Nv.Pend.some(ds))) -> Front(ds, Nv.Mat.out(me, ds, o, k, a, b), M):
  match ds o a b:
    case Con{Nv.Pend.two{_}, _} Nv.Mode.two{} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Con{Nv.Pend.two{_}, _} Nv.Mode.case{_} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Con{Nv.Pend.two{_}, _} Nv.Mode.none{} Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Con{Nv.Pend.two{+t}, +rest} Nv.Mode.one{} +a0 +b0:
      K.ff(Front(Con{Nv.Pend.two{t}, rest}, Nv.Mat.out(me, Con{Nv.Pend.two{t}, rest}, Nv.Mode.one{}, k, a0, b0), M), ok)
    case Con{Nv.Pend.two{+t}, +rest} Nv.Mode.unit{} +a0 +b0:
      K.ff(Front(Con{Nv.Pend.two{t}, rest}, Nv.Mat.out(me, Con{Nv.Pend.two{t}, rest}, Nv.Mode.unit{}, k, a0, b0), M), ok)
    case Con{Nv.Pend.arg{_}, _} _ Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Con{Nv.Pend.field{_}, _} _ Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Con{Nv.Pend.fields{_, _}, _} _ Nv.Out{_, _, _, _, _} Nv.Out{_, _, _, _, _}:
      {==}
    case Nil{} _ _ _:
      {==}

# Terms
# -----

# the code of the term t, when no argument waits
def alone.fit(-ds: List<&2, Nv.Pend>, o: Nv.Out, +W: Nat, -most: Nat, h: Res(Nil{}, None{}, o, W, most)) -> Fit(o, False{}, W, W, most):
  (i, _) = h
  zero.plus(o, W, most, i)

def term.fit(+sg: Nm.Trie<Nv.Sig>, t: Bk.Term, +tn: List<&2, Bool>, +me: Me(), +hd: Maybe<&2, Bool>, +ds: List<&2, Nv.Pend>, +most: Nat, +hm: {Nat.is_le(Nat.add(128n, C.Term.words(t)), most) == True{} : Bool}) -> Res(ds, me, Nv.Term.out(sg, t, tn, me, hd, ds), C.Term.words(t), most):
  match t:
    case Bk.Term.Var{+i}:
      +g = List.get(&2, Bool, tn, i)
      leaf.res(ds, me, Nv.Var.out(i, g), VarW(i), most, var.fit(i, g, most))
    case Bk.Term.Ref{+k}:
      +g = Nm.Trie.get(Nv.Sig, k, sg)
      leaf.res(ds, me, Nv.Ref.out(k, g), 8n, most, ref.fit(k, g, most))
    case Bk.Term.Ann{+x, _}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +W = C.Term.words(x)
      leaf.res(ds, me, Nv.Ann.out(a), Nat.add(16n, W), most, ann.fit(a, W, most, hm, alone.fit(Nil{}, a, W, most, term.fit(sg, x, tn, None{}, None{}, Nil{}, most, Li.lin([W, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (hm, {==}))))))
    case Bk.Term.Let{+q, +v, +f}:
      +a = Nv.Term.out(sg, v, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})
      +Wa = C.Term.words(v)
      +Wb = C.Term.words(f)
      leaf.res(ds, me, Nv.Let.out(q, a, b), Nat.add(16n, Nat.add(Wa, Wb)), most, let.out(q, a, b, Wa, Wb, most, hm,
        alone.fit(Nil{}, a, Wa, most, term.fit(sg, v, tn, None{}, None{}, Nil{}, most, Li.lin([Wa, Wb, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (hm, {==})))),
        alone.fit(Nil{}, b, Wb, most, term.fit(sg, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{}, most, Li.lin([Wa, Wb, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (hm, {==}))))))
    case Bk.Term.Min{+x, +y}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
      +Wa = C.Term.words(x)
      +Wb = C.Term.words(y)
      leaf.res(ds, me, Nv.Min.out(a, b), Nat.add(16n, Nat.add(Wa, Wb)), most, min.out(a, b, Wa, Wb, most, hm,
        alone.fit(Nil{}, a, Wa, most, term.fit(sg, x, tn, None{}, None{}, Nil{}, most, Li.lin([Wa, Wb, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (hm, {==})))),
        alone.fit(Nil{}, b, Wb, most, term.fit(sg, y, tn, None{}, None{}, Nil{}, most, Li.lin([Wa, Wb, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (hm, {==}))))))
    case Bk.Term.Tup{+q, +x, +y}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
      +Wa = C.Term.words(x)
      +Wb = C.Term.words(y)
      leaf.res(ds, me, Nv.Tup.out(q, a, b), Nat.add(16n, Nat.add(Wa, Wb)), most, tup.out(q, a, b, Wa, Wb, most, hm,
        alone.fit(Nil{}, a, Wa, most, term.fit(sg, x, tn, None{}, None{}, Nil{}, most, Li.lin([Wa, Wb, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (hm, {==})))),
        alone.fit(Nil{}, b, Wb, most, term.fit(sg, y, tn, None{}, None{}, Nil{}, most, Li.lin([Wa, Wb, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (hm, {==}))))))
    case Bk.Term.Rwt{+x, _, +y}:
      +a = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +b = Nv.Term.out(sg, y, tn, None{}, None{}, Nil{})
      +Wa = C.Term.words(x)
      +Wb = C.Term.words(y)
      leaf.res(ds, me, Nv.Rwt.out(a, b), Nat.add(16n, Nat.add(Wa, Wb)), most, rwt.out(a, b, Wa, Wb, most, hm,
        alone.fit(Nil{}, a, Wa, most, term.fit(sg, x, tn, None{}, None{}, Nil{}, most, Li.lin([Wa, Wb, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (hm, {==})))),
        alone.fit(Nil{}, b, Wb, most, term.fit(sg, y, tn, None{}, None{}, Nil{}, most, Li.lin([Wa, Wb, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (hm, {==}))))))
    case Bk.Term.Lam{+q, +b}:
      +ds1 = Nv.Pend.some(ds)
      +rest = Nv.Lam.rest(ds1)
      +tn2 = {Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), ds1), tn} : List<&2, Bool>}
      +a = Nv.Term.out(sg, b, tn2, me, None{}, rest)
      +W = C.Term.words(b)
      (lam.fit(me, ds, q, a, W, most, hm, K.p2.fst(Fit(a, C.Pend.near(rest, me), Nat.add(W, Pw(rest, me)), W, most), Front(rest, a, Nat.add(W, Pw(rest, me))), term.fit(sg, b, tn2, me, None{}, rest, most, Li.lin([W, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (hm, {==}))))),
        lam.front(me, ds, q, a, Nat.add(24n+W, Pw(ds, me))))
    case Bk.Term.App{+q, +f, +x}:
      +tk = Nv.Head.takes(hd, f)
      +dead = Cd.Quan.is_dead(q)
      +o = Nv.Call.mode(tk, Bool.or(Nv.Me.tree(me), dead), x, tn)
      +me2 = Nv.Call.in_tree(o, me)
      +ds2 = Nv.Call.args(o, ds)
      +a = Nv.Term.out(sg, f, tn, me2, Some{tk}, ds2)
      +b = Nv.Term.out(sg, x, tn, None{}, None{}, Nil{})
      +Wf = C.Term.words(f)
      +Wx = C.Term.words(x)
      app.res(me, o, dead, ds, a, b, Wf, Wx, most, hm, mode.arg(tk, Bool.or(Nv.Me.tree(me), dead), x, tn),
        K.p2.fst(Fit(a, C.Pend.near(ds2, me2), Nat.add(Wf, Pw(ds2, me2)), Wf, most), Front(ds2, a, Nat.add(Wf, Pw(ds2, me2))), term.fit(sg, f, tn, me2, Some{tk}, ds2, most, Li.lin([Wf, Wx, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (hm, {==})))),
        K.p2.fst(Fit(b, False{}, Nat.add(Wx, 0n), Wx, most), Front(Nil{}, b, Nat.add(Wx, 0n)), term.fit(sg, x, tn, None{}, None{}, Nil{}, most, Li.lin([Wf, Wx, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (hm, {==})))))
    case Bk.Term.Prj{+h}:
      +ds2 = Nv.Prj.rest(Nv.Pend.some(ds))
      +a = Nv.Term.out(sg, h, tn, me, None{}, ds2)
      +W = C.Term.words(h)
      +r = term.fit(sg, h, tn, me, None{}, ds2, most, Li.lin([W, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (hm, {==})))
      (prj.fit(me, ds, a, W, most, hm, K.p2.fst(Fit(a, C.Pend.near(ds2, me), Nat.add(W, Pw(ds2, me)), W, most), Front(ds2, a, Nat.add(W, Pw(ds2, me))), r), K.p2.snd(Fit(a, C.Pend.near(ds2, me), Nat.add(W, Pw(ds2, me)), W, most), Front(ds2, a, Nat.add(W, Pw(ds2, me))), r)),
        prj.front(me, ds, a, Nat.add(16n+W, Pw(ds, me))))
    case Bk.Term.Mat{+k, +h, +m}:
      +ds1 = Nv.Pend.some(ds)
      +o = Nv.Mat.mode(ds1, Nv.Mat.fields(h))
      +dh = Nv.Mat.hit(o, ds1)
      +dm = Nv.Mat.miss(o, ds1)
      +a = Nv.Term.out(sg, h, tn, me, None{}, dh)
      +b = Nv.Term.out(sg, m, tn, me, None{}, dm)
      +Wh = C.Term.words(h)
      +Wm = C.Term.words(m)
      +x0 = C.Lam.spare(h)
      (mat.fit(x0, me, ds, o, k, a, b, Wh, Wm, most, hm, mode.ok(ds1, Nv.Mat.fields(h)), mode.spare(ds1, h),
          K.p2.fst(Fit(a, C.Pend.near(dh, me), Nat.add(Wh, Pw(dh, me)), Wh, most), Front(dh, a, Nat.add(Wh, Pw(dh, me))), term.fit(sg, h, tn, me, None{}, dh, most, Li.lin([Wh, Wm, most, x0], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (hm, {==})))),
          K.p2.fst(Fit(b, C.Pend.near(dm, me), Nat.add(Wm, Pw(dm, me)), Wm, most), Front(dm, b, Nat.add(Wm, Pw(dm, me))), term.fit(sg, m, tn, me, None{}, dm, most, Li.lin([Wh, Wm, most, x0], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{30n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (hm, {==}))))),
        mat.front(me, ds, o, k, a, b, Nat.add(30n+Nat.add(Nat.add(x0, Wh), Wm), Pw(ds, me)), mode.ok(ds1, Nv.Mat.fields(h))))
    case Bk.Term.Efq{}:
      (efq.fit(me, ds, most, hm), efq.front(me, ds, Nat.add(8n, Pw(ds, me))))
    case Bk.Term.Lab{+k}:
      leaf.res(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.lab{k}}), 8n, most, const.fit(Cd.Code.ret{Cd.Atom.lab{k}}, most, {==}, {==}))
    case Bk.Term.Rfl{}:
      leaf.res(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}), 8n, most, const.fit(Cd.Code.ret{Cd.Atom.rfl{}}, most, {==}, {==}))
    case Bk.Term.Typ{_}:
      leaf.res(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), 8n, most, const.fit(Cd.Code.ret{Cd.Atom.opq{}}, most, {==}, {==}))
    case Bk.Term.All{_, _, _}:
      leaf.res(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), 8n, most, const.fit(Cd.Code.ret{Cd.Atom.opq{}}, most, {==}, {==}))
    case Bk.Term.Sig{_, _, _}:
      leaf.res(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), 8n, most, const.fit(Cd.Code.ret{Cd.Atom.opq{}}, most, {==}, {==}))
    case Bk.Term.Enu{_}:
      leaf.res(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), 8n, most, const.fit(Cd.Code.ret{Cd.Atom.opq{}}, most, {==}, {==}))
    case Bk.Term.Eql{_, _, _}:
      leaf.res(ds, me, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), 8n, most, const.fit(Cd.Code.ret{Cd.Atom.opq{}}, most, {==}, {==}))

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

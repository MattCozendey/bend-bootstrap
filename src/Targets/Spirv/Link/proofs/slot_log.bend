# The slots as a log of sets
# ==========================
#
# The tree of the slots depends only on what was set last at each index. So the slots of a turn, that sets some again, are those
# of the new row.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../relocate.bend as Rl
import ./cells_row.bend as R
import ./edit.bend as J
import ./first_slots.bend as S
import ./pieces.bend as P
import ./slot_sets.bend as Sl

def Slots() -> Data:
  Ed.Bodies.Tree()

type Ent is Data:
  Ent{i: Nat, b: Cd.Body}

# the last set first
def Log() -> Data:
  List<&2, Ent>

def Sets(l: Log(), t: Slots()) -> Slots():
  match l:
    case Nil{}:
      t
    case Con{Ent{i, b}, rest}:
      Ed.Bodies.set(Sets(rest, t), i, Some{b})

def Val.if(here: Bool, b: Cd.Body, m: Maybe<&2, Cd.Body>) -> Maybe<&2, Cd.Body>:
  match here:
    case True{}:
      Some{b}
    case False{}:
      m

def Val(l: Log(), +k: Nat) -> Maybe<&2, Cd.Body>:
  match l:
    case Nil{}:
      None{}
    case Con{Ent{i, b}, rest}:
      Val.if(Nat.is_eq(k, i), b, Val(rest, k))

def Under(l: Log(), +n: Nat) -> Data:
  match l:
    case Nil{}:
      Unit
    case Con{Ent{i, _}, rest}:
      K.P2({Nat.is_lt(i, n) == True{} : Bool}, Under(rest, n))

def fits.lt(+i: Nat, +n: Nat, +small: P.Small(n), +lt: {Nat.is_lt(i, n) == True{} : Bool}) -> P.Small(i):
  N.fits.le(Nu.n32(), i, n, K.lt.weak(i, n, lt), small)

# FACT: to set again what is there changes nothing
def again.if(c: Bool, +k: Nat, +i: Nat, +b: Cd.Body, +a: Cd.Body, +rest: Log(), +sk: P.Small(k), +si: P.Small(i), +e: {Nat.is_eq(k, i) == c : Bool},
  ih: ({Val(rest, k) == Some{b} : Maybe<&2, Cd.Body>} -> {Ed.Bodies.set(Sets(rest, Bt.MonTree.none{}), k, Some{b}) == Sets(rest, Bt.MonTree.none{}) : Slots()}), h: {Val.if(c, a, Val(rest, k)) == Some{b} : Maybe<&2, Cd.Body>}) ->
  {Ed.Bodies.set(Ed.Bodies.set(Sets(rest, Bt.MonTree.none{}), i, Some{a}), k, Some{b}) == Ed.Bodies.set(Sets(rest, Bt.MonTree.none{}), i, Some{a}) : Slots()}:
  match c:
    case True{}:
      +t = Sets(rest, Bt.MonTree.none{})
      %Equal.sym(Nat, k, i, K.eq.nat(k, i, e)) : {Ed.Bodies.set(Ed.Bodies.set(t, i, Some{a}), _, Some{b}) == Ed.Bodies.set(t, i, Some{a}) : Slots()}
      %K.some.inj(Cd.Body, a, b, h) : {Ed.Bodies.set(Ed.Bodies.set(t, i, Some{a}), i, Some{_}) == Ed.Bodies.set(t, i, Some{a}) : Slots()}
      Sl.slot.twice(U32.from_nat(i), Some{a}, Some{a}, t)
    case False{}:
      +t = Sets(rest, Bt.MonTree.none{})
      Equal.trans(Slots(), Ed.Bodies.set(Ed.Bodies.set(t, i, Some{a}), k, Some{b}), Ed.Bodies.set(Ed.Bodies.set(t, k, Some{b}), i, Some{a}), Ed.Bodies.set(t, i, Some{a}),
        Sl.slot.swap(U32.from_nat(k), U32.from_nat(i), Some{b}, Some{a}, t, J.nat.ne.u32(k, i, sk, si, e)),
        Equal.cong(Slots(), Slots(), x => Ed.Bodies.set(x, i, Some{a}), Ed.Bodies.set(t, k, Some{b}), t, ih(h)))

def again(l: Log(), +k: Nat, +b: Cd.Body, +n: Nat, +small: P.Small(n), +lt: {Nat.is_lt(k, n) == True{} : Bool}, u: Under(l, n), h: {Val(l, k) == Some{b} : Maybe<&2, Cd.Body>}) ->
  {Ed.Bodies.set(Sets(l, Bt.MonTree.none{}), k, Some{b}) == Sets(l, Bt.MonTree.none{}) : Slots()}:
  match l u:
    case Nil{} _:
      K.none.some(Cd.Body, {Ed.Bodies.set(Bt.MonTree.none{}, k, Some{b}) == Bt.MonTree.none{} : Slots()}, b, h)
    case Con{Ent{+i, +a}, +rest} Tuple{+li, +more}:
      again.if(Nat.is_eq(k, i), k, i, b, a, rest, fits.lt(k, n, small, lt), fits.lt(i, n, small, li), {==}, e => again(rest, k, b, n, small, lt, more, e), h)

# the pieces ys, from the index i on, are what the log says
def Says(ys: P.Fs(), +i: Nat, +names: R.Names(), +l: Log()) -> Data:
  match ys:
    case Nil{}:
      Unit
    case Con{y, rest}:
      K.P2({Val(l, i) == Some{S.Slot.body(y, names)} : Maybe<&2, Cd.Body>}, Says(rest, 1n+i, names, l))

def says.tree(ys: P.Fs(), +i: Nat, +names: R.Names(), +l: Log(), +n: Nat, +small: P.Small(n), f: P.Fit(ys, i, n), +u: Under(l, n), h: Says(ys, i, names, l)) -> {S.Tree(ys, i, names, Sets(l, Bt.MonTree.none{})) == Sets(l, Bt.MonTree.none{}) : Slots()}:
  match ys f h:
    case Nil{} _ _:
      {==}
    case Con{Rl.Fragment{+j, +w, +k, +ws}, +rest} Tuple{_, +more} Tuple{e, others}:
      +y : Rl.Fragment = Rl.Fragment{j, w, k, ws}
      +t = Sets(l, Bt.MonTree.none{})
      %Equal.sym(Slots(), Ed.Bodies.set(t, i, Some{S.Slot.body(y, names)}), t, again(l, i, S.Slot.body(y, names), n, small, K.le.lt(i, n, P.fit.le(rest, 1n+i, n, more)), u, e)) : {S.Tree(rest, 1n+i, names, _) == t : Slots()}
      says.tree(rest, 1n+i, names, l, n, small, more, u, others)

# FACT: a set of an index that the pieces ys set later does not matter
def len.below(ys: P.Fs(), e: Nat, +i: Nat, +n: Nat, f: P.Fit(ys, i, n), +lt: {Nat.is_lt(e, R.Len(ys)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(e, i), n) == True{} : Bool}:
  match ys e f:
    case Nil{} +d _:
      K.lt.zero({Nat.is_lt(Nat.add(d, i), n) == True{} : Bool}, d, lt)
    case Con{Rl.Fragment{_, _, _, _}, +rest} 0n Tuple{_, +more}:
      K.le.lt(i, n, P.fit.le(rest, 1n+i, n, more))
    case Con{Rl.Fragment{_, _, _, _}, +rest} 1n++d Tuple{_, more}:
      %K.add.succ(d, i) : {Nat.is_lt(_, n) == True{} : Bool}
      len.below(rest, d, 1n+i, n, more, lt)

def hide(ys: P.Fs(), d: Nat, +i: Nat, +names: R.Names(), +b: Cd.Body, +t: Slots(), +n: Nat, +small: P.Small(n), f: P.Fit(ys, i, n), +lt: {Nat.is_lt(d, R.Len(ys)) == True{} : Bool}) ->
  {S.Tree(ys, i, names, Ed.Bodies.set(t, Nat.add(d, i), Some{b})) == S.Tree(ys, i, names, t) : Slots()}:
  match ys d f:
    case Nil{} +e _:
      K.lt.zero({Ed.Bodies.set(t, Nat.add(e, i), Some{b}) == t : Slots()}, e, lt)
    case Con{Rl.Fragment{+q, +w, +k, +ws}, +rest} 0n _:
      +v = S.Slot.body(Rl.Fragment{q, w, k, ws}, names)
      Equal.cong(Slots(), Slots(), x => S.Tree(rest, 1n+i, names, x), Ed.Bodies.set(Ed.Bodies.set(t, i, Some{b}), i, Some{v}), Ed.Bodies.set(t, i, Some{v}), Sl.slot.twice(U32.from_nat(i), Some{v}, Some{b}, t))
    case Con{Rl.Fragment{+q, +w, +k, +ws}, +rest} 1n++e Tuple{_, +more}:
      +v = S.Slot.body(Rl.Fragment{q, w, k, ws}, names)
      +j = Nat.add(e, 1n+i)
      +li = K.lt.weak(i, n, K.le.lt(i, n, P.fit.le(rest, 1n+i, n, more)))
      +lj = len.below(rest, e, 1n+i, n, more, lt)
      +ij : {Nat.is_lt(i, j) == True{} : Bool} = K.le.lt(i, j, K.le.right(e, 1n+i))
      %K.add.succ(e, i) : {S.Tree(rest, 1n+i, names, Ed.Bodies.set(Ed.Bodies.set(t, _, Some{b}), i, Some{v})) == S.Tree(rest, 1n+i, names, Ed.Bodies.set(t, i, Some{v})) : Slots()}
      %Equal.sym(Slots(), Ed.Bodies.set(Ed.Bodies.set(t, j, Some{b}), i, Some{v}), Ed.Bodies.set(Ed.Bodies.set(t, i, Some{v}), j, Some{b}), Sl.slot.swap(U32.from_nat(i), U32.from_nat(j), Some{v}, Some{b}, t, S.index.ne(i, j, n, small, ij, K.lt.weak(j, n, lj)))) :
        {S.Tree(rest, 1n+i, names, _) == S.Tree(rest, 1n+i, names, Ed.Bodies.set(t, i, Some{v})) : Slots()}
      hide(rest, e, 1n+i, names, b, Ed.Bodies.set(t, i, Some{v}), n, small, more, lt)

def hide.all(l: Log(), +ys: P.Fs(), +names: R.Names(), +n: Nat, +small: P.Small(n), +f: P.Fit(ys, 0n, n), u: Under(l, R.Len(ys))) -> {S.Tree(ys, 0n, names, Sets(l, Bt.MonTree.none{})) == S.Tree(ys, 0n, names, Bt.MonTree.none{}) : Slots()}:
  match l u:
    case Nil{} _:
      {==}
    case Con{Ent{+i, +b}, +rest} Tuple{+li, +more}:
      +t = Sets(rest, Bt.MonTree.none{})
      Equal.trans(Slots(), S.Tree(ys, 0n, names, Ed.Bodies.set(t, i, Some{b})), S.Tree(ys, 0n, names, t), S.Tree(ys, 0n, names, Bt.MonTree.none{}),
        (%K.add.zero(i) : {S.Tree(ys, 0n, names, Ed.Bodies.set(t, _, Some{b})) == S.Tree(ys, 0n, names, t) : Slots()}; hide(ys, i, 0n, names, b, t, n, small, f, li)), hide.all(rest, ys, names, n, small, f, more))

# FACT: a log of the pieces ys makes their tree
def log.tree(+l: Log(), +ys: P.Fs(), +names: R.Names(), +n: Nat, +small: P.Small(n), +f: P.Fit(ys, 0n, n), +en: {R.Len(ys) == n : Nat}, +u: Under(l, n), +h: Says(ys, 0n, names, l)) -> {Sets(l, Bt.MonTree.none{}) == S.Tree(ys, 0n, names, Bt.MonTree.none{}) : Slots()}:
  Equal.trans(Slots(), Sets(l, Bt.MonTree.none{}), S.Tree(ys, 0n, names, Sets(l, Bt.MonTree.none{})), S.Tree(ys, 0n, names, Bt.MonTree.none{}),
    Equal.sym(Slots(), S.Tree(ys, 0n, names, Sets(l, Bt.MonTree.none{})), Sets(l, Bt.MonTree.none{}), says.tree(ys, 0n, names, l, n, small, f, u, h)),
    hide.all(l, ys, names, n, small, f, (%Equal.sym(Nat, R.Len(ys), n, en) : Under(l, _); u)))

# The log of a tree
# -----------------

def Tree.log(xs: P.Fs(), +i: Nat, +names: R.Names(), l: Log()) -> Log():
  match xs:
    case Nil{}:
      l
    case Con{+x, rest}:
      Tree.log(rest, 1n+i, names, Con{Ent{i, S.Slot.body(x, names)}, l})

def tree.sets(xs: P.Fs(), +i: Nat, +names: R.Names(), +l: Log()) -> {S.Tree(xs, i, names, Sets(l, Bt.MonTree.none{})) == Sets(Tree.log(xs, i, names, l), Bt.MonTree.none{}) : Slots()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      tree.sets(rest, 1n+i, names, Con{Ent{i, S.Slot.body(x, names)}, l})

def under.more(l: Log(), +n: Nat, h: Under(l, n)) -> Under(l, 1n+n):
  match l h:
    case Nil{} _:
      Unit{}
    case Con{Ent{+i, _}, +rest} Tuple{a, more}:
      (K.lt.succ(i, n, a), under.more(rest, n, more))

def under.tree(xs: P.Fs(), +i: Nat, +names: R.Names(), +l: Log(), +n: Nat, f: P.Fit(xs, i, n), +u: Under(l, n)) -> Under(Tree.log(xs, i, names, l), n):
  match xs f:
    case Nil{} _:
      u
    case Con{Rl.Fragment{+j, +w, +k, +ws}, +rest} Tuple{_, +more}:
      under.tree(rest, 1n+i, names, Con{Ent{i, S.Slot.body(Rl.Fragment{j, w, k, ws}, names)}, l}, n, more, (K.le.lt(i, n, P.fit.le(rest, 1n+i, n, more)), u))

# What a lane sees of the others, and the memory of the state
# ===========================================================
#
# The memory m that a lane sees at a call has all words of the buffer. That of the state has those of each lane as they were at its call. So of the places of another lane nothing ties the two: a pass in the call writes there, and leaves the
# cells of the state. They are the same at the places where more than one lane looks (Open). LEMMA back: a turn that gives cells from m gives some from the memory of the state too, which take its words at the places of the others (Mix).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_shows_next.bend as Nx
import ./lanes_next_call.bend as Nc

# the bottom frame, what is shown, and the notes
def Open(c: S.Cells) -> H.Spots():
  match c:
    case S.Cells{_, +shown, +notes, _}:
      Con{Se.Bottom(), List.append(&2, Gc.Spot, shown, notes)}

def others.open(+l: Nat, +y: Rt.Layout, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), h: N.Stay(N.Lane.others(l, y, S.Cells{m0, shown, notes, ss}), m, m0)) -> N.Stay(Open(S.Cells{m0, shown, notes, ss}), m, m0):
  (b, +t) = h
  +qs = S.Spaces.spans(P.Lanes.less(ss, l), y)
  (b, Nx.stay.app(shown, notes, m, m0, Nx.stay.left(shown, Ap.app(notes, qs), m, m0, t), Nx.stay.left(notes, qs, m, m0, Nx.stay.right(shown, Ap.app(notes, qs), m, m0, t))))

# The writes that give the words of m0
# ------------------------------------

def Copy(n: Nat, +m0: H.Mem(), +a: Nat, us: List<&2, S.Put>) -> List<&2, S.Put>:
  match n:
    case 0n:
      us
    case 1n+p:
      Con{S.Put{a, Nt.Mem.get(m0, a)}, Copy(p, m0, 1n+a, us)}

def Copies(ps: H.Spots(), +m0: H.Mem()) -> List<&2, S.Put>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Gc.Spot{+a, +n}, rest}:
      Copy(n, m0, a, Copies(rest, m0))

# each of them gives a word of m0
def True.all(us: List<&2, S.Put>, +m0: H.Mem()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{S.Put{+a, +w}, rest}:
      Gc.And({w == Nt.Mem.get(m0, a) : Nt.Wd}, True.all(rest, m0))

def true.copy(n: Nat, +m0: H.Mem(), +a: Nat, +us: List<&2, S.Put>, h: True.all(us, m0)) -> True.all(Copy(n, m0, a, us), m0):
  match n:
    case 0n:
      h
    case 1n+p:
      ({==}, true.copy(p, m0, 1n+a, us, h))

def true.copies(ps: H.Spots(), +m0: H.Mem()) -> True.all(Copies(ps, m0), m0):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      true.copy(n, m0, a, Copies(rest, m0), true.copies(rest, m0))

def set.keeps(b: Bool, +m: H.Mem(), +m0: H.Mem(), +a: Nat, +w: Nt.Wd, +x: Nat, +e: {Nat.is_eq(a, x) == b : Bool}, +ew: {w == Nt.Mem.get(m0, a) : Nt.Wd}, h: {Nt.Mem.get(m, x) == Nt.Mem.get(m0, x) : Nt.Wd}) -> {Nt.Mem.get(Nt.Wds.set(m, a, w), x) == Nt.Mem.get(m0, x) : Nt.Wd}:
  match b:
    case True{}:
      %K.eq.nat(a, x, e) : {Nt.Mem.get(Nt.Wds.set(m, a, w), _) == Nt.Mem.get(m0, _) : Nt.Wd}
      Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, a, w), a), w, Nt.Mem.get(m0, a), M.get.same(m, a, w), ew)
    case False{}:
      Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, a, w), x), Nt.Mem.get(m, x), Nt.Mem.get(m0, x), M.get.other(m, a, x, w, e), h)

# a word that is that of m0 stays so
def keeps(us: List<&2, S.Put>, +m: H.Mem(), +m0: H.Mem(), +x: Nat, t: True.all(us, m0), +h: {Nt.Mem.get(m, x) == Nt.Mem.get(m0, x) : Nt.Wd}) -> {Nt.Mem.get(S.Puts.on(us, m), x) == Nt.Mem.get(m0, x) : Nt.Wd}:
  match us t:
    case Nil{} _:
      h
    case Con{S.Put{+a, +w}, rest} Tuple{+e, r}:
      keeps(rest, Nt.Wds.set(m, a, w), m0, x, r, set.keeps(Nat.is_eq(a, x), m, m0, a, w, x, {==}, e, h))

def words(n: Nat, +m: H.Mem(), +m0: H.Mem(), +a: Nat, +us: List<&2, S.Put>, +t: True.all(us, m0)) -> {Hp.Mem.words(n, S.Puts.on(Copy(n, m0, a, us), m), a) == Hp.Mem.words(n, m0, a) : H.Mem()}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +w = Nt.Mem.get(m0, a)
      +k = S.Puts.on(Copy(p, m0, 1n+a, us), Nt.Wds.set(m, a, w))
      %Equal.sym(Nt.Wd, Nt.Mem.get(k, a), w, keeps(Copy(p, m0, 1n+a, us), Nt.Wds.set(m, a, w), m0, a, true.copy(p, m0, 1n+a, us, t), M.get.same(m, a, w))) : {Con{_, Hp.Mem.words(p, k, 1n+a)} == Con{w, Hp.Mem.words(p, m0, 1n+a)} : H.Mem()}
      %Equal.sym(H.Mem(), Hp.Mem.words(p, k, 1n+a), Hp.Mem.words(p, m0, 1n+a), words(p, Nt.Wds.set(m, a, w), m0, 1n+a, us, t)) : {Con{w, _} == Con{w, Hp.Mem.words(p, m0, 1n+a)} : H.Mem()}
      {==}

def first(n: Nat, +m: H.Mem(), +m0: H.Mem(), +a: Nat, +us: List<&2, S.Put>) -> Hp.Ex(H.Mem(), k => {S.Puts.on(Copy(n, m0, a, us), m) == S.Puts.on(us, k) : H.Mem()}):
  match n:
    case 0n:
      (m, {==})
    case 1n+p:
      first(p, Nt.Wds.set(m, a, Nt.Mem.get(m0, a)), m0, 1n+a, us)

def stay.rest(+ps: H.Spots(), +us: List<&2, S.Put>, +m0: H.Mem(), +z: H.Mem(), f: @+k: H.Mem() -> N.Stay(ps, S.Puts.on(us, k), m0), h: Hp.Ex(H.Mem(), k => {z == S.Puts.on(us, k) : H.Mem()})) -> N.Stay(ps, z, m0):
  (+k, +e) = h
  %Equal.sym(H.Mem(), z, S.Puts.on(us, k), e) : N.Stay(ps, _, m0)
  f(k)

# LEMMA
def stay(ps: H.Spots(), +m0: H.Mem()) -> @+m: H.Mem() -> N.Stay(ps, S.Puts.on(Copies(ps, m0), m), m0):
  match ps:
    case Nil{}:
      +m => Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      +m => (words(n, m, m0, a, Copies(rest, m0), true.copies(rest, m0)), stay.rest(rest, Copies(rest, m0), m0, S.Puts.on(Copy(n, m0, a, Copies(rest, m0)), m), stay(rest, m0), first(n, m, m0, a, Copies(rest, m0))))

# Where they are
# --------------

def in.copy(n: Nat, +m0: H.Mem(), +a: Nat, +us: List<&2, S.Put>, +x: Nat, +k: Nat, +rest: H.Spots(), +lo: Gc.Le(x, a), +hi: Gc.Le(Nat.add(n, a), Nat.add(k, x)), h: S.Puts.in(us, Con{Gc.Spot{x, k}, rest})) -> S.Puts.in(Copy(n, m0, a, us), Con{Gc.Spot{x, k}, rest}):
  match n:
    case 0n:
      h
    case 1n+(+p):
      (Inl{(lo, K.le.trans(1n+a, 1n+Nat.add(p, a), Nat.add(k, x), K.le.right(p, a), hi))}, in.copy(p, m0, 1n+a, us, x, k, rest, K.le.trans(x, a, 1n+a, lo, K.le.right(1n, a)), (%Equal.sym(Nat, Nat.add(p, 1n+a), 1n+Nat.add(p, a), K.add.succ(p, a)) : Gc.Le(_, Nat.add(k, x)); hi), h))

def in.more(us: List<&2, S.Put>, +x: Gc.Spot, +rest: H.Spots(), h: S.Puts.in(us, rest)) -> S.Puts.in(us, Con{x, rest}):
  match us x h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Put{+a, _}, us2} Gc.Spot{+x0, +k} Tuple{b, t}:
      (Inr{b}, in.more(us2, Gc.Spot{x0, k}, rest, t))

def in.copies(ps: H.Spots(), +m0: H.Mem()) -> S.Puts.in(Copies(ps, m0), ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      in.copy(n, m0, a, Copies(rest, m0), a, n, rest, K.le.refl(a), K.le.refl(Nat.add(n, a)), in.more(Copies(rest, m0), Gc.Spot{a, n}, rest, in.copies(rest, m0)))

# The cells
# ---------

# m with the words that m0 has at the places of the other lanes
def Mix(+l: Nat, +y: Rt.Layout, +ss: List<&2, S.Lane>, +m0: H.Mem(), +m: H.Mem()) -> H.Mem():
  S.Puts.on(Copies(S.Spaces.spans(P.Lanes.less(ss, l), y), m0), m)

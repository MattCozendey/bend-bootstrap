# arrays: words of cells that change
# ==================================
#
# A sweep gives the words of the arrays in the cells new versions. The words before them, the
# registers and the engine stay.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_ops.bend as O
import ./arr_ops.bend as Ao
import ./arr_state.bend as As

# the q words from the address 2 on are the same
def Low(q: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>) -> Data:
  match q:
    case 0n:
      Unit
    case 1n+(+p):
      Sp.And({Nt.Mem.get(n, 2n+p) == Nt.Mem.get(m, 2n+p) : Nt.Wd}, Low(p, m, n))

def low.refl(q: Nat, +m: List<&2, Nt.Wd>) -> Low(q, m, m):
  match q:
    case 0n:
      Unit{}
    case 1n+(+p):
      ({==}, low.refl(p, m))

def low.trans(q: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +o: List<&2, Nt.Wd>, a: Low(q, m, n), b: Low(q, n, o)) -> Low(q, m, o):
  match q a b:
    case 0n _ _:
      Unit{}
    case 1n+(+p) Tuple{a0, a1} Tuple{b0, b1}:
      (Equal.trans(Nt.Wd, Nt.Mem.get(o, 2n+p), Nt.Mem.get(n, 2n+p), Nt.Mem.get(m, 2n+p), b0, a0), low.trans(p, m, n, o, a1, b1))

def low.drop(k: Nat, +p: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, h: Low(Nat.add(k, p), m, n)) -> Low(p, m, n):
  match k h:
    case 0n h0:
      h0
    case 1n+(+j) Tuple{_, more}:
      low.drop(j, p, m, n, more)

# a write to a word at x or after
def low.set(q: Nat, +m: List<&2, Nt.Wd>, +x: Nat, +w: Nt.Wd, +le: Sp.Le(2n+q, x)) -> Low(q, m, Nt.Wds.set(m, x, w)):
  match q:
    case 0n:
      Unit{}
    case 1n+(+p):
      (M.get.other(m, x, 2n+p, w, M.ne.gt(x, 2n+p, le)), low.set(p, m, x, w, K.le.trans(2n+p, 3n+p, x, L.le.up(1n, 2n+p), le)))

def low.flat(q: Nat, +m: List<&2, Nt.Wd>, +w: Nt.Wd) -> Low(q, m, Nt.Wds.set(m, 1n, w)):
  match q:
    case 0n:
      Unit{}
    case 1n+(+p):
      (M.get.other(m, 1n, 2n+p, w, {==}), low.flat(p, m, w))

def low.only(+q: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, h: As.Only(m, n)) -> Low(q, m, n):
  match h:
    case Inl{+e}:
      %Equal.sym(List<&2, Nt.Wd>, n, m, e) : Low(q, m, _)
      low.refl(q, m)
    case Inr{Tuple{+f, e}}:
      %Equal.sym(List<&2, Nt.Wd>, n, Nt.Wds.set(m, Nt.Flat.at(), f), e) : Low(q, m, _)
      low.flat(q, m, f)

# the words after the first k
def skip(k: Nat, m: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match k m:
    case 0n m0:
      m0
    case 1n+_ Nil{}:
      Nil{}
    case 1n+p Con{_, rest}:
      skip(p, rest)

# the words from hi on. The first two are none of them, so the memory of arrays does not count
def Far(+hi: Nat, m: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  skip(Nat.sub(hi, 2n), skip(2n, m))

def Past(+hi: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>) -> Data:
  {Far(hi, n) == Far(hi, m) : List<&2, Nt.Wd>}

def skip.nil(k: Nat) -> {skip(k, Nil{}) == Nil{} : List<&2, Nt.Wd>}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def skip.set(k: Nat, q: Nat, m: List<&2, Nt.Wd>, +w: Nt.Wd, le: Sp.Le(1n+q, k)) -> {skip(k, Nt.Wds.set(m, q, w)) == skip(k, m) : List<&2, Nt.Wd>}:
  match k q m le:
    case 0n +q0 +m0 l:
      K.ff({skip(0n, Nt.Wds.set(m0, q0, w)) == skip(0n, m0) : List<&2, Nt.Wd>}, l)
    case 1n+p 0n Nil{} _:
      skip.nil(p)
    case 1n+_ 0n Con{_, _} _:
      {==}
    case 1n+(+j) 1n+(+p) Nil{} l:
      Equal.trans(List<&2, Nt.Wd>, skip(j, Nt.Wds.set(Nil{}, p, w)), skip(j, Nil{}), Nil{}, skip.set(j, p, Nil{}, w, l), skip.nil(j))
    case 1n+(+j) 1n+(+p) Con{_, +rest} l:
      skip.set(j, p, rest, w, l)

# a write after the first two words
def two.set(m: List<&2, Nt.Wd>, +q: Nat, +w: Nt.Wd) -> {skip(2n, Nt.Wds.set(m, 2n+q, w)) == Nt.Wds.set(skip(2n, m), q, w) : List<&2, Nt.Wd>}:
  match m:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, _}}:
      {==}

def two.flat(m: List<&2, Nt.Wd>, +w: Nt.Wd) -> {skip(2n, Nt.Wds.set(m, Nt.Flat.at(), w)) == skip(2n, m) : List<&2, Nt.Wd>}:
  match m:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, _}}:
      {==}

def sub.two(+q: Nat, hi: Nat, lt: Sp.Le(3n+q, hi)) -> Sp.Le(1n+q, Nat.sub(hi, 2n)):
  match hi lt:
    case 0n l:
      K.ff(Sp.Le(1n+q, Nat.sub(0n, 2n)), l)
    case 1n+0n l:
      K.ff(Sp.Le(1n+q, Nat.sub(1n, 2n)), l)
    case 1n+(1n+0n) l:
      l
    case 1n+(1n+(1n+_)) l:
      l

def past.set(+hi: Nat, +m: List<&2, Nt.Wd>, +q: Nat, +w: Nt.Wd, +lt: Sp.Le(3n+q, hi)) -> Past(hi, m, Nt.Wds.set(m, 2n+q, w)):
  +k = Nat.sub(hi, 2n)
  %Equal.sym(List<&2, Nt.Wd>, skip(2n, Nt.Wds.set(m, 2n+q, w)), Nt.Wds.set(skip(2n, m), q, w), two.set(m, q, w)) : {skip(k, _) == skip(k, skip(2n, m)) : List<&2, Nt.Wd>}
  skip.set(k, q, skip(2n, m), w, sub.two(q, hi, lt))

def past.only(+hi: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, h: As.Only(m, n)) -> Past(hi, m, n):
  match h:
    case Inl{+e}:
      %Equal.sym(List<&2, Nt.Wd>, n, m, e) : Past(hi, m, _)
      {==}
    case Inr{Tuple{+f, e}}:
      %Equal.sym(List<&2, Nt.Wd>, n, Nt.Wds.set(m, Nt.Flat.at(), f), e) : Past(hi, m, _)
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => skip(Nat.sub(hi, 2n), ws), skip(2n, Nt.Wds.set(m, Nt.Flat.at(), f)), skip(2n, m), two.flat(m, f))

# the state t is s, but for the memory of arrays and the words after the first q, up to hi
def Shift(+q: Nat, +hi: Nat, s: Nt.State, t: Nt.State) -> Data:
  match s t:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+n, +hs, +pages2, +max2, +ans}:
      Sp.And(Sp.And(Low(q, m, n), Past(hi, m, n)), Sp.And({hs == gs : List<&2, Nt.Wd>}, Sp.And({pages2 == pages : Nat}, Sp.And({max2 == max : Nat}, As.Drops(oks, ans)))))

def shift.of(+q: Nat, +hi: Nat, s: Nt.State, t: Nt.State, h: As.Moves(s, t)) -> Shift(q, hi, s, t):
  match s t h:
    case Nt.State{+m, _, _, _, _} Nt.State{+n, _, _, _, _} Tuple{+o, more}:
      ((low.only(q, m, n, o), past.only(hi, m, n, o)), more)

def Rest(+gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hs: List<&2, Nt.Wd>, +pages2: Nat, +max2: Nat, +ans: List<&2, Bool>) -> Data:
  Sp.And({hs == gs : List<&2, Nt.Wd>}, Sp.And({pages2 == pages : Nat}, Sp.And({max2 == max : Nat}, As.Drops(oks, ans))))

def rest.trans(+gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hs: List<&2, Nt.Wd>, +pages2: Nat, +max2: Nat, +ans: List<&2, Bool>, +js: List<&2, Nt.Wd>, +pages3: Nat, +max3: Nat, +more: List<&2, Bool>, a: Rest(gs, pages, max, oks, hs, pages2, max2, ans), b: Rest(hs, pages2, max2, ans, js, pages3, max3, more)) ->
  Rest(gs, pages, max, oks, js, pages3, max3, more):
  (a2, (a3, (a4, a5))) = a
  (b2, (b3, (b4, b5))) = b
  (Equal.trans(List<&2, Nt.Wd>, js, hs, gs, b2, a2), (Equal.trans(Nat, pages3, pages2, pages, b3, a3), (Equal.trans(Nat, max3, max2, max, b4, a4), As.drops.trans(oks, ans, more, a5, b5))))

def words.trans(+q: Nat, +hi: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +o: List<&2, Nt.Wd>, a: Sp.And(Low(q, m, n), Past(hi, m, n)), b: Sp.And(Low(q, n, o), Past(hi, n, o))) -> Sp.And(Low(q, m, o), Past(hi, m, o)):
  (a1, a0) = a
  (b1, b0) = b
  (low.trans(q, m, n, o, a1, b1), Equal.trans(List<&2, Nt.Wd>, Far(hi, o), Far(hi, n), Far(hi, m), b0, a0))

def shift.trans(+q: Nat, +hi: Nat, s: Nt.State, t: Nt.State, u: Nt.State, a: Shift(q, hi, s, t), b: Shift(q, hi, t, u)) -> Shift(q, hi, s, u):
  match s t u a b:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.State{+n, +hs, +pages2, +max2, +ans} Nt.State{+o, +js, +pages3, +max3, +more} Tuple{a1, a2} Tuple{b1, b2}:
      (words.trans(q, hi, m, n, o, a1, b1), rest.trans(gs, pages, max, oks, hs, pages2, max2, ans, js, pages3, max3, more, a2, b2))

def shift.drop(+k: Nat, +p: Nat, +hi: Nat, s: Nt.State, t: Nt.State, h: Shift(Nat.add(k, p), hi, s, t)) -> Shift(p, hi, s, t):
  match s t h:
    case Nt.State{+m, _, _, _, _} Nt.State{+n, _, _, _, _} Tuple{Tuple{o, far}, more}:
      ((low.drop(k, p, m, n, o), far), more)

def shift.past(-q: Nat, +hi: Nat, s: Nt.State, t: Nt.State, h: Shift(q, hi, s, t)) -> Past(hi, Sp.State.mem(s), Sp.State.mem(t)):
  match s t h:
    case Nt.State{_, _, _, _, _} Nt.State{_, _, _, _, _} Tuple{Tuple{_, e}, _}:
      e

def skip.get(k: Nat, m: List<&2, Nt.Wd>, +d: Nat) -> {Nt.Mem.get(skip(k, m), d) == Nt.Mem.get(m, Nat.add(k, d)) : Nt.Wd}:
  match k m:
    case 0n _:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+p Con{_, rest}:
      skip.get(p, rest, d)

# a word of the far ones
def past.sum(+k: Nat, +d: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, e: {skip(k, skip(2n, n)) == skip(k, skip(2n, m)) : List<&2, Nt.Wd>}) -> {Nt.Mem.get(n, 2n+Nat.add(k, d)) == Nt.Mem.get(m, 2n+Nat.add(k, d)) : Nt.Wd}:
  +kd = Nat.add(k, d)
  %skip.get(2n, n, kd) : {_ == Nt.Mem.get(m, 2n+kd) : Nt.Wd}
  %skip.get(2n, m, kd) : {Nt.Mem.get(skip(2n, n), kd) == _ : Nt.Wd}
  %skip.get(k, skip(2n, n), d) : {_ == Nt.Mem.get(skip(2n, m), kd) : Nt.Wd}
  %skip.get(k, skip(2n, m), d) : {Nt.Mem.get(skip(k, skip(2n, n)), d) == _ : Nt.Wd}
  Equal.cong(List<&2, Nt.Wd>, Nt.Wd, ws => Nt.Mem.get(ws, d), skip(k, skip(2n, n)), skip(k, skip(2n, m)), e)

def past.at(+hi: Nat, +d: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +two: Sp.Le(2n, hi), +h: Past(hi, m, n)) -> {Nt.Mem.get(n, Nat.add(hi, d)) == Nt.Mem.get(m, Nat.add(hi, d)) : Nt.Wd}:
  +k = Nat.sub(hi, 2n)
  %K.le.sub(2n, hi, two) : {Nt.Mem.get(n, Nat.add(_, d)) == Nt.Mem.get(m, Nat.add(_, d)) : Nt.Wd}
  past.sum(k, d, m, n, h)

def past.words(c: Nat, +hi: Nat, +d: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +two: Sp.Le(2n, hi), +h: Past(hi, m, n)) -> {Hp.Mem.words(c, n, Nat.add(hi, d)) == Hp.Mem.words(c, m, Nat.add(hi, d)) : List<&2, Nt.Wd>}:
  match c:
    case 0n:
      {==}
    case 1n+(+p):
      +a = Nat.add(hi, d)
      M.words.eq(Nt.Mem.get(n, a), Nt.Mem.get(m, a), Hp.Mem.words(p, n, 1n+a), Hp.Mem.words(p, m, 1n+a), past.at(hi, d, m, n, two, h),
        (%K.add.succ(hi, d) : {Hp.Mem.words(p, n, _) == Hp.Mem.words(p, m, _) : List<&2, Nt.Wd>}; past.words(p, hi, 1n+d, m, n, two, h)))

# the word after the first q
def shift.word(-q: Nat, +hi: Nat, s: Nt.State, t: Nt.State, h: Shift(1n+q, hi, s, t)) -> {Nt.Mem.get(Sp.State.mem(t), 2n+q) == Nt.Mem.get(Sp.State.mem(s), 2n+q) : Nt.Wd}:
  match s t h:
    case Nt.State{_, _, _, _, _} Nt.State{_, _, _, _, _} Tuple{Tuple{Tuple{e, _}, _}, _}:
      e

# the state s with the word w at the address x of a cell
def Write(s: Nt.State, +x: Nat, +w: Nt.Wd) -> Nt.State:
  match s:
    case Nt.State{m, gs, pages, max, oks}:
      Nt.State{Nt.Wds.set(m, x, w), gs, pages, max, oks}

def shift.write(+q: Nat, +hi: Nat, s: Nt.State, +w: Nt.Wd, +lt: Sp.Le(3n+q, hi)) -> Shift(q, hi, s, Write(s, 2n+q, w)):
  match s:
    case Nt.State{+m, _, _, _, +oks}:
      ((low.set(q, m, 2n+q, w, K.le.refl(2n+q)), past.set(hi, m, q, w, lt)), ({==}, ({==}, ({==}, As.drops.refl(oks)))))

def write.flat(s: Nt.State, +q: Nat, +w: Nt.Wd) -> {Nt.State.flat(Write(s, 2n+q, w)) == Nt.State.flat(s) : Nt.Wd}:
  match s:
    case Nt.State{+m, _, _, _, _}:
      M.get.other(m, 2n+q, Nt.Flat.at(), w, {==})

def write.word(s: Nt.State, +x: Nat, +w: Nt.Wd) -> {Nt.Mem.get(Sp.State.mem(Write(s, x, w)), x) == w : Nt.Wd}:
  match s:
    case Nt.State{+m, _, _, _, _}:
      M.get.same(m, x, w)

# the words after the one that is written
def write.words(+n: Nat, s: Nt.State, +x: Nat, +w: Nt.Wd) -> {Hp.Mem.words(n, Sp.State.mem(Write(s, x, w)), 1n+x) == Hp.Mem.words(n, Sp.State.mem(s), 1n+x) : List<&2, Nt.Wd>}:
  match s:
    case Nt.State{+m, _, _, _, _}:
      M.words.high(n, m, x, w, 1n+x, K.le.refl(1n+x))

def with.words(+n: Nat, s: Nt.State, +f: Nt.Wd, +q: Nat) -> {Hp.Mem.words(n, Sp.State.mem(Ao.With(s, f)), 2n+q) == Hp.Mem.words(n, Sp.State.mem(s), 2n+q) : List<&2, Nt.Wd>}:
  match s:
    case Nt.State{+m, _, _, _, _}:
      M.words.high(n, m, Nt.Flat.at(), f, 2n+q, K.le.of_zero(q))

def only.words(+n: Nat, +m: List<&2, Nt.Wd>, +m2: List<&2, Nt.Wd>, +q: Nat, h: As.Only(m, m2)) -> {Hp.Mem.words(n, m2, 2n+q) == Hp.Mem.words(n, m, 2n+q) : List<&2, Nt.Wd>}:
  match h:
    case Inl{+e}:
      %Equal.sym(List<&2, Nt.Wd>, m2, m, e) : {Hp.Mem.words(n, _, 2n+q) == Hp.Mem.words(n, m, 2n+q) : List<&2, Nt.Wd>}
      {==}
    case Inr{Tuple{+f, e}}:
      %Equal.sym(List<&2, Nt.Wd>, m2, Nt.Wds.set(m, Nt.Flat.at(), f), e) : {Hp.Mem.words(n, _, 2n+q) == Hp.Mem.words(n, m, 2n+q) : List<&2, Nt.Wd>}
      M.words.high(n, m, Nt.Flat.at(), f, 2n+q, K.le.of_zero(q))

# the words of cells do not change with the memory of arrays
def moves.words(+n: Nat, s: Nt.State, t: Nt.State, +q: Nat, h: As.Moves(s, t)) -> {Hp.Mem.words(n, Sp.State.mem(t), 2n+q) == Hp.Mem.words(n, Sp.State.mem(s), 2n+q) : List<&2, Nt.Wd>}:
  match s t h:
    case Nt.State{+m, _, _, _, _} Nt.State{+m2, _, _, _, _} Tuple{o, _}:
      only.words(n, m, m2, q, o)

def State.pages(s: Nt.State) -> Nat:
  match s:
    case Nt.State{_, _, pages, _, _}:
      pages

def shift.pages(-q: Nat, +hi: Nat, s: Nt.State, t: Nt.State, h: Shift(q, hi, s, t)) -> {State.pages(t) == State.pages(s) : Nat}:
  match s t h:
    case Nt.State{_, _, _, _, _} Nt.State{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{e, _}}}:
      e

def shift.max(-q: Nat, +hi: Nat, s: Nt.State, t: Nt.State, h: Shift(q, hi, s, t)) -> {Sp.State.max(t) == Sp.State.max(s) : Nat}:
  match s t h:
    case Nt.State{_, _, _, _, _} Nt.State{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}:
      e

# Rt code: the word at x, and a write to it
def load(+m: List<&2, Nt.Wd>, +pages: Nat, +x: Nat, +v: Nt.Wd, +in: Sp.Le(1n+x, Nat.mul(pages, Nt.Page.words())), hv: {Nt.Mem.get(m, x) == v : Nt.Wd}) -> {Nt.Mem.load(m, pages, Nt.Wd.adr{x}, 0n) == Some{v} : Maybe<&2, Nt.Wd>}:
  Equal.trans(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, pages, Nt.Wd.adr{x}, 0n), Some{Nt.Mem.get(m, x)}, Some{v}, O.load(m, pages, Nat.mul(pages, Nt.Page.words()), x, 0n, {==}, in), O.some(Nt.Wd, Nt.Mem.get(m, x), v, hv))

def store(s: Nt.State, +x: Nat, +w: Nt.Wd, +in: Sp.Le(1n+x, Nat.mul(State.pages(s), Nt.Page.words())), +two: Sp.Le(2n, x)) -> {Nt.State.store(s, x, w) == Some{Write(s, x, w)} : Maybe<&2, Nt.State>}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      %Equal.sym(Bool, Nt.Mem.has(x, pages), True{}, K.le.lt(x, Nat.mul(pages, Nt.Page.words()), in)) : {Nt.State.store.if(_ && Bool.not(Nat.is_eq(x, Nt.Flat.at())), x, w, m, gs, pages, max, oks) == Some{Nt.State{Nt.Wds.set(m, x, w), gs, pages, max, oks}} : Maybe<&2, Nt.State>}
      %Equal.sym(Bool, Nat.is_eq(x, Nt.Flat.at()), False{}, O.not.flat(x, two)) : {Nt.State.store.if(Bool.not(_), x, w, m, gs, pages, max, oks) == Some{Nt.State{Nt.Wds.set(m, x, w), gs, pages, max, oks}} : Maybe<&2, Nt.State>}
      {==}

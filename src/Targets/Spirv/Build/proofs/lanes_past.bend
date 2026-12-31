# A jump that gets no value for a watched frame
# =============================================
#
# Runs.past of lanes_jump_tasks.bend, from the words of the state (Task.words of lanes_now.bend). Before a jump the lane compares the word of the frames of the call c with the last word
# that it watches. When they differ, each entry stays, and it waits below the frame that may get a value. When they are the same, the lane forgets its last entry, and those before it
# wait below that one.
#
# Up: a frame that the lane noted is above the last entry and above those noted before. Noted.fine of lanes_now.bend does not say it, and without it Runs.past is false (Low, at the end).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/order.bend as O
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as T
import ./lanes_tasks.bend as S
import ./lanes_tasks_entries.bend as E
import ./lanes_now.bend as N
import ./lanes_jump_tasks.bend as J
import ./lanes_jump_fine.bend as F

def Words() -> Data:
  List<&2, Nt.Wd>

def Lists() -> Data:
  List<&2, P.Fs()>

# The last word
# -------------

# the last of the words from a on that point to xs is not w
def Apart(xs: Lists(), +m: Words(), +a: Nat, +w: Nt.Wd) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{_, Nil{}}:
      {Nt.Mem.get(m, a) == w : Nt.Wd} -> Empty
    case Con{_, Con{ys, rest}}:
      Apart(Con{ys, rest}, m, 1n+a, w)

# how many frames wait at the last one of xs; k: when there is none
def Last(xs: Lists(), k: Nat) -> Nat:
  match xs:
    case Nil{}:
      k
    case Con{fs, rest}:
      Last(rest, E.Len(fs))

def some(xs: Lists()) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def le.not(k: Nat, n: Nat, q: {Nat.is_eq(k, n) == False{} : Bool}, l: Gc.Le(k, n)) -> Gc.Le(1n+k, n):
  match k n:
    case 0n 0n:
      K.ft(Gc.Le(1n, 0n), q)
    case 0n 1n+(+b):
      K.le.of_zero(b)
    case 1n+(+a) 0n:
      K.ff(Gc.Le(2n+a, 0n), l)
    case 1n+(+a) 1n+(+b):
      le.not(a, b, q, l)

def less.if(b: Bool, +k: Nat, +n: Nat, +q: {Nat.is_eq(k, n) == b : Bool}, l: Gc.Le(k, n), no: {k == n : Nat} -> Empty) -> Gc.Le(1n+k, n):
  match b:
    case True{}:
      Empty.absurd(Gc.Le(1n+k, n), no(K.eq.nat(k, n, q)))
    case False{}:
      le.not(k, n, q, l)

def sub.same(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      sub.same(p)

# the word of all n frames is w itself
def down.all(+m: Words(), +a: Nat, +w: Nt.Wd, +k: Nat, +n: Nat, +e: {Nt.Mem.get(m, a) == N.Frame.down(Nat.sub(n, k), m, w) : Nt.Wd}, +q: {k == n : Nat}) -> {Nt.Mem.get(m, a) == w : Nt.Wd}:
  Equal.trans(Nt.Wd, Nt.Mem.get(m, a), N.Frame.down(Nat.sub(n, k), m, w), w, e,
    (%Equal.sym(Nat, k, n, q) : {N.Frame.down(Nat.sub(n, _), m, w) == w : Nt.Wd}; %Equal.sym(Nat, Nat.sub(n, n), 0n, sub.same(n)) : {N.Frame.down(_, m, w) == w : Nt.Wd}; {==}))

# the last watched frame is below the first one of the call
def last.less(xs: Lists(), +x: P.Fs(), +m: Words(), +y: T.Lay, +shown: List<&2, Gc.Spot>, +a: Nat, +w: Nt.Wd, +n: Nat, +k: Nat, h: N.Watched.at(Con{x, xs}, m, y, shown, a, w, n), no: Apart(Con{x, xs}, m, a, w)) -> Gc.Le(1n+Last(Con{x, xs}, k), n):
  match xs:
    case Nil{}:
      ((_, (l, +e)), _) = h
      less.if(Nat.is_eq(E.Len(x), n), E.Len(x), n, {==}, l, q => no(down.all(m, a, w, E.Len(x), n, e, q)))
    case Con{+z, +rest}:
      (_, g) = h
      last.less(rest, z, m, y, shown, 1n+a, w, n, E.Len(x), g, no)

# and it is one of them
def last.le(xs: Lists(), +x: P.Fs(), +m: Words(), +y: T.Lay, +shown: List<&2, Gc.Spot>, +a: Nat, +w: Nt.Wd, +n: Nat, +k: Nat, h: N.Watched.at(Con{x, xs}, m, y, shown, a, w, n)) -> Gc.Le(Last(Con{x, xs}, k), n):
  match xs:
    case Nil{}:
      ((_, (l, _)), _) = h
      l
    case Con{+z, +rest}:
      (_, g) = h
      last.le(rest, z, m, y, shown, 1n+a, w, n, E.Len(x), g)

# What the lane watches
# ---------------------

# each noted frame is above those before it, of which the last one has k frames with its own
def Up(xs: List<&2, T.Noted>, +k: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{T.Noted{_, +fs}, rest}:
      Gc.And(Gc.Le(k, E.Len(fs)), Up(rest, 1n+E.Len(fs)))

def Watched(+own: Maybe<&2, T.Own>, +es: J.Entries(), +xs: List<&2, T.Noted>) -> Lists():
  T.Watched.own(own, False{}, T.Watched.entries(es, T.Watched.noted(xs)))

def last.entries(es: J.Entries(), +rest: Lists(), +k: Nat) -> {Last(T.Watched.entries(es, rest), k) == Last(rest, J.Entries.deep(es, k)) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +more}:
      %Equal.sym(Nat, E.Len(T.Entry.watch(e)), T.Entry.depth(e), F.watch.len(e)) : {Last(T.Watched.entries(more, rest), _) == Last(rest, J.Entries.deep(more, T.Entry.depth(e))) : Nat}
      last.entries(more, rest, T.Entry.depth(e))

def last.own(own: Maybe<&2, T.Own>, +rest: Lists()) -> {Last(T.Watched.own(own, False{}, rest), 0n) == Last(rest, T.Own.depth(own)) : Nat}:
  match own:
    case None{}:
      {==}
    case Some{T.Own{+i, T.Offer{+f, +b}, +fs}}:
      {==}

def last.all(+own: Maybe<&2, T.Own>, +es: J.Entries(), +xs: List<&2, T.Noted>) -> {Last(Watched(own, es, xs), 0n) == Last(T.Watched.noted(xs), J.Entries.deep(es, T.Own.depth(own))) : Nat}:
  Equal.trans(Nat, Last(Watched(own, es, xs), 0n), Last(T.Watched.entries(es, T.Watched.noted(xs)), T.Own.depth(own)), Last(T.Watched.noted(xs), J.Entries.deep(es, T.Own.depth(own))),
    last.own(own, T.Watched.entries(es, T.Watched.noted(xs))), last.entries(es, T.Watched.noted(xs), T.Own.depth(own)))

def noted.above(xs: List<&2, T.Noted>, +k: Nat, up: Up(xs, k)) -> Gc.Le(k, Last(T.Watched.noted(xs), k)):
  match xs:
    case Nil{}:
      K.le.refl(k)
    case Con{T.Noted{+f, +fs}, +rest}:
      (+a, b) = up
      K.le.trans(k, 1n+E.Len(fs), Last(T.Watched.noted(rest), 1n+E.Len(fs)), K.le.trans(k, E.Len(fs), 1n+E.Len(fs), a, K.le.succ(E.Len(fs), E.Len(fs), K.le.refl(E.Len(fs)))), noted.above(rest, 1n+E.Len(fs), b))

# no entry is deeper than the last watched frame
def deep.last(+own: Maybe<&2, T.Own>, +es: J.Entries(), +xs: List<&2, T.Noted>, up: Up(xs, J.Entries.deep(es, T.Own.depth(own)))) -> Gc.Le(J.Entries.deep(es, T.Own.depth(own)), Last(Watched(own, es, xs), 0n)):
  %Equal.sym(Nat, Last(Watched(own, es, xs), 0n), Last(T.Watched.noted(xs), J.Entries.deep(es, T.Own.depth(own))), last.all(own, es, xs)) : Gc.Le(J.Entries.deep(es, T.Own.depth(own)), _)
  noted.above(xs, J.Entries.deep(es, T.Own.depth(own)), up)

# Runs.past
# ---------

def below(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), +more: J.Entries(), l: Gc.Le(1n+J.Entries.deep(es, T.Own.depth(own)), J.Len(T.Call.frames(c)))) -> J.Runs.past(bs, own, c, es, more):
  Inr{Inl{l}}

def none.past(js: P.Fs(), +ws: P.Fs(), +k: Nat, +z: {k == 0n : Nat}) -> Gc.Alt(Gc.Le(J.Len(js), J.Len(ws)), Gc.Le(1n+k, J.Len(js))):
  match js:
    case Nil{}:
      Inl{K.le.of_zero(J.Len(ws))}
    case Con{+f, +fs}:
      Inr{(%Equal.sym(Nat, k, 0n, z) : Gc.Le(1n+_, 1n+J.Len(fs)); K.le.of_zero(J.Len(fs)))}

def none.of(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), h: Gc.Alt(Gc.Le(J.Len(T.Call.frames(c)), J.Len(S.Call.rest(bs, c))), Gc.Le(1n+J.Entries.deep(es, T.Own.depth(own)), J.Len(T.Call.frames(c))))) -> J.Runs.past(bs, own, c, es, Nil{}):
  match h:
    case Inl{l}:
      Inl{l}
    case Inr{l}:
      Inr{Inl{l}}

def le.zero(k: Nat, l: Gc.Le(k, 0n)) -> {k == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      K.ff({1n+p == 0n : Nat}, l)

def stays.of(ws: Lists(), +bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), +m: Words(), +y: T.Lay, +shown: List<&2, Gc.Spot>, +a: Nat, +w: Nt.Wd, +d: Gc.Le(J.Entries.deep(es, T.Own.depth(own)), Last(ws, 0n)),
  h: N.Watched.at(ws, m, y, shown, a, w, J.Len(T.Call.frames(c))), no: Apart(ws, m, a, w)) -> J.Runs.past(bs, own, c, es, Nil{}):
  match ws:
    case Nil{}:
      none.of(bs, own, c, es, none.past(T.Call.frames(c), S.Call.rest(bs, c), J.Entries.deep(es, T.Own.depth(own)), le.zero(J.Entries.deep(es, T.Own.depth(own)), d)))
    case Con{+x, +rest}:
      below(bs, own, c, es, Nil{}, K.le.trans(1n+J.Entries.deep(es, T.Own.depth(own)), 1n+Last(Con{x, rest}, 0n), J.Len(T.Call.frames(c)), d, last.less(rest, x, m, y, shown, a, w, J.Len(T.Call.frames(c)), 0n, h, no)))

# FACT: the last watched word is not the word w of the frames of c. Then each entry stays
def stays(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), +xs: List<&2, T.Noted>, +m: Words(), +y: T.Lay, +shown: List<&2, Gc.Spot>, +a: Nat, +w: Nt.Wd, up: Up(xs, J.Entries.deep(es, T.Own.depth(own))),
  h: N.Watched.at(Watched(own, es, xs), m, y, shown, a, w, J.Len(T.Call.frames(c))), no: Apart(Watched(own, es, xs), m, a, w)) -> J.Runs.past(bs, own, c, es, Nil{}):
  stays.of(Watched(own, es, xs), bs, own, c, es, m, y, shown, a, w, deep.last(own, es, xs, up), h, no)

# The last entry goes away
# ------------------------

def noted.less(+xs: List<&2, T.Noted>, +z: T.Noted, +k: Nat, up: Up(Con{z, xs}, k)) -> Gc.Le(1n+k, Last(T.Watched.noted(Con{z, xs}), k)):
  match z:
    case T.Noted{+f, +fs}:
      (+a, b) = up
      K.le.trans(1n+k, 1n+E.Len(fs), Last(T.Watched.noted(xs), 1n+E.Len(fs)), a, noted.above(xs, 1n+E.Len(fs), b))

def some.le(ws: Lists(), +m: Words(), +y: T.Lay, +shown: List<&2, Gc.Spot>, +a: Nat, +w: Nt.Wd, +n: Nat, h: N.Watched.at(ws, m, y, shown, a, w, n)) -> Gc.Le(Last(ws, 0n), n):
  match ws:
    case Nil{}:
      K.le.of_zero(n)
    case Con{+x, +rest}:
      last.le(rest, x, m, y, shown, a, w, n, 0n, h)

# FACT: the lane forgets a frame that it noted: each entry stays
def forgets(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), +z: T.Noted, +xs: List<&2, T.Noted>, +m: Words(), +y: T.Lay, +shown: List<&2, Gc.Spot>, +a: Nat, +w: Nt.Wd, up: Up(Con{z, xs}, J.Entries.deep(es, T.Own.depth(own))),
  h: N.Watched.at(Watched(own, es, Con{z, xs}), m, y, shown, a, w, J.Len(T.Call.frames(c)))) -> J.Runs.past(bs, own, c, es, Nil{}):
  +k = J.Entries.deep(es, T.Own.depth(own))
  below(bs, own, c, es, Nil{}, K.le.trans(1n+k, Last(T.Watched.noted(Con{z, xs}), k), J.Len(T.Call.frames(c)), noted.less(xs, z, k, up),
    (%last.all(own, es, Con{z, xs}) : Gc.Le(_, J.Len(T.Call.frames(c))); some.le(Watched(own, es, Con{z, xs}), m, y, shown, a, w, J.Len(T.Call.frames(c)), h))))

def deep.snoc(es: J.Entries(), +e: T.Entry, +k: Nat) -> {J.Entries.deep(List.append(&2, T.Entry, es, [e]), k) == T.Entry.depth(e) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      deep.snoc(rest, e, T.Entry.depth(x))

def under.snoc(es: J.Entries(), +e: T.Entry, +k: Nat, +js: P.Fs(), h: F.Nest(List.append(&2, T.Entry, es, [e]), k, js)) -> Gc.Le(1n+J.Entries.deep(es, k), T.Entry.depth(e)):
  match es:
    case Nil{}:
      (+a, _) = h
      K.le.trans(1n+k, 1n+E.Len(T.Entry.under(e)), T.Entry.depth(e), a, E.under.depth(e))
    case Con{+x, +rest}:
      (_, (_, b)) = h
      under.snoc(rest, e, T.Entry.depth(x), js, b)

# FACT: the lane forgets its last entry e: those before it stay. Nest is from Entries.fine (nested of lanes_jump_fine.bend)
def pops(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), +e: T.Entry, +m: Words(), +y: T.Lay, +shown: List<&2, Gc.Spot>, +a: Nat, +w: Nt.Wd, nest: F.Nest(List.append(&2, T.Entry, es, [e]), T.Own.depth(own), T.Call.frames(c)),
  h: N.Watched.at(Watched(own, List.append(&2, T.Entry, es, [e]), Nil{}), m, y, shown, a, w, J.Len(T.Call.frames(c)))) -> J.Runs.past(bs, own, c, es, [e]):
  +k = T.Own.depth(own)
  +all = {List.append(&2, T.Entry, es, [e]) : J.Entries()}
  below(bs, own, c, es, [e], K.le.trans(1n+J.Entries.deep(es, k), T.Entry.depth(e), J.Len(T.Call.frames(c)), under.snoc(es, e, k, T.Call.frames(c), nest),
    (%deep.snoc(es, e, k) : Gc.Le(_, J.Len(T.Call.frames(c))); %last.all(own, all, Nil{}) : Gc.Le(_, J.Len(T.Call.frames(c))); some.le(Watched(own, all, Nil{}), m, y, shown, a, w, J.Len(T.Call.frames(c)), h))))

# From the state
# --------------

# what the state says of the watched words
def At(+own: Maybe<&2, T.Own>, +c: Ss.Call, +w: Nt.Wd, +es: J.Entries(), +xs: List<&2, T.Noted>, cs: T.Cells, +s: T.Space) -> Data:
  match cs:
    case T.Cells{+m, +shown, _, _}:
      N.Watched.at(Watched(own, es, xs), m, T.Space.lay(s), shown, T.Space.watch(s, 0n), w, J.Len(T.Call.frames(c)))

# FACT: for a call that does not enter the frame of the own work
def at(+own: Maybe<&2, T.Own>, +c: Ss.Call, +w: Nt.Wd, +es: J.Entries(), +xs: List<&2, T.Noted>, +ys: N.Halfs(), +v: Mm.Buffers, +two: Nat, cs: T.Cells, +s: T.Space, +no: {T.Call.is_own(own, c) == False{} : Bool}, h: N.Task.words(own, c, w, es, xs, ys, v, two, cs, s)) -> At(own, c, w, es, xs, cs, s):
  match cs:
    case T.Cells{+m, +shown, +p, +q}:
      (_, (_, (_, (_, (_, (_, a)))))) = h
      %no : N.Watched.at(T.Watched.own(own, _, T.Watched.entries(es, T.Watched.noted(xs))), m, T.Space.lay(s), shown, T.Space.watch(s, 0n), w, J.Len(T.Call.frames(c)))
      a

# The words of the machine
# ------------------------
#
# The lane compares the low halves only. Two words whose low halves differ are two words

def low.ptr(+n: Lr.Nums, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +w: Nt.Wd, +lo: U32, +hi: U32, +p: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +h: Lr.Is(n, w, lo, hi)) -> {lo == Lr.Lo(n, Cd.Wd.ref(Nt.Wd.ptr{t, d, a, o})) : U32}:
  Lr.whole.lo(n, Nt.Wd.ptr{t, d, a, o}, lo, hi, (%p : Lr.Is(n, _, lo, hi); h))

def same.word(+l: U32) -> {U32.is_eq(l, l) == True{} : Bool}:
  Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(l, l), EQ{}, O.u32.refl(l))

# FACT: w points to a cell, as the word of frames does
def low.apart(+n: Lr.Nums, +t: Nt.Cell, +d: Bool, +x: Nat, +o: Bool, +u: Nt.Wd, +w: Nt.Wd, +lo: U32, +hi: U32, +l: U32, +h: U32, +p: {w == Nt.Wd.ptr{t, d, x, o} : Nt.Wd}, +a: Lr.Is(n, u, lo, hi), +b: Lr.Is(n, w, l, h), +no: {U32.is_eq(l, lo) == False{} : Bool}, +q: {u == w : Nt.Wd}) -> Empty:
  +z = Lr.Lo(n, Cd.Wd.ref(Nt.Wd.ptr{t, d, x, o}))
  +e = {Equal.trans(U32, l, z, lo, low.ptr(n, t, d, x, o, w, l, h, p, b), Equal.sym(U32, lo, z, low.ptr(n, t, d, x, o, w, lo, hi, p, (%q : Lr.Is(n, _, lo, hi); a)))) : {l == lo : U32}}
  K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(l, lo), False{}, (%e : {True{} == U32.is_eq(l, _) : Bool}; Equal.sym(Bool, U32.is_eq(l, l), True{}, same.word(l))), no))

# Why Up is there
# ---------------
#
# The call gives a value to the frame F, which is on G. An entry is at F, and the lane noted G after it. Both are frames of the call, so Entries.fine and Noted.fine hold. The last watched
# frame is not the one of the call, so the lane forgets nothing, and the entry stays: but its frame goes away now.

def Low.f() -> Fl.Frame:
  Fl.Frame{Nt.Fn.rt{0n}, Fl.Val.nil{}}

def Low.call() -> Ss.Call:
  Ss.Call.block{Nt.Fn.rt{0n}, Fl.Way.frame{}, Fl.Val.con{Fl.Val.nil{}, Fl.Val.nil{}}, [Low.f()]}

def Low.blocks() -> T.Blocks():
  [Fl.Block{Nt.Fn.rt{0n}, Fl.Way.frame{}, 1n, Fl.Code.stuck{}}]

def Low.entry() -> T.Entry:
  T.Entry.closed{Low.f(), [Low.f()]}

def low.noted() -> N.Noted.fine([T.Noted{Low.f(), Nil{}}], Low.call()):
  (([Low.f()], {==}), Unit{})

def low.nest() -> F.Nest([Low.entry()], 0n, T.Call.frames(Low.call())):
  ({==}, ((Nil{}, {==}), Unit{}))

def low.up(up: Up([T.Noted{Low.f(), Nil{}}], J.Entries.deep([Low.entry()], 0n))) -> Empty:
  (a, _) = up
  K.ff(Empty, a)

def low.past(h: J.Runs.past(Low.blocks(), None{}, Low.call(), [Low.entry()], Nil{})) -> Empty:
  match h:
    case Inl{a}:
      K.ff(Empty, a)
    case Inr{Inl{a}}:
      K.ff(Empty, a)
    case Inr{Inr{a}}:
      a

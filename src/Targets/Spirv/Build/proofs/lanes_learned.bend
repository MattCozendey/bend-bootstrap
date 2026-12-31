# What the first lane has when it has walked down its stack: the memory
# =====================================================================
#
# The walk writes a pointer to each fork, from the top one on: the entry i is the fork with i forks below it, and only the first 24 are written (All.noted of ../../Machine/proofs/learn_walk.bend). Found is the list of these
# frames in the state. LEMMAS: the buffer with these writes has the words of the memory with them (words), and the list of the lane points to the frames of Found (watched).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/passes_step.bend as Ps
import ../../Machine/proofs/learn_step.bend as Lt
import ../../Machine/proofs/learn_walk.bend as Lk
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_watch.bend as Wa
import ./lanes_note_law.bend as Nl
import ./lanes_noted.bend as Ne
import ./lanes_told.bend as Td
import ./lanes_topped.bend as Td2
import ./lanes_stack.bend as Sk

# The entries
# -----------

def Low(+c: Nat) -> Bool:
  Nat.is_lt(c, 24n)

def Found.next(fork: Bool, low: Bool, +f: Fl.Frame, +fs: S.Frames(), xs: List<&2, S.Noted>) -> List<&2, S.Noted>:
  match fork low:
    case True{} True{}:
      List.append(&2, S.Noted, xs, [S.Noted{f, fs}])
    case _ _:
      xs

# the forks among fs, from the lowest one on
def Found(fs: S.Frames(), gs: Lt.Frames()) -> List<&2, S.Noted>:
  match fs gs:
    case Con{+f, +rest} Con{Lt.Frame{_, _, +fork}, +hs}:
      Found.next(fork, Low(Lt.Forks(hs)), f, rest, Found(rest, hs))
    case _ _:
      Nil{}

def Puts.next(fork: Bool, low: Bool, +a: Nat, +w: Nt.Wd, vs: List<&2, S.Put>) -> List<&2, S.Put>:
  match fork low:
    case True{} True{}:
      Con{S.Put{a, w}, vs}
    case _ _:
      vs

# what the walk writes, when the word w holds the frames in the memory m0
def Puts(gs: Lt.Frames(), +m0: H.Mem(), +b: Nat, +w: Nt.Wd) -> List<&2, S.Put>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{Lt.Frame{+p, _, +fork}, +hs}:
      Puts.next(fork, Low(Lt.Forks(hs)), Nl.Spot(b, Lt.Forks(hs)), w, Puts(hs, m0, b, Nt.Mem.get(m0, 1n+p)))

# Where it writes
# ---------------

# each one is an entry before the number k, and one of the 24
def Below(vs: List<&2, S.Put>, +b: Nat, +k: Nat) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{S.Put{+a, _}, rest}:
      Gc.And(Hp.Ex(Nat, c => Gc.And({a == Nl.Spot(b, c) : Nat}, Gc.And(Gc.Le(1n+c, k), Gc.Le(1n+c, 24n)))), Below(rest, b, k))

def below.more(vs: List<&2, S.Put>, +b: Nat, +k: Nat, h: Below(vs, b, k)) -> Below(vs, b, 1n+k):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{S.Put{_, _}, +rest} Tuple{Tuple{+c, Tuple{e, Tuple{+l, r}}}, more}:
      ((c, (e, (K.le.succ(1n+c, k, l), r))), below.more(rest, b, k, more))

def below.next(fork: Bool, low: Bool, +c: Nat, +b: Nat, +w: Nt.Wd, +vs: List<&2, S.Put>, +hs: Lt.Frames(), +p: Nat, +h: U32, +ec: {c == Lt.Forks(hs) : Nat}, +el: {Low(c) == low : Bool}, +i: Below(vs, b, Lt.Forks(hs))) -> Below(Puts.next(fork, low, Nl.Spot(b, c), w, vs), b, Lt.Forks(Con{Lt.Frame{p, h, fork}, hs})):
  match fork low:
    case True{} True{}:
      ((c, ({==}, ((%Equal.sym(Nat, c, Lt.Forks(hs), ec) : Gc.Le(1n+_, 1n+Lt.Forks(hs)); K.le.refl(1n+Lt.Forks(hs))), K.lt.le(c, 24n, el)))), below.more(vs, b, Lt.Forks(hs), i))
    case True{} False{}:
      below.more(vs, b, Lt.Forks(hs), i)
    case False{} True{}:
      i
    case False{} False{}:
      i

def below(gs: Lt.Frames(), +m0: H.Mem(), +b: Nat, +w: Nt.Wd) -> Below(Puts(gs, m0, b, w), b, Lt.Forks(gs)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Lt.Frame{+p, +h, +fork}, +hs}:
      below.next(fork, Low(Lt.Forks(hs)), Lt.Forks(hs), b, w, Puts(hs, m0, b, Nt.Mem.get(m0, 1n+p)), hs, p, h, {==}, {==}, below(hs, m0, b, Nt.Mem.get(m0, 1n+p)))

# a word before the entries, or from the entry k on, stays
def Past(+b: Nat, +k: Nat, +x: Nat) -> Data:
  Gc.Alt(Gc.Le(x, b), Gc.Alt(Gc.Le(Nl.Spot(b, k), x), Gc.Le(Nl.Spot(b, 24n), x)))

def past.ne(+b: Nat, +k: Nat, +x: Nat, +c: Nat, +lk: Gc.Le(1n+c, k), +lc: Gc.Le(1n+c, 24n), h: Past(b, k, x)) -> {Nat.is_eq(Nl.Spot(b, c), x) == False{} : Bool}:
  match h:
    case Inl{l}:
      Wa.ne.above(x, Nl.Spot(b, c), Li.le([b, c, x], [Li.Two{Li.E.v{2n}, Li.E.v{0n}}], Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, (l, Unit{}), {==}))
    case Inr{Inl{l}}:
      K.lt.ne(Nl.Spot(b, c), x, K.le.lt(Nl.Spot(b, c), x, Li.le([b, c, x, k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{3n}}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{3n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}, (l, (lk, Unit{})), {==})))
    case Inr{Inr{l}}:
      K.lt.ne(Nl.Spot(b, c), x, K.le.lt(Nl.Spot(b, c), x, Li.le([b, c, x], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{24n}}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}, (l, (lc, Unit{})), {==})))

def misses(vs: List<&2, S.Put>, +b: Nat, +k: Nat, +x: Nat, h: Below(vs, b, k), +g: Past(b, k, x)) -> Wa.Miss(vs, x):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{S.Put{+a, _}, +rest} Tuple{Tuple{+c, Tuple{e, Tuple{+lk, +lc}}}, more}:
      ((%Equal.sym(Nat, a, Nl.Spot(b, c), e) : {Nat.is_eq(_, x) == False{} : Bool}; past.ne(b, k, x, c, lk, lc, g)), misses(rest, b, k, x, more, g))

def Area(+b: Nat) -> H.Spots():
  [Gc.Spot{b, 960n}]

def in.area(vs: List<&2, S.Put>, +b: Nat, +k: Nat, h: Below(vs, b, k)) -> S.Puts.in(vs, Area(b)):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{S.Put{+a, _}, +rest} Tuple{Tuple{+c, Tuple{e, Tuple{_, +lc}}}, more}:
      ((%Equal.sym(Nat, a, Nl.Spot(b, c), e) : S.In(Area(b), _, 1n);
          Inl{(Li.le([b, c], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}), Li.le([b, c], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, (lc, Unit{}), {==}))}),
        in.area(rest, b, k, more))

# The words
# ---------

def slot.at(+b: Nat, +c: Nat) -> {Ls.At(Nl.Spot(b, c)) == Gr.U(Lt.Slot(Sk.Slots(b), c)) : U32}:
  +e = {Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}} : Li.E}
  +q = {(%Li.ev.ex(e, [b, c]) : {_ == Lt.Slot(Sk.Slots(b), c) : Nat}; Li.lineq([b, c], Li.E.ex(e), Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, {==})) : {Nat.double(Nl.Spot(b, c)) == Lt.Slot(Sk.Slots(b), c) : Nat}}
  Equal.trans(U32, Ls.At(Nl.Spot(b, c)), Gr.U(Nat.double(Nl.Spot(b, c))), Gr.U(Lt.Slot(Sk.Slots(b), c)), Ls.at.u(Nl.Spot(b, c)), Equal.cong(Nat, U32, z => Gr.U(z), Nat.double(Nl.Spot(b, c)), Lt.Slot(Sk.Slots(b), c), q))

def inc.at(+x: Nat) -> {U32.add(Gr.U(x), 1) == Gr.U(1n+x) : U32}:
  Gr.eq([x], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{1}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, {==})

# the write of the walk is that of Note
def write.same(+b: Nat, +c: Nat, +l: U32, +h: U32, +v: Mm.Buffers) -> {St.After(Ne.Cs(b, c, l, h), v) == Lt.Noted(Sk.Slots(b), c, l, h, v) : Mm.Buffers}:
  +x = Lt.Slot(Sk.Slots(b), c)
  %Equal.sym(U32, Ls.At(Nl.Spot(b, c)), Gr.U(x), slot.at(b, c)) : {St.Do(St.Do(v, 1, _, l), 1, U32.add(_, 1), h) == Lt.Noted(Sk.Slots(b), c, l, h, v) : Mm.Buffers}
  %Equal.sym(U32, U32.add(Gr.U(x), 1), Gr.U(1n+x), inc.at(x)) : {St.Do(St.Do(v, 1, Gr.U(x), l), 1, _, h) == Lt.Noted(Sk.Slots(b), c, l, h, v) : Mm.Buffers}
  {==}

# the buffer v has the words of m, as many as before, and the words of control stay
def Fine(+n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +q: Nat, +v0: Mm.Buffers, +v: Mm.Buffers) -> Data:
  K.P2(Lw.Words(m, n, ms, v, 1, 0n), K.P2(Wa.Pages(v, q), Wa.Same0(v0, v)))

# the memory after one of the writes
def Step(fork: Bool, low: Bool, +a: Nat, +w: Nt.Wd, +m: H.Mem()) -> H.Mem():
  match fork low:
    case True{} True{}:
      Nt.Wds.set(m, a, w)
    case _ _:
      m

def on.next(fork: Bool, low: Bool, +a: Nat, +w: Nt.Wd, +vs: List<&2, S.Put>, +m: H.Mem()) -> {S.Puts.on(Puts.next(fork, low, a, w, vs), m) == S.Puts.on(vs, Step(fork, low, a, w, m)) : H.Mem()}:
  match fork low:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def fine.put(+n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +b: Nat, +c: Nat, +q: Nat, +w: Nt.Wd, +p: Nat, +h: U32, +v0: Mm.Buffers, +v: Mm.Buffers, +fq: Wa.Fits16(q), +le: Nl.Long(b, q), +hw: Lw.Is(n, ms, w, Lt.Byte(p), h), +hc: Gc.Le(1n+c, 24n), g: Fine(n, ms, m, q, v0, v)) ->
  Fine(n, ms, Nt.Wds.set(m, Nl.Spot(b, c), w), q, v0, Lt.Noted(Sk.Slots(b), c, Lt.Byte(p), h, v)):
  (+x, (+pg, +e0)) = g
  +cs = {Ne.Cs(b, c, Lt.Byte(p), h) : St.Stores()}
  +t = {Ne.slots(v, b, c, q, hc, le, fq, pg, Lt.Byte(p), h) : St.There(cs, v)}
  %write.same(b, c, Lt.Byte(p), h, v) : Fine(n, ms, Nt.Wds.set(m, Nl.Spot(b, c), w), q, v0, _)
  (Ne.words(m, n, ms, v, b, c, q, Lt.Byte(p), h, w, hc, le, fq, pg, hw, x, t), (Td.pages(cs, v, q, t, pg), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(St.After(cs, v), 0), Mm.Buffers.at(v, 0), Mm.Buffers.at(v0, 0), Wa.same0(cs, v, t, {==}), e0)))

def fine.next(fork: Bool, low: Bool, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +b: Nat, +c: Nat, +q: Nat, +w: Nt.Wd, +p: Nat, +h: U32, +v0: Mm.Buffers, +v: Mm.Buffers, +fq: Wa.Fits16(q), +le: Nl.Long(b, q), +hw: Lw.Is(n, ms, w, Lt.Byte(p), h), +el: {Low(c) == low : Bool}, +g: Fine(n, ms, m, q, v0, v)) ->
  Fine(n, ms, Step(fork, low, Nl.Spot(b, c), w, m), q, v0, Lk.Next.noted(fork, Sk.Slots(b), c, p, h, v)):
  match fork low:
    case True{} True{}:
      %Equal.sym(Bool, Low(c), True{}, el) : Fine(n, ms, Nt.Wds.set(m, Nl.Spot(b, c), w), q, v0, Lk.Note(_, Sk.Slots(b), c, p, h, v))
      fine.put(n, ms, m, b, c, q, w, p, h, v0, v, fq, le, hw, K.lt.le(c, 24n, el), g)
    case True{} False{}:
      %Equal.sym(Bool, Low(c), False{}, el) : Fine(n, ms, m, q, v0, Lk.Note(_, Sk.Slots(b), c, p, h, v))
      g
    case False{} True{}:
      g
    case False{} False{}:
      g

# LEMMA: all writes of the walk
def words(fs: S.Frames(), gs: Lt.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m0: H.Mem(), +y: S.Lay, +shown: H.Spots(), +m: H.Mem(), +b: Nat, +q: Nat, +w: Nt.Wd, +v0: Mm.Buffers, +v: Mm.Buffers, +fq: Wa.Fits16(q), +le: Nl.Long(b, q), fo: Sk.Follows(fs, gs, n, ms, m0, y, shown, w), +g: Fine(n, ms, m, q, v0, v)) ->
  Fine(n, ms, S.Puts.on(Puts(gs, m0, b, w), m), q, v0, Lk.All.noted(gs, Sk.Slots(b), v)):
  match fs gs fo:
    case Nil{} Nil{} _:
      g
    case Con{+f, +rest} Con{Lt.Frame{+p, +h, +fork}, +hs} Tuple{_, Tuple{+hw, more}}:
      +c = Lt.Forks(hs)
      +vs = Puts(hs, m0, b, Nt.Mem.get(m0, 1n+p))
      %Equal.sym(H.Mem(), S.Puts.on(Puts.next(fork, Low(c), Nl.Spot(b, c), w, vs), m), S.Puts.on(vs, Step(fork, Low(c), Nl.Spot(b, c), w, m)), on.next(fork, Low(c), Nl.Spot(b, c), w, vs, m)) : Fine(n, ms, _, q, v0, Lk.All.noted(Con{Lt.Frame{p, h, fork}, hs}, Sk.Slots(b), v))
      words(rest, hs, n, ms, m0, y, shown, Step(fork, Low(c), Nl.Spot(b, c), w, m), b, q, Nt.Mem.get(m0, 1n+p), v0, Lk.Next.noted(fork, Sk.Slots(b), c, p, h, v), fq, le, more, fine.next(fork, Low(c), n, ms, m, b, c, q, w, p, h, v0, v, fq, le, hw, {==}, g))
    case Nil{} Con{_, _} x:
      Empty.absurd(Fine(n, ms, S.Puts.on(Puts(gs, m0, b, w), m), q, v0, Lk.All.noted(gs, Sk.Slots(b), v)), x)
    case Con{_, _} Nil{} x:
      Empty.absurd(Fine(n, ms, S.Puts.on(Puts(gs, m0, b, w), m), q, v0, Lk.All.noted(gs, Sk.Slots(b), v)), x)

# How many there are
# ------------------

def app.len(xs: List<&2, S.Noted>, +x: S.Noted) -> {List.length(&2, S.Noted, List.append(&2, S.Noted, xs, [x])) == 1n+List.length(&2, S.Noted, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, S.Noted, List.append(&2, S.Noted, rest, [x])), 1n+List.length(&2, S.Noted, rest), app.len(rest, x))

def few.low(+c: Nat, +e: {Low(c) == True{} : Bool}) -> {Lk.Few(c) == c : Nat}:
  %Equal.sym(Bool, Low(c), True{}, e) : {Bool.pick(Nat, _, c, 24n) == c : Nat}
  {==}

def few.high(+c: Nat, +e: {Low(c) == False{} : Bool}) -> {Lk.Few(c) == 24n : Nat}:
  %Equal.sym(Bool, Low(c), False{}, e) : {Bool.pick(Nat, _, c, 24n) == 24n : Nat}
  {==}

# one more, but not over 24
def few.more(b: Bool, +c: Nat, +h: Gc.Le(1n+c, 24n), +e: {Low(1n+c) == b : Bool}) -> {Lk.Few(1n+c) == 1n+c : Nat}:
  match b:
    case True{}:
      few.low(1n+c, e)
    case False{}:
      Equal.trans(Nat, Lk.Few(1n+c), 24n, 1n+c, few.high(1n+c, e), Equal.sym(Nat, 1n+c, 24n, Li.le.eq(1n+c, 24n, h, K.lt.not(1n+c, 24n, e))))

def high.more(+c: Nat, +e: {Low(c) == False{} : Bool}) -> {Low(1n+c) == False{} : Bool}:
  Uw.lt.no(1n+c, 24n, K.le.succ(24n, c, K.lt.not(c, 24n, e)))

def len.next(fork: Bool, low: Bool, +c: Nat, +f: Fl.Frame, +fs: S.Frames(), +xs: List<&2, S.Noted>, +hs: Lt.Frames(), +p: Nat, +h: U32, +ec: {Lt.Forks(hs) == c : Nat}, +el: {Low(c) == low : Bool}, +i: {List.length(&2, S.Noted, xs) == Lk.Few(c) : Nat}) ->
  {List.length(&2, S.Noted, Found.next(fork, low, f, fs, xs)) == Lk.Few(Lt.Forks(Con{Lt.Frame{p, h, fork}, hs})) : Nat}:
  match fork low:
    case True{} True{}:
      +hc = {K.lt.le(c, 24n, el) : Gc.Le(1n+c, 24n)}
      %Equal.sym(Nat, Lt.Forks(hs), c, ec) : {List.length(&2, S.Noted, List.append(&2, S.Noted, xs, [S.Noted{f, fs}])) == Lk.Few(1n+_) : Nat}
      Equal.trans(Nat, List.length(&2, S.Noted, List.append(&2, S.Noted, xs, [S.Noted{f, fs}])), 1n+List.length(&2, S.Noted, xs), Lk.Few(1n+c), app.len(xs, S.Noted{f, fs}),
        Equal.trans(Nat, 1n+List.length(&2, S.Noted, xs), 1n+c, Lk.Few(1n+c), Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, S.Noted, xs), c, Equal.trans(Nat, List.length(&2, S.Noted, xs), Lk.Few(c), c, i, few.low(c, el))), Equal.sym(Nat, Lk.Few(1n+c), 1n+c, few.more(Low(1n+c), c, hc, {==}))))
    case True{} False{}:
      %Equal.sym(Nat, Lt.Forks(hs), c, ec) : {List.length(&2, S.Noted, xs) == Lk.Few(1n+_) : Nat}
      Equal.trans(Nat, List.length(&2, S.Noted, xs), Lk.Few(c), Lk.Few(1n+c), i, Equal.trans(Nat, Lk.Few(c), 24n, Lk.Few(1n+c), few.high(c, el), Equal.sym(Nat, Lk.Few(1n+c), 24n, few.high(1n+c, high.more(c, el)))))
    case False{} True{}:
      %Equal.sym(Nat, Lt.Forks(hs), c, ec) : {List.length(&2, S.Noted, xs) == Lk.Few(_) : Nat}
      i
    case False{} False{}:
      %Equal.sym(Nat, Lt.Forks(hs), c, ec) : {List.length(&2, S.Noted, xs) == Lk.Few(_) : Nat}
      i

# LEMMA
def found.len(fs: S.Frames(), gs: Lt.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m0: H.Mem(), +y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, fo: Sk.Follows(fs, gs, n, ms, m0, y, shown, w)) -> {List.length(&2, S.Noted, Found(fs, gs)) == Lk.Few(Lt.Forks(gs)) : Nat}:
  match fs gs fo:
    case Nil{} Nil{} _:
      {==}
    case Con{+f, +rest} Con{Lt.Frame{+p, +h, +fork}, +hs} Tuple{_, Tuple{_, more}}:
      len.next(fork, Low(Lt.Forks(hs)), Lt.Forks(hs), f, rest, Found(rest, hs), hs, p, h, {==}, {==}, found.len(rest, hs, n, ms, m0, y, shown, Nt.Mem.get(m0, 1n+p), more))
    case Nil{} Con{_, _} x:
      Empty.absurd({List.length(&2, S.Noted, Found(fs, gs)) == Lk.Few(Lt.Forks(gs)) : Nat}, x)
    case Con{_, _} Nil{} x:
      Empty.absurd({List.length(&2, S.Noted, Found(fs, gs)) == Lk.Few(Lt.Forks(gs)) : Nat}, x)

# What the lane watches
# ---------------------

def Seen(+xs: List<&2, S.Noted>, +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +b: Nat) -> Data:
  S.Watched.at(S.Watched.noted(xs), m, y, shown, Nl.Spot(b, 0n))

def seen.next(fork: Bool, low: Bool, +c: Nat, +f: Fl.Frame, +fs: S.Frames(), +xs: List<&2, S.Noted>, +ex: {List.length(&2, S.Noted, xs) == Lk.Few(c) : Nat}, +m1: H.Mem(), +mf: H.Mem(), +y: S.Lay, +shown: H.Spots(), +b: Nat, +w: Nt.Wd, +vs: List<&2, S.Put>, +be: Below(vs, b, c), +el: {Low(c) == low : Bool}, +em: {mf == S.Puts.on(vs, Step(fork, low, Nl.Spot(b, c), w, m1)) : H.Mem()},
  +hh: S.Holds(mf, y, shown, Re.Frames.tree(Con{f, fs}), w), +i: Seen(xs, mf, y, shown, b)) -> Seen(Found.next(fork, low, f, fs, xs), mf, y, shown, b):
  match fork low:
    case True{} True{}:
      +a = Nl.Spot(b, c)
      +m2 = Nt.Wds.set(m1, a, w)
      +g = {Equal.trans(Nt.Wd, Nt.Mem.get(mf, a), Nt.Mem.get(S.Puts.on(vs, m2), a), w, Equal.cong(H.Mem(), Nt.Wd, z => Nt.Mem.get(z, a), mf, S.Puts.on(vs, m2), em),
        Equal.trans(Nt.Wd, Nt.Mem.get(S.Puts.on(vs, m2), a), Nt.Mem.get(m2, a), w, Wa.get.other(vs, m2, a, misses(vs, b, c, a, be, Inr{Inl{K.le.refl(a)}})), M.get.same(m1, a, w))) : {Nt.Mem.get(mf, a) == w : Nt.Wd}}
      +len = List.length(&2, S.Frames(), S.Watched.noted(xs))
      +en = {Equal.trans(Nat, len, List.length(&2, S.Noted, xs), c, Nl.noted.len(xs), Equal.trans(Nat, List.length(&2, S.Noted, xs), Lk.Few(c), c, ex, few.low(c, el))) : {len == c : Nat}}
      %Equal.sym(List<&2, S.Frames()>, S.Watched.noted(List.append(&2, S.Noted, xs, [S.Noted{f, fs}])), List.append(&2, S.Frames(), S.Watched.noted(xs), [Con{f, fs}]), Nl.noted.app(xs, f, fs)) : S.Watched.at(_, mf, y, shown, Nl.Spot(b, 0n))
      Wa.more(S.Watched.noted(xs), Con{f, fs}, mf, y, shown, Nl.Spot(b, 0n), i, (%Equal.sym(Nat, len, c, en) : S.Holds(mf, y, shown, Re.Frames.tree(Con{f, fs}), Nt.Mem.get(mf, Nat.add(_, Nl.Spot(b, 0n))));
        %Equal.sym(Nat, Nat.add(c, Nl.Spot(b, 0n)), a, Li.eq([b, c], Nil{}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}, {==})) : S.Holds(mf, y, shown, Re.Frames.tree(Con{f, fs}), Nt.Mem.get(mf, _));
        %Equal.sym(Nt.Wd, Nt.Mem.get(mf, a), w, g) : S.Holds(mf, y, shown, Re.Frames.tree(Con{f, fs}), _); hh))
    case True{} False{}:
      i
    case False{} True{}:
      i
    case False{} False{}:
      i

# LEMMA: mf is the memory after all writes
def seen(fs: S.Frames(), gs: Lt.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m0: H.Mem(), +y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, fo: Sk.Follows(fs, gs, n, ms, m0, y, shown, w), +m: H.Mem(), +mf: H.Mem(), +b: Nat, +em: {mf == S.Puts.on(Puts(gs, m0, b, w), m) : H.Mem()}, +k: H.Keeps(m0, y, shown, mf, y, shown), +g: Ah.Grows(m0, mf)) -> Seen(Found(fs, gs), mf, y, shown, b):
  match fs gs fo em:
    case Nil{} Nil{} _ _:
      Unit{}
    case Con{+f, +rest} Con{Lt.Frame{+p, +h, +fork}, +hs} Tuple{Tuple{hh, _}, Tuple{_, +more}} e0:
      +c = Lt.Forks(hs)
      +w1 = Nt.Mem.get(m0, 1n+p)
      +vs = Puts(hs, m0, b, w1)
      +m1 = Step(fork, Low(c), Nl.Spot(b, c), w, m)
      +e1 = {Equal.trans(H.Mem(), mf, S.Puts.on(Puts.next(fork, Low(c), Nl.Spot(b, c), w, vs), m), S.Puts.on(vs, m1), e0, on.next(fork, Low(c), Nl.Spot(b, c), w, vs, m)) : {mf == S.Puts.on(vs, m1) : H.Mem()}}
      seen.next(fork, Low(c), c, f, rest, Found(rest, hs), found.len(rest, hs, n, ms, m0, y, shown, w1, more), m, mf, y, shown, b, w, vs, below(hs, m0, b, w1), {==}, e1, H.keep(m0, y, shown, mf, y, shown, Re.Frames.tree(Con{f, rest}), w, k, g, hh),
        seen(rest, hs, n, ms, m0, y, shown, w1, more, m1, mf, b, e1, k, g))
    case Nil{} Con{_, _} x _:
      Empty.absurd(Seen(Found(fs, gs), mf, y, shown, b), x)
    case Con{_, _} Nil{} x _:
      Empty.absurd(Seen(Found(fs, gs), mf, y, shown, b), x)

# The rest of the memory
# ----------------------

def grows(+gs: Lt.Frames(), +m: H.Mem(), +b: Nat, +w: Nt.Wd, +hb: Gc.Le(64n, b)) -> Ah.Grows(m, S.Puts.on(Puts(gs, m, b, w), m)):
  Inl{Wa.get.other(Puts(gs, m, b, w), m, Nt.Flat.at(), misses(Puts(gs, m, b, w), b, Lt.Forks(gs), Nt.Flat.at(), below(gs, m, b, w), Inl{K.le.trans(Nt.Flat.at(), 64n, b, {==}, hb)}))}

# the two words of the list that Top writes
def count.stays(+gs: Lt.Frames(), +m: H.Mem(), +b: Nat, +w: Nt.Wd) -> {Nt.Mem.get(S.Puts.on(Puts(gs, m, b, w), m), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  Wa.get.other(Puts(gs, m, b, w), m, b, misses(Puts(gs, m, b, w), b, Lt.Forks(gs), b, below(gs, m, b, w), Inl{K.le.refl(b)}))

def late.stays(+gs: Lt.Frames(), +m: H.Mem(), +b: Nat, +w: Nt.Wd) -> {Nt.Mem.get(S.Puts.on(Puts(gs, m, b, w), m), Td2.Late(b)) == Nt.Mem.get(m, Td2.Late(b)) : Nt.Wd}:
  Wa.get.other(Puts(gs, m, b, w), m, Td2.Late(b), misses(Puts(gs, m, b, w), b, Lt.Forks(gs), Td2.Late(b), below(gs, m, b, w),
    Inr{Inr{Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{24n}}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, Unit{}, {==})}}))

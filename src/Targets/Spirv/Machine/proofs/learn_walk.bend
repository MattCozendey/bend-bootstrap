# The first lane walks down its stack: all frames
# ===============================================
#
# Walks says what holds between two steps. Steps that count the forks, from the top frame on, end with their number total in KF. Steps that note them end with the least of total and 24 entries, and with the memory
# All.noted: the entry i is the fork that has i forks below it. LEMMAS: step, steps.

import Base
import ../../../../Shared/proofs/u32.bend as Us
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order.bend as Or
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./floats/numbers.bend as Fn
import ./floats/mul.bend as Fm
import ./operand.bend as O
import ./words.bend as Wo
import ./writes.bend as W
import ./stores.bend as St
import ./lets.bend as Le
import ./passes_step.bend as Ps
import ./passes_count.bend as Pc
import ./park_words.bend as Pw
import ./park_pass.bend as Pp
import ./passes_code.bend as P
import ./park_kept.bend as Pt
import ./park_twin.bend as Tw
import ./park_rows.bend as Pr
import ./park_out.bend as Po
import ./park_back.bend as Bk
import ./park_round.bend as Ro
import ./sure.bend as Su
import ./park_show.bend as Sw
import ./park_turn.bend as Tu
import ./park_among.bend as Am
import ./learn_step.bend as Ls

def Vals() -> Data:
  List<&2, U32>

def MU() -> Data:
  Maybe<&2, U32>

# as many entries as there can be
def Few(+x: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(x, 24n), x, 24n)

# the fork that has c forks below it
def Note(low: Bool, +r: Nat, +c: Nat, +p: Nat, +h: U32, +v: Mm.Buffers) -> Mm.Buffers:
  match low:
    case True{}:
      Ls.Noted(r, c, Ls.Byte(p), h, v)
    case False{}:
      v

def Next.noted(fork: Bool, +r: Nat, +c: Nat, +p: Nat, +h: U32, +v: Mm.Buffers) -> Mm.Buffers:
  match fork:
    case True{}:
      Note(Nat.is_lt(c, 24n), r, c, p, h, v)
    case False{}:
      v

# all forks of these frames, from the top one on
def All.noted(fs: Ls.Frames(), +r: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  match fs:
    case Nil{}:
      v
    case Con{Ls.Frame{p, h, fork}, +rest}:
      All.noted(rest, r, Next.noted(fork, r, Ls.Forks(rest), p, h, v))

# The numbers between two steps
# -----------------------------

# c: KF; e: the entries; total: the forks of all frames; w: the memory at the end
def Numbers(noting: Bool, +fs: Ls.Frames(), +total: Nat, +r: Nat, +w: Mm.Buffers, +c: Nat, +e: Nat, +v: Mm.Buffers) -> Data:
  match noting:
    case True{}:
      K.P2(K.P2({c == Ls.Forks(fs) : Nat}, {Nat.add(e, Few(Ls.Forks(fs))) == Few(total) : Nat}), {All.noted(fs, r, v) == w : Mm.Buffers})
    case False{}:
      K.P2(K.P2({Nat.add(c, Ls.Forks(fs)) == total : Nat}, {e == 0n : Nat}), {v == w : Mm.Buffers})

def Walks(+noting: Bool, +us: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +fs: Ls.Frames(), +vs: Vals(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, cl => Sigma<&2, &2, U32, ch => Sigma<&2, &2, Nat, c => Sigma<&2, &2, Nat, e => K.P2(K.P2(Ls.Walking(us, vs, cl, ch, noting, c, e), Ls.Stack(fs, cl, ch, r, v)), K.P2(K.P2(Ls.Ground(b, r, v), Li.Le(Ls.Forks(fs), total)), Numbers(noting, fs, total, r, w, c, e, v)))>>>>

def Tail(fs: Ls.Frames()) -> Ls.Frames():
  match fs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# a code goes one frame down
def Goes(+q: Sh.Code, +n: U32, +noting: Bool, +us: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +fs: Ls.Frames(), +vs: Vals(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Vals(), ws => Sigma<&2, &2, Mm.Buffers, d => K.P2({Me.Code.run(q, n, 0, 0, vs, v) == Some{Me.St{ws, d}} : Maybe<&2, Me.St>}, Walks(noting, us, b, r, total, w, fs, ws, d))>>

# The memory after a mark
# -----------------------

def Clear(+r: Nat, +p: Nat) -> Data:
  Either<&2, &2, Li.Le(Nat.add(Pw.Note0(p), 4n), r), Li.Le(Nat.add(r, 48n), Pw.Note0(p))>

def memory.word(noting: Bool, fork: Bool, low: Bool, +b: Nat, +r: Nat, +c: Nat, +cl: U32, +ch: U32, +v: Mm.Buffers, +g: Ls.Ground(b, r, v), +el: {Nat.is_lt(Nat.sub(c, 1n), 24n) == low : Bool}, +p: Nat, +i: Nat, +li: Li.Le(1n+i, 4n), +fp: Pc.Fits(Nat.add(Pw.Note0(p), 4n)), +a: Clear(r, p)) ->
  {Me.Read(Ls.Memory(noting, fork, low, r, c, cl, ch, v), 1, Ls.At(p, i)) == Me.Read(v, 1, Ls.At(p, i)) : MU()}:
  match noting fork low:
    case False{} _ _:
      {==}
    case True{} False{} _:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      Ls.noted.word(b, r, Nat.sub(c, 1n), cl, ch, v, g, K.lt.le(Nat.sub(c, 1n), 24n, el), p, i, li, fp, a)

def memory.ground(noting: Bool, fork: Bool, low: Bool, +b: Nat, +r: Nat, +c: Nat, +cl: U32, +ch: U32, +v: Mm.Buffers, +g: Ls.Ground(b, r, v), +el: {Nat.is_lt(Nat.sub(c, 1n), 24n) == low : Bool}) -> Ls.Ground(b, r, Ls.Memory(noting, fork, low, r, c, cl, ch, v)):
  match noting fork low:
    case False{} _ _:
      g
    case True{} False{} _:
      g
    case True{} True{} False{}:
      g
    case True{} True{} True{}:
      Ls.ground.noted(b, r, Nat.sub(c, 1n), cl, ch, v, g, K.lt.le(Nat.sub(c, 1n), 24n, el))

# After: the memory after the mark of a frame
def After(+noting: Bool, +fork: Bool, +r: Nat, +c: Nat, +cl: U32, +ch: U32, +v: Mm.Buffers) -> Mm.Buffers:
  Ls.Memory(noting, fork, Nat.is_lt(Nat.sub(c, 1n), 24n), r, c, cl, ch, v)

def after.word(+noting: Bool, +fork: Bool, +b: Nat, +r: Nat, +c: Nat, +cl: U32, +ch: U32, +v: Mm.Buffers, +g: Ls.Ground(b, r, v), +p: Nat, +i: Nat, +li: Li.Le(1n+i, 4n), +fp: Pc.Fits(Nat.add(Pw.Note0(p), 4n)), +a: Clear(r, p), +x: U32, h: {Me.Read(v, 1, Ls.At(p, i)) == Some{x} : MU()}) -> {Me.Read(After(noting, fork, r, c, cl, ch, v), 1, Ls.At(p, i)) == Some{x} : MU()}:
  Equal.trans(MU(), Me.Read(After(noting, fork, r, c, cl, ch, v), 1, Ls.At(p, i)), Me.Read(v, 1, Ls.At(p, i)), Some{x}, memory.word(noting, fork, Nat.is_lt(Nat.sub(c, 1n), 24n), b, r, c, cl, ch, v, g, {==}, p, i, li, fp, a), h)

def after.reads(+noting: Bool, +fork: Bool, +b: Nat, +r: Nat, +c: Nat, +cl: U32, +ch: U32, +v: Mm.Buffers, +g: Ls.Ground(b, r, v), +p: Nat, +q: Bool, +l: U32, +k: U32, +fp: Pc.Fits(Nat.add(Pw.Note0(p), 4n)), +a: Clear(r, p), h: Ls.Reads(p, q, l, k, v)) -> Ls.Reads(p, q, l, k, After(noting, fork, r, c, cl, ch, v)):
  ((+f, (e1, z)), (e2, e3)) = h
  ((f, (after.word(noting, fork, b, r, c, cl, ch, v, g, p, 1n, {==}, fp, a, f, e1), z)), (after.word(noting, fork, b, r, c, cl, ch, v, g, p, 2n, {==}, fp, a, l, e2), after.word(noting, fork, b, r, c, cl, ch, v, g, p, 3n, {==}, fp, a, k, e3)))

# the frames stay
def after.stack(fs: Ls.Frames(), +noting: Bool, +fork: Bool, +b: Nat, +r: Nat, +c: Nat, +cl: U32, +ch: U32, +v: Mm.Buffers, +g: Ls.Ground(b, r, v), +l: U32, +k: U32, h: Ls.Stack(fs, l, k, r, v)) -> Ls.Stack(fs, l, k, r, After(noting, fork, r, c, cl, ch, v)):
  match fs h:
    case Nil{} _:
      h
    case Con{Ls.Frame{+p, +w, +q}, +rest} Tuple{x, Tuple{Tuple{Tuple{+f1, +f2}, +a}, Tuple{+l2, Tuple{+k2, Tuple{rs, more}}}}}:
      (x, (((f1, f2), a), (l2, (k2, (after.reads(noting, fork, b, r, c, cl, ch, v, g, p, q, l2, k2, f2, a, rs), after.stack(rest, noting, fork, b, r, c, cl, ch, v, g, l2, k2, more))))))

# The numbers after a step
# ------------------------

def few.up(q: Bool, +x: Nat, +e: Nat, +le: Li.Le(1n+x, 24n), +eq: {Nat.is_lt(1n+x, 24n) == q : Bool}) -> {Nat.add(1n+e, x) == Nat.add(e, Bool.pick(Nat, q, 1n+x, 24n)) : Nat}:
  match q:
    case True{}:
      Equal.sym(Nat, Nat.add(e, 1n+x), 1n+Nat.add(e, x), K.add.succ(e, x))
    case False{}:
      %Li.le.eq(1n+x, 24n, le, K.lt.not(1n+x, 24n, eq)) : {Nat.add(1n+e, x) == Nat.add(e, _) : Nat}
      Equal.sym(Nat, Nat.add(e, 1n+x), 1n+Nat.add(e, x), K.add.succ(e, x))

def no.if(q: Bool, +x: Nat, +eq: {Nat.is_lt(1n+x, 24n) == q : Bool}, h: Li.Le(24n, x)) -> {q == False{} : Bool}:
  match q:
    case True{}:
      +bad = {Li.lin([x], [Li.Hy{1n, Li.Ex.k{24n}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.k{24n}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (h, (K.lt.le(1n+x, 24n, eq), {==}))) : Li.Le(1n, 0n)}
      K.ff({True{} == False{} : Bool}, bad)
    case False{}:
      {==}

def no.more(+x: Nat, h: {Nat.is_lt(x, 24n) == False{} : Bool}) -> {Nat.is_lt(1n+x, 24n) == False{} : Bool}:
  no.if(Nat.is_lt(1n+x, 24n), x, {==}, K.lt.not(x, 24n, h))

def few.next(q: Bool, +x: Nat, +e: Nat, +eq: {Nat.is_lt(x, 24n) == q : Bool}) -> {Nat.add(Ls.Entries(True{}, True{}, q, e), Bool.pick(Nat, q, x, 24n)) == Nat.add(e, Few(1n+x)) : Nat}:
  match q:
    case True{}:
      few.up(Nat.is_lt(1n+x, 24n), x, e, K.lt.le(x, 24n, eq), {==})
    case False{}:
      %Equal.sym(Bool, Nat.is_lt(1n+x, 24n), False{}, no.more(x, eq)) : {Nat.add(e, 24n) == Nat.add(e, Bool.pick(Nat, _, 1n+x, 24n)) : Nat}
      {==}

# noting: the memory after a mark is the one that All.noted goes on with
def note.is(q: Bool, +r: Nat, +c: Nat, +p: Nat, +h: U32, +v: Mm.Buffers) -> {Ls.Memory(True{}, True{}, q, r, 1n+c, Ls.Byte(p), h, v) == Note(q, r, c, p, h, v) : Mm.Buffers}:
  match q:
    case True{}:
      %Ls.sub.one(c) : {Ls.Noted(r, _, Ls.Byte(p), h, v) == Ls.Noted(r, c, Ls.Byte(p), h, v) : Mm.Buffers}
      {==}
    case False{}:
      {==}

def numbers.fork(noting: Bool, +rest: Ls.Frames(), +total: Nat, +r: Nat, +w: Mm.Buffers, +c: Nat, +e: Nat, +p: Nat, +h: U32, +v: Mm.Buffers, k: Numbers(noting, Con{Ls.Frame{p, h, True{}}, rest}, total, r, w, c, e, v)) ->
  Numbers(noting, rest, total, r, w, Ls.Count(noting, True{}, c), Ls.Entries(noting, True{}, Nat.is_lt(Nat.sub(c, 1n), 24n), e), After(noting, True{}, r, c, Ls.Byte(p), h, v)):
  match noting k:
    case False{} Tuple{Tuple{ec, ee}, ev}:
      ((Equal.trans(Nat, 1n+Nat.add(c, Ls.Forks(rest)), Nat.add(c, 1n+Ls.Forks(rest)), total, Equal.sym(Nat, Nat.add(c, 1n+Ls.Forks(rest)), 1n+Nat.add(c, Ls.Forks(rest)), K.add.succ(c, Ls.Forks(rest))), ec), ee), ev)
    case True{} Tuple{Tuple{+ec, +ee}, +ev}:
      +x = Ls.Forks(rest)
      +q = Nat.is_lt(x, 24n)
      %Equal.sym(Nat, c, 1n+x, ec) : Numbers(True{}, rest, total, r, w, Nat.sub(_, 1n), Ls.Entries(True{}, True{}, Nat.is_lt(Nat.sub(_, 1n), 24n), e), After(True{}, True{}, r, _, Ls.Byte(p), h, v))
      ((Equal.sym(Nat, x, Nat.sub(1n+x, 1n), Ls.sub.one(x)), (%Ls.sub.one(x) : {Nat.add(Ls.Entries(True{}, True{}, Nat.is_lt(_, 24n), e), Few(x)) == Few(total) : Nat}; Equal.trans(Nat, Nat.add(Ls.Entries(True{}, True{}, q, e), Few(x)), Nat.add(e, Few(1n+x)), Few(total), few.next(q, x, e, {==}), ee))),
        (%Ls.sub.one(x) : {All.noted(rest, r, Ls.Memory(True{}, True{}, Nat.is_lt(_, 24n), r, 1n+x, Ls.Byte(p), h, v)) == w : Mm.Buffers}; %Equal.sym(Mm.Buffers, Ls.Memory(True{}, True{}, q, r, 1n+x, Ls.Byte(p), h, v), Note(q, r, x, p, h, v), note.is(q, r, x, p, h, v)) : {All.noted(rest, r, _) == w : Mm.Buffers}; ev))

def some.of(noting: Bool, +rest: Ls.Frames(), +total: Nat, +r: Nat, +w: Mm.Buffers, +c: Nat, +e: Nat, +p: Nat, +h: U32, +v: Mm.Buffers, k: Numbers(noting, Con{Ls.Frame{p, h, True{}}, rest}, total, r, w, c, e, v)) -> {Ls.Some.fork(noting, True{}, c) == True{} : Bool}:
  match noting k:
    case False{} _:
      {==}
    case True{} Tuple{Tuple{+ec, _}, _}:
      %Equal.sym(Nat, c, 1n+Ls.Forks(rest), ec) : {Ls.Some.fork(True{}, True{}, _) == True{} : Bool}
      {==}

# KF is a number of the machine
def count.fits(noting: Bool, +fs: Ls.Frames(), +total: Nat, +r: Nat, +w: Mm.Buffers, +c: Nat, +e: Nat, +v: Mm.Buffers, +ft: Pc.Fits(total), +le: Li.Le(Ls.Forks(fs), total), k: Numbers(noting, fs, total, r, w, c, e, v)) -> Pc.Fits(c):
  match noting k:
    case False{} Tuple{Tuple{+ec, _}, _}:
      N.fits.le(Nu.n32(), c, total, (%ec : Li.Le(c, _); K.le.add(c, Ls.Forks(fs))), ft)
    case True{} Tuple{Tuple{+ec, _}, _}:
      %Equal.sym(Nat, c, Ls.Forks(fs), ec) : Pc.Fits(_)
      N.fits.le(Nu.n32(), Ls.Forks(fs), total, le, ft)

# One step
# --------

def mark.none(noting: Bool, +c: Nat, +n: U32, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +r: Nat, +e: Nat, +cl: U32, +ch: U32, +h: Ls.Walking(us, vs, cl, ch, noting, c, e), +f: {Me.Code.run(G.When(Ls.Fork(), Ls.Marks()), n, 0, 0, vs, v) == Me.Code.run(Ma.End(), n, 0, 0, vs, v) : Maybe<&2, Me.St>}) ->
  Ls.Ran(G.When(Ls.Fork(), Ls.Marks()), n, us, vs, v, After(noting, False{}, r, c, cl, ch, v), cl, ch, noting, Ls.Count(noting, False{}, c), Ls.Entries(noting, False{}, Nat.is_lt(Nat.sub(c, 1n), 24n), e)):
  match noting:
    case True{}:
      (vs, (f, h))
    case False{}:
      (vs, (f, h))

def numbers.none(noting: Bool, +rest: Ls.Frames(), +total: Nat, +r: Nat, +w: Mm.Buffers, +c: Nat, +e: Nat, +p: Nat, +h: U32, +v: Mm.Buffers, k: Numbers(noting, Con{Ls.Frame{p, h, False{}}, rest}, total, r, w, c, e, v)) ->
  Numbers(noting, rest, total, r, w, Ls.Count(noting, False{}, c), Ls.Entries(noting, False{}, Nat.is_lt(Nat.sub(c, 1n), 24n), e), After(noting, False{}, r, c, Ls.Byte(p), h, v)):
  match noting:
    case True{}:
      k
    case False{}:
      k

def fork.of(+p: Nat, +fork: Bool, +l: U32, +k: U32, +v: Mm.Buffers, h: Ls.Reads(p, fork, l, k, v)) -> Sigma<&2, &2, U32, x => K.P2({Me.Read(v, 1, Ls.At(p, 1n)) == Some{x} : MU()}, {U32.and(x, 1) == Me.Bit(fork) : U32})>:
  (x, _) = h
  x

def links.of(+p: Nat, +fork: Bool, +l: U32, +k: U32, +v: Mm.Buffers, h: Ls.Reads(p, fork, l, k, v)) -> K.P2({Me.Read(v, 1, Ls.At(p, 2n)) == Some{l} : MU()}, {Me.Read(v, 1, Ls.At(p, 3n)) == Some{k} : MU()}):
  (_, x) = h
  x

def mark(fork: Bool, +noting: Bool, +c: Nat, +n: U32, +us: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +b: Nat, +r: Nat, +e: Nat, +cl: U32, +ch: U32, +g: Ls.Ground(b, r, v), +fr: Ls.Free(us), +fc: Pc.Fits(c), +so: {Bool.not(fork) || Ls.Some.fork(noting, True{}, c) == True{} : Bool}, +h: Ls.Walking(us, vs, cl, ch, noting, c, e), +ef: {Me.Exp.eval(Ls.Fork(), n, vs, v) == Some{Me.Bit(fork)} : MU()}) ->
  Ls.Ran(G.When(Ls.Fork(), Ls.Marks()), n, us, vs, v, After(noting, fork, r, c, cl, ch, v), cl, ch, noting, Ls.Count(noting, fork, c), Ls.Entries(noting, fork, Nat.is_lt(Nat.sub(c, 1n), 24n), e)):
  match fork:
    case True{}:
      Ls.ran.eq(G.When(Ls.Fork(), Ls.Marks()), Ls.Marks(), n, us, vs, v, vs, v, After(noting, True{}, r, c, cl, ch, v), cl, ch, noting, Ls.Count(noting, True{}, c), Ls.Entries(noting, True{}, Nat.is_lt(Nat.sub(c, 1n), 24n), e), Pw.way(Ls.Fork(), Ls.Marks(), Ma.End(), n, vs, v, 1, True{}, ef, {==}), Ls.marks(noting, c, n, us, vs, v, b, r, e, cl, ch, g, fr, fc, so, h))
    case False{}:
      mark.none(noting, c, n, us, vs, v, r, e, cl, ch, h, Pw.way(Ls.Fork(), Ls.Marks(), Ma.End(), n, vs, v, 0, False{}, ef, {==}))

def numbers.next(fork: Bool, +noting: Bool, +rest: Ls.Frames(), +total: Nat, +r: Nat, +w: Mm.Buffers, +c: Nat, +e: Nat, +p: Nat, +h: U32, +v: Mm.Buffers, k: Numbers(noting, Con{Ls.Frame{p, h, fork}, rest}, total, r, w, c, e, v)) ->
  Numbers(noting, rest, total, r, w, Ls.Count(noting, fork, c), Ls.Entries(noting, fork, Nat.is_lt(Nat.sub(c, 1n), 24n), e), After(noting, fork, r, c, Ls.Byte(p), h, v)):
  match fork:
    case True{}:
      numbers.fork(noting, rest, total, r, w, c, e, p, h, v, k)
    case False{}:
      numbers.none(noting, rest, total, r, w, c, e, p, h, v, k)

def some.next(fork: Bool, +noting: Bool, +rest: Ls.Frames(), +total: Nat, +r: Nat, +w: Mm.Buffers, +c: Nat, +e: Nat, +p: Nat, +h: U32, +v: Mm.Buffers, k: Numbers(noting, Con{Ls.Frame{p, h, fork}, rest}, total, r, w, c, e, v)) -> {Bool.not(fork) || Ls.Some.fork(noting, True{}, c) == True{} : Bool}:
  match fork:
    case True{}:
      some.of(noting, rest, total, r, w, c, e, p, h, v, k)
    case False{}:
      {==}

def forks.less(fork: Bool, +p: Nat, +h: U32, +rest: Ls.Frames(), +total: Nat, le: Li.Le(Ls.Forks(Con{Ls.Frame{p, h, fork}, rest}), total)) -> Li.Le(Ls.Forks(rest), total):
  match fork:
    case True{}:
      K.lt.weak(Ls.Forks(rest), total, K.le.lt(Ls.Forks(rest), total, le))
    case False{}:
      le

def cl.of(+us: Le.Sets(), +vs: Vals(), +cl: U32, +ch: U32, +noting: Bool, +c: Nat, +e: Nat, h: Le.Has.all(Ls.Now(cl, ch, noting, c, e), vs)) -> K.P2(Ps.Held(vs, G.CL(), cl), Ps.Held(vs, G.CH(), ch)):
  (h1, (h2, _)) = h
  (h1, h2)

# a frame is there
def step.frame(+n: U32, +noting: Bool, +us: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +p: Nat, +h: U32, +fork: Bool, +rest: Ls.Frames(), +vs: Vals(), +v: Mm.Buffers, +ch: U32, +c: Nat, +e: Nat, +l: U32, +k: U32, +fr: Ls.Free(us), +ft: Pc.Fits(total), +wk: Ls.Walking(us, vs, Ls.Byte(p), ch, noting, c, e), +o: Ls.On(Ls.Byte(p), ch), +eh: {ch == h : U32}, +f1: Pc.Fits(Nat.mul(8n, p)), +f2: Pc.Fits(Nat.add(Pw.Note0(p), 4n)), +a: Clear(r, p),
  +rs: Ls.Reads(p, fork, l, k, v), +more: Ls.Stack(rest, l, k, r, v), +g: Ls.Ground(b, r, v), +le: Li.Le(Ls.Forks(Con{Ls.Frame{p, h, fork}, rest}), total), +nu: Numbers(noting, Con{Ls.Frame{p, h, fork}, rest}, total, r, w, c, e, v), +hd: K.P2(Ps.Held(vs, G.CL(), Ls.Byte(p)), Ps.Held(vs, G.CH(), ch)), m: Ls.Ran(G.When(Ls.Fork(), Ls.Marks()), n, us, vs, v, After(noting, fork, r, c, Ls.Byte(p), ch, v), Ls.Byte(p), ch, noting, Ls.Count(noting, fork, c), Ls.Entries(noting, fork, Nat.is_lt(Nat.sub(c, 1n), 24n), e))) ->
  Goes(G.Learn.step(), n, noting, us, b, r, total, w, rest, vs, v):
  (+ws, (+f, +kw)) = m
  +cl = Ls.Byte(p)
  +d = After(noting, fork, r, c, cl, ch, v)
  +c2 = Ls.Count(noting, fork, c)
  +e2 = Ls.Entries(noting, fork, Nat.is_lt(Nat.sub(c, 1n), 24n), e)
  +h1 = {K.p2.fst(Ps.Held(vs, G.CL(), cl), Ps.Held(vs, G.CH(), ch), hd) : Ps.Held(vs, G.CL(), cl)}
  +h2 = {K.p2.snd(Ps.Held(vs, G.CL(), cl), Ps.Held(vs, G.CH(), ch), hd) : Ps.Held(vs, G.CH(), ch)}
  +rd = {after.reads(noting, fork, b, r, c, cl, ch, v, g, p, fork, l, k, f2, a, rs) : Ls.Reads(p, fork, l, k, d)}
  +body = {Sh.Code.if{Sh.Exp.k{1}, G.When(Ls.Fork(), Ls.Marks()), Ma.End(), Ls.Down()} : Sh.Code}
  +zs = Ls.Lower(p, l, k, ws)
  +x = {links.of(p, fork, l, k, d, rd) : K.P2({Me.Read(d, 1, Ls.At(p, 2n)) == Some{l} : MU()}, {Me.Read(d, 1, Ls.At(p, 3n)) == Some{k} : MU()})}
  (zs, (d, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Learn.step(), n, 0, 0, vs, v), Me.Code.run(body, n, 0, 0, vs, v), Some{Me.St{zs, d}}, Pw.way(Ls.More(), body, Ma.End(), n, vs, v, 1, True{}, Ls.more.on(n, vs, v, cl, ch, h1, h2, o), {==}),
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(body, n, 0, 0, vs, v), Me.Code.run(Ls.Down(), n, 0, 0, ws, d), Some{Me.St{zs, d}}, Le.seq(G.When(Ls.Fork(), Ls.Marks()), Ls.Down(), n, vs, v, ws, d, f),
        Ls.down(n, ws, d, p, l, k, Ls.walking.room(us, ws, cl, ch, noting, c2, e2, kw), K.p2.fst(Ps.Held(ws, G.CL(), cl), Ps.Held(ws, G.CH(), ch), cl.of(us, ws, cl, ch, noting, c2, e2, Ls.walking.now(us, ws, cl, ch, noting, c2, e2, kw))), f1,
          K.p2.fst({Me.Read(d, 1, Ls.At(p, 2n)) == Some{l} : MU()}, {Me.Read(d, 1, Ls.At(p, 3n)) == Some{k} : MU()}, x), K.p2.snd({Me.Read(d, 1, Ls.At(p, 2n)) == Some{l} : MU()}, {Me.Read(d, 1, Ls.At(p, 3n)) == Some{k} : MU()}, x)))),
    (l, (k, (c2, (e2, ((Ls.lower(us, ws, cl, ch, noting, c2, e2, p, l, k, fr, kw), after.stack(rest, noting, fork, b, r, c, cl, ch, v, g, l, k, more)), ((memory.ground(noting, fork, Nat.is_lt(Nat.sub(c, 1n), 24n), b, r, c, cl, ch, v, g, {==}), forks.less(fork, p, h, rest, total, le)),
      (%Equal.sym(U32, ch, h, eh) : Numbers(noting, rest, total, r, w, c2, e2, After(noting, fork, r, c, cl, _, v)); numbers.next(fork, noting, rest, total, r, w, c, e, p, h, v, nu)))))))))))

def step.at(+n: U32, +noting: Bool, +us: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +fs: Ls.Frames(), +vs: Vals(), +v: Mm.Buffers, +cl: U32, +ch: U32, +c: Nat, +e: Nat, +fr: Ls.Free(us), +ft: Pc.Fits(total), +wk: Ls.Walking(us, vs, cl, ch, noting, c, e), st: Ls.Stack(fs, cl, ch, r, v), +g: Ls.Ground(b, r, v), +le: Li.Le(Ls.Forks(fs), total), +nu: Numbers(noting, fs, total, r, w, c, e, v), +hd: K.P2(Ps.Held(vs, G.CL(), cl), Ps.Held(vs, G.CH(), ch))) ->
  Goes(G.Learn.step(), n, noting, us, b, r, total, w, Tail(fs), vs, v):
  match fs st:
    case Nil{} +of:
      +body = {Sh.Code.if{Sh.Exp.k{1}, G.When(Ls.Fork(), Ls.Marks()), Ma.End(), Ls.Down()} : Sh.Code}
      (vs, (v, (Pw.way(Ls.More(), body, Ma.End(), n, vs, v, 0, False{}, Ls.more.off(n, vs, v, cl, ch, K.p2.fst(Ps.Held(vs, G.CL(), cl), Ps.Held(vs, G.CH(), ch), hd), K.p2.snd(Ps.Held(vs, G.CL(), cl), Ps.Held(vs, G.CH(), ch), hd), of), {==}), (cl, (ch, (c, (e, ((wk, of), ((g, le), nu)))))))))
    case Con{Ls.Frame{+p, +h, +fork}, +rest} Tuple{Tuple{Tuple{+ec, +eh}, +o}, Tuple{Tuple{Tuple{+f1, +f2}, +a}, Tuple{+l, Tuple{+k, Tuple{+rs, +more}}}}}:
      +wk2 = {(%ec : Ls.Walking(us, vs, _, ch, noting, c, e); wk) : Ls.Walking(us, vs, Ls.Byte(p), ch, noting, c, e)}
      +hd2 = {(%ec : K.P2(Ps.Held(vs, G.CL(), _), Ps.Held(vs, G.CH(), ch)); hd) : K.P2(Ps.Held(vs, G.CL(), Ls.Byte(p)), Ps.Held(vs, G.CH(), ch))}
      +rf = {fork.of(p, fork, l, k, v, rs) : Sigma<&2, &2, U32, x => K.P2({Me.Read(v, 1, Ls.At(p, 1n)) == Some{x} : MU()}, {U32.and(x, 1) == Me.Bit(fork) : U32})>}
      step.frame(n, noting, us, b, r, total, w, p, h, fork, rest, vs, v, ch, c, e, l, k, fr, ft, wk2, (%ec : Ls.On(_, ch); o), eh, f1, f2, a, rs, more, g, le, nu, hd2,
        mark(fork, noting, c, n, us, vs, v, b, r, e, Ls.Byte(p), ch, g, fr, count.fits(noting, Con{Ls.Frame{p, h, fork}, rest}, total, r, w, c, e, v, ft, le, nu), some.next(fork, noting, rest, total, r, w, c, e, p, h, v, nu), wk2, Ls.fork.at(n, vs, v, p, fork, K.p2.fst(Ps.Held(vs, G.CL(), Ls.Byte(p)), Ps.Held(vs, G.CH(), ch), hd2), f1, rf)))

# LEMMA: a step goes one frame down
def step(+n: U32, +noting: Bool, +us: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +fs: Ls.Frames(), +vs: Vals(), +v: Mm.Buffers, +fr: Ls.Free(us), +ft: Pc.Fits(total), h: Walks(noting, us, b, r, total, w, fs, vs, v)) -> Goes(G.Learn.step(), n, noting, us, b, r, total, w, Tail(fs), vs, v):
  (+cl, (+ch, (+c, (+e, ((+wk, +st), ((+g, +le), +nu)))))) = h
  step.at(n, noting, us, b, r, total, w, fs, vs, v, cl, ch, c, e, fr, ft, wk, st, g, le, nu, cl.of(us, vs, cl, ch, noting, c, e, Ls.walking.now(us, vs, cl, ch, noting, c, e, wk)))

# Some steps
# ----------

def Steps(m: Nat) -> Sh.Code:
  match m:
    case 0n:
      Ma.End()
    case 1n+q:
      Sh.Code.if{Sh.Exp.k{1}, G.Learn.step(), Ma.End(), Steps(q)}

def Drop(m: Nat, +fs: Ls.Frames()) -> Ls.Frames():
  match m:
    case 0n:
      fs
    case 1n+q:
      Drop(q, Tail(fs))

def goes.join(+q: Sh.Code, +n: U32, +noting: Bool, +us: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +fs: Ls.Frames(), +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +d: Mm.Buffers, +e: {Me.Code.run(G.Learn.step(), n, 0, 0, vs, v) == Some{Me.St{ws, d}} : Maybe<&2, Me.St>}, h: Goes(q, n, noting, us, b, r, total, w, fs, ws, d)) -> Goes(Sh.Code.if{Sh.Exp.k{1}, G.Learn.step(), Ma.End(), q}, n, noting, us, b, r, total, w, fs, vs, v):
  (+zs, (+x, (+f, k))) = h
  (zs, (x, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Sh.Code.if{Sh.Exp.k{1}, G.Learn.step(), Ma.End(), q}, n, 0, 0, vs, v), Me.Code.run(q, n, 0, 0, ws, d), Some{Me.St{zs, x}}, Le.seq(G.Learn.step(), q, n, vs, v, ws, d, e), f), k)))

def goes.then(+q: Sh.Code, +n: U32, +noting: Bool, +us: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +gs: Ls.Frames(), +fs: Ls.Frames(), +vs: Vals(), +v: Mm.Buffers, h: Goes(G.Learn.step(), n, noting, us, b, r, total, w, gs, vs, v), next: @+ws: Vals() -> @+d: Mm.Buffers -> Walks(noting, us, b, r, total, w, gs, ws, d) -> Goes(q, n, noting, us, b, r, total, w, fs, ws, d)) -> Goes(Sh.Code.if{Sh.Exp.k{1}, G.Learn.step(), Ma.End(), q}, n, noting, us, b, r, total, w, fs, vs, v):
  (+ws, (+d, (+e, k))) = h
  goes.join(q, n, noting, us, b, r, total, w, fs, vs, v, ws, d, e, next(ws)(d)(k))

# LEMMA: m steps go m frames down
def steps(m: Nat, +n: U32, +noting: Bool, +us: Le.Sets(), +b: Nat, +r: Nat, +total: Nat, +w: Mm.Buffers, +fs: Ls.Frames(), +vs: Vals(), +v: Mm.Buffers, +fr: Ls.Free(us), +ft: Pc.Fits(total), h: Walks(noting, us, b, r, total, w, fs, vs, v)) -> Goes(Steps(m), n, noting, us, b, r, total, w, Drop(m, fs), vs, v):
  match m:
    case 0n:
      (vs, (v, ({==}, h)))
    case 1n+(+q):
      goes.then(Steps(q), n, noting, us, b, r, total, w, Tail(fs), Drop(q, Tail(fs)), vs, v, step(n, noting, us, b, r, total, w, fs, vs, v, fr, ft, h), +ws => +d => k => steps(q, n, noting, us, b, r, total, w, Tail(fs), ws, d, fr, ft, k))

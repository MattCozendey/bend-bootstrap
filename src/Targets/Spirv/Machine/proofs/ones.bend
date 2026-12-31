import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./writes.bend as Wr
import ./lets.bend as L
import ./operand.bend as O
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./cells.bend as C
import ./spares.bend as Sp

# One memory for all words
# ========================
#
# The laws of ./areas_run.bend say of any word j that is not in the list that there is a memory after the run which has this word as before. A run ends with one memory, so this one has all such words as before.

def same.st(+ws: List<&2, U32>, +cs: Mm.Buffers, +ds: Mm.Buffers, h: {Some{Me.St{ws, ds}} == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {ds == cs : Mm.Buffers}:
  Equal.cong(Me.St, Mm.Buffers, x => Sp.St.buffers(x), Me.St{ws, ds}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{ws, ds}, Me.St{ws, cs}, h))

def stays.of(+m: Maybe<&2, Me.St>, +us: V.Facts(), +ps: V.Cells(), +vs: List<&2, U32>, +fs: V.Facts(), +bs: Mm.Buffers, +cs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +e: {m == Some{Me.St{L.Puts(V.Un(us, rs), vs), cs}} : Maybe<&2, Me.St>}, x: R.Ends(m, R.State{us, ps}, vs, fs, bs, rs, s, b, j)) -> C.Kept(bs, cs, b, j):
  match x:
    case (+ds, (+run, (_, (_, +kp)))):
      +ws = L.Puts(V.Un(us, rs), vs)
      %same.st(ws, cs, ds, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{ws, ds}}, m, Some{Me.St{ws, cs}}, Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{ws, ds}}, run), e)) : C.Kept(bs, _, b, j)
      kp

# THE WORD j OF THE BUFFER b STAYS, in the memory cs that the run gives
def stays(+c: Sh.Code, +n: U32, +us: V.Facts(), +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +p1: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +cs: Mm.Buffers, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +h: {R.Go(c, us, fs, ps, rs) == Some{R.State{u1, p1}} : Maybe<&2, R.State>}, +e: {R.Run(c, n, us, vs, bs, rs) == Some{Me.St{L.Puts(V.Un(u1, rs), vs), cs}} : Maybe<&2, Me.St>}, +mi: R.Miss(ps, rs, s, b, j)) -> C.Kept(bs, cs, b, j):
  stays.of(R.Run(c, n, us, vs, bs, rs), u1, p1, vs, fs, bs, cs, rs, s, b, j, e, R.go(c, n, us, vs, fs, ps, bs, R.State{u1, p1}, rs, s, b, j, r, fi, su, mi, h))

# THAT MEMORY, with the words of the list in it, and d after c
def Whole(+c: Sh.Code, +d: Sh.Code, +n: U32, +us: V.Facts(), +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +p1: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2({R.Run(c, n, us, vs, bs, rs) == Some{Me.St{L.Puts(V.Un(u1, rs), vs), cs}} : Maybe<&2, Me.St>}, K.P2({R.Run(T.Then(c, d), n, us, vs, bs, rs) == R.Run(d, n, u1, vs, cs, rs) : Maybe<&2, Me.St>}, R.Sure(u1, vs, fs, p1, cs, rs, s)))>

def whole.of(+c: Sh.Code, +n: U32, +us: V.Facts(), +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +p1: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +d: Sh.Code, +w: {T.Is.whole(c) == True{} : Bool}, x: R.Ends(R.Run(c, n, us, vs, bs, rs), R.State{u1, p1}, vs, fs, bs, rs, s, 2, 0)) -> Whole(c, d, n, us, u1, vs, fs, p1, bs, rs, s):
  match x:
    case (+cs, (+run, (+su, _))):
      +ws = L.Puts(V.Un(us, rs), vs)
      +w1 = L.Puts(V.Un(u1, rs), vs)
      (cs, (run, (Equal.trans(Maybe<&2, Me.St>, T.Code(T.Then(c, d), n, ws, bs), T.Goes(T.Code(c, n, ws, bs), d, n), T.Code(d, n, w1, cs), T.then(c, d, n, ws, bs, w), Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, d, n), T.Code(c, n, ws, bs), Some{Me.St{w1, cs}}, run)), su)))

def whole(+c: Sh.Code, +n: U32, +us: V.Facts(), +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +p1: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +d: Sh.Code, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +w: {T.Is.whole(c) == True{} : Bool}, h: {R.Go(c, us, fs, ps, rs) == Some{R.State{u1, p1}} : Maybe<&2, R.State>}) -> Whole(c, d, n, us, u1, vs, fs, p1, bs, rs, s):
  whole.of(c, n, us, u1, vs, fs, ps, p1, bs, rs, s, d, w, R.go(c, n, us, vs, fs, ps, bs, R.State{u1, p1}, rs, s, 2, 0, r, fi, su, Sp.misses(ps, rs, s), h))

# A word that is only read
# ------------------------
#
# wr: the words of the list that the run may write; what they hold in wr does not count.

# each other word of the list has the same value after the run
def Same.but(ps: V.Cells(), p1: V.Cells(), +wr: V.Cells()) -> Data:
  match ps p1:
    case Nil{} Nil{}:
      Unit
    case Con{V.Cell{+r, +q, +v}, rest} Con{+c, more}:
      K.P2(Either<&2, &2, {c == V.Cell{r, q, v} : V.Cell}, {V.Find(wr, r, q) == Some{A.Num{0}} : Maybe<&2, A.Val>}>, Same.but(rest, more, wr))
    case Nil{} Con{_, _}:
      Empty
    case Con{_, _} Nil{}:
      Empty

def Kept.word(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32) -> Data:
  {Me.Read(cs, b, j) == Me.Read(bs, b, j) : Maybe<&2, U32>}

def not.f(a: Bool, h: {Bool.not(a) == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ft(({False{} == True{} : Bool}), h)

def or.both(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a b:
    case False{} False{}:
      ({==}, {==})
    case False{} True{}:
      K.ft((K.P2({False{} == False{} : Bool}, {True{} == False{} : Bool})), h)
    case True{} _:
      K.ft((K.P2({True{} == False{} : Bool}, {b == False{} : Bool})), h)

# the word j of b is this one, whose value is known before and after
def here(+u: U32, +i: U32, +b: U32, +j: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +x: U32, h: K.P2({Bool.not(U32.is_eq(b, u)) == False{} : Bool}, {Bool.not(U32.is_eq(j, i)) == False{} : Bool}), h0: {Me.Read(bs, u, i) == Some{x} : Maybe<&2, U32>}, h1: {Me.Read(cs, u, i) == Some{x} : Maybe<&2, U32>}) -> Kept.word(bs, cs, b, j):
  match h:
    case (e1, e2):
      %Equal.sym(U32, b, u, No.eq.of(b, u, not.f(U32.is_eq(b, u), e1))) : Kept.word(bs, cs, _, j)
      %Equal.sym(U32, j, i, No.eq.of(j, i, not.f(U32.is_eq(j, i), e2))) : Kept.word(bs, cs, u, _)
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, u, i), Some{x}, Me.Read(bs, u, i), h1, Equal.sym(Maybe<&2, U32>, Me.Read(bs, u, i), Some{x}, h0))

def Settled(+ps: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32) -> Data:
  Either<&2, &2, R.Miss(ps, rs, s, b, j), Kept.word(bs, cs, b, j)>

def one(z: Bool, +r: Nat, +q: U32, +v: A.Val, +c: V.Cell, +rest: V.Cells(), +more: V.Cells(), +wr: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32, +hz: {Wr.Apart(A.Buf(rs, r), A.Addr(rs, s, r, q), b, j) == z : Bool}, +mw: R.Miss(wr, rs, s, b, j), +h0: V.Holds(r, q, A.Real(v, rs), rs, s, bs), +h1: V.All(Con{c, more}, rs, s, cs),
    e: Either<&2, &2, {c == V.Cell{r, q, v} : V.Cell}, {V.Find(wr, r, q) == Some{A.Num{0}} : Maybe<&2, A.Val>}>, ih: Settled(rest, rs, s, bs, cs, b, j)) -> Settled(Con{V.Cell{r, q, v}, rest}, rs, s, bs, cs, b, j):
  match z e ih:
    case True{} _ Inl{m}:
      Inl{(hz, m)}
    case True{} _ Inr{k}:
      Inr{k}
    case False{} Inr{f} _:
      K.ft(Settled(Con{V.Cell{r, q, v}, rest}, rs, s, bs, cs, b, j), Equal.trans(Bool, True{}, Wr.Apart(A.Buf(rs, r), A.Addr(rs, s, r, q), b, j), False{}, Equal.sym(Bool, Wr.Apart(A.Buf(rs, r), A.Addr(rs, s, r, q), b, j), True{}, R.miss.found(wr, r, q, A.Num{0}, rs, s, b, j, mw, f)), hz))
    case False{} Inl{+g} _:
      +k = {(%g : V.All(Con{_, more}, rs, s, cs); h1) : V.All(Con{V.Cell{r, q, v}, more}, rs, s, cs)}
      Inr{here(A.Buf(rs, r), A.Addr(rs, s, r, q), b, j, bs, cs, A.Real(v, rs), or.both(Bool.not(U32.is_eq(b, A.Buf(rs, r))), Bool.not(U32.is_eq(j, A.Addr(rs, s, r, q))), hz), K.p2.fst({Me.Read(bs, A.Buf(rs, r), A.Addr(rs, s, r, q)) == Some{A.Real(v, rs)} : Maybe<&2, U32>}, {A.Has(rs, r, q) == True{} : Bool}, h0),
        K.p2.fst({Me.Read(cs, A.Buf(rs, r), A.Addr(rs, s, r, q)) == Some{A.Real(v, rs)} : Maybe<&2, U32>}, {A.Has(rs, r, q) == True{} : Bool}, K.p2.fst(V.Holds(r, q, A.Real(v, rs), rs, s, cs), V.All(more, rs, s, cs), k)))}

def tail(+c: V.Cell, +more: V.Cells(), +rs: A.Areas(), +s: U32, +cs: Mm.Buffers, h: V.All(Con{c, more}, rs, s, cs)) -> V.All(more, rs, s, cs):
  match c h:
    case V.Cell{_, _, _} Tuple{_, d}:
      d

def settle(ps: V.Cells(), p1: V.Cells(), +wr: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32, +mw: R.Miss(wr, rs, s, b, j), e: Same.but(ps, p1, wr), h0: V.All(ps, rs, s, bs), +h1: V.All(p1, rs, s, cs)) -> Settled(ps, rs, s, bs, cs, b, j):
  match ps p1 e h0:
    case Nil{} Nil{} _ _:
      Inl{Unit{}}
    case Con{V.Cell{+r, +q, +v}, +rest} Con{+c, +more} Tuple{e1, e2} Tuple{+a, a2}:
      one(Wr.Apart(A.Buf(rs, r), A.Addr(rs, s, r, q), b, j), r, q, v, c, rest, more, wr, rs, s, bs, cs, b, j, {==}, mw, a, h1, e1, settle(rest, more, wr, rs, s, bs, cs, b, j, mw, e2, a2, tail(c, more, rs, s, cs, h1)))
    case Nil{} Con{_, _} x _:
      Empty.absurd(Settled(Nil{}, rs, s, bs, cs, b, j), x)
    case Con{V.Cell{+r, +q, +v}, +rest} Nil{} x _:
      Empty.absurd(Settled(Con{V.Cell{r, q, v}, rest}, rs, s, bs, cs, b, j), x)

def ending(+c: Sh.Code, +n: U32, +us: V.Facts(), +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +p1: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +cs: Mm.Buffers, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +h: {R.Go(c, us, fs, ps, rs) == Some{R.State{u1, p1}} : Maybe<&2, R.State>}, +e: {R.Run(c, n, us, vs, bs, rs) == Some{Me.St{L.Puts(V.Un(u1, rs), vs), cs}} : Maybe<&2, Me.St>},
    x: Settled(ps, rs, s, bs, cs, b, j)) -> Kept.word(bs, cs, b, j):
  match x:
    case Inl{+m}:
      K.p2.fst(Kept.word(bs, cs, b, j), {Wr.Size(cs, b) == Wr.Size(bs, b) : Maybe<&2, U32>}, stays(c, n, us, u1, vs, fs, ps, p1, bs, rs, s, cs, b, j, r, fi, su, h, e, m))
    case Inr{k}:
      k

# THE WORD j OF THE BUFFER b STAYS when it is none of wr, in the memory cs that the run gives
def stays.but(+c: Sh.Code, +n: U32, +us: V.Facts(), +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +p1: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +wr: V.Cells(), +cs: Mm.Buffers, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +h: {R.Go(c, us, fs, ps, rs) == Some{R.State{u1, p1}} : Maybe<&2, R.State>}, +e: {R.Run(c, n, us, vs, bs, rs) == Some{Me.St{L.Puts(V.Un(u1, rs), vs), cs}} : Maybe<&2, Me.St>},
    +sb: Same.but(ps, p1, wr), +mw: R.Miss(wr, rs, s, b, j), +al: V.All(p1, rs, s, cs)) -> Kept.word(bs, cs, b, j):
  ending(c, n, us, u1, vs, fs, ps, p1, bs, rs, s, cs, b, j, r, fi, su, h, e, settle(ps, p1, wr, rs, s, bs, cs, b, j, mw, sb, R.all.of(us, vs, fs, ps, bs, rs, s, su), al))

# what the list says after the run is so in that memory
def found.of(+m: Maybe<&2, Me.St>, +us: V.Facts(), +ps: V.Cells(), +vs: List<&2, U32>, +fs: V.Facts(), +bs: Mm.Buffers, +cs: Mm.Buffers, +rs: A.Areas(), +s: U32, +e: {m == Some{Me.St{L.Puts(V.Un(us, rs), vs), cs}} : Maybe<&2, Me.St>}, x: R.Ends(m, R.State{us, ps}, vs, fs, bs, rs, s, 2, 0)) -> V.All(ps, rs, s, cs):
  match x:
    case (+ds, (+run, ((_, (_, (_, +al))), _))):
      +ws = L.Puts(V.Un(us, rs), vs)
      %same.st(ws, cs, ds, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{ws, ds}}, m, Some{Me.St{ws, cs}}, Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{ws, ds}}, run), e)) : V.All(ps, rs, s, _)
      al

def found(+c: Sh.Code, +n: U32, +us: V.Facts(), +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +p1: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +cs: Mm.Buffers, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +h: {R.Go(c, us, fs, ps, rs) == Some{R.State{u1, p1}} : Maybe<&2, R.State>}, +e: {R.Run(c, n, us, vs, bs, rs) == Some{Me.St{L.Puts(V.Un(u1, rs), vs), cs}} : Maybe<&2, Me.St>}) -> V.All(p1, rs, s, cs):
  found.of(R.Run(c, n, us, vs, bs, rs), u1, p1, vs, fs, bs, cs, rs, s, e, R.go(c, n, us, vs, fs, ps, bs, R.State{u1, p1}, rs, s, 2, 0, r, fi, su, Sp.misses(ps, rs, s), h))

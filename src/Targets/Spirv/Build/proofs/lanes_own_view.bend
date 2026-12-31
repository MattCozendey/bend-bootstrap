# From the buffers of a walk to what the lane sees
# ================================================
#
# Lane.goes of lanes_now.bend says where a lane l > 0 is by a walk of the plain machine. The buffers w at the end of the walk are not those that the lane sees, v: the lane has noted frames in its cells
# (Notes.put), other lanes have written into the words of control before the registers, and the arrays are of the first lane (View.same). LEMMA code: a code that touches none of these words does on v what it
# does on w, and the same notes on the end of the one are what the lane sees at the end of the other.
#
# n: how many words of control from the word 16 on are the same.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_writes.bend as Wr
import ../../Machine/proofs/together_marks.bend as Tm
import ../../Machine/proofs/together_step.bend as St
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/together_same.bend as Sm
import ../../Machine/proofs/like_code.bend as Lc
import ../../Machine/proofs/note_code.bend as Nc
import ./lanes_state.bend as S

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Mm.Buffers>

def Ps() -> Data:
  List<&2, Nc.Note>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# A list of notes
# ---------------

def Puts(ps: Ps(), m: Mm.Buffers) -> Ms():
  match ps:
    case Nil{}:
      Some{m}
    case Con{Nc.Note{+b, +i, +x}, +rest}:
      Maybe.bind(&2, Mm.Buffers, Mm.Buffers, Me.Write(m, b, i, x), u => Puts(rest, u))

def Frees(ps: Ps(), +ts: T.Touches()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nc.Note{b, i, _}, rest}:
      Gc.And(Nc.Free(ts, b, i), Frees(rest, ts))

def Mid(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +rest: Ps(), +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, k => K.P2({Me.Write(m, b, i, x) == Some{k} : Ms()}, {Puts(rest, k) == Some{u} : Ms()})>

def mid.of(q: Ms(), +rest: Ps(), +u: Mm.Buffers, e: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, q, u => Puts(rest, u)) == Some{u} : Ms()}) -> Sigma<&2, &2, Mm.Buffers, k => K.P2({q == Some{k} : Ms()}, {Puts(rest, k) == Some{u} : Ms()})>:
  match q e:
    case None{} e:
      K.none.some(Mm.Buffers, Sigma<&2, &2, Mm.Buffers, k => K.P2({None{} == Some{k} : Ms()}, {Puts(rest, k) == Some{u} : Ms()})>, u, e)
    case Some{+k} e:
      (k, ({==}, e))

def puts.reads.of(+b: U32, +i: U32, +x: U32, +rest: Ps(), +ts: T.Touches(), +c: U32, +j: U32, +m: Mm.Buffers, +u: Mm.Buffers, +f: Nc.Free(ts, b, i), g: St.In(T.Touch{False{}, c, j}, ts), h: Mid(m, b, i, x, rest, u),
  next: @+k: Mm.Buffers -> {Puts(rest, k) == Some{u} : Ms()} -> {Me.Read(k, c, j) == Me.Read(u, c, j) : Mu()}) -> {Me.Read(m, c, j) == Me.Read(u, c, j) : Mu()}:
  (+k, h1) = h
  (+e, r) = h1
  Equal.trans(Mu(), Me.Read(m, c, j), Me.Read(k, c, j), Me.Read(u, c, j), Nc.note.reads(Nc.Note{b, i, x}, ts, c, j, m, k, (f, e), g), next(k)(r))

def puts.reads(ps: Ps(), +ts: T.Touches(), +c: U32, +j: U32, +m: Mm.Buffers, +u: Mm.Buffers, fs: Frees(ps, ts), e: {Puts(ps, m) == Some{u} : Ms()}, +g: St.In(T.Touch{False{}, c, j}, ts)) -> {Me.Read(m, c, j) == Me.Read(u, c, j) : Mu()}:
  match ps fs e:
    case Nil{} _ e:
      Equal.cong(Mm.Buffers, Mu(), z => Me.Read(z, c, j), m, u, K.some.inj(Mm.Buffers, m, u, e))
    case Con{Nc.Note{+b, +i, +x}, +rest} Tuple{f, r} e:
      puts.reads.of(b, i, x, rest, ts, c, j, m, u, f, g, mid.of(Me.Write(m, b, i, x), rest, u, e), k => p => puts.reads(rest, ts, c, j, k, u, r, p, g))

def Wrote2(+ps: Ps(), +u: Mm.Buffers, +c: U32, +j: U32, +y: U32, +z: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, z2 => K.P2({Me.Write(u, c, j, y) == Some{z2} : Ms()}, {Puts(ps, z) == Some{z2} : Ms()})>

def puts.next(+b: U32, +i: U32, +x: U32, +rest: Ps(), +ts: T.Touches(), +k: Mm.Buffers, +u: Mm.Buffers, +c: U32, +j: U32, +y: U32, +z: Mm.Buffers,
  h: Sigma<&2, &2, Mm.Buffers, k2 => K.P2({Me.Write(k, c, j, y) == Some{k2} : Ms()}, Nc.Noted(Nc.Note{b, i, x}, ts, z, k2))>, next: @+k2: Mm.Buffers -> {Me.Write(k, c, j, y) == Some{k2} : Ms()} -> Wrote2(rest, u, c, j, y, k2)) -> Wrote2(Con{Nc.Note{b, i, x}, rest}, u, c, j, y, z):
  (+k2, h1) = h
  (e, h2) = h1
  (_, +w) = h2
  %Equal.sym(Ms(), Me.Write(z, b, i, x), Some{k2}, w) : Sigma<&2, &2, Mm.Buffers, z2 => K.P2({Me.Write(u, c, j, y) == Some{z2} : Ms()}, {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, u => Puts(rest, u)) == Some{z2} : Ms()})>
  next(k2)(e)

def puts.writes.of(+b: U32, +i: U32, +x: U32, +rest: Ps(), +ts: T.Touches(), +c: U32, +j: U32, +y: U32, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +f: Nc.Free(ts, b, i), +g: St.In(T.Touch{True{}, c, j}, ts), +p: {Me.Write(m, c, j, y) == Some{z} : Ms()}, h: Mid(m, b, i, x, rest, u),
  next: @+k: Mm.Buffers -> {Puts(rest, k) == Some{u} : Ms()} -> @+k2: Mm.Buffers -> {Me.Write(k, c, j, y) == Some{k2} : Ms()} -> Wrote2(rest, u, c, j, y, k2)) -> Wrote2(Con{Nc.Note{b, i, x}, rest}, u, c, j, y, z):
  (+k, h1) = h
  (+e, r) = h1
  puts.next(b, i, x, rest, ts, k, u, c, j, y, z, Nc.note.writes(Nc.Note{b, i, x}, ts, c, j, y, m, k, z, (f, e), g, p), next(k)(r))

def puts.writes(ps: Ps(), +ts: T.Touches(), +c: U32, +j: U32, +y: U32, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, fs: Frees(ps, ts), e: {Puts(ps, m) == Some{u} : Ms()}, +g: St.In(T.Touch{True{}, c, j}, ts), +p: {Me.Write(m, c, j, y) == Some{z} : Ms()}) -> Wrote2(ps, u, c, j, y, z):
  match ps fs e:
    case Nil{} _ e:
      (z, ((%K.some.inj(Mm.Buffers, m, u, e) : {Me.Write(_, c, j, y) == Some{z} : Ms()}; p), {==}))
    case Con{Nc.Note{+b, +i, +x}, +rest} Tuple{f, r} e:
      puts.writes.of(b, i, x, rest, ts, c, j, y, m, u, z, f, g, p, mid.of(Me.Write(m, b, i, x), rest, u, e), k => q => k2 => p2 => puts.writes(rest, ts, c, j, y, k, u, k2, r, q, g, p2))

# What the lane sees
# ------------------

# the answer of the host, which the turn after the question reads
def Answer(+u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And({Me.Read(u, 0, 4) == Me.Read(v, 0, 4) : Mu()}, {Me.Read(u, 0, 5) == Me.Read(v, 0, 5) : Mu()})

# as View.same for a lane l > 0, with the answer
def Like(+n: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Answer(u, v), Gc.And(Sc.Buffer.same(u, v, 1), Gc.And(Sc.Buffer.same(u, v, 3), S.Words.both(n, u, 0, 16n, v, 0, 16n))))

# the word is one of those that are the same: a word of the cells or of the program, one of the n words of control, or one of the answer
def Touch.own(+n: Nat, t: T.Touch) -> Data:
  match t:
    case T.Touch{_, +b, +i}:
      Gc.Alt({b == 1 : U32}, Gc.Alt({b == 3 : U32}, Gc.Alt(Gc.And({b == 0 : U32}, Sigma<&2, &2, Nat, p => Gc.And(Gc.Le(1n+p, n), {i == Gr.U(Nat.add(16n, p)) : U32})>), Gc.And({b == 0 : U32}, Gc.Alt({i == 4 : U32}, {i == 5 : U32})))))

def Touches.own(ts: T.Touches(), +n: Nat) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      Gc.And(Touch.own(n, t), Touches.own(rest, n))

def own.at(ts: T.Touches(), +n: Nat, +t: T.Touch, h: Touches.own(ts, n), g: St.In(t, ts)) -> Touch.own(n, t):
  match ts h g:
    case Nil{} _ z:
      Empty.absurd(Touch.own(n, t), z)
    case Con{+x, rest} Tuple{a, _} Inl{+e}:
      %Equal.sym(T.Touch, t, x, e) : Touch.own(n, _)
      a
    case Con{+x, rest} Tuple{_, r} Inr{z}:
      own.at(rest, n, t, r, z)

def le.drop(p: Nat, q: Nat, h: Gc.Le(1n+p, 1n+q), ne: {Nat.is_eq(p, q) == False{} : Bool}) -> Gc.Le(1n+p, q):
  match p q h ne:
    case 0n 0n _ ne:
      K.ft(Gc.Le(1n, 0n), ne)
    case 0n 1n+r _ _:
      K.le.of_zero(r)
    case 1n+s 0n h _:
      K.ff(Gc.Le(2n+s, 0n), h)
    case 1n+s 1n+r h ne:
      le.drop(s, r, h, ne)

def Word.same(+p: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  {Me.Read(u, 0, Gr.U(Nat.add(16n, p))) == Me.Read(v, 0, Gr.U(Nat.add(16n, p))) : Mu()}

def both.if(b: Bool, +p: Nat, +q: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +e: {Nat.is_eq(p, q) == b : Bool}, l: Gc.Le(1n+p, 1n+q), a: Word.same(q, u, v), next: Gc.Le(1n+p, q) -> Word.same(p, u, v)) -> Word.same(p, u, v):
  match b:
    case True{}:
      %Equal.sym(Nat, p, q, K.eq.nat(p, q, e)) : Word.same(_, u, v)
      a
    case False{}:
      next(le.drop(p, q, l, e))

def both.at(n: Nat, +p: Nat, +u: Mm.Buffers, +v: Mm.Buffers, l: Gc.Le(1n+p, n), h: S.Words.both(n, u, 0, 16n, v, 0, 16n)) -> Word.same(p, u, v):
  match n l h:
    case 0n l _:
      K.ff(Word.same(p, u, v), l)
    case 1n++q l Tuple{a, r}:
      both.if(Nat.is_eq(p, q), p, q, u, v, {==}, l, a, k => both.at(q, p, u, v, k, r))

def buffer.read(+u: Mm.Buffers, +v: Mm.Buffers, +b: U32, +j: U32, h: Sc.Buffer.same(u, v, b)) -> {Me.Read(u, b, j) == Me.Read(v, b, j) : Mu()}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), q => Tm.Reads(q, j), Mm.Buffers.at(u, b), Mm.Buffers.at(v, b), h)

def like.reads(+n: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +w: Bool, +c: U32, +j: U32, +a: Like(n, u, v), o: Touch.own(n, T.Touch{w, c, j})) -> {Me.Read(u, c, j) == Me.Read(v, c, j) : Mu()}:
  match a o:
    case Tuple{_, Tuple{h, _}} Inl{+e}:
      %Equal.sym(U32, c, 1, e) : {Me.Read(u, _, j) == Me.Read(v, _, j) : Mu()}
      buffer.read(u, v, 1, j, h)
    case Tuple{_, Tuple{_, Tuple{h, _}}} Inr{Inl{+e}}:
      %Equal.sym(U32, c, 3, e) : {Me.Read(u, _, j) == Me.Read(v, _, j) : Mu()}
      buffer.read(u, v, 3, j, h)
    case Tuple{_, Tuple{_, Tuple{_, h}}} Inr{Inr{Inl{Tuple{+e, Tuple{+p, Tuple{+l, +f}}}}}}:
      %Equal.sym(U32, c, 0, e) : {Me.Read(u, _, j) == Me.Read(v, _, j) : Mu()}
      %Equal.sym(U32, j, Gr.U(Nat.add(16n, p)), f) : {Me.Read(u, 0, _) == Me.Read(v, 0, _) : Mu()}
      both.at(n, p, u, v, l, h)
    case Tuple{Tuple{h, _}, _} Inr{Inr{Inr{Tuple{+e, Inl{+f}}}}}:
      %Equal.sym(U32, c, 0, e) : {Me.Read(u, _, j) == Me.Read(v, _, j) : Mu()}
      %Equal.sym(U32, j, 4, f) : {Me.Read(u, 0, _) == Me.Read(v, 0, _) : Mu()}
      h
    case Tuple{Tuple{_, h}, _} Inr{Inr{Inr{Tuple{+e, Inr{+f}}}}}:
      %Equal.sym(U32, c, 0, e) : {Me.Read(u, _, j) == Me.Read(v, _, j) : Mu()}
      %Equal.sym(U32, j, 5, f) : {Me.Read(u, 0, _) == Me.Read(v, 0, _) : Mu()}
      h

# After the same write on both sides
# ----------------------------------

def word.after(+u: Mm.Buffers, +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +u2: Mm.Buffers, +v2: Mm.Buffers, +p: Sm.Wrote(u, c, j, y, u2), +q: Sm.Wrote(v, c, j, y, v2), +b: U32, +i: U32, +a: {Me.Read(u, b, i) == Me.Read(v, b, i) : Mu()}) -> {Me.Read(u2, b, i) == Me.Read(v2, b, i) : Mu()}:
  +e = {Wr.Ev.write{c, j, Me.Word.of(y)} : Wr.Ev}
  K.trans3(Mu(), Me.Read(u2, b, i), Tm.New(e, b, i, Me.Read(u, b, i)), Tm.New(e, b, i, Me.Read(v, b, i)), Me.Read(v2, b, i), Sm.wrote.new(u, c, j, y, u2, p, b, i),
    Equal.cong(Mu(), Mu(), z => Tm.New(e, b, i, z), Me.Read(u, b, i), Me.Read(v, b, i), a), Equal.sym(Mu(), Me.Read(v2, b, i), Tm.New(e, b, i, Me.Read(v, b, i)), Sm.wrote.new(v, c, j, y, v2, q, b, i)))

def words.after(n: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +u2: Mm.Buffers, +v2: Mm.Buffers, +p: Sm.Wrote(u, c, j, y, u2), +q: Sm.Wrote(v, c, j, y, v2), h: S.Words.both(n, u, 0, 16n, v, 0, 16n)) -> S.Words.both(n, u2, 0, 16n, v2, 0, 16n):
  match n h:
    case 0n _:
      Unit{}
    case 1n++k Tuple{+a, r}:
      (word.after(u, v, c, j, y, u2, v2, p, q, 0, Gr.U(Nat.add(16n, k)), a), words.after(k, u, v, c, j, y, u2, v2, p, q, r))

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# the buffer b after a write into the buffer c
def Put.at(same: Bool, +j: U32, +y: U32, +q: Mb()) -> Mb():
  match same:
    case True{}:
      Maybe.map(&2, Mm.Buffer, Mm.Buffer, d => Mm.Buffer.with_word(d, j, Me.Word.of(y)), q)
    case False{}:
      q

def put.if(s: Bool, +u: Mm.Buffers, +c: U32, +j: U32, +y: U32, +d: Mm.Buffer, +b: U32, +e: {U32.is_eq(b, c) == s : Bool}, +f: {Mm.Buffers.at(u, c) == Some{d} : Mb()}) ->
  {Mm.Buffers.at(Mm.Buffers.with(u, c, Mm.Buffer.with_word(d, j, Me.Word.of(y))), b) == Put.at(s, j, y, Mm.Buffers.at(u, b)) : Mb()}:
  match s:
    case False{}:
      Wr.at.other(u, c, b, Mm.Buffer.with_word(d, j, Me.Word.of(y)), e)
    case True{}:
      %Equal.sym(U32, b, c, U.u32.eq(b, c, e)) : {Mm.Buffers.at(Mm.Buffers.with(u, c, Mm.Buffer.with_word(d, j, Me.Word.of(y))), _) == Put.at(True{}, j, y, Mm.Buffers.at(u, _)) : Mb()}
      %Equal.sym(Mb(), Mm.Buffers.at(u, c), Some{d}, f) : {Mm.Buffers.at(Mm.Buffers.with(u, c, Mm.Buffer.with_word(d, j, Me.Word.of(y))), c) == Put.at(True{}, j, y, _) : Mb()}
      Wr.at.new(u, c, Mm.Buffer.with_word(d, j, Me.Word.of(y)))

def put.at(s: Bool, +u: Mm.Buffers, +c: U32, +j: U32, +y: U32, +u2: Mm.Buffers, +b: U32, +e: {U32.is_eq(b, c) == s : Bool}, p: Sm.Wrote(u, c, j, y, u2)) -> {Mm.Buffers.at(u2, b) == Put.at(s, j, y, Mm.Buffers.at(u, b)) : Mb()}:
  (+d, p1) = p
  (+f, g) = p1
  %g : {Mm.Buffers.at(_, b) == Put.at(s, j, y, Mm.Buffers.at(u, b)) : Mb()}
  put.if(s, u, c, j, y, d, b, e, f)

def buffer.after(+u: Mm.Buffers, +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +u2: Mm.Buffers, +v2: Mm.Buffers, +p: Sm.Wrote(u, c, j, y, u2), +q: Sm.Wrote(v, c, j, y, v2), +b: U32, h: Sc.Buffer.same(u, v, b)) -> Sc.Buffer.same(u2, v2, b):
  +s = U32.is_eq(b, c)
  K.trans3(Mb(), Mm.Buffers.at(u2, b), Put.at(s, j, y, Mm.Buffers.at(u, b)), Put.at(s, j, y, Mm.Buffers.at(v, b)), Mm.Buffers.at(v2, b), put.at(s, u, c, j, y, u2, b, {==}, p),
    Equal.cong(Mb(), Mb(), z => Put.at(s, j, y, z), Mm.Buffers.at(u, b), Mm.Buffers.at(v, b), h), Equal.sym(Mb(), Mm.Buffers.at(v2, b), Put.at(s, j, y, Mm.Buffers.at(v, b)), put.at(s, v, c, j, y, v2, b, {==}, q)))

def like.after(+n: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +u2: Mm.Buffers, +v2: Mm.Buffers, +p: Sm.Wrote(u, c, j, y, u2), +q: Sm.Wrote(v, c, j, y, v2), a: Like(n, u, v)) -> Like(n, u2, v2):
  (g, a0) = a
  (g4, g5) = g
  (h1, a1) = a0
  (h3, h0) = a1
  ((word.after(u, v, c, j, y, u2, v2, p, q, 0, 4, g4), word.after(u, v, c, j, y, u2, v2, p, q, 0, 5, g5)), (buffer.after(u, v, c, j, y, u2, v2, p, q, 1, h1), (buffer.after(u, v, c, j, y, u2, v2, p, q, 3, h3), words.after(n, u, v, c, j, y, u2, v2, p, q, h0))))

def Wrote3(+n: Nat, +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +u2: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, v2 => K.P2({Me.Write(v, c, j, y) == Some{v2} : Ms()}, Like(n, u2, v2))>

def like.write(+n: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +u2: Mm.Buffers, +a: Like(n, u, v), +p: Sm.Wrote(u, c, j, y, u2), h: Sm.Writes(v, c, j, y)) -> Wrote3(n, v, c, j, y, u2):
  (+v2, h1) = h
  (e, +q) = h1
  (v2, (e, like.after(n, u, v, c, j, y, u2, v2, p, q, a)))

def like.writes(+n: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +u2: Mm.Buffers, +a: Like(n, u, v), o: Touch.own(n, T.Touch{True{}, c, j}), e: {Me.Write(u, c, j, y) == Some{u2} : Ms()}) -> Wrote3(n, v, c, j, y, u2):
  +w = Nc.wrote.of(u, c, j, y, u2, e)
  like.write(n, u, v, c, j, y, u2, a, K.p2.fst(Sm.Wrote(u, c, j, y, u2), Yes(Maybe.is_some(&2, U32, Me.Read(u, c, j))), w),
    Sm.writes(Mm.Buffers.at(v, c), v, c, j, y, {==}, Sm.some.yes(Me.Read(u, c, j), Me.Read(v, c, j), like.reads(n, u, v, True{}, c, j, a, o), K.p2.snd(Sm.Wrote(u, c, j, y, u2), Yes(Maybe.is_some(&2, U32, Me.Read(u, c, j))), w))))

# Both together
# -------------

type Way is Data:
  Way{n: Nat, ps: Ps()}

# w with the notes ps is what the lane sees, v; and ts has only words that are the same on both sides
def Seen(q: Way, ts: T.Touches(), w: Mm.Buffers, v: Mm.Buffers) -> Data:
  match q:
    case Way{+n, +ps}:
      K.P2(K.P2(Frees(ps, ts), Touches.own(ts, n)), Sigma<&2, &2, Mm.Buffers, t => K.P2({Puts(ps, w) == Some{t} : Ms()}, Like(n, t, v))>)

def seen.reads(+q: Way, +ts: T.Touches(), +c: U32, +j: U32, +w: Mm.Buffers, +v: Mm.Buffers, +a: Seen(q, ts, w, v), +g: St.In(T.Touch{False{}, c, j}, ts)) -> {Me.Read(w, c, j) == Me.Read(v, c, j) : Mu()}:
  match q a:
    case Way{+n, +ps} Tuple{Tuple{+f, +o}, Tuple{+t, Tuple{+e, +l}}}:
      Equal.trans(Mu(), Me.Read(w, c, j), Me.Read(t, c, j), Me.Read(v, c, j), puts.reads(ps, ts, c, j, w, t, f, e, g), like.reads(n, t, v, False{}, c, j, l, own.at(ts, n, T.Touch{False{}, c, j}, o, g)))

def Goal(+q: Way, +ts: T.Touches(), +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +z: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, v2 => K.P2({Me.Write(v, c, j, y) == Some{v2} : Ms()}, Seen(q, ts, z, v2))>

def seen.join(+n: Nat, +ps: Ps(), +ts: T.Touches(), +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +z: Mm.Buffers, +t2: Mm.Buffers, f: Frees(ps, ts), o: Touches.own(ts, n), e: {Puts(ps, z) == Some{t2} : Ms()}, h: Wrote3(n, v, c, j, y, t2)) -> Goal(Way{n, ps}, ts, v, c, j, y, z):
  (+v2, h1) = h
  (r, l) = h1
  (v2, (r, ((f, o), (t2, (e, l)))))

def seen.put(+n: Nat, +ps: Ps(), +ts: T.Touches(), +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +z: Mm.Buffers, +t: Mm.Buffers, +f: Frees(ps, ts), +o: Touches.own(ts, n), +l: Like(n, t, v), +g: St.In(T.Touch{True{}, c, j}, ts), h: Wrote2(ps, t, c, j, y, z)) -> Goal(Way{n, ps}, ts, v, c, j, y, z):
  (+t2, h1) = h
  (r, e) = h1
  seen.join(n, ps, ts, v, c, j, y, z, t2, f, o, e, like.writes(n, t, v, c, j, y, t2, l, own.at(ts, n, T.Touch{True{}, c, j}, o, g), r))

def seen.writes(+q: Way, +ts: T.Touches(), +c: U32, +j: U32, +y: U32, +w: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +a: Seen(q, ts, w, v), +g: St.In(T.Touch{True{}, c, j}, ts), +p: {Me.Write(w, c, j, y) == Some{z} : Ms()}) -> Goal(q, ts, v, c, j, y, z):
  match q a:
    case Way{+n, +ps} Tuple{Tuple{+f, +o}, Tuple{+t, Tuple{+e, +l}}}:
      seen.put(n, ps, ts, v, c, j, y, z, t, f, o, l, g, puts.writes(ps, ts, c, j, y, w, t, z, f, e, g, p))

# LEMMA
def code(+q: Way, +c: Sh.Code, +l: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +ts: T.Touches(), +w: Mm.Buffers, +v: Mm.Buffers, +s: Me.St, h: {Me.Code.run(c, l, k, i, vs, w) == Some{s} : Maybe<&2, Me.St>},
  +tc: Xt.Subs(T.Code.touches(c, l, k, i, vs, w), ts), +a: Seen(q, ts, w, v)) -> Lc.Res(~Way, ~Seen, q, ts, Me.Code.run(c, l, k, i, vs, v), s):
  Lc.code(~Way, ~Seen, ~seen.reads, ~seen.writes, q, c, l, k, i, vs, ts, w, v, s, h, tc, a)

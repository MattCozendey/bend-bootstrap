# The buffers of a walk and what the lane sees: one form for each turn
# ====================================================================
#
# For each lane, also the first one. rs: which words of control are the same on both sides, besides the registers and the frames of the machine: Scan for a collection in bulk, Heard for the answer of the host. LEMMA turn: a
# code that touches only such words does on what the lane sees, v, what it does on the buffers w of the walk; and the same notes on the end of the one are what the lane sees at the end of the other.
#
# It is lanes_scan_view.bend of the bulk with a list in place of the four words of a scan.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_step.bend as St
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/together_same.bend as Sm
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/like_code.bend as Lc
import ../../Machine/proofs/note_code.bend as Nc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# How many words of the machine are the same, from the word 16 on, and where those of the scan are
def Room(+two: Nat) -> Nat:
  Nat.sub(Sl.Slice.links(two), 16n)

# n words of control from the word a on
type Range is Data:
  Range{a: Nat, n: Nat}

def Rs() -> Data:
  List<&2, Range>

# what a collection in bulk keeps behind the machine (Scan.same of lanes_now.bend), and the answer of the host
def Scan(+two: Nat) -> Range:
  Range{Nat.add(Sl.Slice.links(two), 96n), 4n}

def Heard() -> Range:
  Range{4n, 2n}

def Known(rs: Rs(), +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Range{+a, +n}, rest}:
      Gc.And(S.Words.both(n, u, 0, a, v, 0, a), Known(rest, u, v))

# View.same, and these words
def Like(+l: Nat, +two: Nat, +rs: Rs(), +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(S.View.same(l, u, v, two), Known(rs, u, v))

def In(+n: Nat, +a: Nat, +i: U32) -> Data:
  Sigma<&2, &2, Nat, p => Gc.And(Gc.Le(1n+p, n), {i == Gr.U(Nat.add(a, p)) : U32})>

def In.one(rs: Rs(), +i: U32) -> Data:
  match rs:
    case Nil{}:
      Empty
    case Con{Range{+a, +n}, rest}:
      Gc.Alt(In(n, a, i), In.one(rest, i))

# the word is one of those that are the same: a word of the cells or of the program, a register, a word of a frame, or one of rs
def Touch.own(+two: Nat, +rs: Rs(), t: T.Touch) -> Data:
  match t:
    case T.Touch{_, +b, +i}:
      Gc.Alt({b == 1 : U32}, Gc.Alt({b == 3 : U32}, Gc.And({b == 0 : U32}, Gc.Alt(In(Room(two), 16n, i), In.one(rs, i)))))

def Touches.own(ts: T.Touches(), +two: Nat, +rs: Rs()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      Gc.And(Touch.own(two, rs, t), Touches.own(rest, two, rs))

def own.at(ts: T.Touches(), +two: Nat, +rs: Rs(), +t: T.Touch, h: Touches.own(ts, two, rs), g: St.In(t, ts)) -> Touch.own(two, rs, t):
  match ts h g:
    case Nil{} _ z:
      Empty.absurd(Touch.own(two, rs, t), z)
    case Con{+x, rest} Tuple{a, _} Inl{+e}:
      %Equal.sym(T.Touch, t, x, e) : Touch.own(two, rs, _)
      a
    case Con{+x, rest} Tuple{_, r} Inr{z}:
      own.at(rest, two, rs, t, r, z)

# Reads
# -----

def Word.same(+a: Nat, +p: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  {Me.Read(u, 0, Gr.U(Nat.add(a, p))) == Me.Read(v, 0, Gr.U(Nat.add(a, p))) : O.Mu()}

def both.if(b: Bool, +a: Nat, +p: Nat, +q: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +e: {Nat.is_eq(p, q) == b : Bool}, l: Gc.Le(1n+p, 1n+q), h: Word.same(a, q, u, v), next: Gc.Le(1n+p, q) -> Word.same(a, p, u, v)) -> Word.same(a, p, u, v):
  match b:
    case True{}:
      %Equal.sym(Nat, p, q, K.eq.nat(p, q, e)) : Word.same(a, _, u, v)
      h
    case False{}:
      next(O.le.drop(p, q, l, e))

def both.at(n: Nat, +a: Nat, +p: Nat, +u: Mm.Buffers, +v: Mm.Buffers, l: Gc.Le(1n+p, n), h: S.Words.both(n, u, 0, a, v, 0, a)) -> Word.same(a, p, u, v):
  match n l h:
    case 0n l _:
      K.ff(Word.same(a, p, u, v), l)
    case 1n++q l Tuple{b, r}:
      both.if(Nat.is_eq(p, q), a, p, q, u, v, {==}, l, b, k => both.at(q, a, p, u, v, k, r))

def in.read(+n: Nat, +a: Nat, +i: U32, +u: Mm.Buffers, +v: Mm.Buffers, h: S.Words.both(n, u, 0, a, v, 0, a), o: In(n, a, i)) -> {Me.Read(u, 0, i) == Me.Read(v, 0, i) : O.Mu()}:
  match o:
    case Tuple{+p, Tuple{l, +f}}:
      %Equal.sym(U32, i, Gr.U(Nat.add(a, p)), f) : {Me.Read(u, 0, _) == Me.Read(v, 0, _) : O.Mu()}
      both.at(n, a, p, u, v, l, h)

def known.read(rs: Rs(), +i: U32, +u: Mm.Buffers, +v: Mm.Buffers, h: Known(rs, u, v), o: In.one(rs, i)) -> {Me.Read(u, 0, i) == Me.Read(v, 0, i) : O.Mu()}:
  match rs h o:
    case Nil{} _ z:
      Empty.absurd({Me.Read(u, 0, i) == Me.Read(v, 0, i) : O.Mu()}, z)
    case Con{Range{+a, +n}, rest} Tuple{b, _} Inl{k}:
      in.read(n, a, i, u, v, b, k)
    case Con{Range{+a, +n}, rest} Tuple{_, r} Inr{k}:
      known.read(rest, i, u, v, r, k)

# the parts of View.same
def Parts(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Sc.Buffer.same(u, v, 1), Gc.And(Sc.Buffer.same(u, v, 3), S.Words.both(Room(two), u, 0, 16n, v, 0, 16n)))

def parts(l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, h: S.View.same(l, u, v, two)) -> Parts(two, u, v):
  match l h:
    case 0n Tuple{Tuple{a, Tuple{_, c}}, w}:
      (a, (c, w))
    case 1n+_ g:
      g

def like.parts(+two: Nat, +rs: Rs(), +u: Mm.Buffers, +v: Mm.Buffers, +w: Bool, +c: U32, +j: U32, a: Parts(two, u, v), s: Known(rs, u, v), o: Touch.own(two, rs, T.Touch{w, c, j})) -> {Me.Read(u, c, j) == Me.Read(v, c, j) : O.Mu()}:
  match a o:
    case Tuple{h, _} Inl{+e}:
      %Equal.sym(U32, c, 1, e) : {Me.Read(u, _, j) == Me.Read(v, _, j) : O.Mu()}
      O.buffer.read(u, v, 1, j, h)
    case Tuple{_, Tuple{h, _}} Inr{Inl{+e}}:
      %Equal.sym(U32, c, 3, e) : {Me.Read(u, _, j) == Me.Read(v, _, j) : O.Mu()}
      O.buffer.read(u, v, 3, j, h)
    case Tuple{_, Tuple{_, h}} Inr{Inr{Tuple{+e, Inl{i}}}}:
      %Equal.sym(U32, c, 0, e) : {Me.Read(u, _, j) == Me.Read(v, _, j) : O.Mu()}
      in.read(Room(two), 16n, j, u, v, h, i)
    case Tuple{_, Tuple{_, _}} Inr{Inr{Tuple{+e, Inr{i}}}}:
      %Equal.sym(U32, c, 0, e) : {Me.Read(u, _, j) == Me.Read(v, _, j) : O.Mu()}
      known.read(rs, j, u, v, s, i)

def like.reads(+l: Nat, +two: Nat, +rs: Rs(), +u: Mm.Buffers, +v: Mm.Buffers, +w: Bool, +c: U32, +j: U32, a: Like(l, two, rs, u, v), o: Touch.own(two, rs, T.Touch{w, c, j})) -> {Me.Read(u, c, j) == Me.Read(v, c, j) : O.Mu()}:
  match a:
    case Tuple{h, s}:
      like.parts(two, rs, u, v, w, c, j, parts(l, two, u, v, h), s, o)

# Writes
# ------

def words.after(n: Nat, +a: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +u2: Mm.Buffers, +v2: Mm.Buffers, +p: Sm.Wrote(u, c, j, y, u2), +q: Sm.Wrote(v, c, j, y, v2), h: S.Words.both(n, u, 0, a, v, 0, a)) -> S.Words.both(n, u2, 0, a, v2, 0, a):
  match n h:
    case 0n _:
      Unit{}
    case 1n++k Tuple{+b, r}:
      (O.word.after(u, v, c, j, y, u2, v2, p, q, 0, Gr.U(Nat.add(a, k)), b), words.after(k, a, u, v, c, j, y, u2, v2, p, q, r))

def known.after(rs: Rs(), +u: Mm.Buffers, +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +u2: Mm.Buffers, +v2: Mm.Buffers, +p: Sm.Wrote(u, c, j, y, u2), +q: Sm.Wrote(v, c, j, y, v2), h: Known(rs, u, v)) -> Known(rs, u2, v2):
  match rs h:
    case Nil{} _:
      Unit{}
    case Con{Range{+a, +n}, rest} Tuple{b, r}:
      (words.after(n, a, u, v, c, j, y, u2, v2, p, q, b), known.after(rest, u, v, c, j, y, u2, v2, p, q, r))

def view.after(l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +u2: Mm.Buffers, +v2: Mm.Buffers, +p: Sm.Wrote(u, c, j, y, u2), +q: Sm.Wrote(v, c, j, y, v2), h: S.View.same(l, u, v, two)) -> S.View.same(l, u2, v2, two):
  match l h:
    case 0n Tuple{Tuple{a, Tuple{b, d}}, w}:
      ((O.buffer.after(u, v, c, j, y, u2, v2, p, q, 1, a), (O.buffer.after(u, v, c, j, y, u2, v2, p, q, 2, b), O.buffer.after(u, v, c, j, y, u2, v2, p, q, 3, d))), words.after(Room(two), 16n, u, v, c, j, y, u2, v2, p, q, w))
    case 1n+_ Tuple{a, Tuple{d, w}}:
      (O.buffer.after(u, v, c, j, y, u2, v2, p, q, 1, a), (O.buffer.after(u, v, c, j, y, u2, v2, p, q, 3, d), words.after(Room(two), 16n, u, v, c, j, y, u2, v2, p, q, w)))

def Wrote3(+l: Nat, +two: Nat, +rs: Rs(), +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +u2: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, v2 => K.P2({Me.Write(v, c, j, y) == Some{v2} : O.Ms()}, Like(l, two, rs, u2, v2))>

def like.write(+l: Nat, +two: Nat, +rs: Rs(), +u: Mm.Buffers, +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +u2: Mm.Buffers, a: Like(l, two, rs, u, v), +p: Sm.Wrote(u, c, j, y, u2), h: Sm.Writes(v, c, j, y)) -> Wrote3(l, two, rs, v, c, j, y, u2):
  match a h:
    case Tuple{g, s} Tuple{+v2, Tuple{e, +q}}:
      (v2, (e, (view.after(l, two, u, v, c, j, y, u2, v2, p, q, g), known.after(rs, u, v, c, j, y, u2, v2, p, q, s))))

def like.writes(+l: Nat, +two: Nat, +rs: Rs(), +u: Mm.Buffers, +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +u2: Mm.Buffers, +a: Like(l, two, rs, u, v), o: Touch.own(two, rs, T.Touch{True{}, c, j}), e: {Me.Write(u, c, j, y) == Some{u2} : O.Ms()}) -> Wrote3(l, two, rs, v, c, j, y, u2):
  +w = Nc.wrote.of(u, c, j, y, u2, e)
  like.write(l, two, rs, u, v, c, j, y, u2, a, K.p2.fst(Sm.Wrote(u, c, j, y, u2), Yes(Maybe.is_some(&2, U32, Me.Read(u, c, j))), w),
    Sm.writes(Mm.Buffers.at(v, c), v, c, j, y, {==}, Sm.some.yes(Me.Read(u, c, j), Me.Read(v, c, j), like.reads(l, two, rs, u, v, True{}, c, j, a, o), K.p2.snd(Sm.Wrote(u, c, j, y, u2), Yes(Maybe.is_some(&2, U32, Me.Read(u, c, j))), w))))

# With the notes
# --------------

type Way is Data:
  Way{l: Nat, two: Nat, rs: Rs(), ps: O.Ps()}

def Seen(q: Way, ts: T.Touches(), w: Mm.Buffers, v: Mm.Buffers) -> Data:
  match q:
    case Way{+l, +two, +rs, +ps}:
      K.P2(K.P2(O.Frees(ps, ts), Touches.own(ts, two, rs)), Sigma<&2, &2, Mm.Buffers, t => K.P2({O.Puts(ps, w) == Some{t} : O.Ms()}, Like(l, two, rs, t, v))>)

def seen.reads(+q: Way, +ts: T.Touches(), +c: U32, +j: U32, +w: Mm.Buffers, +v: Mm.Buffers, +a: Seen(q, ts, w, v), +g: St.In(T.Touch{False{}, c, j}, ts)) -> {Me.Read(w, c, j) == Me.Read(v, c, j) : O.Mu()}:
  match q a:
    case Way{+l, +two, +rs, +ps} Tuple{Tuple{+f, +o}, Tuple{+t, Tuple{+e, +k}}}:
      Equal.trans(O.Mu(), Me.Read(w, c, j), Me.Read(t, c, j), Me.Read(v, c, j), O.puts.reads(ps, ts, c, j, w, t, f, e, g), like.reads(l, two, rs, t, v, False{}, c, j, k, own.at(ts, two, rs, T.Touch{False{}, c, j}, o, g)))

def Goal(+q: Way, +ts: T.Touches(), +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +z: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, v2 => K.P2({Me.Write(v, c, j, y) == Some{v2} : O.Ms()}, Seen(q, ts, z, v2))>

def seen.join(+l: Nat, +two: Nat, +rs: Rs(), +ps: O.Ps(), +ts: T.Touches(), +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +z: Mm.Buffers, +t2: Mm.Buffers, f: O.Frees(ps, ts), o: Touches.own(ts, two, rs), e: {O.Puts(ps, z) == Some{t2} : O.Ms()}, h: Wrote3(l, two, rs, v, c, j, y, t2)) -> Goal(Way{l, two, rs, ps}, ts, v, c, j, y, z):
  match h:
    case Tuple{+v2, Tuple{r, k}}:
      (v2, (r, ((f, o), (t2, (e, k)))))

def seen.put(+l: Nat, +two: Nat, +rs: Rs(), +ps: O.Ps(), +ts: T.Touches(), +v: Mm.Buffers, +c: U32, +j: U32, +y: U32, +z: Mm.Buffers, +t: Mm.Buffers, +f: O.Frees(ps, ts), +o: Touches.own(ts, two, rs), +k: Like(l, two, rs, t, v), +g: St.In(T.Touch{True{}, c, j}, ts), h: O.Wrote2(ps, t, c, j, y, z)) -> Goal(Way{l, two, rs, ps}, ts, v, c, j, y, z):
  match h:
    case Tuple{+t2, Tuple{r, e}}:
      seen.join(l, two, rs, ps, ts, v, c, j, y, z, t2, f, o, e, like.writes(l, two, rs, t, v, c, j, y, t2, k, own.at(ts, two, rs, T.Touch{True{}, c, j}, o, g), r))

def seen.writes(+q: Way, +ts: T.Touches(), +c: U32, +j: U32, +y: U32, +w: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +a: Seen(q, ts, w, v), +g: St.In(T.Touch{True{}, c, j}, ts), +p: {Me.Write(w, c, j, y) == Some{z} : O.Ms()}) -> Goal(q, ts, v, c, j, y, z):
  match q a:
    case Way{+l, +two, +rs, +ps} Tuple{Tuple{+f, +o}, Tuple{+t, Tuple{+e, +k}}}:
      seen.put(l, two, rs, ps, ts, v, c, j, y, z, t, f, o, k, g, O.puts.writes(ps, ts, c, j, y, w, t, z, f, e, g, p))

# One code on both sides
# ----------------------

# the lane l sees v where the walk is at w, with ys noted behind n others: these clauses of N.Lane.goes
def Sees(+l: Nat, +two: Nat, +rs: Rs(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, t => K.P2({N.Notes.put(ys, n, s, w) == Some{t} : O.Ms()}, Like(l, two, rs, t, v))>

# WHAT THE OWNER OF A TURN SHOWS: the words that it touches are none that the lane noted, and of control only registers, words of frames and those of rs
def Fine(+two: Nat, +rs: Rs(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +ts: T.Touches()) -> Data:
  K.P2(O.Frees(On.Notes(ys, n, s), ts), Touches.own(ts, two, rs))

def After.sees(+l: Nat, +two: Nat, +rs: Rs(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +ws: List<&2, U32>, +w2: Mm.Buffers, r: Maybe<&2, Me.St>) -> Data:
  Sigma<&2, &2, Mm.Buffers, v2 => K.P2({r == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>}, Sees(l, two, rs, ys, n, s, w2, v2))>

def seen.to(+l: Nat, +two: Nat, +rs: Rs(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +ts: T.Touches(), +w: Mm.Buffers, +v: Mm.Buffers, f: Fine(two, rs, ys, n, s, ts), h: Sees(l, two, rs, ys, n, s, w, v)) -> Seen(Way{l, two, rs, On.Notes(ys, n, s)}, ts, w, v):
  match h:
    case Tuple{+t, Tuple{e, a}}:
      (f, (t, (Equal.trans(O.Ms(), O.Puts(On.Notes(ys, n, s), w), N.Notes.put(ys, n, s, w), Some{t}, Equal.sym(O.Ms(), N.Notes.put(ys, n, s, w), O.Puts(On.Notes(ys, n, s), w), On.notes(ys, n, s, w)), e), a)))

def turn.of(+l: Nat, +two: Nat, +rs: Rs(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +ts: T.Touches(), +ws: List<&2, U32>, +w2: Mm.Buffers, +r: Maybe<&2, Me.St>, h: Lc.Res(~Way, ~Seen, Way{l, two, rs, On.Notes(ys, n, s)}, ts, r, Me.St{ws, w2})) -> After.sees(l, two, rs, ys, n, s, ws, w2, r):
  match h:
    case Tuple{+v2, Tuple{e, Tuple{_, Tuple{+t, Tuple{+p, a}}}}}:
      (v2, (e, (t, (Equal.trans(O.Ms(), N.Notes.put(ys, n, s, w2), O.Puts(On.Notes(ys, n, s), w2), Some{t}, On.notes(ys, n, s, w2), p), a))))

# LEMMA
def turn(+l: Nat, +two: Nat, +rs: Rs(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +c: Sh.Code, +vs: List<&2, U32>, +ws: List<&2, U32>, +w: Mm.Buffers, +v: Mm.Buffers, +w2: Mm.Buffers, h: Sees(l, two, rs, ys, n, s, w, v), +run: {Me.Code.run(c, 0, 0, 0, vs, w) == Some{Me.St{ws, w2}} : Maybe<&2, Me.St>},
  +f: Fine(two, rs, ys, n, s, T.Code.touches(c, 0, 0, 0, vs, w))) -> After.sees(l, two, rs, ys, n, s, ws, w2, Me.Code.run(c, 0, 0, 0, vs, v)):
  +ts = T.Code.touches(c, 0, 0, 0, vs, w)
  turn.of(l, two, rs, ys, n, s, ts, ws, w2, Me.Code.run(c, 0, 0, 0, vs, v), Lc.code(~Way, ~Seen, ~seen.reads, ~seen.writes, Way{l, two, rs, On.Notes(ys, n, s)}, c, 0, 0, 0, vs, ts, w, v, Me.St{ws, w2}, run, Tl.subs.all(ts), seen.to(l, two, rs, ys, n, s, ts, w, v, f, h)))

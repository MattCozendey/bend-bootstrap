# A write to a word that a code does not touch can come before the code or after it
# ==================================================================================
#
# LEMMA code: a run of c on m that touches only words of ts, and a write of x to the word i of the buffer b, which is none of ts: on the buffers after the write c ends with the same variables, and
# with the buffers of its end after the same write. So what a lane notes in its cells does not change what its turns do.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./together.bend as T
import ./together_writes.bend as Wr
import ./together_marks.bend as Ma
import ./together_step.bend as St
import ./together_exp.bend as Xt
import ./together_same.bend as Sm
import ./like_code.bend as Lc

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the write
type Note is Data:
  Note{b: U32, i: U32, x: U32}

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

def Is.at(+c: U32, +j: U32, +b: U32, +i: U32) -> Bool:
  U32.is_eq(c, b) && U32.is_eq(j, i)

# no word of ts is the word i of the buffer b
def Free(ts: T.Touches(), +b: U32, +i: U32) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{T.Touch{_, c, j}, rest}:
      K.P2({Is.at(c, j, b, i) == False{} : Bool}, Free(rest, b, i))

def free.at(ts: T.Touches(), +w: Bool, +c: U32, +j: U32, +b: U32, +i: U32, f: Free(ts, b, i), g: St.In(T.Touch{w, c, j}, ts)) -> {Is.at(c, j, b, i) == False{} : Bool}:
  match ts f g:
    case Nil{} _ z:
      Empty.absurd({Is.at(c, j, b, i) == False{} : Bool}, z)
    case Con{T.Touch{+v, +d, +k}, rest} Tuple{a, _} Inl{+e}:
      %Equal.sym(U32, c, d, Equal.cong(T.Touch, U32, t => Sm.Buf(t), T.Touch{w, c, j}, T.Touch{v, d, k}, e)) : {Is.at(_, j, b, i) == False{} : Bool}
      %Equal.sym(U32, j, k, Equal.cong(T.Touch, U32, t => Sm.Place(t), T.Touch{w, c, j}, T.Touch{v, d, k}, e)) : {Is.at(d, _, b, i) == False{} : Bool}
      a
    case Con{T.Touch{+v, +d, +k}, rest} Tuple{_, r} Inr{z}:
      free.at(rest, w, c, j, b, i, r, z)

# u is m after the write, and no word of ts is the one that it writes
def Noted(p: Note, ts: T.Touches(), m: Mm.Buffers, u: Mm.Buffers) -> Data:
  match p:
    case Note{+b, +i, +x}:
      K.P2(Free(ts, b, i), {Me.Write(m, b, i, x) == Some{u} : Maybe<&2, Mm.Buffers>})

# A read
# ------

def wrote.of(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +u: Mm.Buffers, e: {Me.Write(m, b, i, x) == Some{u} : Maybe<&2, Mm.Buffers>}) -> K.P2(Sm.Wrote(m, b, i, x, u), Yes(Maybe.is_some(&2, U32, Me.Read(m, b, i)))):
  Sm.wrote(Mm.Buffers.at(m, b), m, b, i, x, u, {==}, e)

def read.apart(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +u: Mm.Buffers, w: Sm.Wrote(m, b, i, x, u), +c: U32, +j: U32, +n: {Is.at(c, j, b, i) == False{} : Bool}) -> {Me.Read(u, c, j) == Me.Read(m, c, j) : Mu()}:
  Equal.trans(Mu(), Me.Read(u, c, j), Ma.New(Wr.Ev.write{b, i, Me.Word.of(x)}, c, j, Me.Read(m, c, j)), Me.Read(m, c, j), Sm.wrote.new(m, b, i, x, u, w, c, j),
    Equal.cong(Bool, Mu(), z => Bool.pick(Mu(), z, Maybe.map(&2, U32, U32, _ => U32{Me.Word.of(x)}, Me.Read(m, c, j)), Me.Read(m, c, j)), Is.at(c, j, b, i), False{}, n))

def note.reads(+q: Note, +ts: T.Touches(), +c: U32, +j: U32, +m: Mm.Buffers, +u: Mm.Buffers, +a: Noted(q, ts, m, u), g: St.In(T.Touch{False{}, c, j}, ts)) -> {Me.Read(m, c, j) == Me.Read(u, c, j) : Mu()}:
  match q a:
    case Note{+b, +i, +x} Tuple{f, +e}:
      Equal.sym(Mu(), Me.Read(u, c, j), Me.Read(m, c, j), read.apart(m, b, i, x, u, K.p2.fst(Sm.Wrote(m, b, i, x, u), Yes(Maybe.is_some(&2, U32, Me.Read(m, b, i))), wrote.of(m, b, i, x, u, e)), c, j, free.at(ts, False{}, c, j, b, i, f, g)))

# Two writes
# ----------

def Ev.of(p: Note) -> Wr.Ev:
  match p:
    case Note{b, i, x}:
      Wr.Ev.write{b, i, Me.Word.of(x)}

def wrote.do(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +u: Mm.Buffers, w: Sm.Wrote(m, b, i, x, u)) -> {Wr.Do(Ev.of(Note{b, i, x}), m) == u : Mm.Buffers}:
  (+d, h) = w
  (+e, g) = h
  %Equal.sym(Mb(), Mm.Buffers.at(m, b), Some{d}, e) : {Wr.Put.at(_, m, b, i, Me.Word.of(x)) == u : Mm.Buffers}
  g

def apart.if(p: Bool, q: Bool, h: {p && q == False{} : Bool}) -> Yes((Bool.not(p) || Bool.not(q)) || False{}):
  match p q:
    case True{} True{}:
      K.ft(Yes(False{}), h)
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def apart.of(+c: U32, +j: U32, +b: U32, +i: U32, h: {Is.at(c, j, b, i) == False{} : Bool}) -> Yes(T.Touch.is_apart(T.Touch{True{}, c, j}, T.Touch{True{}, b, i})):
  apart.if(U32.is_eq(c, b), U32.is_eq(j, i), h)

def is.flip(+c: U32, +j: U32, +b: U32, +i: U32) -> {Is.at(b, i, c, j) == Is.at(c, j, b, i) : Bool}:
  %Equal.sym(Bool, U32.is_eq(b, c), U32.is_eq(c, b), Q.eq.sym(c, b, U32.is_eq(c, b), {==})) : {_ && U32.is_eq(i, j) == Is.at(c, j, b, i) : Bool}
  %Equal.sym(Bool, U32.is_eq(i, j), U32.is_eq(j, i), Q.eq.sym(j, i, U32.is_eq(j, i), {==})) : {U32.is_eq(c, b) && _ == Is.at(c, j, b, i) : Bool}
  {==}

def Both(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +u: Mm.Buffers, +c: U32, +j: U32, +y: U32, +z: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, z2 => K.P2({Me.Write(u, c, j, y) == Some{z2} : Maybe<&2, Mm.Buffers>}, {Me.Write(z, b, i, x) == Some{z2} : Maybe<&2, Mm.Buffers>})>

def both.of(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +u: Mm.Buffers, +c: U32, +j: U32, +y: U32, +z: Mm.Buffers, +n: {Is.at(c, j, b, i) == False{} : Bool}, +wu: Sm.Wrote(m, b, i, x, u), +wz: Sm.Wrote(m, c, j, y, z), k: Sm.Writes(u, c, j, y), l: Sm.Writes(z, b, i, x)) -> Both(m, b, i, x, u, c, j, y, z):
  (+z1, k1) = k
  (+e1, w1) = k1
  (+z2, l1) = l
  (+e2, w2) = l1
  +ev = Ev.of(Note{b, i, x})
  +ew = Ev.of(Note{c, j, y})
  +g1 = Equal.trans(Mm.Buffers, z1, Wr.Do(ew, u), Wr.Do(ew, Wr.Do(ev, m)), Equal.sym(Mm.Buffers, Wr.Do(ew, u), z1, wrote.do(u, c, j, y, z1, w1)), Equal.cong(Mm.Buffers, Mm.Buffers, q => Wr.Do(ew, q), u, Wr.Do(ev, m), Equal.sym(Mm.Buffers, Wr.Do(ev, m), u, wrote.do(m, b, i, x, u, wu))))
  +g2 = Equal.trans(Mm.Buffers, Wr.Do(ev, Wr.Do(ew, m)), Wr.Do(ev, z), z2, Equal.cong(Mm.Buffers, Mm.Buffers, q => Wr.Do(ev, q), Wr.Do(ew, m), z, wrote.do(m, c, j, y, z, wz)), wrote.do(z, b, i, x, z2, w2))
  +g3 = Wr.do.swap(ew, ev, m, apart.of(c, j, b, i, n))
  (z1, (e1, (%Equal.sym(Mm.Buffers, z1, z2, K.trans3(Mm.Buffers, z1, Wr.Do(ew, Wr.Do(ev, m)), Wr.Do(ev, Wr.Do(ew, m)), z2, g1, Equal.sym(Mm.Buffers, Wr.Do(ev, Wr.Do(ew, m)), Wr.Do(ew, Wr.Do(ev, m)), g3), g2)) : {Me.Write(z, b, i, x) == Some{_} : Maybe<&2, Mm.Buffers>}; e2)))

def both(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +u: Mm.Buffers, +c: U32, +j: U32, +y: U32, +z: Mm.Buffers, +n: {Is.at(c, j, b, i) == False{} : Bool}, pu: K.P2(Sm.Wrote(m, b, i, x, u), Yes(Maybe.is_some(&2, U32, Me.Read(m, b, i)))), pz: K.P2(Sm.Wrote(m, c, j, y, z), Yes(Maybe.is_some(&2, U32, Me.Read(m, c, j))))) ->
  Both(m, b, i, x, u, c, j, y, z):
  (+wu, su) = pu
  (+wz, sz) = pz
  both.of(m, b, i, x, u, c, j, y, z, n, wu, wz,
    Sm.writes(Mm.Buffers.at(u, c), u, c, j, y, {==}, Sm.some.yes(Me.Read(m, c, j), Me.Read(u, c, j), Equal.sym(Mu(), Me.Read(u, c, j), Me.Read(m, c, j), read.apart(m, b, i, x, u, wu, c, j, n)), sz)),
    Sm.writes(Mm.Buffers.at(z, b), z, b, i, x, {==}, Sm.some.yes(Me.Read(m, b, i), Me.Read(z, b, i), Equal.sym(Mu(), Me.Read(z, b, i), Me.Read(m, b, i), read.apart(m, c, j, y, z, wz, b, i, Equal.trans(Bool, Is.at(b, i, c, j), Is.at(c, j, b, i), False{}, is.flip(c, j, b, i), n))), su)))

def note.put(+ts: T.Touches(), +b: U32, +i: U32, +x: U32, +c: U32, +j: U32, +y: U32, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +f: Free(ts, b, i), h: Both(m, b, i, x, u, c, j, y, z)) ->
  Sigma<&2, &2, Mm.Buffers, z2 => K.P2({Me.Write(u, c, j, y) == Some{z2} : Maybe<&2, Mm.Buffers>}, Noted(Note{b, i, x}, ts, z, z2))>:
  (+z2, h1) = h
  (e, g) = h1
  (z2, (e, (f, g)))

def note.writes(+q: Note, +ts: T.Touches(), +c: U32, +j: U32, +y: U32, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +a: Noted(q, ts, m, u), g: St.In(T.Touch{True{}, c, j}, ts), +p: {Me.Write(m, c, j, y) == Some{z} : Maybe<&2, Mm.Buffers>}) ->
  Sigma<&2, &2, Mm.Buffers, z2 => K.P2({Me.Write(u, c, j, y) == Some{z2} : Maybe<&2, Mm.Buffers>}, Noted(q, ts, z, z2))>:
  match q a:
    case Note{+b, +i, +x} Tuple{+f, +e}:
      note.put(ts, b, i, x, c, j, y, m, u, z, f, both(m, b, i, x, u, c, j, y, z, free.at(ts, True{}, c, j, b, i, f, g), wrote.of(m, b, i, x, u, e), wrote.of(m, c, j, y, z, p)))

# LEMMA
def code(+q: Note, +c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Maybe<&2, Me.St>},
  +tc: Xt.Subs(T.Code.touches(c, n, k, i, vs, m), ts), +a: Noted(q, ts, m, u)) -> Lc.Res(~Note, ~Noted, q, ts, Me.Code.run(c, n, k, i, vs, u), s):
  Lc.code(~Note, ~Noted, ~note.reads, ~note.writes, q, c, n, k, i, vs, ts, m, u, s, h, tc, a)

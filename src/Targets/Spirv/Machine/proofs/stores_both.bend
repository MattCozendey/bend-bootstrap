# One code on two memories: the same writes in both
# =================================================
#
# w: the buffers of a walk, and v: those of a lane. They may differ where the code does not look. Meets: each word that it reads is the same in both, and each one that it writes is the same too, or it is a word of control, which is as long in both.
# LEMMA run: then the code does the same on v as on w, and both get the same writes cs, in the same order. So a word, a buffer or a list of words that was the same in both is the same after it (word, buffer, words), and no size changes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./together.bend as T
import ./together_step.bend as Ts
import ./together_exp.bend as Xt
import ./together_law.bend as Tl
import ./like_code.bend as Lc
import ./like_same.bend as Ls
import ./writes.bend as W
import ./writes_split.bend as Ws
import ./stores.bend as St

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Ms() -> Data:
  Maybe<&2, Mm.Buffers>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Alt(-A: Data, -B: Data) -> Data:
  Either<&2, &2, A, B>

def Is(+w: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: U32) -> Data:
  {Me.Read(w, b, i) == Me.Read(v, b, i) : Mu()}

# What the code touches
# ---------------------

def Meet(t: T.Touch, +w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match t:
    case T.Touch{False{}, +b, +i}:
      Is(w, v, b, i)
    case T.Touch{True{}, +b, +i}:
      Alt(Is(w, v, b, i), {b == 0 : U32})

def All(ts: T.Touches(), +w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, rest}:
      K.P2(Meet(t, w, v), All(rest, w, v))

def Meets(+ts: T.Touches(), +w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  K.P2({W.Size(v, 0) == W.Size(w, 0) : Mu()}, All(ts, w, v))

def all.at(ts: T.Touches(), +t: T.Touch, +w: Mm.Buffers, +v: Mm.Buffers, h: All(ts, w, v), g: Ts.In(t, ts)) -> Meet(t, w, v):
  match ts h g:
    case Nil{} _ g:
      Empty.absurd(Meet(t, w, v), g)
    case Con{+y, rest} Tuple{a, _} Inl{e}:
      %Equal.sym(T.Touch, t, y, e) : Meet(_, w, v)
      a
    case Con{_, rest} Tuple{_, b} Inr{g}:
      all.at(rest, t, w, v, b, g)

# a place that is there in w is there in v
def in.same(+w: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: U32, e: Is(w, v, b, i), h: Sigma<&2, &2, U32, y => {Me.Read(w, b, i) == Some{y} : Mu()}>) -> W.In(v, b, i):
  (+y, p) = h
  K.p2.snd({Ls.Raw(v, b, i) == Some{y} : Mu()}, W.In(v, b, i), Ls.raw.read(v, b, i, y, Equal.trans(Mu(), Me.Read(v, b, i), Me.Read(w, b, i), Some{y}, Equal.sym(Mu(), Me.Read(w, b, i), Me.Read(v, b, i), e), p)))

def in.both(+w: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: U32, +z: {W.Size(v, 0) == W.Size(w, 0) : Mu()}, m: Alt(Is(w, v, b, i), {b == 0 : U32}), +h: W.In(w, b, i)) -> W.In(v, b, i):
  match m:
    case Inl{e}:
      in.same(w, v, b, i, e, Ls.in.some(w, b, i, h))
    case Inr{+e}:
      W.in.move(w, v, b, i, (%Equal.sym(U32, b, 0, e) : {W.Size(v, _) == W.Size(w, _) : Mu()}; z), h)

# The writes
# ----------

def Made(cs: St.Stores(), +ts: T.Touches()) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{St.Store{+b, +i, _}, rest}:
      K.P2(Ts.In(T.Touch{True{}, b, i}, ts), Made(rest, ts))

# m and u are w and v after the writes cs
def Done(+w: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +cs: St.Stores()) -> Data:
  K.P2(K.P2({m == St.After(cs, w) : Mm.Buffers}, {u == St.After(cs, v) : Mm.Buffers}), K.P2(K.P2(St.There(cs, w), St.There(cs, v)), Made(cs, ts)))

# a word that is the same in both stays so
def get.same(cs: St.Stores(), +w: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: U32, e: Is(w, v, b, i)) -> {St.Get(cs, w, b, i) == St.Get(cs, v, b, i) : Mu()}:
  match cs:
    case Nil{}:
      e
    case Con{St.Store{+c, +j, +x}, +rest}:
      Equal.cong(Mu(), Mu(), z => Bool.pick(Mu(), St.Same(c, j, b, i), Some{x}, z), St.Get(rest, w, b, i), St.Get(rest, v, b, i), get.same(rest, w, v, b, i, e))

def after.same(+cs: St.Stores(), +w: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: U32, tw: St.There(cs, w), tv: St.There(cs, v), e: Is(w, v, b, i)) -> Is(St.After(cs, w), St.After(cs, v), b, i):
  K.trans3(Mu(), Me.Read(St.After(cs, w), b, i), St.Get(cs, w, b, i), St.Get(cs, v, b, i), Me.Read(St.After(cs, v), b, i), St.get(cs, w, b, i, tw), get.same(cs, w, v, b, i, e), Equal.sym(Mu(), Me.Read(St.After(cs, v), b, i), St.Get(cs, v, b, i), St.get(cs, v, b, i, tv)))

def word.at(+w: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +cs: St.Stores(), +b: U32, +i: U32, h: Done(w, v, ts, m, u, cs), e: Is(w, v, b, i)) -> Is(m, u, b, i):
  ((+em, +eu), ((tw, tv), _)) = h
  %Equal.sym(Mm.Buffers, m, St.After(cs, w), em) : Is(_, u, b, i)
  %Equal.sym(Mm.Buffers, u, St.After(cs, v), eu) : Is(St.After(cs, w), _, b, i)
  after.same(cs, w, v, b, i, tw, tv, e)

# The run
# -------

type Two is Data:
  Two{w: Mm.Buffers, v: Mm.Buffers, ts: List<&2, T.Touch>}

def Rel(p: Two, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match p:
    case Two{+w, +v, +t0}:
      K.P2({t0 == ts : T.Touches()}, K.P2(Meets(ts, w, v), Sigma<&2, &2, St.Stores(), cs => Done(w, v, ts, m, u, cs)>))

def reads(+p: Two, +ts: T.Touches(), +b: U32, +i: U32, +m: Mm.Buffers, +u: Mm.Buffers, +a: Rel(p, ts, m, u), g: Ts.In(T.Touch{False{}, b, i}, ts)) -> {Me.Read(m, b, i) == Me.Read(u, b, i) : Mu()}:
  match p a:
    case Two{+w, +v, _} Tuple{_, Tuple{Tuple{_, al}, Tuple{+cs, d}}}:
      word.at(w, v, ts, m, u, cs, b, i, d, all.at(ts, T.Touch{False{}, b, i}, w, v, al, g))

def Goal(p: Two, +ts: T.Touches(), +u: Mm.Buffers, +b: U32, +i: U32, +x: U32, +z: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, z2 => K.P2({Me.Write(u, b, i, x) == Some{z2} : Ms()}, Rel(p, ts, z, z2))>

def writes.of(+w: Mm.Buffers, +v: Mm.Buffers, +t0: T.Touches(), +ts: T.Touches(), +b: U32, +i: U32, +x: U32, +z: Mm.Buffers, +cs: St.Stores(), +e0: {t0 == ts : T.Touches()}, +me: Meets(ts, w, v), +tw: St.There(cs, w), +tv: St.There(cs, v), md: Made(cs, ts), +g: Ts.In(T.Touch{True{}, b, i}, ts), +p: {Me.Write(St.After(cs, w), b, i, x) == Some{z} : Ms()}) ->
  Goal(Two{w, v, t0}, ts, St.After(cs, v), b, i, x, z):
  (+sz, +al) = me
  +n = {W.in.move(St.After(cs, w), w, b, i, Equal.sym(Mu(), W.Size(St.After(cs, w), b), W.Size(w, b), St.after.size(cs, w, b, tw)), Ws.in.write(St.After(cs, w), b, i, x, z, p)) : W.In(w, b, i)}
  +k = {in.both(w, v, b, i, sz, all.at(ts, T.Touch{True{}, b, i}, w, v, al, g), n) : W.In(v, b, i)}
  +ds = {Con{St.Store{b, i, x}, cs} : St.Stores()}
  +q = {K.some.inj(Mm.Buffers, z, St.After(ds, w), Equal.trans(Ms(), Some{z}, Me.Write(St.After(cs, w), b, i, x), Some{St.After(ds, w)}, Equal.sym(Ms(), Me.Write(St.After(cs, w), b, i, x), Some{z}, p), St.write(cs, w, b, i, x, tw, n))) : {z == St.After(ds, w) : Mm.Buffers}}
  (St.After(ds, v), (St.write(cs, v, b, i, x, tv, k), (e0, ((sz, al), (ds, ((q, {==}), (((n, tw), (k, tv)), (g, md))))))))

def writes(+p: Two, +ts: T.Touches(), +b: U32, +i: U32, +x: U32, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +a: Rel(p, ts, m, u), g: Ts.In(T.Touch{True{}, b, i}, ts), +h: {Me.Write(m, b, i, x) == Some{z} : Ms()}) -> Goal(p, ts, u, b, i, x, z):
  match p a:
    case Two{+w, +v, +t0} Tuple{+e0, Tuple{+me, Tuple{+cs, Tuple{Tuple{+em, +eu}, Tuple{Tuple{+tw, +tv}, +md}}}}}:
      %Equal.sym(Mm.Buffers, u, St.After(cs, v), eu) : Goal(Two{w, v, t0}, ts, _, b, i, x, z)
      writes.of(w, v, t0, ts, b, i, x, z, cs, e0, me, tw, tv, md, g, (%em : {Me.Write(_, b, i, x) == Some{z} : Ms()}; h))

def Touches(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +w: Mm.Buffers) -> T.Touches():
  T.Code.touches(c, n, 0, 0, vs, w)

# what comes of the run on v, when the run on w gives the variables ws and the buffers m
def Ends(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +w: Mm.Buffers, +v: Mm.Buffers, +ws: List<&2, U32>, +m: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, u => K.P2({Me.Code.run(c, n, 0, 0, vs, v) == Some{Me.St{ws, u}} : Mst()}, Sigma<&2, &2, St.Stores(), cs => Done(w, v, Touches(c, n, vs, w), m, u, cs)>)>

def ends(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +w: Mm.Buffers, +v: Mm.Buffers, +ws: List<&2, U32>, +m: Mm.Buffers, h: Lc.Res(~Two, ~Rel, Two{w, v, Touches(c, n, vs, w)}, Touches(c, n, vs, w), Me.Code.run(c, n, 0, 0, vs, v), Me.St{ws, m})) -> Ends(c, n, vs, w, v, ws, m):
  (+u, (e, (_, (_, d)))) = h
  (u, (e, d))

# LEMMA
def run(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +w: Mm.Buffers, +v: Mm.Buffers, +ws: List<&2, U32>, +m: Mm.Buffers, +h: {Me.Code.run(c, n, 0, 0, vs, w) == Some{Me.St{ws, m}} : Mst()}, +a: Meets(Touches(c, n, vs, w), w, v)) -> Ends(c, n, vs, w, v, ws, m):
  +ts = {Touches(c, n, vs, w) : T.Touches()}
  ends(c, n, vs, w, v, ws, m, Lc.code(~Two, ~Rel, ~reads, ~writes, Two{w, v, ts}, c, n, 0, 0, vs, ts, w, v, Me.St{ws, m}, h, Tl.subs.all(ts), ({==}, (a, (Nil{}, (({==}, {==}), ((Unit{}, Unit{}), Unit{})))))))

# What is the same after it
# -------------------------

# LEMMA
def word(+w: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, h: Sigma<&2, &2, St.Stores(), cs => Done(w, v, ts, m, u, cs)>, e: Is(w, v, b, i)) -> Is(m, u, b, i):
  (+cs, d) = h
  word.at(w, v, ts, m, u, cs, b, i, d, e)

def Same(+w: Mm.Buffers, +v: Mm.Buffers, +b: U32) -> Data:
  {Mm.Buffers.at(w, b) == Mm.Buffers.at(v, b) : Mb()}

def wrote.same(+w: Mm.Buffers, +v: Mm.Buffers, +c: U32, +j: U32, +x: U32, +m: Mm.Buffers, +u: Mm.Buffers, +e: Same(w, v, c), p: W.Changed(w, c, j, x, m), q: W.Changed(v, c, j, x, u)) -> Same(m, u, c):
  match p q:
    case Tuple{+d, Tuple{+a, Tuple{_, +k}}} Tuple{+f, Tuple{+g, Tuple{_, +n}}}:
      +y = {Mm.Buffer.with_word(d, j, Me.Word.of(x)) : Mm.Buffer}
      +z = {Mm.Buffer.with_word(f, j, Me.Word.of(x)) : Mm.Buffer}
      +i = {K.some.inj(Mm.Buffer, d, f, K.trans3(Mb(), Some{d}, Mm.Buffers.at(w, c), Mm.Buffers.at(v, c), Some{f}, Equal.sym(Mb(), Mm.Buffers.at(w, c), Some{d}, a), e, g)) : {d == f : Mm.Buffer}}
      %k : Same(_, u, c)
      %n : Same(W.Written(w, c, j, x, d), _, c)
      K.trans3(Mb(), Mm.Buffers.at(W.Written(w, c, j, x, d), c), Some{y}, Some{z}, Mm.Buffers.at(W.Written(v, c, j, x, f), c), W.with.same(w, c, y), Equal.cong(Mm.Buffer, Mb(), b => Some{Mm.Buffer.with_word(b, j, Me.Word.of(x))}, d, f, i), Equal.sym(Mb(), Mm.Buffers.at(W.Written(v, c, j, x, f), c), Some{z}, W.with.same(v, c, z)))

def do.same.of(s: Bool, +w: Mm.Buffers, +v: Mm.Buffers, +c: U32, +j: U32, +x: U32, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +eb: {U32.is_eq(b, c) == s : Bool}, e: Same(w, v, b), +p: {Me.Write(w, c, j, x) == Some{m} : Ms()}, +q: {Me.Write(v, c, j, x) == Some{u} : Ms()}) -> Same(m, u, b):
  match s:
    case False{}:
      K.trans3(Mb(), Mm.Buffers.at(m, b), Mm.Buffers.at(w, b), Mm.Buffers.at(v, b), Mm.Buffers.at(u, b), Ls.at.stays(w, c, j, x, m, b, p, eb), e, Equal.sym(Mb(), Mm.Buffers.at(u, b), Mm.Buffers.at(v, b), Ls.at.stays(v, c, j, x, u, b, q, eb)))
    case True{}:
      +bc = {Q.eq.of(b, c, eb) : {b == c : U32}}
      %Equal.sym(U32, b, c, bc) : Same(m, u, _)
      wrote.same(w, v, c, j, x, m, u, (%bc : Same(w, v, _); e), W.changed(w, c, j, x, m, p), W.changed(v, c, j, x, u, q))

def after.at(cs: St.Stores(), +w: Mm.Buffers, +v: Mm.Buffers, +b: U32, +tw: St.There(cs, w), +tv: St.There(cs, v), +e: Same(w, v, b)) -> Same(St.After(cs, w), St.After(cs, v), b):
  match cs tw tv:
    case Nil{} _ _:
      e
    case Con{St.Store{+c, +j, +x}, +rest} Tuple{+a, +tw} Tuple{+d, +tv}:
      do.same.of(U32.is_eq(b, c), St.After(rest, w), St.After(rest, v), c, j, x, St.After(Con{St.Store{c, j, x}, rest}, w), St.After(Con{St.Store{c, j, x}, rest}, v), b, {==}, after.at(rest, w, v, b, tw, tv, e), St.write(rest, w, c, j, x, tw, a), St.write(rest, v, c, j, x, tv, d))

# LEMMA: a whole buffer
def buffer(+w: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, h: Sigma<&2, &2, St.Stores(), cs => Done(w, v, ts, m, u, cs)>, +e: Same(w, v, b)) -> Same(m, u, b):
  (+cs, ((+em, +eu), ((+tw, +tv), _))) = h
  %Equal.sym(Mm.Buffers, m, St.After(cs, w), em) : Same(_, u, b)
  %Equal.sym(Mm.Buffers, u, St.After(cs, v), eu) : Same(St.After(cs, w), _, b)
  after.at(cs, w, v, b, tw, tv, e)

# LEMMA: no size changes
def sizes(+w: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, h: Sigma<&2, &2, St.Stores(), cs => Done(w, v, ts, m, u, cs)>) -> K.P2({W.Size(m, b) == W.Size(w, b) : Mu()}, {W.Size(u, b) == W.Size(v, b) : Mu()}):
  (+cs, ((+em, +eu), ((+tw, +tv), _))) = h
  ((%Equal.sym(Mm.Buffers, m, St.After(cs, w), em) : {W.Size(_, b) == W.Size(w, b) : Mu()}; St.after.size(cs, w, b, tw)), (%Equal.sym(Mm.Buffers, u, St.After(cs, v), eu) : {W.Size(_, b) == W.Size(v, b) : Mu()}; St.after.size(cs, v, b, tv)))

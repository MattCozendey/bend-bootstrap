# The first lane parks its place: a whole pass
# ============================================
#
# LEMMAS: Park.pass of ../group.bend moves eight words, and counts them (more); when they are the last, the lane is done (out), or it takes back the rest of its place: Back (in).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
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

def Vals() -> Data:
  List<&2, U32>

# The text
# --------

def Tail() -> Sh.Code:
  P.Rest(1n, G.Park.pass())

def Ready() -> Sh.Code:
  Ps.First(P.Rest(1n, Tail()))

def Out() -> Sh.Code:
  Sh.Code.set{G.Stage(), G.K(0), G.Hold(G.K(17), G.K(0), Sh.Code.set{Ma.Run(), G.K(0), Ma.End()})}

# the rest of the way back, after Stage is 0
def Back() -> Sh.Code:
  P.Rest(1n, Ps.Second(Ready()))

def ready.is() -> {Ready() == Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(10)), Out(), Sh.Code.set{G.Stage(), G.K(0), Back()}, Ma.End()} : Sh.Code}:
  {==}

def pass.is() -> {G.Park.pass() == Sh.Code.if{Sh.Exp.k{1}, Pp.Some.words(8n, 0n), Ma.End(), Sh.Code.set{G.CH(), Ma.Add(G.V(G.CH()), G.K(8)), Sh.Code.if{Ma.Ge(G.V(G.CH()), Ps.Frames()), Ready(), Ma.End(), Ma.End()}}} : Sh.Code}:
  {==}

# One step
# --------

def set.of(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Vals(), +v: Mm.Buffers, +x: U32, h: {Me.Exp.eval(e, n, vs, v) == Some{x} : Maybe<&2, U32>}) -> {Me.Code.run(Sh.Code.set{i, e, d}, n, 0, 0, vs, v) == Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, x), v) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, v), Some{x}, h) : {Maybe.bind(&2, U32, Me.St, _, y => Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, y), v)) == Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, x), v) : Maybe<&2, Me.St>}
  {==}

def put.of(+b: U32, +at: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Vals(), +v: Mm.Buffers, +j: U32, +x: U32, ha: {Me.Exp.eval(at, n, vs, v) == Some{j} : Maybe<&2, U32>}, he: {Me.Exp.eval(e, n, vs, v) == Some{x} : Maybe<&2, U32>}, hi: W.In(v, b, j)) ->
  {Me.Code.run(Sh.Code.put{b, at, e, d}, n, 0, 0, vs, v) == Me.Code.run(d, n, 0, 0, vs, St.Do(v, b, j, x)) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(at, n, vs, v), Some{j}, ha) : {Maybe.bind(&2, U32, Me.St, _, +y => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, v), z => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, y, z), cs => Me.Code.run(d, n, 0, 0, vs, cs)))) == Me.Code.run(d, n, 0, 0, vs, St.Do(v, b, j, x)) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, v), Some{x}, he) : {Maybe.bind(&2, U32, Me.St, _, z => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, z), cs => Me.Code.run(d, n, 0, 0, vs, cs))) == Me.Code.run(d, n, 0, 0, vs, St.Do(v, b, j, x)) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(v, b, j, x), Some{St.Do(v, b, j, x)}, St.do.is(v, b, j, x, hi)) : {Maybe.bind(&2, Mm.Buffers, Me.St, _, cs => Me.Code.run(d, n, 0, 0, vs, cs)) == Me.Code.run(d, n, 0, 0, vs, St.Do(v, b, j, x)) : Maybe<&2, Me.St>}
  {==}

# The pass
# --------

# CH counts eight words more
def Counts(+vs: Vals(), +c: Nat) -> Vals():
  Me.With(U32, vs, G.CH(), 0, Gr.U(Nat.add(c, 8n)))

def Done(+two: Nat, +c: Nat) -> Bool:
  Nat.is_le(Ps.Two(two), Nat.add(c, 8n))

def ge.le(a: Nat, b: Nat) -> {Cmp.is_ge(Nat.cmp(a, b)) == Nat.is_le(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      ge.le(p, q)

def ge.of(+vs: Vals(), +n: U32, +v: Mm.Buffers, +two: Nat, +a: Nat, +c: Nat, e: Pw.Env(vs, v, two, a, c), +fc: Pc.Fits(Nat.add(c, 8n)), +ft: Pc.Fits(Ps.Two(two)), +u: Mm.Buffers) -> {Me.Exp.eval(Ma.Ge(G.V(G.CH()), Ps.Frames()), n, Counts(vs, c), u) == Some{Me.Bit(Done(two, c))} : Maybe<&2, U32>}:
  ((+ht, _), (+hc, _)) = e
  +d = Nat.add(c, 8n)
  +ws = Counts(vs, c)
  Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Ma.Ge(G.V(G.CH()), Ps.Frames()), n, ws, u), Some{Me.Bit(U32.is_ge(Gr.U(d), Gr.U(Ps.Two(two))))}, Some{Me.Bit(Done(two, c))},
    Pc.ge.eval(ws, n, u, two, Gr.U(d), Ps.held.other(vs, G.CH(), Ma.Two(), Gr.U(two), Gr.U(d), {==}, ht), Ps.held.now(vs, G.CH(), Gr.U(c), Gr.U(d), hc)),
    Equal.trans(Maybe<&2, U32>, Some{Me.Bit(Cmp.is_ge(U32.cmp(Gr.U(d), Gr.U(Ps.Two(two)))))}, Some{Me.Bit(Cmp.is_ge(Nat.cmp(d, Ps.Two(two))))}, Some{Me.Bit(Done(two, c))},
      Equal.cong(Cmp, Maybe<&2, U32>, z => Some{Me.Bit(Cmp.is_ge(z))}, U32.cmp(Gr.U(d), Gr.U(Ps.Two(two))), Nat.cmp(d, Ps.Two(two)), Q.cmp(Nu.n32(), d, Ps.Two(two), fc, ft)),
      Equal.cong(Bool, Maybe<&2, U32>, z => Some{Me.Bit(z)}, Cmp.is_ge(Nat.cmp(d, Ps.Two(two))), Done(two, c), ge.le(d, Ps.Two(two)))))

def ge.with(+vs: Vals(), +n: U32, +v: Mm.Buffers, +two: Nat, +a: Nat, +c: Nat, h: Pp.Holds(vs, two, a, c, v), +fc: Pc.Fits(Nat.add(c, 8n)), +ft: Pc.Fits(Ps.Two(two)), +u: Mm.Buffers) -> {Me.Exp.eval(Ma.Ge(G.V(G.CH()), Ps.Frames()), n, Counts(vs, c), u) == Some{Me.Bit(Done(two, c))} : Maybe<&2, U32>}:
  (_, +e) = h
  ge.of(vs, n, v, two, a, c, e, fc, ft, u)

def count(+vs: Vals(), +n: U32, +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Pp.Holds(vs, two, a, c, v)) -> {Me.Exp.eval(Ma.Add(G.V(G.CH()), G.K(8)), n, vs, u) == Some{Gr.U(Nat.add(c, 8n))} : Maybe<&2, U32>}:
  (_, (_, (+hc, _))) = h
  Pw.op(Sh.Bin.add{}, G.V(G.CH()), G.K(8), n, vs, u, Gr.U(c), 8, Gr.U(Nat.add(c, 8n)), hc, {==}, Pw.sum(c, 8n))

# LEMMA: a pass is eight words, and then the question whether they were the last
def pass(+out: Bool, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers, +w: Pp.Way(vs, out), +f: Pc.Fits(Nat.mul(8n, a)), +fc: Pc.Fits(Nat.add(8n, c)), +fs: Pc.Fits(Sl.Slice.size(two)), +ft: Pc.Fits(Ps.Two(two)), +h: Pp.Holds(vs, two, a, c, v)) ->
  {Me.Code.run(G.Park.pass(), n, 0, 0, vs, v) == Me.Code.run(Ps.Arm(Done(two, c), Ready(), Ma.End()), n, 0, 0, Counts(vs, c), Pp.Moved(8n, out, two, a, c, v)) : Maybe<&2, Me.St>}:
  +u = Pp.Moved(8n, out, two, a, c, v)
  +q = {Sh.Code.if{Ma.Ge(G.V(G.CH()), Ps.Frames()), Ready(), Ma.End(), Ma.End()} : Sh.Code}
  +t = {Sh.Code.set{G.CH(), Ma.Add(G.V(G.CH()), G.K(8)), q} : Sh.Code}
  +fd = {(%K.add.comm(8n, c) : Pc.Fits(_); fc) : Pc.Fits(Nat.add(c, 8n))}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Park.pass(), n, 0, 0, vs, v), Me.Code.run(t, n, 0, 0, vs, u), Me.Code.run(Ps.Arm(Done(two, c), Ready(), Ma.End()), n, 0, 0, Counts(vs, c), u),
    Le.seq(Pp.Some.words(8n, 0n), t, n, vs, v, vs, u, Pp.words(8n, out, vs, n, two, a, c, 0n, c, v, w, f, Equal.sym(Nat, Nat.add(c, 0n), c, K.add.zero(c)), fc, fs, ft, h)),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(t, n, 0, 0, vs, u), Me.Code.run(q, n, 0, 0, Counts(vs, c), u), Me.Code.run(Ps.Arm(Done(two, c), Ready(), Ma.End()), n, 0, 0, Counts(vs, c), u),
      set.of(G.CH(), Ma.Add(G.V(G.CH()), G.K(8)), q, n, vs, u, Gr.U(Nat.add(c, 8n)), count(vs, n, two, a, c, v, u, h)),
      Pw.way(Ma.Ge(G.V(G.CH()), Ps.Frames()), Ready(), Ma.End(), n, Counts(vs, c), u, Me.Bit(Done(two, c)), Done(two, c), ge.with(vs, n, v, two, a, c, h, fd, ft, u), Le.bit.ne(Done(two, c)))))

# LEMMA: there are more words
def more(+out: Bool, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers, +w: Pp.Way(vs, out), +f: Pc.Fits(Nat.mul(8n, a)), +fc: Pc.Fits(Nat.add(8n, c)), +fs: Pc.Fits(Sl.Slice.size(two)), +ft: Pc.Fits(Ps.Two(two)), +h: Pp.Holds(vs, two, a, c, v), e: {Done(two, c) == False{} : Bool}) ->
  {Me.Code.run(G.Park.pass(), n, 0, 0, vs, v) == Some{Me.St{Counts(vs, c), Pp.Moved(8n, out, two, a, c, v)}} : Maybe<&2, Me.St>}:
  %e : {Me.Code.run(G.Park.pass(), n, 0, 0, vs, v) == Me.Code.run(Ps.Arm(_, Ready(), Ma.End()), n, 0, 0, Counts(vs, c), Pp.Moved(8n, out, two, a, c, v)) : Maybe<&2, Me.St>}
  pass(out, vs, n, two, a, c, v, w, f, fc, fs, ft, h)

# after the last word: the way out, or back
def Goes(out: Bool) -> Sh.Code:
  Ps.Arm(out, Out(), Sh.Code.set{G.Stage(), G.K(0), Back()})

def goes(out: Bool, +vs: Vals(), +n: U32, +c: Nat, +u: Mm.Buffers, w: Pp.Way(vs, out)) -> {Me.Code.run(Ready(), n, 0, 0, Counts(vs, c), u) == Me.Code.run(Goes(out), n, 0, 0, Counts(vs, c), u) : Maybe<&2, Me.St>}:
  (+st, (+hs, +es)) = w
  Pw.way(Ma.Eq(G.V(G.Stage()), G.K(10)), Out(), Sh.Code.set{G.Stage(), G.K(0), Back()}, n, Counts(vs, c), u, Me.Bit(U32.is_eq(st, 10)), out,
    Ps.test(Sh.Bin.eq{}, G.Stage(), 10, n, Counts(vs, c), u, st, Me.Bit(U32.is_eq(st, 10)), Ps.held.other(vs, G.CH(), G.Stage(), st, Gr.U(Nat.add(c, 8n)), {==}, hs), {==}),
    Equal.trans(Bool, U32.is_ne(Me.Bit(U32.is_eq(st, 10)), 0), U32.is_eq(st, 10), out, Le.bit.ne(U32.is_eq(st, 10)), es))

def last(+out: Bool, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers, +w: Pp.Way(vs, out), +f: Pc.Fits(Nat.mul(8n, a)), +fc: Pc.Fits(Nat.add(8n, c)), +fs: Pc.Fits(Sl.Slice.size(two)), +ft: Pc.Fits(Ps.Two(two)), +h: Pp.Holds(vs, two, a, c, v), e: {Done(two, c) == True{} : Bool}) ->
  {Me.Code.run(G.Park.pass(), n, 0, 0, vs, v) == Me.Code.run(Goes(out), n, 0, 0, Counts(vs, c), Pp.Moved(8n, out, two, a, c, v)) : Maybe<&2, Me.St>}:
  +u = Pp.Moved(8n, out, two, a, c, v)
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Park.pass(), n, 0, 0, vs, v), Me.Code.run(Ready(), n, 0, 0, Counts(vs, c), u), Me.Code.run(Goes(out), n, 0, 0, Counts(vs, c), u),
    (%e : {Me.Code.run(G.Park.pass(), n, 0, 0, vs, v) == Me.Code.run(Ps.Arm(_, Ready(), Ma.End()), n, 0, 0, Counts(vs, c), u) : Maybe<&2, Me.St>}; pass(out, vs, n, two, a, c, v, w, f, fc, fs, ft, h)),
    goes(out, vs, n, c, u, w))

# the variables, and the words, when the frames are out
def Out.vars(+vs: Vals(), +c: Nat) -> Vals():
  Me.With(U32, Me.With(U32, Counts(vs, c), G.Stage(), 0, 0), Ma.Run(), 0, 0)

def link.at(+vs: Vals(), +n: U32, +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Pp.Holds(vs, two, a, c, v), +i: Nat) -> {Me.Exp.eval(Ma.Add(G.V(G.Rel()), G.K(Gr.U(i))), n, Me.With(U32, Counts(vs, c), G.Stage(), 0, 0), u) == Some{Gr.U(Nat.add(Sl.Slice.links(two), i))} : Maybe<&2, U32>}:
  (_, ((_, +hr), _)) = h
  +l = Sl.Slice.links(two)
  Pw.op(Sh.Bin.add{}, G.V(G.Rel()), G.K(Gr.U(i)), n, Me.With(U32, Counts(vs, c), G.Stage(), 0, 0), u, Gr.U(l), Gr.U(i), Gr.U(Nat.add(l, i)),
    Ps.held.other(Counts(vs, c), G.Stage(), G.Rel(), Gr.U(l), 0, {==}, Ps.held.other(vs, G.CH(), G.Rel(), Gr.U(l), Gr.U(Nat.add(c, 8n)), {==}, hr)), {==}, Pw.sum(l, i))

# LEMMA: the last words go out: the lane has no work (word 17), and its turns stop
def out(+vs: Vals(), +n: U32, +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers, +w: Pp.Way(vs, True{}), +f: Pc.Fits(Nat.mul(8n, a)), +fc: Pc.Fits(Nat.add(8n, c)), +fs: Pc.Fits(Sl.Slice.size(two)), +ft: Pc.Fits(Ps.Two(two)), +h: Pp.Holds(vs, two, a, c, v), +e: {Done(two, c) == True{} : Bool}, +hi: W.In(Pp.Moved(8n, True{}, two, a, c, v), 0, Gr.U(Nat.add(Sl.Slice.links(two), 17n)))) ->
  {Me.Code.run(G.Park.pass(), n, 0, 0, vs, v) == Some{Me.St{Out.vars(vs, c), St.Do(Pp.Moved(8n, True{}, two, a, c, v), 0, Gr.U(Nat.add(Sl.Slice.links(two), 17n)), 0)}} : Maybe<&2, Me.St>}:
  +u = Pp.Moved(8n, True{}, two, a, c, v)
  +ws = Me.With(U32, Counts(vs, c), G.Stage(), 0, 0)
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Park.pass(), n, 0, 0, vs, v), Me.Code.run(Out(), n, 0, 0, Counts(vs, c), u), Some{Me.St{Out.vars(vs, c), St.Do(u, 0, Gr.U(Nat.add(Sl.Slice.links(two), 17n)), 0)}},
    last(True{}, vs, n, two, a, c, v, w, f, fc, fs, ft, h, e),
    put.of(0, Ma.Add(G.V(G.Rel()), G.K(17)), G.K(0), Sh.Code.set{Ma.Run(), G.K(0), Ma.End()}, n, ws, u, Gr.U(Nat.add(Sl.Slice.links(two), 17n)), 0, link.at(vs, n, two, a, c, v, u, h, 17n), {==}, hi))

# LEMMA: the last words are back: Back comes
def in(+vs: Vals(), +n: U32, +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers, +w: Pp.Way(vs, False{}), +f: Pc.Fits(Nat.mul(8n, a)), +fc: Pc.Fits(Nat.add(8n, c)), +fs: Pc.Fits(Sl.Slice.size(two)), +ft: Pc.Fits(Ps.Two(two)), +h: Pp.Holds(vs, two, a, c, v), +e: {Done(two, c) == True{} : Bool}) ->
  {Me.Code.run(G.Park.pass(), n, 0, 0, vs, v) == Me.Code.run(Back(), n, 0, 0, Me.With(U32, Counts(vs, c), G.Stage(), 0, 0), Pp.Moved(8n, False{}, two, a, c, v)) : Maybe<&2, Me.St>}:
  last(False{}, vs, n, two, a, c, v, w, f, fc, fs, ft, h, e)

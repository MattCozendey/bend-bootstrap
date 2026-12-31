# The first lane parks its place: all passes, and the round trip
# ==============================================================
#
# LEMMAS: out, in: as many passes as the frames need, one after the other. round: a word of the frames that went out and came back is what it was, when nobody wrote to the parked place.

import Base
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
import ./park_turn.bend as Tu
import ./park_twin.bend as Tw
import ./park_rows.bend as Pr
import ./park_regs.bend as Re
import ./park_out.bend as Po
import ./park_whole.bend as Pk
import ./park_back.bend as Bk

def Vals() -> Data:
  List<&2, U32>

# Passes
# ------

def Loop(q: Nat, +n: U32, +vs: Vals(), +v: Mm.Buffers) -> Maybe<&2, Me.St>:
  match q:
    case 0n:
      Some{Me.St{vs, v}}
    case 1n+p:
      Me.St.then(Me.Code.run(G.Park.pass(), n, 0, 0, vs, v), ws => u => Loop(p, n, ws, u))

# the words of q passes
def Words(q: Nat) -> Nat:
  match q:
    case 0n:
      0n
    case 1n+p:
      Nat.add(8n, Words(p))

def Counted(q: Nat, +c: Nat, +vs: Vals()) -> Vals():
  match q:
    case 0n:
      vs
    case 1n+p:
      Counted(p, Nat.add(8n, c), Me.With(U32, vs, G.CH(), 0, Gr.U(Nat.add(8n, c))))

def le.no(a: Nat, b: Nat, h: Li.Le(1n+b, a)) -> {Nat.is_le(a, b) == False{} : Bool}:
  match a b:
    case 0n +b0:
      K.ff({Nat.is_le(0n, b0) == False{} : Bool}, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      le.no(p, q, h)

def done.no(+two: Nat, +c: Nat, h: Li.Le(1n+Nat.add(8n, c), Ps.Two(two))) -> {Tu.Done(two, c) == False{} : Bool}:
  %K.add.comm(8n, c) : {Nat.is_le(Ps.Two(two), _) == False{} : Bool}
  le.no(Ps.Two(two), Nat.add(8n, c), h)

def moved.holds(n: Nat, +out: Bool, +vs: Vals(), +two: Nat, +a: Nat, +c: Nat, +k: Nat, +v: Mm.Buffers, +fs: Pc.Fits(Sl.Slice.size(two)), +h: Pp.Holds(vs, two, a, c, v)) -> Pp.Holds(vs, two, a, c, Pp.Moved(n, out, two, a, k, v)):
  match n:
    case 0n:
      h
    case 1n+(+p):
      +b = Nat.is_lt(k, Ps.Two(two))
      moved.holds(p, out, vs, two, a, c, 1n+k, Pp.Turn(b, out, two, a, k, v), fs, Pp.holds.turn(b, out, vs, two, a, c, k, v, fs, h, {==}))

def next.holds(+vs: Vals(), +two: Nat, +a: Nat, +c: Nat, +d: Nat, +v: Mm.Buffers, h: Pp.Holds(vs, two, a, c, v)) -> Pp.Holds(Me.With(U32, vs, G.CH(), 0, Gr.U(d)), two, a, d, v):
  (r, ((ht, hr), (hc, hp))) = h
  (r, ((Ps.held.other(vs, G.CH(), Ma.Two(), Gr.U(two), Gr.U(d), {==}, ht), Ps.held.other(vs, G.CH(), G.Rel(), Gr.U(Sl.Slice.links(two)), Gr.U(d), {==}, hr)), (Ps.held.now(vs, G.CH(), Gr.U(c), Gr.U(d), hc), hp)))

def next.way(+vs: Vals(), +out: Bool, +d: Nat, w: Pp.Way(vs, out)) -> Pp.Way(Me.With(U32, vs, G.CH(), 0, Gr.U(d)), out):
  (+st, (hs, es)) = w
  (st, (Ps.held.other(vs, G.CH(), G.Stage(), st, Gr.U(d), {==}, hs), es))

# what a pass needs, and what it leaves for the next one
def Goes(+out: Bool, +vs: Vals(), +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers) -> Data:
  K.P2(Pp.Way(vs, out), Pp.Holds(vs, two, a, c, v))

def Fine(+two: Nat, +a: Nat) -> Data:
  K.P2(Pc.Fits(Nat.mul(8n, a)), K.P2(Pc.Fits(Sl.Slice.size(two)), Pc.Fits(Nat.add(8n, Ps.Two(two)))))

def fits.two(+two: Nat, +f: Pc.Fits(Nat.add(8n, Ps.Two(two)))) -> Pc.Fits(Ps.Two(two)):
  N.fits.part(8n, Nu.n32(), Ps.Two(two), f)

def fits.next(+two: Nat, +c: Nat, +f: Pc.Fits(Nat.add(8n, Ps.Two(two))), +lt: Li.Le(1n+c, Ps.Two(two))) -> Pc.Fits(Nat.add(8n, c)):
  N.fits.le(Nu.n32(), Nat.add(8n, c), Nat.add(8n, Ps.Two(two)), K.le.mono(8n, c, Ps.Two(two), K.lt.weak(c, Ps.Two(two), K.le.lt(c, Ps.Two(two), lt))), f)

def goes.next(+out: Bool, +vs: Vals(), +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers, h: Goes(out, vs, two, a, c, v), fi: Fine(two, a)) -> Goes(out, Me.With(U32, vs, G.CH(), 0, Gr.U(Nat.add(8n, c))), two, a, Nat.add(8n, c), Pp.Moved(8n, out, two, a, c, v)):
  (w, ho) = h
  (_, (+fs, _)) = fi
  (next.way(vs, out, Nat.add(8n, c), w), next.holds(vs, two, a, c, Nat.add(8n, c), Pp.Moved(8n, out, two, a, c, v), moved.holds(8n, out, vs, two, a, c, c, v, fs, ho)))

def less(+c: Nat, +t: Nat, h: Li.Le(1n+Nat.add(8n, c), t)) -> Li.Le(1n+c, t):
  Li.lin([c, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{9n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (h, {==}))

def one(+out: Bool, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers, h: Goes(out, vs, two, a, c, v), fi: Fine(two, a), +lt: Li.Le(1n+Nat.add(8n, c), Ps.Two(two))) ->
  {Me.Code.run(G.Park.pass(), n, 0, 0, vs, v) == Some{Me.St{Me.With(U32, vs, G.CH(), 0, Gr.U(Nat.add(8n, c))), Pp.Moved(8n, out, two, a, c, v)}} : Maybe<&2, Me.St>}:
  (+w, +ho) = h
  (+fa, (+fs, +f8)) = fi
  %K.add.comm(c, 8n) : {Me.Code.run(G.Park.pass(), n, 0, 0, vs, v) == Some{Me.St{Me.With(U32, vs, G.CH(), 0, Gr.U(_)), Pp.Moved(8n, out, two, a, c, v)}} : Maybe<&2, Me.St>}
  Tu.more(out, vs, n, two, a, c, v, w, fa, fits.next(two, c, f8, less(c, Ps.Two(two), lt)), fs, fits.two(two, f8), ho, done.no(two, c, lt))

def Middle(+q: Nat, +c: Nat, +two: Nat) -> Data:
  Li.Le(1n+Nat.add(Words(q), c), Ps.Two(two))

def words.next(+p: Nat, +c: Nat) -> {Nat.add(Words(1n+p), c) == Nat.add(Words(p), Nat.add(8n, c)) : Nat}:
  Li.lineq([Words(p), c], Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}}, {==})

def first.lt(+p: Nat, +c: Nat, +t: Nat, h: Li.Le(1n+Nat.add(Words(1n+p), c), t)) -> Li.Le(1n+Nat.add(8n, c), t):
  Li.lin([Words(p), c, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{9n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{9n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (h, {==}))

def loop.next(+p: Nat, +out: Bool, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers, e: {Me.Code.run(G.Park.pass(), n, 0, 0, vs, v) == Some{Me.St{Me.With(U32, vs, G.CH(), 0, Gr.U(Nat.add(8n, c))), Pp.Moved(8n, out, two, a, c, v)}} : Maybe<&2, Me.St>},
  h: K.P2({Loop(p, n, Me.With(U32, vs, G.CH(), 0, Gr.U(Nat.add(8n, c))), Pp.Moved(8n, out, two, a, c, v)) == Some{Me.St{Counted(1n+p, c, vs), Pp.Moved(Words(p), out, two, a, Nat.add(8n, c), Pp.Moved(8n, out, two, a, c, v))}} : Maybe<&2, Me.St>},
    Goes(out, Counted(1n+p, c, vs), two, a, Nat.add(Words(p), Nat.add(8n, c)), Pp.Moved(Words(p), out, two, a, Nat.add(8n, c), Pp.Moved(8n, out, two, a, c, v))))) ->
  K.P2({Loop(1n+p, n, vs, v) == Some{Me.St{Counted(1n+p, c, vs), Pp.Moved(Words(1n+p), out, two, a, c, v)}} : Maybe<&2, Me.St>}, Goes(out, Counted(1n+p, c, vs), two, a, Nat.add(Words(1n+p), c), Pp.Moved(Words(1n+p), out, two, a, c, v))):
  (+g, w) = h
  +u = Pp.Moved(8n, out, two, a, c, v)
  +ws = Me.With(U32, vs, G.CH(), 0, Gr.U(Nat.add(8n, c)))
  +z = Pp.Moved(Words(p), out, two, a, Nat.add(8n, c), u)
  +m = Pt.moved.more(8n, Words(p), out, two, a, c, v)
  %Equal.sym(Mm.Buffers, Pp.Moved(Words(1n+p), out, two, a, c, v), z, m) : K.P2({Loop(1n+p, n, vs, v) == Some{Me.St{Counted(1n+p, c, vs), _}} : Maybe<&2, Me.St>}, Goes(out, Counted(1n+p, c, vs), two, a, Nat.add(Words(1n+p), c), _))
  %Equal.sym(Nat, Nat.add(Words(1n+p), c), Nat.add(Words(p), Nat.add(8n, c)), words.next(p, c)) : K.P2({Loop(1n+p, n, vs, v) == Some{Me.St{Counted(1n+p, c, vs), z}} : Maybe<&2, Me.St>}, Goes(out, Counted(1n+p, c, vs), two, a, _, z))
  ((%Equal.sym(Maybe<&2, Me.St>, Me.Code.run(G.Park.pass(), n, 0, 0, vs, v), Some{Me.St{ws, u}}, e) : {Me.St.then(_, xs => t => Loop(p, n, xs, t)) == Some{Me.St{Counted(1n+p, c, vs), z}} : Maybe<&2, Me.St>}; g), w)

# LEMMA: q passes, none of which is the last one
def loop(q: Nat, +out: Bool, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers, +h: Goes(out, vs, two, a, c, v), +fi: Fine(two, a), +lt: Middle(q, c, two)) ->
  K.P2({Loop(q, n, vs, v) == Some{Me.St{Counted(q, c, vs), Pp.Moved(Words(q), out, two, a, c, v)}} : Maybe<&2, Me.St>}, Goes(out, Counted(q, c, vs), two, a, Nat.add(Words(q), c), Pp.Moved(Words(q), out, two, a, c, v))):
  match q:
    case 0n:
      ({==}, h)
    case 1n+(+p):
      +u = Pp.Moved(8n, out, two, a, c, v)
      +ws = Me.With(U32, vs, G.CH(), 0, Gr.U(Nat.add(8n, c)))
      loop.next(p, out, vs, n, two, a, c, v, one(out, vs, n, two, a, c, v, h, fi, first.lt(p, c, Ps.Two(two), lt)),
        loop(p, out, ws, n, two, a, Nat.add(8n, c), u, goes.next(out, vs, two, a, c, v, h, fi), fi, (%words.next(p, c) : Li.Le(1n+_, Ps.Two(two)); lt)))

# All passes
# ----------

# q passes, and the last one
def Ends(+q: Nat, +two: Nat) -> Data:
  K.P2(Li.Le(1n+Words(q), Ps.Two(two)), {Tu.Done(two, Words(q)) == True{} : Bool})

# all words
def All(+q: Nat, +out: Bool, +two: Nat, +a: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  Pp.Moved(Nat.add(Words(q), 8n), out, two, a, 0n, v)

def All.run(+q: Nat, +n: U32, +vs: Vals(), +v: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.St.then(Loop(q, n, vs, v), ws => u => Me.Code.run(G.Park.pass(), n, 0, 0, ws, u))

def all.is(+q: Nat, +out: Bool, +two: Nat, +a: Nat, +v: Mm.Buffers) -> {Pp.Moved(8n, out, two, a, Words(q), Pp.Moved(Words(q), out, two, a, 0n, v)) == All(q, out, two, a, v) : Mm.Buffers}:
  %Equal.sym(Mm.Buffers, Pp.Moved(Nat.add(Words(q), 8n), out, two, a, 0n, v), Pp.Moved(8n, out, two, a, Nat.add(Words(q), 0n), Pp.Moved(Words(q), out, two, a, 0n, v)), Pt.moved.more(Words(q), 8n, out, two, a, 0n, v)) : {Pp.Moved(8n, out, two, a, Words(q), Pp.Moved(Words(q), out, two, a, 0n, v)) == _ : Mm.Buffers}
  %Equal.sym(Nat, Nat.add(Words(q), 0n), Words(q), K.add.zero(Words(q))) : {Pp.Moved(8n, out, two, a, Words(q), Pp.Moved(Words(q), out, two, a, 0n, v)) == Pp.Moved(8n, out, two, a, _, Pp.Moved(Words(q), out, two, a, 0n, v)) : Mm.Buffers}
  {==}

# the state before the last pass
def Late(+q: Nat, +out: Bool, +n: U32, +vs: Vals(), +two: Nat, +a: Nat, +v: Mm.Buffers) -> Data:
  K.P2({Loop(q, n, vs, v) == Some{Me.St{Counted(q, 0n, vs), Pp.Moved(Words(q), out, two, a, 0n, v)}} : Maybe<&2, Me.St>}, Goes(out, Counted(q, 0n, vs), two, a, Words(q), Pp.Moved(Words(q), out, two, a, 0n, v)))

def late(+q: Nat, +out: Bool, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +v: Mm.Buffers, +h: Goes(out, vs, two, a, 0n, v), +fi: Fine(two, a), +lt: Li.Le(1n+Words(q), Ps.Two(two))) -> Late(q, out, n, vs, two, a, v):
  +e = K.add.zero(Words(q))
  %e : K.P2({Loop(q, n, vs, v) == Some{Me.St{Counted(q, 0n, vs), Pp.Moved(Words(q), out, two, a, 0n, v)}} : Maybe<&2, Me.St>}, Goes(out, Counted(q, 0n, vs), two, a, _, Pp.Moved(Words(q), out, two, a, 0n, v)))
  loop(q, out, vs, n, two, a, 0n, v, h, fi, (%Equal.sym(Nat, Nat.add(Words(q), 0n), Words(q), e) : Li.Le(1n+_, Ps.Two(two)); lt))

def last.run(+q: Nat, +out: Bool, +n: U32, +vs: Vals(), +two: Nat, +a: Nat, +v: Mm.Buffers, l: Late(q, out, n, vs, two, a, v)) -> {All.run(q, n, vs, v) == Me.Code.run(G.Park.pass(), n, 0, 0, Counted(q, 0n, vs), Pp.Moved(Words(q), out, two, a, 0n, v)) : Maybe<&2, Me.St>}:
  (+e, _) = l
  %Equal.sym(Maybe<&2, Me.St>, Loop(q, n, vs, v), Some{Me.St{Counted(q, 0n, vs), Pp.Moved(Words(q), out, two, a, 0n, v)}}, e) : {Me.St.then(_, ws => u => Me.Code.run(G.Park.pass(), n, 0, 0, ws, u)) == Me.Code.run(G.Park.pass(), n, 0, 0, Counted(q, 0n, vs), Pp.Moved(Words(q), out, two, a, 0n, v)) : Maybe<&2, Me.St>}
  {==}

def Outed(+q: Nat, +two: Nat, +a: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  Po.D(All(q, True{}, two, a, v), Po.L(two, 17n), 0)

def room.of(+vs: Vals(), +two: Nat, +a: Nat, +c: Nat, +v: Mm.Buffers, h: Pp.Holds(vs, two, a, c, v)) -> Po.Slice(two, v):
  ((r, _), _) = h
  r

def out.last(+q: Nat, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +v: Mm.Buffers, l: Late(q, True{}, n, vs, two, a, v), fi: Fine(two, a), +lt: Li.Le(1n+Words(q), Ps.Two(two)), +ed: {Tu.Done(two, Words(q)) == True{} : Bool}) ->
  {Me.Code.run(G.Park.pass(), n, 0, 0, Counted(q, 0n, vs), Pp.Moved(Words(q), True{}, two, a, 0n, v)) == Some{Me.St{Tu.Out.vars(Counted(q, 0n, vs), Words(q)), Outed(q, two, a, v)}} : Maybe<&2, Me.St>}:
  (_, (+w, +ho)) = l
  (+fa, (+fs, +f8)) = fi
  +ws = Counted(q, 0n, vs)
  +u = Pp.Moved(Words(q), True{}, two, a, 0n, v)
  +z = Pp.Moved(8n, True{}, two, a, Words(q), u)
  %all.is(q, True{}, two, a, v) : {Me.Code.run(G.Park.pass(), n, 0, 0, ws, u) == Some{Me.St{Tu.Out.vars(ws, Words(q)), Po.D(_, Po.L(two, 17n), 0)}} : Maybe<&2, Me.St>}
  Tu.out(ws, n, two, a, Words(q), u, w, fa, fits.next(two, Words(q), f8, lt), fs, fits.two(two, f8), ho, ed,
    Po.slice.in(two, z, room.of(ws, two, a, Words(q), z, moved.holds(8n, True{}, ws, two, a, Words(q), Words(q), u, fs, ho)), Po.L(two, 17n), Po.link.lt(two, 17n, {==})))

def in.last(+q: Nat, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +v: Mm.Buffers, l: Late(q, False{}, n, vs, two, a, v), fi: Fine(two, a), +lt: Li.Le(1n+Words(q), Ps.Two(two)), +ed: {Tu.Done(two, Words(q)) == True{} : Bool}) ->
  {Me.Code.run(G.Park.pass(), n, 0, 0, Counted(q, 0n, vs), Pp.Moved(Words(q), False{}, two, a, 0n, v)) == Me.Code.run(Tu.Back(), n, 0, 0, Me.With(U32, Tu.Counts(Counted(q, 0n, vs), Words(q)), G.Stage(), 0, 0), All(q, False{}, two, a, v)) : Maybe<&2, Me.St>}:
  (_, (+w, +ho)) = l
  (+fa, (+fs, +f8)) = fi
  +ws = Counted(q, 0n, vs)
  +u = Pp.Moved(Words(q), False{}, two, a, 0n, v)
  %all.is(q, False{}, two, a, v) : {Me.Code.run(G.Park.pass(), n, 0, 0, ws, u) == Me.Code.run(Tu.Back(), n, 0, 0, Me.With(U32, Tu.Counts(ws, Words(q)), G.Stage(), 0, 0), _) : Maybe<&2, Me.St>}
  Tu.in(ws, n, two, a, Words(q), u, w, fa, fits.next(two, Words(q), f8, lt), fs, fits.two(two, f8), ho, ed)

# LEMMA: all passes on the way out: the lane has no work then
def out(+q: Nat, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +v: Mm.Buffers, +h: Goes(True{}, vs, two, a, 0n, v), +fi: Fine(two, a), en: Ends(q, two)) -> {All.run(q, n, vs, v) == Some{Me.St{Tu.Out.vars(Counted(q, 0n, vs), Words(q)), Outed(q, two, a, v)}} : Maybe<&2, Me.St>}:
  (+lt, +ed) = en
  +l = late(q, True{}, vs, n, two, a, v, h, fi, lt)
  Equal.trans(Maybe<&2, Me.St>, All.run(q, n, vs, v), Me.Code.run(G.Park.pass(), n, 0, 0, Counted(q, 0n, vs), Pp.Moved(Words(q), True{}, two, a, 0n, v)), Some{Me.St{Tu.Out.vars(Counted(q, 0n, vs), Words(q)), Outed(q, two, a, v)}},
    last.run(q, True{}, n, vs, two, a, v, l), out.last(q, vs, n, two, a, v, l, fi, lt, ed))

# LEMMA: all passes on the way back: Back comes
def in(+q: Nat, +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +v: Mm.Buffers, +h: Goes(False{}, vs, two, a, 0n, v), +fi: Fine(two, a), en: Ends(q, two)) -> {All.run(q, n, vs, v) == Me.Code.run(Tu.Back(), n, 0, 0, Me.With(U32, Tu.Counts(Counted(q, 0n, vs), Words(q)), G.Stage(), 0, 0), All(q, False{}, two, a, v)) : Maybe<&2, Me.St>}:
  (+lt, +ed) = en
  +l = late(q, False{}, vs, n, two, a, v, h, fi, lt)
  Equal.trans(Maybe<&2, Me.St>, All.run(q, n, vs, v), Me.Code.run(G.Park.pass(), n, 0, 0, Counted(q, 0n, vs), Pp.Moved(Words(q), False{}, two, a, 0n, v)), Me.Code.run(Tu.Back(), n, 0, 0, Me.With(U32, Tu.Counts(Counted(q, 0n, vs), Words(q)), G.Stage(), 0, 0), All(q, False{}, two, a, v)),
    last.run(q, False{}, n, vs, two, a, v, l), in.last(q, vs, n, two, a, v, l, fi, lt, ed))

# The round trip
# --------------

# the passes were enough for the word k
def enough(+q: Nat, +two: Nat, +k: Nat, en: Ends(q, two), +lt: Li.Le(1n+k, Ps.Two(two))) -> Li.Le(1n+k, Nat.add(Words(q), 8n)):
  (_, ed) = en
  K.le.trans(1n+k, Ps.Two(two), Nat.add(Words(q), 8n), lt, ed)

# LEMMA: the word k of the frames came
def came(+q: Nat, +out: Bool, +two: Nat, +a: Nat, +v: Mm.Buffers, +r: Pp.Rooms(v, two, a), +ft: Pc.Fits(Nat.add(Pt.To.at(out, two, a), Ps.Two(two))), +en: Ends(q, two), +k: Nat, +lt: Li.Le(1n+k, Ps.Two(two))) ->
  {Me.Read(All(q, out, two, a, v), Pt.To.buf(out), Gr.U(Nat.add(Pt.To.at(out, two, a), k))) == Me.Read(v, Pt.From.buf(out), Gr.U(Nat.add(Pt.From.at(out, two, a), k))) : Maybe<&2, U32>}:
  Pt.got(Nat.add(Words(q), 8n), k, out, two, a, 0n, k, v, r, ft, Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)), lt, enough(q, two, k, en, lt))

# LEMMA: v went out, u comes back, and the parked place is the same in both: the frames are the same
def round(+q: Nat, +two: Nat, +a: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +rv: Pp.Rooms(v, two, a), +ru: Pp.Rooms(u, two, a), +fo: Pc.Fits(Nat.add(Pw.Note0(a), Ps.Two(two))), +fi: Pc.Fits(Nat.add(Pw.Frame0(two), Ps.Two(two))), +en: Ends(q, two), +k: Nat, +lt: Li.Le(1n+k, Ps.Two(two)),
  h: {Me.Read(u, 1, Gr.U(Nat.add(Pw.Note0(a), k))) == Me.Read(All(q, True{}, two, a, v), 1, Gr.U(Nat.add(Pw.Note0(a), k))) : Maybe<&2, U32>}) ->
  {Me.Read(All(q, False{}, two, a, u), 0, Gr.U(Nat.add(Pw.Frame0(two), k))) == Me.Read(v, 0, Gr.U(Nat.add(Pw.Frame0(two), k))) : Maybe<&2, U32>}:
  +i = Gr.U(Nat.add(Pw.Frame0(two), k))
  +j = Gr.U(Nat.add(Pw.Note0(a), k))
  Equal.trans(Maybe<&2, U32>, Me.Read(All(q, False{}, two, a, u), 0, i), Me.Read(u, 1, j), Me.Read(v, 0, i), came(q, False{}, two, a, u, ru, fi, en, k, lt),
    Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, j), Me.Read(All(q, True{}, two, a, v), 1, j), Me.Read(v, 0, i), h, came(q, True{}, two, a, v, rv, fo, en, k, lt)))

# There is such a number of passes
# --------------------------------

def Enough(+t: Nat, +q: Nat) -> Data:
  K.P2(Li.Le(1n+Words(q), t), Li.Le(t, Nat.add(Words(q), 8n)))

def enough.if(b: Bool, +t: Nat, +q: Nat, h: Enough(t, q), +e: {Nat.is_lt(t, Nat.add(Words(q), 8n)) == b : Bool}) -> Sigma<&2, &2, Nat, p => Enough(1n+t, p)>:
  match b h:
    case True{} Tuple{+lt, _}:
      (q, (K.le.succ(1n+Words(q), t, lt), K.lt.le(t, Nat.add(Words(q), 8n), e)))
    case False{} Tuple{_, +le}:
      +g = K.lt.not(t, Nat.add(Words(q), 8n), e)
      (1n+q, (Li.lin([t, Words(q)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{8n}}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{9n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, (g, {==})),
        Li.lin([t, Words(q)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{8n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{1n}}, Li.Ex.k{8n}}, {==}, (le, {==}))))

def enough.next(+t: Nat, h: Sigma<&2, &2, Nat, q => Enough(t, q)>) -> Sigma<&2, &2, Nat, p => Enough(1n+t, p)>:
  (+q, +g) = h
  enough.if(Nat.is_lt(t, Nat.add(Words(q), 8n)), t, q, g, {==})

# LEMMA: for each number of words, but 0
def enough.is(t: Nat) -> Sigma<&2, &2, Nat, q => Enough(1n+t, q)>:
  match t:
    case 0n:
      (0n, ({==}, {==}))
    case 1n+(+p):
      enough.next(1n+p, enough.is(p))

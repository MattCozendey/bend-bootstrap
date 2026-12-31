import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Model/impl.bend as Sp
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as S
import ../impl.bend as Ma
import ../group.bend as G
import ./together.bend as T
import ./writes.bend as W
import ./slice.bend as Sc
import ./ks.bend as Ks
import ./run.bend as R
import ./group_turn.bend as Gt
import ./wait.bend as Wa

# The host after a dispatch of the first module
# =============================================
#
# The machine goes on with the status 0. Wait.shader may ask then, and the host answers in the word 4 and dispatches again. So both make the same
# dispatches, and the next one starts as wait.bend needs it.

# r is the answer, t the turns of the next dispatch
def Host.next(+m: Mm.Buffers, t: U32) -> Mm.Buffers:
  Sp.Spirv.with_control(Sp.Spirv.with_control(m, 0, 0), 2, t)

# The host writes a word
# ----------------------

def word.same(x: U32, +d: Mm.Buffer, +j: U32) -> {Mm.Buffer.with_word(d, j, Me.Word.of(x)) == Sp.Spirv.with_word(d, j, x) : Mm.Buffer}:
  match x:
    case U32{w}:
      {==}

def Puts(+m: Mm.Buffers, +j: U32, +x: U32) -> Data:
  {Me.Write(m, 0, j, x) == Some{Sp.Spirv.with_control(m, j, x)} : Maybe<&2, Mm.Buffers>}

def puts.of(+m: Mm.Buffers, +j: U32, +x: U32, h: Sigma<&2, &2, Mm.Buffer, d => K.P2({Mm.Buffers.at(m, 0) == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, j) == True{} : Bool})>) -> Puts(m, j, x):
  (+d, h1) = h
  (+a, g) = h1
  Equal.trans(Maybe<&2, Mm.Buffers>, Me.Write(m, 0, j, x), Some{W.Written(m, 0, j, x, d)}, Some{Sp.Spirv.with_control(m, j, x)}, Sc.write.done(m, 0, j, x, d, a, g),
    (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 0), Some{d}, a) :
      {Some{W.Written(m, 0, j, x, d)} == Some{Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b => Mm.Buffers.with(m, 0, Sp.Spirv.with_word(b, j, x)), _), m)} : Maybe<&2, Mm.Buffers>};
      Equal.cong(Mm.Buffer, Maybe<&2, Mm.Buffers>, z => Some{Mm.Buffers.with(m, 0, z)}, Mm.Buffer.with_word(d, j, Me.Word.of(x)), Sp.Spirv.with_word(d, j, x), word.same(x, d, j))))

def puts(+m: Mm.Buffers, +j: U32, +x: U32, h: Wa.In(m, j)) -> Puts(m, j, x):
  (+n, h1) = h
  (e, l) = h1
  puts.of(m, j, x, W.in.of(Mm.Buffers.at(m, 0), j, n, e, l))

# the host writes the same word in both
def both(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Wa.Words(), +j: U32, +x: U32, +w2: Mm.Buffers, +m2: Mm.Buffers, +g: {Me.Write(w, 0, j, x) == Some{w2} : Maybe<&2, Mm.Buffers>}, +h: {Me.Write(m, 0, j, x) == Some{m2} : Maybe<&2, Mm.Buffers>}, l: Wa.Like(w, m, size, hs)) -> Wa.Like(w2, m2, size, Wa.Words.less(hs, j)):
  (ws, l1) = l
  (sw, l2) = l1
  (sm, l3) = l2
  (s1, l4) = l3
  (s2, s3) = l4
  (Wa.write.words(size, w, m, hs, j, x, w2, m2, g, h, ws), (Equal.trans(Wa.MU(), W.Size(w2, 0), W.Size(w, 0), Some{Gr.U(size)}, W.size(w, 0, j, x, w2, 0, g), sw), (Equal.trans(Wa.MU(), W.Size(m2, 0), W.Size(m, 0), Some{Gr.U(size)}, W.size(m, 0, j, x, m2, 0, h), sm), (
    Sc.same.both(w, m, w2, m2, 1, Sc.buffer.keep(w, 0, j, x, w2, 1, {==}, g), s1, Sc.buffer.keep(m, 0, j, x, m2, 1, {==}, h)), (
    Sc.same.both(w, m, w2, m2, 2, Sc.buffer.keep(w, 0, j, x, w2, 2, {==}, g), s2, Sc.buffer.keep(m, 0, j, x, m2, 2, {==}, h)),
    Sc.same.both(w, m, w2, m2, 3, Sc.buffer.keep(w, 0, j, x, w2, 3, {==}, g), s3, Sc.buffer.keep(m, 0, j, x, m2, 3, {==}, h)))))))

def host.both(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Wa.Words(), +i: Nat, +x: U32, +ro: Wa.Room(size), +l: Wa.Like(w, m, size, hs), +fi: Sc.Yes(N.fits(Nu.n32(), i)), +f30: Sc.Yes(N.fits(Nu.n30(), i)), +h: {Nat.is_lt(i, 64n) == True{} : Bool}) ->
  Wa.Like(Sp.Spirv.with_control(w, Gr.U(i), x), Sp.Spirv.with_control(m, Gr.U(i), x), size, Wa.Words.less(hs, Gr.U(i))):
  both(w, m, size, hs, Gr.U(i), x, Sp.Spirv.with_control(w, Gr.U(i), x), Sp.Spirv.with_control(m, Gr.U(i), x), puts(w, Gr.U(i), x, Wa.room.in(w, i, size, ro, Wa.size.of(w, m, size, hs, l), fi, f30, h)), puts(m, Gr.U(i), x, Wa.room.in(m, i, size, ro, Wa.size.m(w, m, size, hs, l), fi, f30, h)), l)

# another word is as it was
def kept(+w: Mm.Buffers, +j: U32, +x: U32, +i: U32, h: Wa.In(w, j), n: {U32.is_eq(i, j) == False{} : Bool}) -> {Me.Read(Sp.Spirv.with_control(w, j, x), 0, i) == Me.Read(w, 0, i) : Wa.MU()}:
  W.other(w, 0, j, x, Sp.Spirv.with_control(w, j, x), 0, i, puts(w, j, x, h), Sc.apart.word(0, j, i, n))

# the words of the next dispatch but 0 and 2
def next.kept(+w: Mm.Buffers, +t: U32, +size: Nat, +i: U32, +ro: Wa.Room(size), +s: {W.Size(w, 0) == Some{Gr.U(size)} : Wa.MU()}, a: {U32.is_eq(i, 0) == False{} : Bool}, b: {U32.is_eq(i, 2) == False{} : Bool}) -> {Me.Read(Host.next(w, t), 0, i) == Me.Read(w, 0, i) : Wa.MU()}:
  +w1 = Sp.Spirv.with_control(w, 0, 0)
  +h0 = {Wa.room.in(w, 0n, size, ro, s, {==}, {==}, {==}) : Wa.In(w, 0)}
  Equal.trans(Wa.MU(), Me.Read(Host.next(w, t), 0, i), Me.Read(w1, 0, i), Me.Read(w, 0, i),
    kept(w1, 2, t, i, Wa.room.in(w1, 2n, size, ro, Equal.trans(Wa.MU(), W.Size(w1, 0), W.Size(w, 0), Some{Gr.U(size)}, W.size(w, 0, 0, 0, w1, 0, puts(w, 0, 0, h0)), s), {==}, {==}, {==}), b), kept(w, 0, 0, i, h0, a))

# both go on to the next dispatch
def next.like(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Wa.Words(), +t: U32, +ro: Wa.Room(size), +l: Wa.Like(w, m, size, hs)) -> Wa.Like(Host.next(w, t), Host.next(m, t), size, Wa.Words.less(Wa.Words.less(hs, 0), 2)):
  host.both(Sp.Spirv.with_control(w, 0, 0), Sp.Spirv.with_control(m, 0, 0), size, Wa.Words.less(hs, 0), 2n, t, ro, host.both(w, m, size, hs, 0n, 0, ro, l, {==}, {==}, {==}), {==}, {==}, {==})

# one more word may differ
def more.word(b: Bool, +c: Bool, -d: Data, s: Wa.Only(Bool.not(c), d)) -> Wa.Only(Bool.not(b || c), d):
  match b:
    case True{}:
      Unit{}
    case False{}:
      s

def more.words(n: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +hs: Wa.Words(), +j: U32, l: Wa.Words.like(n, w, m, hs)) -> Wa.Words.like(n, w, m, Con{j, hs}):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (s, rest) = l
      (more.word(U32.is_eq(j, Gr.U(p)), Wa.Words.has(hs, Gr.U(p)), {Me.Read(w, 0, Gr.U(p)) == Me.Read(m, 0, Gr.U(p)) : Wa.MU()}, s), more.words(p, w, m, hs, j, rest))

def like.more(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Wa.Words(), +j: U32, l: Wa.Like(w, m, size, hs)) -> Wa.Like(w, m, size, Con{j, hs}):
  (ws, r) = l
  (more.words(size, w, m, hs, j, ws), r)

# LEMMA: after a question and its answer, the next dispatch starts as that of the machine does
def answered(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +r: U32, +t: U32, +fits: Sc.Yes(N.fits(Nu.n30(), size)), +room: {Nat.is_le(64n, size) == True{} : Bool}, asked: Wa.Asked(w, m, size)) ->
  Wa.Start(Host.next(Sp.Spirv.with_control(w, 4, r), t), Host.next(m, t), size, True{}):
  (+l, a1) = asked
  (_, a2) = a1
  (_, a3) = a2
  (_, a4) = a3
  (k49, a5) = a4
  (k47, k48) = a5
  +ro = {(fits, room) : Wa.Room(size)}
  +sw = Wa.size.of(w, m, size, Con{0, Wa.Asks()}, l)
  +sm = Wa.size.m(w, m, size, Con{0, Wa.Asks()}, l)
  +h4 = {Wa.room.in(w, 4n, size, ro, sw, {==}, {==}, {==}) : Wa.In(w, 4)}
  +wa = Sp.Spirv.with_control(w, 4, r)
  +sa = Equal.trans(Wa.MU(), W.Size(wa, 0), W.Size(w, 0), Some{Gr.U(size)}, W.size(w, 0, 4, r, wa, 0, puts(w, 4, r, h4)), sw)
  +la = Wa.alone.at(w, m, size, Con{5, Con{0, Wa.Asks()}}, 4, r, wa, puts(w, 4, r, h4), like.more(w, m, size, Con{0, Wa.Asks()}, 5, l))
  (next.like(wa, m, size, Con{4, Con{5, Con{0, Wa.Asks()}}}, t, ro, la), (
    K.trans3(Wa.MU(), Me.Read(Host.next(wa, t), 0, 49), Me.Read(wa, 0, 49), Me.Read(w, 0, 49), Some{1}, next.kept(wa, t, size, 49, ro, sa, {==}, {==}), kept(w, 4, r, 49, h4, {==}), k49), (
    K.trans4(Wa.MU(), Me.Read(Host.next(wa, t), 0, 47), Me.Read(wa, 0, 47), Me.Read(w, 0, 47), Me.Read(m, 0, 4), Me.Read(Host.next(m, t), 0, 4), next.kept(wa, t, size, 47, ro, sa, {==}, {==}), kept(w, 4, r, 47, h4, {==}), k47, Equal.sym(Wa.MU(), Me.Read(Host.next(m, t), 0, 4), Me.Read(m, 0, 4), next.kept(m, t, size, 4, ro, sm, {==}, {==}))),
    K.trans4(Wa.MU(), Me.Read(Host.next(wa, t), 0, 48), Me.Read(wa, 0, 48), Me.Read(w, 0, 48), Me.Read(m, 0, 5), Me.Read(Host.next(m, t), 0, 5), next.kept(wa, t, size, 48, ro, sa, {==}, {==}), kept(w, 4, r, 48, h4, {==}), k48, Equal.sym(Wa.MU(), Me.Read(Host.next(m, t), 0, 5), Me.Read(m, 0, 5), next.kept(m, t, size, 5, ro, sm, {==}, {==}))))))

# LEMMA: without a question both go on alike. The host may have done before what the status of both asks for, in both
def went(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +t: U32, +fits: Sc.Yes(N.fits(Nu.n30(), size)), +room: {Nat.is_le(64n, size) == True{} : Bool}, +l: Wa.Like(w, m, size, Wa.Asks()), z: Wa.Has(w, 49, 0)) -> Wa.Start(Host.next(w, t), Host.next(m, t), size, False{}):
  +ro = {(fits, room) : Wa.Room(size)}
  (next.like(w, m, size, Wa.Asks(), t, ro, l), Equal.trans(Wa.MU(), Me.Read(Host.next(w, t), 0, 49), Me.Read(w, 0, 49), Some{0}, next.kept(w, t, size, 49, ro, Wa.size.of(w, m, size, Wa.Asks(), l), {==}, {==}), z))

def count.word(b: Bool, c: Bool, +ts: T.Touches(), +hs: Wa.Words(), +j: U32, +i: U32, -d: Data, +e: {Wa.Words.has(hs, i) == b : Bool}, +f: {U32.is_eq(j, i) == c : Bool}, +h: {Wa.Words.has(hs, j) == True{} : Bool}, s: Wa.Only(Bool.not(c || Wa.Words.has(Wa.Touches.left(ts, hs), i)), d)) -> Wa.Only(Bool.not(b), d):
  match b c:
    case True{} _:
      Unit{}
    case False{} True{}:
      Sc.no(Wa.Words.has(hs, i), d, (%Q.eq.of(j, i, f) : {Wa.Words.has(hs, _) == True{} : Bool}; h), e)
    case False{} False{}:
      Wa.only.get(d, Bool.not(Wa.Words.has(Wa.Touches.left(ts, hs), i)), s, Wa.not.i(Wa.Words.has(Wa.Touches.left(ts, hs), i), Wa.left.not(ts, hs, i, e)))

def count.words(n: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +ts: T.Touches(), +hs: Wa.Words(), +j: U32, +h: {Wa.Words.has(hs, j) == True{} : Bool}, l: Wa.Words.like(n, w, m, Con{j, Wa.Touches.left(ts, hs)})) -> Wa.Words.like(n, w, m, hs):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (s, rest) = l
      (count.word(Wa.Words.has(hs, Gr.U(p)), U32.is_eq(j, Gr.U(p)), ts, hs, j, Gr.U(p), {Me.Read(w, 0, Gr.U(p)) == Me.Read(m, 0, Gr.U(p)) : Wa.MU()}, {==}, {==}, h, s), count.words(p, w, m, ts, hs, j, h, rest))

# what `went` needs of Ends of wait.bend
def ends.like(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +ts: T.Touches(), l: Wa.Like(w, m, size, Con{G.Wait.count(), Wa.Touches.left(ts, Wa.Asks())})) -> Wa.Like(w, m, size, Wa.Asks()):
  (ws, r) = l
  (count.words(size, w, m, ts, Wa.Asks(), G.Wait.count(), {==}, ws), r)

# The variables of the module
# ---------------------------
#
# The module of Wait.shader is one of Dispatch.words (../../Shader/impl.bend): two more variables come after those of the machine, how many lanes there are
# and how many words control has. Wait.shader does not use them. So `wait` holds of the module that runs, whatever is in them.

def then.more(+a: R.End(), -f: Wa.Words() -> Mm.Buffers -> R.End(), +more: Wa.Words(), +us: Wa.Words(), +u: Mm.Buffers, +ws: Wa.Words(), +w2: Mm.Buffers, x: Gt.Wide(Gt.First(), more, us, u, a), next: Gt.Full(us) -> Gt.Wide(Gt.First(), more, ws, w2, f(Gt.Lane.vars(us, more))(u))) -> Gt.Wide(Gt.First(), more, ws, w2, Me.St.then(a, f)):
  (h, z) = x
  %Equal.sym(R.End(), a, Some{Me.St{Gt.Lane.vars(us, more), u}}, h) : Gt.Wide(Gt.First(), more, ws, w2, Me.St.then(_, f))
  next(z)

def loop.pick(b: Bool, +a: R.End(), +c: R.End(), +vs: Wa.Words(), +more: Wa.Words(), +w: Mm.Buffers, +ws: Wa.Words(), +w2: Mm.Buffers, +full: Gt.Full(vs), h: {Bool.pick(R.End(), b, a, Some{Me.St{vs, w}}) == Some{Me.St{ws, w2}} : R.End()}, f: {a == Some{Me.St{ws, w2}} : R.End()} -> Gt.Wide(Gt.First(), more, ws, w2, c)) ->
  Gt.Wide(Gt.First(), more, ws, w2, Bool.pick(R.End(), b, c, Some{Me.St{Gt.Lane.vars(vs, more), w}})):
  match b:
    case True{}:
      f(h)
    case False{}:
      Gt.wide.end(vs, more, w, Gt.First(), ws, w2, full, K.some.inj(Me.St, Me.St{vs, w}, Me.St{ws, w2}, h))

def loop.more(k: Nat, +vs: Wa.Words(), +more: Wa.Words(), +w: Mm.Buffers, +ws: Wa.Words(), +w2: Mm.Buffers, +full: Gt.Full(vs), run: {Lo.Loop.run(k, Ma.V(Ma.Run()), Ma.Turn(), 0, vs, w) == Some{Me.St{ws, w2}} : R.End()}) ->
  Gt.Wide(Gt.First(), more, ws, w2, Lo.Loop.run(k, Ma.V(Ma.Run()), Ma.Turn(), 0, Gt.Lane.vars(vs, more), w)):
  match k:
    case 0n:
      X.given(U32, Me.St, Gt.Wide(Gt.First(), more, ws, w2, Lo.Loop.run(0n, Ma.V(Ma.Run()), Ma.Turn(), 0, Gt.Lane.vars(vs, more), w)), Me.Exp.eval(Ma.V(Ma.Run()), 0, vs, w), x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, w}}), Me.St{ws, w2}, run, x => p => r =>
        (%Equal.sym(Wa.MU(), Me.Exp.eval(Ma.V(Ma.Run()), 0, Gt.Lane.vars(vs, more), w), Some{x}, Gt.wide.exp(Ma.V(Ma.Run()), vs, more, w, x, p)) : Gt.Wide(Gt.First(), more, ws, w2, Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{Gt.Lane.vars(vs, more), w}})));
          loop.pick(U32.is_ne(x, 0), None{}, None{}, vs, more, w, ws, w2, full, r, g => K.none.some(Me.St, Gt.Wide(Gt.First(), more, ws, w2, None{}), Me.St{ws, w2}, g))))
    case 1n++n:
      X.given(U32, Me.St, Gt.Wide(Gt.First(), more, ws, w2, Lo.Loop.run(1n+n, Ma.V(Ma.Run()), Ma.Turn(), 0, Gt.Lane.vars(vs, more), w)), Me.Exp.eval(Ma.V(Ma.Run()), 0, vs, w),
        x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(R.Run(Ma.Turn(), 0, 0, vs, w), us => cs => Lo.Loop.run(n, Ma.V(Ma.Run()), Ma.Turn(), 0, us, cs)), Some{Me.St{vs, w}}), Me.St{ws, w2}, run, x => p => r =>
        (%Equal.sym(Wa.MU(), Me.Exp.eval(Ma.V(Ma.Run()), 0, Gt.Lane.vars(vs, more), w), Some{x}, Gt.wide.exp(Ma.V(Ma.Run()), vs, more, w, x, p)) :
            Gt.Wide(Gt.First(), more, ws, w2, Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(R.Run(Ma.Turn(), 0, 0, Gt.Lane.vars(vs, more), w), us => cs => Lo.Loop.run(n, Ma.V(Ma.Run()), Ma.Turn(), 0, us, cs)), Some{Me.St{Gt.Lane.vars(vs, more), w}})));
          loop.pick(U32.is_ne(x, 0), Me.St.then(R.Run(Ma.Turn(), 0, 0, vs, w), us => cs => Lo.Loop.run(n, Ma.V(Ma.Run()), Ma.Turn(), 0, us, cs)), Me.St.then(R.Run(Ma.Turn(), 0, 0, Gt.Lane.vars(vs, more), w), us => cs => Lo.Loop.run(n, Ma.V(Ma.Run()), Ma.Turn(), 0, us, cs)), vs, more, w, ws, w2, full, r,
            g => C.ran(Gt.Wide(Gt.First(), more, ws, w2, Me.St.then(R.Run(Ma.Turn(), 0, 0, Gt.Lane.vars(vs, more), w), us => cs => Lo.Loop.run(n, Ma.V(Ma.Run()), Ma.Turn(), 0, us, cs))), R.Run(Ma.Turn(), 0, 0, vs, w), us => cs => Lo.Loop.run(n, Ma.V(Ma.Run()), Ma.Turn(), 0, us, cs), Me.St{ws, w2}, g, us => u => p2 => r2 =>
              then.more(R.Run(Ma.Turn(), 0, 0, Gt.Lane.vars(vs, more), w), us => cs => Lo.Loop.run(n, Ma.V(Ma.Run()), Ma.Turn(), 0, us, cs), more, us, u, ws, w2, Gt.wide(Ma.Turn(), 0, 0, vs, more, w, Gt.First(), us, u, {==}, full, p2), f => loop.more(n, us, more, u, ws, w2, f, r2))))))

# what the lane 0 of the module gives, with the variables more after those of the machine
def Module.run(+k: Nat, +more: Wa.Words(), +w: Mm.Buffers) -> R.End():
  Me.St.then(Me.St.then(R.Run(Ks.A(G.Wait.shader()), 0, 0, Gt.Lane.vars(Wa.Zeros(), more), w), vs => u => Lo.Loop.run(k, Ma.V(Ma.Run()), Ma.Turn(), 0, vs, u)), vs => u => R.Run(Ks.Z(G.Wait.shader()), 0, 0, vs, u))

# LEMMA: the module does what Wait.shader does
def module(+k: Nat, +more: Wa.Words(), +w: Mm.Buffers, +vs: Wa.Words(), +w2: Mm.Buffers, run: {S.Shader.run(G.Wait.shader(), k, 0, w) == Some{Me.St{vs, w2}} : R.End()}) -> {Module.run(k, more, w) == Some{Me.St{Gt.Lane.vars(vs, more), w2}} : R.End()}:
  C.ran({Module.run(k, more, w) == Some{Me.St{Gt.Lane.vars(vs, more), w2}} : R.End()}, Me.St.then(R.Run(Ks.A(G.Wait.shader()), 0, 0, Wa.Zeros(), w), vs => u => Lo.Loop.run(k, Ma.V(Ma.Run()), Ma.Turn(), 0, vs, u)), vs => u => R.Run(Ks.Z(G.Wait.shader()), 0, 0, vs, u), Me.St{vs, w2}, run, us => u => q => r =>
    C.ran({Module.run(k, more, w) == Some{Me.St{Gt.Lane.vars(vs, more), w2}} : R.End()}, R.Run(Ks.A(G.Wait.shader()), 0, 0, Wa.Zeros(), w), vs => u => Lo.Loop.run(k, Ma.V(Ma.Run()), Ma.Turn(), 0, vs, u), Me.St{us, u}, q, xs => y => a => b =>
      K.p2.fst({Module.run(k, more, w) == Some{Me.St{Gt.Lane.vars(vs, more), w2}} : R.End()}, Gt.Full(vs),
        then.more(Me.St.then(R.Run(Ks.A(G.Wait.shader()), 0, 0, Gt.Lane.vars(Wa.Zeros(), more), w), vs => u => Lo.Loop.run(k, Ma.V(Ma.Run()), Ma.Turn(), 0, vs, u)), vs => u => R.Run(Ks.Z(G.Wait.shader()), 0, 0, vs, u), more, us, u, vs, w2,
          then.more(R.Run(Ks.A(G.Wait.shader()), 0, 0, Gt.Lane.vars(Wa.Zeros(), more), w), vs => u => Lo.Loop.run(k, Ma.V(Ma.Run()), Ma.Turn(), 0, vs, u), more, xs, y, us, u, Gt.wide(Ks.A(G.Wait.shader()), 0, 0, Wa.Zeros(), more, w, Gt.First(), xs, y, {==}, {==}, a), f => loop.more(k, xs, more, y, us, u, f, b)),
          f => Gt.wide(Ks.Z(G.Wait.shader()), 0, 0, us, more, u, Gt.First(), vs, w2, {==}, f, r)))))

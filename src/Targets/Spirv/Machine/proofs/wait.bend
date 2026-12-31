import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as S
import ../impl.bend as Ma
import ../group.bend as G
import ./together.bend as T
import ./writes.bend as W
import ./run.bend as R
import ./slice.bend as Sc
import ./slice_view.bend as Sv
import ../../Link/proofs/frames.bend as Fr
import ./group_turn.bend as Gt

# The first module of a program with forks
# ========================================
#
# Wait.shader of ../group.bend is the machine of ../impl.bend, which asks at the end of each eighth dispatch whether the other module is ready. m: the
# buffers of the machine, and w those of Wait.shader. Both make the same dispatches, and the words of control where they differ are none that the
# program reads, and it writes none of them but the word 3, its request. Which words a run touches, together.bend says.

# Words that may differ
# ---------------------

def Words() -> Data:
  List<&2, U32>

def Words.has(hs: Words(), +q: U32) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{h, rest}:
      U32.is_eq(h, q) || Words.has(rest, q)

def Words.less(hs: Words(), +q: U32) -> Words():
  match hs:
    case Nil{}:
      Nil{}
    case Con{+h, +rest}:
      Bool.pick(Words(), U32.is_eq(h, q), Words.less(rest, q), Con{h, Words.less(rest, q)})

# the words of the question: which module comes next; what the program asks for; how many dispatches there were; the two words that are kept, and
# whether it asked
def Asks() -> Words():
  [1, 3, 46, 47, 48, 49]

# those that only the question may write
def Asks.own() -> Words():
  [1, 46, 47, 48, 49]

# what may still differ after a touch: a word that the program writes is the same in both
def Touch.left(t: T.Touch, +hs: Words()) -> Words():
  match t:
    case T.Touch{True{}, +b, +i}:
      Bool.pick(Words(), U32.is_eq(b, 0), Words.less(hs, i), hs)
    case T.Touch{False{}, _, _}:
      hs

# whether the touch reads no word that may differ, and writes none of the question
def Touch.is_fine(t: T.Touch, hs: Words()) -> Bool:
  match t:
    case T.Touch{False{}, 0, +i}:
      Bool.not(Words.has(hs, i))
    case T.Touch{True{}, 0, +i}:
      Bool.not(Words.has(Asks.own(), i))
    case _:
      True{}

def Touches.left(ts: T.Touches(), +hs: Words()) -> Words():
  match ts:
    case Nil{}:
      hs
    case Con{t, rest}:
      Touches.left(rest, Touch.left(t, hs))

# the same of these touches, one after the other
def Touches.are_fine(ts: T.Touches(), +hs: Words()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{+t, rest}:
      Touch.is_fine(t, hs) && Touches.are_fine(rest, Touch.left(t, hs))

# The two states
# --------------

def Only(b: Bool, d: Data) -> Data:
  match b:
    case True{}:
      d
    case False{}:
      Unit

# the first n words of control are the same, but for hs
def Words.like(n: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +hs: Words()) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      K.P2(Only(Bool.not(Words.has(hs, Gr.U(p))), {Me.Read(w, 0, Gr.U(p)) == Me.Read(m, 0, Gr.U(p)) : Maybe<&2, U32>}), Words.like(p, w, m, hs))

# control has size words in both, which are the same but for hs, and the other buffers are the same
def Like(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words()) -> Data:
  K.P2(Words.like(size, w, m, hs), K.P2({W.Size(w, 0) == Some{Gr.U(size)} : Maybe<&2, U32>}, K.P2({W.Size(m, 0) == Some{Gr.U(size)} : Maybe<&2, U32>}, Sc.Shared.same(w, m))))

def Has(+w: Mm.Buffers, +i: U32, +x: U32) -> Data:
  {Me.Read(w, 0, i) == Some{x} : Maybe<&2, U32>}

# the word i of w is the word j of m
def Keeps(+w: Mm.Buffers, +i: U32, +m: Mm.Buffers, +j: U32) -> Data:
  {Me.Read(w, 0, i) == Me.Read(m, 0, j) : Maybe<&2, U32>}

# before a dispatch. a: whether the last one asked. Then the host has put its answer in the word 4, and the words 4 and 5 are kept
def Start(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, a: Bool) -> Data:
  match a:
    case False{}:
      K.P2(Like(w, m, size, Asks()), Has(w, G.Wait.asked(), 0))
    case True{}:
      K.P2(Like(w, m, size, Con{4, Con{5, Asks()}}), K.P2(Has(w, G.Wait.asked(), 1), K.P2(Keeps(w, G.Wait.kept(), m, 4), Keeps(w, U32.inc(G.Wait.kept()), m, 5))))

# after a dispatch that asked, before the host: the machine has the status 0, so it goes on; and this one asks for the module 1
def Asked(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat) -> Data:
  K.P2(Like(w, m, size, Con{0, Asks()}), K.P2(Has(m, 0, 0), K.P2(Has(w, 0, 7), K.P2(Has(w, 3, 1),
    K.P2(Has(w, G.Wait.asked(), 1), K.P2(Keeps(w, G.Wait.kept(), m, 4), Keeps(w, U32.inc(G.Wait.kept()), m, 5)))))))

# whether it asks: s is the status, r the next module, wide whether control has a slice for each lane, and c how many dispatches there were
def Is.asking(s: U32, r: U32, wide: U32, c: U32) -> Bool:
  U32.is_ne(U32.and(U32.and(Me.Bit(U32.is_eq(s, 0)), Me.Bit(U32.is_eq(r, 0))), U32.and(wide, Me.Bit(U32.is_eq(U32.and(c, 7), 0)))), 0)

def Ends.if(b: Bool, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words()) -> Data:
  match b:
    case True{}:
      Asked(w, m, size)
    case False{}:
      K.P2(Like(w, m, size, hs), Has(w, G.Wait.asked(), 0))

# after a dispatch with the touches ts of the machine: w0 are the buffers before it. A word that it wrote is the same in both, so a request of the program is
def Ends(+w0: Mm.Buffers, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +ts: T.Touches()) -> Data:
  Sigma<&2, &2, U32, c => Sigma<&2, &2, U32, s => Sigma<&2, &2, U32, r => Sigma<&2, &2, U32, wide =>
    K.P2(Has(w0, G.Wait.count(), c), K.P2(Has(w, G.Wait.count(), U32.add(c, 1)), K.P2(Has(m, 0, s), K.P2(Has(w, 1, r), K.P2(Has(m, G.Wait.wide(), wide),
      Ends.if(Is.asking(s, r, wide, U32.add(c, 1)), w, m, size, Con{G.Wait.count(), Touches.left(ts, Asks())}))))))>>>>

# the touches of the machine on the lane 0 in a dispatch whose loop ends in k turns at most
def Touched(+k: Nat, +m: Mm.Buffers) -> T.Touches():
  T.Touched(Ma.Machine.shader(), S.Zeros(U32.to_nat(Ma.Vars.count())), k, 0, m)

# Its parts
# ---------

def MU() -> Data:
  Maybe<&2, U32>

def only.get(-d: Data, b: Bool, o: Only(b, d), h: {b == True{} : Bool}) -> d:
  match b:
    case True{}:
      o
    case False{}:
      K.ff(d, h)

def not.i(b: Bool, h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  %Equal.sym(Bool, b, False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

def only.any(b: Bool, -d: Data, x: d) -> Only(b, d):
  match b:
    case True{}:
      x
    case False{}:
      Unit{}

def only.map(b: Bool, -d: Data, -e: Data, o: Only(b, d), f: d -> e) -> Only(b, e):
  match b:
    case True{}:
      f(o)
    case False{}:
      Unit{}

def or.l(a: Bool, -b: Bool, h: {a || b == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.r(a: Bool, -b: Bool, h: {a || b == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

# the word i of both
def words.at.if(b: Bool, +p: Nat, +i: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +hs: Words(), +e: {Nat.is_eq(i, p) == b : Bool}, h: {Nat.is_lt(i, 1n+p) == True{} : Bool}, +n: {Words.has(hs, Gr.U(i)) == False{} : Bool},
  x: Only(Bool.not(Words.has(hs, Gr.U(p))), {Me.Read(w, 0, Gr.U(p)) == Me.Read(m, 0, Gr.U(p)) : MU()}), r: {Nat.is_lt(i, p) == True{} : Bool} -> {Me.Read(w, 0, Gr.U(i)) == Me.Read(m, 0, Gr.U(i)) : MU()}) ->
  {Me.Read(w, 0, Gr.U(i)) == Me.Read(m, 0, Gr.U(i)) : MU()}:
  match b:
    case True{}:
      +ip = K.eq.nat(i, p, e)
      %Equal.sym(Nat, i, p, ip) : {Me.Read(w, 0, Gr.U(_)) == Me.Read(m, 0, Gr.U(_)) : MU()}
      only.get({Me.Read(w, 0, Gr.U(p)) == Me.Read(m, 0, Gr.U(p)) : MU()}, Bool.not(Words.has(hs, Gr.U(p))), x, not.i(Words.has(hs, Gr.U(p)), (%ip : {Words.has(hs, Gr.U(_)) == False{} : Bool}; n)))
    case False{}:
      r(K.lt.before(i, p, h, e))

def words.at(n: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +hs: Words(), +i: Nat, h: {Nat.is_lt(i, n) == True{} : Bool}, +o: {Words.has(hs, Gr.U(i)) == False{} : Bool}, l: Words.like(n, w, m, hs)) -> {Me.Read(w, 0, Gr.U(i)) == Me.Read(m, 0, Gr.U(i)) : MU()}:
  match n:
    case 0n:
      K.lt.zero({Me.Read(w, 0, Gr.U(i)) == Me.Read(m, 0, Gr.U(i)) : MU()}, i, h)
    case 1n++p:
      (x, rest) = l
      words.at.if(Nat.is_eq(i, p), p, i, w, m, hs, {==}, h, o, x, g => words.at(p, w, m, hs, i, g, o, rest))

# a word that m has and that does not differ
def like.read(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +j: U32, +x: U32, +fits: Sc.Yes(N.fits(Nu.n32(), size)), l: Like(w, m, size, hs), +o: {Words.has(hs, j) == False{} : Bool}, +h: {Me.Read(m, 0, j) == Some{x} : MU()}) -> {Me.Read(w, 0, j) == Some{x} : MU()}:
  (ws, l1) = l
  (_, l2) = l1
  (s, _) = l2
  +e = Dv.U32.nat(j)
  Equal.trans(MU(), Me.Read(w, 0, j), Me.Read(m, 0, j), Some{x},
    (%Equal.sym(U32, j, Gr.U(U32.to_nat(j)), e) : {Me.Read(w, 0, _) == Me.Read(m, 0, _) : MU()};
      words.at(size, w, m, hs, U32.to_nat(j), Sc.lt.size(j, size, fits, K.and.r(U32.is_lt(j, 1073741824), U32.is_lt(j, Gr.U(size)), Sc.read.in(Mm.Buffers.at(m, 0), j, Gr.U(size), x, h, s))), (%e : {Words.has(hs, _) == False{} : Bool}; o), ws)), h)

# Writes
# ------

def less.has.if(b: Bool, +h: U32, +q: U32, +p: U32, +rest: Words(), +e: {U32.is_eq(h, q) == b : Bool}, +n: {U32.is_eq(q, p) == False{} : Bool}, r: {Words.has(Words.less(rest, q), p) == Words.has(rest, p) : Bool}) ->
  {Words.has(Bool.pick(Words(), b, Words.less(rest, q), Con{h, Words.less(rest, q)}), p) == (U32.is_eq(h, p) || Words.has(rest, p)) : Bool}:
  match b:
    case True{}:
      %Equal.sym(U32, h, q, Q.eq.of(h, q, e)) : {Words.has(Words.less(rest, q), p) == (U32.is_eq(_, p) || Words.has(rest, p)) : Bool}
      %Equal.sym(Bool, U32.is_eq(q, p), False{}, n) : {Words.has(Words.less(rest, q), p) == (_ || Words.has(rest, p)) : Bool}
      r
    case False{}:
      Equal.cong(Bool, Bool, z => U32.is_eq(h, p) || z, Words.has(Words.less(rest, q), p), Words.has(rest, p), r)

# hs and the words after a write of the word j: each word that both have the same keeps it
def less.has(hs: Words(), +q: U32, +p: U32, +n: {U32.is_eq(q, p) == False{} : Bool}) -> {Words.has(Words.less(hs, q), p) == Words.has(hs, p) : Bool}:
  match hs:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      less.has.if(U32.is_eq(h, q), h, q, p, rest, {==}, n, less.has(rest, q, p, n))

def write.word(b: Bool, +w: Mm.Buffers, +m: Mm.Buffers, +hs: Words(), +j: U32, +x: U32, +w2: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +e: {U32.is_eq(i, j) == b : Bool}, +g: {Me.Write(w, 0, j, x) == Some{w2} : Maybe<&2, Mm.Buffers>}, +h: {Me.Write(m, 0, j, x) == Some{m2} : Maybe<&2, Mm.Buffers>},
  s: Only(Bool.not(Words.has(hs, i)), {Me.Read(w, 0, i) == Me.Read(m, 0, i) : MU()})) -> Only(Bool.not(Words.has(Words.less(hs, j), i)), {Me.Read(w2, 0, i) == Me.Read(m2, 0, i) : MU()}):
  match b:
    case True{}:
      only.any(Bool.not(Words.has(Words.less(hs, j), i)), {Me.Read(w2, 0, i) == Me.Read(m2, 0, i) : MU()},
        (%Equal.sym(U32, i, j, Q.eq.of(i, j, e)) : {Me.Read(w2, 0, _) == Me.Read(m2, 0, _) : MU()};
          Equal.trans(MU(), Me.Read(w2, 0, j), Some{x}, Me.Read(m2, 0, j), W.there(w, 0, j, x, w2, g), Equal.sym(MU(), Me.Read(m2, 0, j), Some{x}, W.there(m, 0, j, x, m2, h)))))
    case False{}:
      %Equal.sym(Bool, Words.has(Words.less(hs, j), i), Words.has(hs, i), less.has(hs, j, i, Q.eq.sym(i, j, False{}, e))) : Only(Bool.not(_), {Me.Read(w2, 0, i) == Me.Read(m2, 0, i) : MU()})
      only.map(Bool.not(Words.has(hs, i)), {Me.Read(w, 0, i) == Me.Read(m, 0, i) : MU()}, {Me.Read(w2, 0, i) == Me.Read(m2, 0, i) : MU()}, s, z =>
        K.trans3(MU(), Me.Read(w2, 0, i), Me.Read(w, 0, i), Me.Read(m, 0, i), Me.Read(m2, 0, i), W.other(w, 0, j, x, w2, 0, i, g, Sc.apart.word(0, j, i, e)), z, Equal.sym(MU(), Me.Read(m2, 0, i), Me.Read(m, 0, i), W.other(m, 0, j, x, m2, 0, i, h, Sc.apart.word(0, j, i, e)))))

def write.words(n: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +hs: Words(), +j: U32, +x: U32, +w2: Mm.Buffers, +m2: Mm.Buffers, +g: {Me.Write(w, 0, j, x) == Some{w2} : Maybe<&2, Mm.Buffers>}, +h: {Me.Write(m, 0, j, x) == Some{m2} : Maybe<&2, Mm.Buffers>}, l: Words.like(n, w, m, hs)) -> Words.like(n, w2, m2, Words.less(hs, j)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (s, rest) = l
      (write.word(U32.is_eq(Gr.U(p), j), w, m, hs, j, x, w2, m2, Gr.U(p), {==}, g, h, s), write.words(p, w, m, hs, j, x, w2, m2, g, h, rest))

# only w gets the word j
def alone.word(b: Bool, +w: Mm.Buffers, +m: Mm.Buffers, +hs: Words(), +j: U32, +x: U32, +w2: Mm.Buffers, +i: U32, +e: {U32.is_eq(j, i) == b : Bool}, +g: {Me.Write(w, 0, j, x) == Some{w2} : Maybe<&2, Mm.Buffers>},
  s: Only(Bool.not(Words.has(hs, i)), {Me.Read(w, 0, i) == Me.Read(m, 0, i) : MU()})) -> Only(Bool.not(b || Words.has(hs, i)), {Me.Read(w2, 0, i) == Me.Read(m, 0, i) : MU()}):
  match b:
    case True{}:
      Unit{}
    case False{}:
      only.map(Bool.not(Words.has(hs, i)), {Me.Read(w, 0, i) == Me.Read(m, 0, i) : MU()}, {Me.Read(w2, 0, i) == Me.Read(m, 0, i) : MU()}, s, z =>
        Equal.trans(MU(), Me.Read(w2, 0, i), Me.Read(w, 0, i), Me.Read(m, 0, i), W.other(w, 0, j, x, w2, 0, i, g, Sc.apart.word(0, j, i, Q.eq.sym(j, i, False{}, e))), z))

def alone.words(n: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +hs: Words(), +j: U32, +x: U32, +w2: Mm.Buffers, +g: {Me.Write(w, 0, j, x) == Some{w2} : Maybe<&2, Mm.Buffers>}, l: Words.like(n, w, m, hs)) -> Words.like(n, w2, m, Con{j, hs}):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (s, rest) = l
      (alone.word(U32.is_eq(j, Gr.U(p)), w, m, hs, j, x, w2, Gr.U(p), {==}, g, s), alone.words(p, w, m, hs, j, x, w2, g, rest))

# w gets the word j that m has
def heal.word(b: Bool, +w: Mm.Buffers, +m: Mm.Buffers, +hs: Words(), +j: U32, +x: U32, +w2: Mm.Buffers, +i: U32, +e: {U32.is_eq(i, j) == b : Bool}, +g: {Me.Write(w, 0, j, x) == Some{w2} : Maybe<&2, Mm.Buffers>}, +h: {Me.Read(m, 0, j) == Some{x} : MU()},
  s: Only(Bool.not(Words.has(hs, i)), {Me.Read(w, 0, i) == Me.Read(m, 0, i) : MU()})) -> Only(Bool.not(Words.has(Words.less(hs, j), i)), {Me.Read(w2, 0, i) == Me.Read(m, 0, i) : MU()}):
  match b:
    case True{}:
      only.any(Bool.not(Words.has(Words.less(hs, j), i)), {Me.Read(w2, 0, i) == Me.Read(m, 0, i) : MU()},
        (%Equal.sym(U32, i, j, Q.eq.of(i, j, e)) : {Me.Read(w2, 0, _) == Me.Read(m, 0, _) : MU()}; Equal.trans(MU(), Me.Read(w2, 0, j), Some{x}, Me.Read(m, 0, j), W.there(w, 0, j, x, w2, g), Equal.sym(MU(), Me.Read(m, 0, j), Some{x}, h))))
    case False{}:
      %Equal.sym(Bool, Words.has(Words.less(hs, j), i), Words.has(hs, i), less.has(hs, j, i, Q.eq.sym(i, j, False{}, e))) : Only(Bool.not(_), {Me.Read(w2, 0, i) == Me.Read(m, 0, i) : MU()})
      only.map(Bool.not(Words.has(hs, i)), {Me.Read(w, 0, i) == Me.Read(m, 0, i) : MU()}, {Me.Read(w2, 0, i) == Me.Read(m, 0, i) : MU()}, s, z => Equal.trans(MU(), Me.Read(w2, 0, i), Me.Read(w, 0, i), Me.Read(m, 0, i), W.other(w, 0, j, x, w2, 0, i, g, Sc.apart.word(0, j, i, e)), z))

def heal.words(n: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +hs: Words(), +j: U32, +x: U32, +w2: Mm.Buffers, +g: {Me.Write(w, 0, j, x) == Some{w2} : Maybe<&2, Mm.Buffers>}, +h: {Me.Read(m, 0, j) == Some{x} : MU()}, l: Words.like(n, w, m, hs)) -> Words.like(n, w2, m, Words.less(hs, j)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (s, rest) = l
      (heal.word(U32.is_eq(Gr.U(p), j), w, m, hs, j, x, w2, Gr.U(p), {==}, g, h, s), heal.words(p, w, m, hs, j, x, w2, g, h, rest))

# both get a word of another buffer
def far.word(+w: Mm.Buffers, +m: Mm.Buffers, +hs: Words(), +b: U32, +j: U32, +x: U32, +w2: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +o: {U32.is_eq(0, b) == False{} : Bool}, +g: {Me.Write(w, b, j, x) == Some{w2} : Maybe<&2, Mm.Buffers>}, +h: {Me.Write(m, b, j, x) == Some{m2} : Maybe<&2, Mm.Buffers>},
  s: Only(Bool.not(Words.has(hs, i)), {Me.Read(w, 0, i) == Me.Read(m, 0, i) : MU()})) -> Only(Bool.not(Words.has(hs, i)), {Me.Read(w2, 0, i) == Me.Read(m2, 0, i) : MU()}):
  only.map(Bool.not(Words.has(hs, i)), {Me.Read(w, 0, i) == Me.Read(m, 0, i) : MU()}, {Me.Read(w2, 0, i) == Me.Read(m2, 0, i) : MU()}, s, z =>
    K.trans3(MU(), Me.Read(w2, 0, i), Me.Read(w, 0, i), Me.Read(m, 0, i), Me.Read(m2, 0, i), W.other(w, b, j, x, w2, 0, i, g, Sc.apart.buffer(b, j, 0, i, o)), z, Equal.sym(MU(), Me.Read(m2, 0, i), Me.Read(m, 0, i), W.other(m, b, j, x, m2, 0, i, h, Sc.apart.buffer(b, j, 0, i, o)))))

def far.words(n: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +hs: Words(), +b: U32, +j: U32, +x: U32, +w2: Mm.Buffers, +m2: Mm.Buffers, +o: {U32.is_eq(0, b) == False{} : Bool}, +g: {Me.Write(w, b, j, x) == Some{w2} : Maybe<&2, Mm.Buffers>}, +h: {Me.Write(m, b, j, x) == Some{m2} : Maybe<&2, Mm.Buffers>}, l: Words.like(n, w, m, hs)) ->
  Words.like(n, w2, m2, hs):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (s, rest) = l
      (far.word(w, m, hs, b, j, x, w2, m2, Gr.U(p), o, g, h, s), far.words(p, w, m, hs, b, j, x, w2, m2, o, g, h, rest))

# the words os of w are as they were
def Reads.same(os: Words(), +w: Mm.Buffers, +w2: Mm.Buffers) -> Data:
  match os:
    case Nil{}:
      Unit
    case Con{+o, rest}:
      K.P2({Me.Read(w2, 0, o) == Me.Read(w, 0, o) : MU()}, Reads.same(rest, w, w2))

def reads.refl(os: Words(), +w: Mm.Buffers) -> Reads.same(os, w, w):
  match os:
    case Nil{}:
      Unit{}
    case Con{+o, rest}:
      ({==}, reads.refl(rest, w))

def reads.trans(os: Words(), +w: Mm.Buffers, +w1: Mm.Buffers, +w2: Mm.Buffers, a: Reads.same(os, w, w1), b: Reads.same(os, w1, w2)) -> Reads.same(os, w, w2):
  match os a b:
    case Nil{} _ _:
      Unit{}
    case Con{+o, +rest} Tuple{x, a2} Tuple{y, b2}:
      (Equal.trans(MU(), Me.Read(w2, 0, o), Me.Read(w1, 0, o), Me.Read(w, 0, o), y, x), reads.trans(rest, w, w1, w2, a2, b2))

def reads.write(os: Words(), +w: Mm.Buffers, +j: U32, +x: U32, +w2: Mm.Buffers, +g: {Me.Write(w, 0, j, x) == Some{w2} : Maybe<&2, Mm.Buffers>}, +n: {Words.has(os, j) == False{} : Bool}) -> Reads.same(os, w, w2):
  match os:
    case Nil{}:
      Unit{}
    case Con{+o, +rest}:
      (W.other(w, 0, j, x, w2, 0, o, g, Sc.apart.word(0, j, o, or.l(U32.is_eq(o, j), Words.has(rest, j), n))), reads.write(rest, w, j, x, w2, g, or.r(U32.is_eq(o, j), Words.has(rest, j), n)))

def reads.far(os: Words(), +w: Mm.Buffers, +b: U32, +j: U32, +x: U32, +w2: Mm.Buffers, +o: {U32.is_eq(0, b) == False{} : Bool}, +g: {Me.Write(w, b, j, x) == Some{w2} : Maybe<&2, Mm.Buffers>}) -> Reads.same(os, w, w2):
  match os:
    case Nil{}:
      Unit{}
    case Con{+q, +rest}:
      (W.other(w, b, j, x, w2, 0, q, g, Sc.apart.buffer(b, j, 0, q, o)), reads.far(rest, w, b, j, x, w2, o, g))

# what w has after the machine wrote x at j in the buffer b
def Puts(+b: U32, +w: Mm.Buffers, +m2: Mm.Buffers, +size: Nat, +hs: Words(), +j: U32, +x: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, w2 => K.P2({Me.Write(w, b, j, x) == Some{w2} : Maybe<&2, Mm.Buffers>}, K.P2(Like(w2, m2, size, Touch.left(T.Touch{True{}, b, j}, hs)), Reads.same(Asks.own(), w, w2)))>

# the word j is there
def in.size(+w: Mm.Buffers, +size: Nat, +j: U32, s: {W.Size(w, 0) == Some{Gr.U(size)} : MU()}, h: {Bool.and(U32.is_lt(j, 1073741824), U32.is_lt(j, Gr.U(size))) == True{} : Bool}) -> W.In(w, 0, j):
  (Gr.U(size), (s, h))

def write.has(+m: Mm.Buffers, +b: U32, +j: U32, +x: U32, +m2: Mm.Buffers, +n: U32, s: {W.Size(m, b) == Some{n} : MU()}, h: W.Changed(m, b, j, x, m2)) -> {Bool.and(U32.is_lt(j, 1073741824), U32.is_lt(j, n)) == True{} : Bool}:
  (+d, h1) = h
  (a, h2) = h1
  (g, _) = h2
  %K.some.inj(U32, Mm.Buffer.size(d), n, Equal.trans(MU(), W.Size.of(Some{d}), W.Size(m, b), Some{n}, Equal.cong(Maybe<&2, Mm.Buffer>, MU(), z => W.Size.of(z), Some{d}, Mm.Buffers.at(m, b), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{d}, a)), s)) :
    {Bool.and(U32.is_lt(j, 1073741824), U32.is_lt(j, _)) == True{} : Bool}
  g

def put.zero.of(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +j: U32, +x: U32, +m2: Mm.Buffers, l: Like(w, m, size, hs), +h: {Me.Write(m, 0, j, x) == Some{m2} : Maybe<&2, Mm.Buffers>}, +n: {Words.has(Asks.own(), j) == False{} : Bool}, c: W.Can(w, 0, j, x)) -> Puts(0, w, m2, size, hs, j, x):
  (ws, l1) = l
  (+sw, l2) = l1
  (sm, l3) = l2
  (s1, l4) = l3
  (s2, s3) = l4
  (+w2, +g) = c
  (w2, (g, ((write.words(size, w, m, hs, j, x, w2, m2, g, h, ws), (Equal.trans(MU(), W.Size(w2, 0), W.Size(w, 0), Some{Gr.U(size)}, W.size(w, 0, j, x, w2, 0, g), sw), (Equal.trans(MU(), W.Size(m2, 0), W.Size(m, 0), Some{Gr.U(size)}, W.size(m, 0, j, x, m2, 0, h), sm), (
    Sc.same.both(w, m, w2, m2, 1, Sc.buffer.keep(w, 0, j, x, w2, 1, {==}, g), s1, Sc.buffer.keep(m, 0, j, x, m2, 1, {==}, h)), (
    Sc.same.both(w, m, w2, m2, 2, Sc.buffer.keep(w, 0, j, x, w2, 2, {==}, g), s2, Sc.buffer.keep(m, 0, j, x, m2, 2, {==}, h)),
    Sc.same.both(w, m, w2, m2, 3, Sc.buffer.keep(w, 0, j, x, w2, 3, {==}, g), s3, Sc.buffer.keep(m, 0, j, x, m2, 3, {==}, h))))))), reads.write(Asks.own(), w, j, x, w2, g, n))))

def put.zero(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +j: U32, +x: U32, +m2: Mm.Buffers, +l: Like(w, m, size, hs), +n: {Words.has(Asks.own(), j) == False{} : Bool}, +h: {Me.Write(m, 0, j, x) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> Puts(0, w, m2, size, hs, j, x):
  (_, l1) = l
  (sw, l2) = l1
  (sm, _) = l2
  put.zero.of(w, m, size, hs, j, x, m2, l, h, n, W.can(w, 0, j, x, in.size(w, size, j, sw, write.has(m, 0, j, x, m2, Gr.U(size), sm, W.changed(m, 0, j, x, m2, h)))))

def Far(+b: U32, +w: Mm.Buffers, +m2: Mm.Buffers, +size: Nat, +hs: Words(), +j: U32, +x: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, w2 => K.P2({Me.Write(w, b, j, x) == Some{w2} : Maybe<&2, Mm.Buffers>}, K.P2(Like(w2, m2, size, hs), Reads.same(Asks.own(), w, w2)))>

def put.far.of(+b: U32, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +j: U32, +x: U32, +m2: Mm.Buffers, l: Like(w, m, size, hs), sb: Sc.Buffer.same(w, m, b), +o: {U32.is_eq(0, b) == False{} : Bool}, +h: {Me.Write(m, b, j, x) == Some{m2} : Maybe<&2, Mm.Buffers>}, c: W.Changed(m, b, j, x, m2)) -> Far(b, w, m2, size, hs, j, x):
  (ws, l1) = l
  (sw, l2) = l1
  (sm, l3) = l2
  (s1, l4) = l3
  (s2, s3) = l4
  (+d, c1) = c
  (a, c2) = c1
  (g0, +e) = c2
  +w2 = W.Written(w, b, j, x, d)
  +f = Mm.Buffer.with_word(d, j, Me.Word.of(x))
  +g = Sc.write.done(w, b, j, x, d, Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, b), Mm.Buffers.at(m, b), Some{d}, sb, a), g0)
  (w2, (g, ((far.words(size, w, m, hs, b, j, x, w2, m2, o, g, h, ws), (Equal.trans(MU(), W.Size(w2, 0), W.Size(w, 0), Some{Gr.U(size)}, W.size(w, b, j, x, w2, 0, g), sw), (Equal.trans(MU(), W.Size(m2, 0), W.Size(m, 0), Some{Gr.U(size)}, W.size(m, b, j, x, m2, 0, h), sm), (
    (%e : Sc.Buffer.same(w2, _, 1); Sc.buffer.put(U32.is_eq(1, b), w, m, b, f, 1, {==}, s1)), (
    (%e : Sc.Buffer.same(w2, _, 2); Sc.buffer.put(U32.is_eq(2, b), w, m, b, f, 2, {==}, s2)),
    (%e : Sc.Buffer.same(w2, _, 3); Sc.buffer.put(U32.is_eq(3, b), w, m, b, f, 3, {==}, s3))))))), reads.far(Asks.own(), w, b, j, x, w2, o, g))))

def put.far(+b: U32, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +j: U32, +x: U32, +m2: Mm.Buffers, l: Like(w, m, size, hs), sb: Sc.Buffer.same(w, m, b), +o: {U32.is_eq(0, b) == False{} : Bool}, +h: {Me.Write(m, b, j, x) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> Far(b, w, m2, size, hs, j, x):
  put.far.of(b, w, m, size, hs, j, x, m2, l, sb, o, h, W.changed(m, b, j, x, m2, h))

def put(+b: U32, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +j: U32, +x: U32, +m2: Mm.Buffers, +l: Like(w, m, size, hs), k: Sc.Yes(Sc.Buffer.is_known(b)), t: Sc.Yes(Touch.is_fine(T.Touch{True{}, b, j}, hs)), h: {Me.Write(m, b, j, x) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> Puts(b, w, m2, size, hs, j, x):
  (_, l1) = l
  (_, l2) = l1
  (_, l3) = l2
  (s1, l4) = l3
  (s2, s3) = l4
  Sc.known(b, c => Sc.Yes(Touch.is_fine(T.Touch{True{}, c, j}, hs)) -> {Me.Write(m, c, j, x) == Some{m2} : Maybe<&2, Mm.Buffers>} -> Puts(c, w, m2, size, hs, j, x), k,
    n => g => put.zero(w, m, size, hs, j, x, m2, l, K.not.t(Words.has(Asks.own(), j), n), g), n => g => put.far(1, w, m, size, hs, j, x, m2, l, s1, {==}, g), n => g => put.far(2, w, m, size, hs, j, x, m2, l, s2, {==}, g), n => g => put.far(3, w, m, size, hs, j, x, m2, l, s3, {==}, g))(t)(h)

def same.read(+b: U32, +w: Mm.Buffers, +m: Mm.Buffers, +j: U32, +x: U32, e: Sc.Buffer.same(w, m, b), h: {Me.Read(m, b, j) == Some{x} : MU()}) -> {Me.Read(w, b, j) == Some{x} : MU()}:
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, b), Mm.Buffers.at(m, b), e) : {W.Read.at(_, j) == Some{x} : MU()}
  h

def get(+b: U32, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +j: U32, +x: U32, +fits: Sc.Yes(N.fits(Nu.n32(), size)), +l: Like(w, m, size, hs), k: Sc.Yes(Sc.Buffer.is_known(b)), t: Sc.Yes(Touch.is_fine(T.Touch{False{}, b, j}, hs)), h: {Me.Read(m, b, j) == Some{x} : MU()}) -> {Me.Read(w, b, j) == Some{x} : MU()}:
  (_, l1) = l
  (_, l2) = l1
  (_, l3) = l2
  (s1, l4) = l3
  (s2, s3) = l4
  Sc.known(b, c => Sc.Yes(Touch.is_fine(T.Touch{False{}, c, j}, hs)) -> {Me.Read(m, c, j) == Some{x} : MU()} -> {Me.Read(w, c, j) == Some{x} : MU()}, k,
    n => g => like.read(w, m, size, hs, j, x, fits, l, K.not.t(Words.has(hs, j), n), g), n => g => same.read(1, w, m, j, x, s1, g), n => g => same.read(2, w, m, j, x, s2, g), n => g => same.read(3, w, m, j, x, s3, g))(t)(h)

# Touches
# -------

def fine.l.of(a: Bool, -b: Bool, -c: Bool, h: Sc.Yes(a && b), r: Sc.Yes(b) -> Sc.Yes(c)) -> Sc.Yes(a && c):
  match a:
    case True{}:
      r(h)
    case False{}:
      h

def fine.l(xs: T.Touches(), +ys: T.Touches(), +hs: Words(), h: Sc.Yes(Touches.are_fine(T.Both(xs, ys), hs))) -> Sc.Yes(Touches.are_fine(xs, hs)):
  match xs:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      +a = Touch.is_fine(t, hs)
      +b = Touches.are_fine(T.Both(rest, ys), Touch.left(t, hs))
      fine.l.of(a, b, Touches.are_fine(rest, Touch.left(t, hs)), h, g => fine.l(rest, ys, Touch.left(t, hs), g))

def fine.r(xs: T.Touches(), +ys: T.Touches(), +hs: Words(), h: Sc.Yes(Touches.are_fine(T.Both(xs, ys), hs))) -> Sc.Yes(Touches.are_fine(ys, Touches.left(xs, hs))):
  match xs:
    case Nil{}:
      h
    case Con{+t, +rest}:
      fine.r(rest, ys, Touch.left(t, hs), K.and.r(Touch.is_fine(t, hs), Touches.are_fine(T.Both(rest, ys), Touch.left(t, hs)), h))

def left.both(xs: T.Touches(), +ys: T.Touches(), +hs: Words()) -> {Touches.left(T.Both(xs, ys), hs) == Touches.left(ys, Touches.left(xs, hs)) : Words()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      left.both(rest, ys, Touch.left(t, hs))

# an expression writes nothing
def left.next(q: MU(), +b: U32, +hs: Words()) -> {Touches.left(T.Next(q, j => [T.Touch{False{}, b, j}]), hs) == hs : Words()}:
  match q:
    case None{}:
      {==}
    case Some{+j}:
      {==}

def left.two(+xs: T.Touches(), +ys: T.Touches(), +hs: Words(), a: {Touches.left(xs, hs) == hs : Words()}, b: {Touches.left(ys, hs) == hs : Words()}) -> {Touches.left(T.Both(xs, ys), hs) == hs : Words()}:
  %Equal.sym(Words(), Touches.left(T.Both(xs, ys), hs), Touches.left(ys, Touches.left(xs, hs)), left.both(xs, ys, hs)) : {_ == hs : Words()}
  %Equal.sym(Words(), Touches.left(xs, hs), hs, a) : {Touches.left(ys, _) == hs : Words()}
  b

def left.exp(e: Sh.Exp, +n: U32, +vs: Words(), +m: Mm.Buffers, +hs: Words()) -> {Touches.left(T.Exp.touches(e, n, vs, m), hs) == hs : Words()}:
  match e:
    case Sh.Exp.k{+x}:
      {==}
    case Sh.Exp.var{+x}:
      {==}
    case Sh.Exp.at{+b, +i}:
      left.two(T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), hs, left.exp(i, n, vs, m, hs), left.next(Me.Exp.eval(i, n, vs, m), b, hs))
    case Sh.Exp.op{+o, +x, +y}:
      left.two(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), hs, left.exp(x, n, vs, m, hs), left.exp(y, n, vs, m, hs))
    case Sh.Exp.ones{+x}:
      left.exp(x, n, vs, m, hs)
    case Sh.Exp.pick{+c, +x, +y}:
      left.two(T.Exp.touches(c, n, vs, m), T.Both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m)), hs, left.exp(c, n, vs, m, hs), left.two(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), hs, left.exp(x, n, vs, m, hs), left.exp(y, n, vs, m, hs)))
    case Sh.Exp.lane{}:
      {==}

# the touches after those of an expression
def fine.after(+e: Sh.Exp, +vs: Words(), +m: Mm.Buffers, +ys: T.Touches(), +hs: Words(), h: Sc.Yes(Touches.are_fine(T.Both(T.Exp.touches(e, 0, vs, m), ys), hs))) -> Sc.Yes(Touches.are_fine(ys, hs)):
  %left.exp(e, 0, vs, m, hs) : Sc.Yes(Touches.are_fine(ys, _))
  fine.r(T.Exp.touches(e, 0, vs, m), ys, hs, h)

# Runs
# ----

def Exp.is_known(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.at{+b, i}:
      Sc.Buffer.is_known(b) && Exp.is_known(i)
    case Sh.Exp.op{_, x, y}:
      Exp.is_known(x) && Exp.is_known(y)
    case Sh.Exp.ones{x}:
      Exp.is_known(x)
    case Sh.Exp.pick{c, x, y}:
      Exp.is_known(c) && (Exp.is_known(x) && Exp.is_known(y))
    case _:
      True{}

def Code.is_known(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, e, d}:
      Exp.is_known(e) && Code.is_known(d)
    case Sh.Code.put{+b, i, e, d}:
      Sc.Buffer.is_known(b) && (Exp.is_known(i) && (Exp.is_known(e) && Code.is_known(d)))
    case Sh.Code.if{t, a, b, d}:
      Exp.is_known(t) && (Code.is_known(a) && (Code.is_known(b) && Code.is_known(d)))
    case Sh.Code.switch{e, cs, d}:
      Exp.is_known(e) && (Code.is_known(cs) && Code.is_known(d))
    case Sh.Code.case{a, cs}:
      Code.is_known(a) && Code.is_known(cs)

def exp(e: Sh.Exp, +vs: Words(), +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +x: U32, +fits: Sc.Yes(N.fits(Nu.n32(), size)), +ok: Sc.Yes(Exp.is_known(e)), +l: Like(w, m, size, hs), +t: Sc.Yes(Touches.are_fine(T.Exp.touches(e, 0, vs, m), hs)), h: R.Is(e, vs, m, x)) -> R.Is(e, vs, w, x):
  match e:
    case Sh.Exp.k{+y}:
      h
    case Sh.Exp.var{+i}:
      h
    case Sh.Exp.at{+b, +i}:
      +kb = K.and.l(Sc.Buffer.is_known(b), Exp.is_known(i), ok)
      X.given(U32, U32, R.Is(Sh.Exp.at{b, i}, vs, w, x), Me.Exp.eval(i, 0, vs, m), j => Me.Read(m, b, j), x, h, j => p => r =>
        R.at(b, i, vs, w, j, x, exp(i, vs, w, m, size, hs, j, fits, K.and.r(Sc.Buffer.is_known(b), Exp.is_known(i), ok), l, fine.l(T.Exp.touches(i, 0, vs, m), T.Next(Me.Exp.eval(i, 0, vs, m), j => [T.Touch{False{}, b, j}]), hs, t), p),
          get(b, w, m, size, hs, j, x, fits, l, kb, K.and.l(Touch.is_fine(T.Touch{False{}, b, j}, hs), True{}, (%p : Sc.Yes(Touches.are_fine(T.Next(_, j => [T.Touch{False{}, b, j}]), hs)); fine.after(i, vs, m, T.Next(Me.Exp.eval(i, 0, vs, m), j => [T.Touch{False{}, b, j}]), hs, t))), r)))
    case Sh.Exp.op{+o, +y, +z}:
      +ty = T.Exp.touches(y, 0, vs, m)
      +tz = T.Exp.touches(z, 0, vs, m)
      X.given(U32, U32, R.Is(Sh.Exp.op{o, y, z}, vs, w, x), Me.Exp.eval(y, 0, vs, m), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, 0, vs, m), b => Me.Bin.eval(o, a, b)), x, h, a => p => r =>
        X.given(U32, U32, R.Is(Sh.Exp.op{o, y, z}, vs, w, x), Me.Exp.eval(z, 0, vs, m), b => Me.Bin.eval(o, a, b), x, r, b => p2 => r2 =>
          R.bin(o, y, z, vs, w, a, b, x, exp(y, vs, w, m, size, hs, a, fits, K.and.l(Exp.is_known(y), Exp.is_known(z), ok), l, fine.l(ty, tz, hs, t), p), exp(z, vs, w, m, size, hs, b, fits, K.and.r(Exp.is_known(y), Exp.is_known(z), ok), l, fine.after(y, vs, m, tz, hs, t), p2), r2)))
    case Sh.Exp.ones{+y}:
      X.given(U32, U32, R.Is(Sh.Exp.ones{y}, vs, w, x), Me.Exp.eval(y, 0, vs, m), a => Some{Me.Ones(a)}, x, h, a => p => r => Sc.eval.ones(y, 0, vs, w, a, x, exp(y, vs, w, m, size, hs, a, fits, ok, l, t, p), r))
    case Sh.Exp.pick{+c, +y, +z}:
      +tc = T.Exp.touches(c, 0, vs, m)
      +ty = T.Exp.touches(y, 0, vs, m)
      +tz = T.Exp.touches(z, 0, vs, m)
      +k2 = K.and.r(Exp.is_known(c), Exp.is_known(y) && Exp.is_known(z), ok)
      +t2 = fine.after(c, vs, m, T.Both(ty, tz), hs, t)
      X.given(U32, U32, R.Is(Sh.Exp.pick{c, y, z}, vs, w, x), Me.Exp.eval(c, 0, vs, m), +o => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, 0, vs, m), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, 0, vs, m), b => Some{Me.Pick(o, a, b)})), x, h, o => p => r =>
        X.given(U32, U32, R.Is(Sh.Exp.pick{c, y, z}, vs, w, x), Me.Exp.eval(y, 0, vs, m), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, 0, vs, m), b => Some{Me.Pick(o, a, b)}), x, r, a => p2 => r2 =>
          X.given(U32, U32, R.Is(Sh.Exp.pick{c, y, z}, vs, w, x), Me.Exp.eval(z, 0, vs, m), b => Some{Me.Pick(o, a, b)}, x, r2, b => p3 => r3 =>
            Sc.eval.pick(c, y, z, 0, vs, w, o, a, b, x, exp(c, vs, w, m, size, hs, o, fits, K.and.l(Exp.is_known(c), Exp.is_known(y) && Exp.is_known(z), ok), l, fine.l(tc, T.Both(ty, tz), hs, t), p),
              exp(y, vs, w, m, size, hs, a, fits, K.and.l(Exp.is_known(y), Exp.is_known(z), k2), l, fine.l(ty, tz, hs, t2), p2), exp(z, vs, w, m, size, hs, b, fits, K.and.r(Exp.is_known(y), Exp.is_known(z), k2), l, fine.after(y, vs, m, tz, hs, t2), p3), r3))))
    case Sh.Exp.lane{}:
      h

# the run r starts with w. It ends with the variables ws and with buffers like m2, but for hs
def Ran(+r: R.End(), +w: Mm.Buffers, +m2: Mm.Buffers, +size: Nat, +hs: Words(), +ws: Words()) -> Data:
  Sigma<&2, &2, Mm.Buffers, w2 => K.P2({r == Some{Me.St{ws, w2}} : R.End()}, K.P2(Like(w2, m2, size, hs), Reads.same(Asks.own(), w, w2)))>

# the same after the touches ts, when they are fine
def Fol(+ts: T.Touches(), +r: R.End(), +w: Mm.Buffers, +m2: Mm.Buffers, +size: Nat, +hs: Words(), +ws: Words()) -> Type:
  Sc.Yes(Touches.are_fine(ts, hs)) -> Ran(r, w, m2, size, Touches.left(ts, hs), ws)

def ran.after(-r: R.End(), +w: Mm.Buffers, +w1: Mm.Buffers, +m2: Mm.Buffers, +size: Nat, +hs: Words(), +ws: Words(), a: Reads.same(Asks.own(), w, w1), n: Ran(r, w1, m2, size, hs, ws)) -> Ran(r, w, m2, size, hs, ws):
  (+w2, n1) = n
  (e, n2) = n1
  (l, b) = n2
  (w2, (e, (l, reads.trans(Asks.own(), w, w1, w2, a, b))))

# an expression first: its value is that of the machine
def fol.exp(+e: Sh.Exp, +vs: Words(), +x: U32, +ts: T.Touches(), +r: R.End(), +w: Mm.Buffers, +m: Mm.Buffers, +m2: Mm.Buffers, +size: Nat, +hs: Words(), +ws: Words(), +fits: Sc.Yes(N.fits(Nu.n32(), size)), ok: Sc.Yes(Exp.is_known(e)), l: Like(w, m, size, hs), p: R.Is(e, vs, m, x),
  next: R.Is(e, vs, w, x) -> Fol(ts, r, w, m2, size, hs, ws)) -> Fol(T.Both(T.Exp.touches(e, 0, vs, m), ts), r, w, m2, size, hs, ws):
  +t =>
    %Equal.sym(Words(), Touches.left(T.Both(T.Exp.touches(e, 0, vs, m), ts), hs), Touches.left(ts, hs), Equal.trans(Words(), Touches.left(T.Both(T.Exp.touches(e, 0, vs, m), ts), hs), Touches.left(ts, Touches.left(T.Exp.touches(e, 0, vs, m), hs)), Touches.left(ts, hs),
      left.both(T.Exp.touches(e, 0, vs, m), ts, hs), Equal.cong(Words(), Words(), q => Touches.left(ts, q), Touches.left(T.Exp.touches(e, 0, vs, m), hs), hs, left.exp(e, 0, vs, m, hs)))) : Ran(r, w, m2, size, _, ws)
    next(exp(e, vs, w, m, size, hs, x, fits, ok, l, fine.l(T.Exp.touches(e, 0, vs, m), ts, hs, t), p))(fine.after(e, vs, m, ts, hs, t))

def fol.then.of(+tb: T.Touches(), +a: R.End(), -f: Words() -> Mm.Buffers -> R.End(), +w: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +size: Nat, +hs: Words(), +us: Words(), +ws: Words(), x: Ran(a, w, m1, size, hs, us), t: Sc.Yes(Touches.are_fine(tb, hs)),
  next: @+w1: Mm.Buffers -> Like(w1, m1, size, hs) -> Fol(tb, f(us)(w1), w1, m2, size, hs, ws)) -> Ran(Me.St.then(a, f), w, m2, size, Touches.left(tb, hs), ws):
  (+w1, x1) = x
  (e, x2) = x1
  (l, s) = x2
  %Equal.sym(R.End(), a, Some{Me.St{us, w1}}, e) : Ran(Me.St.then(_, f), w, m2, size, Touches.left(tb, hs), ws)
  ran.after(f(us)(w1), w, w1, m2, size, Touches.left(tb, hs), ws, s, next(w1)(l)(t))

# two runs, one after the other
def fol.then(+ta: T.Touches(), +tb: T.Touches(), +a: R.End(), -f: Words() -> Mm.Buffers -> R.End(), +w: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +size: Nat, +hs: Words(), +us: Words(), +ws: Words(), x: Fol(ta, a, w, m1, size, hs, us),
  next: @+w1: Mm.Buffers -> Like(w1, m1, size, Touches.left(ta, hs)) -> Fol(tb, f(us)(w1), w1, m2, size, Touches.left(ta, hs), ws)) -> Fol(T.Both(ta, tb), Me.St.then(a, f), w, m2, size, hs, ws):
  +t =>
    %Equal.sym(Words(), Touches.left(T.Both(ta, tb), hs), Touches.left(tb, Touches.left(ta, hs)), left.both(ta, tb, hs)) : Ran(Me.St.then(a, f), w, m2, size, _, ws)
    fol.then.of(tb, a, f, w, m1, m2, size, Touches.left(ta, hs), us, ws, x(fine.l(ta, tb, hs, t)), fine.r(ta, tb, hs, t), next)

def fol.pick(b: Bool, +t1: T.Touches(), +t2: T.Touches(), +r1: R.End(), +r2: R.End(), +a: R.End(), +c: R.End(), +w: Mm.Buffers, +m2: Mm.Buffers, +size: Nat, +hs: Words(), +ws: Words(), h: {Bool.pick(R.End(), b, a, c) == Some{Me.St{ws, m2}} : R.End()},
  x: {a == Some{Me.St{ws, m2}} : R.End()} -> Fol(t1, r1, w, m2, size, hs, ws), y: {c == Some{Me.St{ws, m2}} : R.End()} -> Fol(t2, r2, w, m2, size, hs, ws)) -> Fol(Bool.pick(T.Touches(), b, t1, t2), Bool.pick(R.End(), b, r1, r2), w, m2, size, hs, ws):
  match b:
    case True{}:
      x(h)
    case False{}:
      y(h)

def fol.end(+vs: Words(), +w: Mm.Buffers, +m: Mm.Buffers, +m2: Mm.Buffers, +size: Nat, +hs: Words(), +ws: Words(), l: Like(w, m, size, hs), +h: {Me.St{vs, m} == Me.St{ws, m2} : Me.St}) -> Fol(Nil{}, Some{Me.St{vs, w}}, w, m2, size, hs, ws):
  t =>
    %Equal.cong(Me.St, Words(), s => C.St.vs(s), Me.St{vs, m}, Me.St{ws, m2}, h) : Ran(Some{Me.St{vs, w}}, w, m2, size, hs, _)
    %Equal.cong(Me.St, Mm.Buffers, s => C.St.bs(s), Me.St{vs, m}, Me.St{ws, m2}, h) : Ran(Some{Me.St{vs, w}}, w, _, size, hs, vs)
    (w, ({==}, (l, reads.refl(Asks.own(), w))))

def Run.put(+b: U32, +j: U32, +x: U32, +d: Sh.Code, +k: U32, +i: U32, +vs: Words(), +m: Mm.Buffers) -> T.Touches():
  Con{T.Touch{True{}, b, j}, T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))}

def fol.put.go(+b: U32, +j: U32, +x: U32, +d: Sh.Code, +k: U32, +i: U32, +vs: Words(), +w: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +size: Nat, +hs: Words(), +ws: Words(), g: Puts(b, w, m1, size, hs, j, x), t: Sc.Yes(Touches.are_fine(T.Code.touches(d, 0, k, i, vs, m1), Touch.left(T.Touch{True{}, b, j}, hs))),
  next: @+w1: Mm.Buffers -> Like(w1, m1, size, Touch.left(T.Touch{True{}, b, j}, hs)) -> Fol(T.Code.touches(d, 0, k, i, vs, m1), R.Run(d, k, i, vs, w1), w1, m2, size, Touch.left(T.Touch{True{}, b, j}, hs), ws)) ->
  Ran(Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(w, b, j, x), cs => R.Run(d, k, i, vs, cs)), w, m2, size, Touches.left(T.Code.touches(d, 0, k, i, vs, m1), Touch.left(T.Touch{True{}, b, j}, hs)), ws):
  (+w1, g1) = g
  (e, g2) = g1
  (l, s) = g2
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(w, b, j, x), Some{w1}, e) : Ran(Maybe.bind(&2, Mm.Buffers, Me.St, _, cs => R.Run(d, k, i, vs, cs)), w, m2, size, Touches.left(T.Code.touches(d, 0, k, i, vs, m1), Touch.left(T.Touch{True{}, b, j}, hs)), ws)
  ran.after(R.Run(d, k, i, vs, w1), w, w1, m2, size, Touches.left(T.Code.touches(d, 0, k, i, vs, m1), Touch.left(T.Touch{True{}, b, j}, hs)), ws, s, next(w1)(l)(t))

def fol.put(+b: U32, +j: U32, +x: U32, +d: Sh.Code, +k: U32, +i: U32, +vs: Words(), +w: Mm.Buffers, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +size: Nat, +hs: Words(), +ws: Words(), kb: Sc.Yes(Sc.Buffer.is_known(b)), l: Like(w, m, size, hs), +h: {Me.Write(m, b, j, x) == Some{m1} : Maybe<&2, Mm.Buffers>},
  next: @+w1: Mm.Buffers -> Like(w1, m1, size, Touch.left(T.Touch{True{}, b, j}, hs)) -> Fol(T.Code.touches(d, 0, k, i, vs, m1), R.Run(d, k, i, vs, w1), w1, m2, size, Touch.left(T.Touch{True{}, b, j}, hs), ws)) ->
  Fol(Run.put(b, j, x, d, k, i, vs, m), Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(w, b, j, x), cs => R.Run(d, k, i, vs, cs)), w, m2, size, hs, ws):
  +hs2 = Touch.left(T.Touch{True{}, b, j}, hs)
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(m, b, j, x), Some{m1}, h) : Fol(Con{T.Touch{True{}, b, j}, T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, _), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))}, Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(w, b, j, x), cs => R.Run(d, k, i, vs, cs)), w, m2, size, hs, ws)
  +t => fol.put.go(b, j, x, d, k, i, vs, w, m1, m2, size, hs, ws, put(b, w, m, size, hs, j, x, m1, l, kb, K.and.l(Touch.is_fine(T.Touch{True{}, b, j}, hs), Touches.are_fine(T.Code.touches(d, 0, k, i, vs, m1), hs2), t), h),
    K.and.r(Touch.is_fine(T.Touch{True{}, b, j}, hs), Touches.are_fine(T.Code.touches(d, 0, k, i, vs, m1), hs2), t), next)

# LEMMA: a code does the same on w as on m
def code(c: Sh.Code, +k: U32, +i: U32, +vs: Words(), +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +ws: Words(), +m2: Mm.Buffers, +fits: Sc.Yes(N.fits(Nu.n32(), size)), +ok: Sc.Yes(Code.is_known(c)), +l: Like(w, m, size, hs), run: {R.Run(c, k, i, vs, m) == Some{Me.St{ws, m2}} : R.End()}) ->
  Fol(T.Code.touches(c, 0, k, i, vs, m), R.Run(c, k, i, vs, w), w, m2, size, hs, ws):
  match c:
    case Sh.Code.end{}:
      fol.end(vs, w, m, m2, size, hs, ws, l, K.some.inj(Me.St, Me.St{vs, m}, Me.St{ws, m2}, run))
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, Fol(T.Code.touches(Sh.Code.set{v, e, d}, 0, k, i, vs, m), R.Run(Sh.Code.set{v, e, d}, k, i, vs, w), w, m2, size, hs, ws), Me.Exp.eval(e, 0, vs, m), x => Me.Code.run(d, 0, k, i, Me.With(U32, vs, v, 0, x), m), Me.St{ws, m2}, run, x => +p => r =>
        fol.exp(e, vs, x, T.Next(Me.Exp.eval(e, 0, vs, m), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, v, 0, x), m)), R.Run(Sh.Code.set{v, e, d}, k, i, vs, w), w, m, m2, size, hs, ws, fits, K.and.l(Exp.is_known(e), Code.is_known(d), ok), l, p, q =>
          (%Equal.sym(MU(), Me.Exp.eval(e, 0, vs, m), Some{x}, p) : Fol(T.Next(_, x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, v, 0, x), m)), R.Run(Sh.Code.set{v, e, d}, k, i, vs, w), w, m2, size, hs, ws);
            %Equal.sym(MU(), Me.Exp.eval(e, 0, vs, w), Some{x}, q) : Fol(T.Code.touches(d, 0, k, i, Me.With(U32, vs, v, 0, x), m), Maybe.bind(&2, U32, Me.St, _, x => R.Run(d, k, i, Me.With(U32, vs, v, 0, x), w)), w, m2, size, hs, ws);
            code(d, k, i, Me.With(U32, vs, v, 0, x), w, m, size, hs, ws, m2, fits, K.and.r(Exp.is_known(e), Code.is_known(d), ok), l, r))))
    case Sh.Code.put{+b, +at, +e, +d}:
      +o1 = Sc.Buffer.is_known(b)
      +o2 = Exp.is_known(at)
      +o3 = Exp.is_known(e)
      +o4 = Code.is_known(d)
      +k2 = K.and.r(o1, o2 && (o3 && o4), ok)
      +k3 = K.and.r(o2, o3 && o4, k2)
      X.given(U32, Me.St, Fol(T.Code.touches(Sh.Code.put{b, at, e, d}, 0, k, i, vs, m), R.Run(Sh.Code.put{b, at, e, d}, k, i, vs, w), w, m2, size, hs, ws), Me.Exp.eval(at, 0, vs, m), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs))), Me.St{ws, m2}, run, j => +p => r =>
        X.given(U32, Me.St, Fol(T.Code.touches(Sh.Code.put{b, at, e, d}, 0, k, i, vs, m), R.Run(Sh.Code.put{b, at, e, d}, k, i, vs, w), w, m2, size, hs, ws), Me.Exp.eval(e, 0, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs)), Me.St{ws, m2}, r, x => +p2 => r2 =>
          X.given(Mm.Buffers, Me.St, Fol(T.Code.touches(Sh.Code.put{b, at, e, d}, 0, k, i, vs, m), R.Run(Sh.Code.put{b, at, e, d}, k, i, vs, w), w, m2, size, hs, ws), Me.Write(m, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs), Me.St{ws, m2}, r2, m1 => p3 => r3 =>
            fol.exp(at, vs, j, T.Both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(at, 0, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))})),
              R.Run(Sh.Code.put{b, at, e, d}, k, i, vs, w), w, m, m2, size, hs, ws, fits, K.and.l(o2, o3 && o4, k2), l, p, q =>
                fol.exp(e, vs, x, T.Next(Me.Exp.eval(at, 0, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}),
                  R.Run(Sh.Code.put{b, at, e, d}, k, i, vs, w), w, m, m2, size, hs, ws, fits, K.and.l(o3, o4, k3), l, p2, q2 =>
                    (%Equal.sym(MU(), Me.Exp.eval(at, 0, vs, m), Some{j}, p) : Fol(T.Next(_, +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}), R.Run(Sh.Code.put{b, at, e, d}, k, i, vs, w), w, m2, size, hs, ws);
                      %Equal.sym(MU(), Me.Exp.eval(e, 0, vs, m), Some{x}, p2) : Fol(Con{T.Touch{True{}, b, j}, T.Next(_, x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}, R.Run(Sh.Code.put{b, at, e, d}, k, i, vs, w), w, m2, size, hs, ws);
                      %Equal.sym(MU(), Me.Exp.eval(at, 0, vs, w), Some{j}, q) : Fol(Run.put(b, j, x, d, k, i, vs, m), Maybe.bind(&2, U32, Me.St, _, +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, w), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(w, b, j, x), cs => R.Run(d, k, i, vs, cs)))), w, m2, size, hs, ws);
                      %Equal.sym(MU(), Me.Exp.eval(e, 0, vs, w), Some{x}, q2) : Fol(Run.put(b, j, x, d, k, i, vs, m), Maybe.bind(&2, U32, Me.St, _, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(w, b, j, x), cs => R.Run(d, k, i, vs, cs))), w, m2, size, hs, ws);
                      fol.put(b, j, x, d, k, i, vs, w, m, m1, m2, size, hs, ws, K.and.l(o1, o2 && (o3 && o4), ok), l, p3, w1 => l1 => code(d, k, i, vs, w1, m1, size, Touch.left(T.Touch{True{}, b, j}, hs), ws, m2, fits, K.and.r(o3, o4, k3), l1, r3)))))))) 
    case Sh.Code.if{+t, +a, +b, +d}:
      +o1 = Exp.is_known(t)
      +o2 = Code.is_known(a)
      +o3 = Code.is_known(b)
      +o4 = Code.is_known(d)
      +k2 = K.and.r(o1, o2 && (o3 && o4), ok)
      +k3 = K.and.r(o2, o3 && o4, k2)
      X.given(U32, Me.St, Fol(T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, vs, m), R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, w), w, m2, size, hs, ws), Me.Exp.eval(t, 0, vs, m), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), us => cs => Me.Code.run(d, 0, k, i, us, cs)), Me.St{ws, m2}, run, x => +p => r =>
        C.ran(Fol(T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, vs, m), R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, w), w, m2, size, hs, ws), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), us => cs => Me.Code.run(d, 0, k, i, us, cs), Me.St{ws, m2}, r, us => m1 => +p2 => r2 =>
          fol.exp(t, vs, x, T.Next(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, w), w, m, m2, size, hs, ws, fits, K.and.l(o1, o2 && (o3 && o4), ok), l, p, q =>
            (%Equal.sym(MU(), Me.Exp.eval(t, 0, vs, m), Some{x}, p) : Fol(T.Next(_, +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, w), w, m2, size, hs, ws);
              %Equal.sym(R.End(), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), Some{Me.St{us, m1}}, p2) : Fol(T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)), T.After(_, ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, w), w, m2, size, hs, ws);
              %Equal.sym(MU(), Me.Exp.eval(t, 0, vs, w), Some{x}, q) : Fol(T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)), T.Code.touches(d, 0, k, i, us, m1)), Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, w), Me.Code.run(b, 0, k, i, vs, w)), us => cs => Me.Code.run(d, 0, k, i, us, cs))), w, m2, size, hs, ws);
              fol.then(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)), T.Code.touches(d, 0, k, i, us, m1), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, w), Me.Code.run(b, 0, k, i, vs, w)), us => cs => Me.Code.run(d, 0, k, i, us, cs), w, m1, m2, size, hs, us, ws,
                fol.pick(U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m), R.Run(a, k, i, vs, w), R.Run(b, k, i, vs, w), R.Run(a, k, i, vs, m), R.Run(b, k, i, vs, m), w, m1, size, hs, us, p2,
                  g => code(a, k, i, vs, w, m, size, hs, us, m1, fits, K.and.l(o2, o3 && o4, k2), l, g), g => code(b, k, i, vs, w, m, size, hs, us, m1, fits, K.and.l(o3, o4, k3), l, g)),
                w1 => l1 => code(d, k, i, us, w1, m1, size, Touches.left(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)), hs), ws, m2, fits, K.and.r(o3, o4, k3), l1, r2))))))
    case Sh.Code.switch{+e, +a, +d}:
      +o1 = Exp.is_known(e)
      +o2 = Code.is_known(a)
      +o3 = Code.is_known(d)
      +k2 = K.and.r(o1, o2 && o3, ok)
      X.given(U32, Me.St, Fol(T.Code.touches(Sh.Code.switch{e, a, d}, 0, k, i, vs, m), R.Run(Sh.Code.switch{e, a, d}, k, i, vs, w), w, m2, size, hs, ws), Me.Exp.eval(e, 0, vs, m), x => Me.St.then(Me.Code.run(a, 0, x, 0, vs, m), us => cs => Me.Code.run(d, 0, k, i, us, cs)), Me.St{ws, m2}, run, x => +p => r =>
        C.ran(Fol(T.Code.touches(Sh.Code.switch{e, a, d}, 0, k, i, vs, m), R.Run(Sh.Code.switch{e, a, d}, k, i, vs, w), w, m2, size, hs, ws), Me.Code.run(a, 0, x, 0, vs, m), us => cs => Me.Code.run(d, 0, k, i, us, cs), Me.St{ws, m2}, r, us => m1 => +p2 => r2 =>
          fol.exp(e, vs, x, T.Next(Me.Exp.eval(e, 0, vs, m), +x => T.Both(T.Code.touches(a, 0, x, 0, vs, m), T.After(Me.Code.run(a, 0, x, 0, vs, m), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), R.Run(Sh.Code.switch{e, a, d}, k, i, vs, w), w, m, m2, size, hs, ws, fits, K.and.l(o1, o2 && o3, ok), l, p, q =>
            (%Equal.sym(MU(), Me.Exp.eval(e, 0, vs, m), Some{x}, p) : Fol(T.Next(_, +x => T.Both(T.Code.touches(a, 0, x, 0, vs, m), T.After(Me.Code.run(a, 0, x, 0, vs, m), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), R.Run(Sh.Code.switch{e, a, d}, k, i, vs, w), w, m2, size, hs, ws);
              %Equal.sym(R.End(), Me.Code.run(a, 0, x, 0, vs, m), Some{Me.St{us, m1}}, p2) : Fol(T.Both(T.Code.touches(a, 0, x, 0, vs, m), T.After(_, ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), R.Run(Sh.Code.switch{e, a, d}, k, i, vs, w), w, m2, size, hs, ws);
              %Equal.sym(MU(), Me.Exp.eval(e, 0, vs, w), Some{x}, q) : Fol(T.Both(T.Code.touches(a, 0, x, 0, vs, m), T.Code.touches(d, 0, k, i, us, m1)), Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Me.Code.run(a, 0, x, 0, vs, w), us => cs => Me.Code.run(d, 0, k, i, us, cs))), w, m2, size, hs, ws);
              fol.then(T.Code.touches(a, 0, x, 0, vs, m), T.Code.touches(d, 0, k, i, us, m1), Me.Code.run(a, 0, x, 0, vs, w), us => cs => Me.Code.run(d, 0, k, i, us, cs), w, m1, m2, size, hs, us, ws,
                code(a, x, 0, vs, w, m, size, hs, us, m1, fits, K.and.l(o2, o3, k2), l, p2), w1 => l1 => code(d, k, i, us, w1, m1, size, Touches.left(T.Code.touches(a, 0, x, 0, vs, m), hs), ws, m2, fits, K.and.r(o2, o3, k2), l1, r2))))))
    case Sh.Code.case{+a, +d}:
      fol.pick(U32.is_eq(i, k), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(d, 0, k, U32.inc(i), vs, m), R.Run(a, k, i, vs, w), R.Run(d, k, U32.inc(i), vs, w), R.Run(a, k, i, vs, m), R.Run(d, k, U32.inc(i), vs, m), w, m2, size, hs, ws, run,
        g => code(a, k, i, vs, w, m, size, hs, ws, m2, fits, K.and.l(Code.is_known(a), Code.is_known(d), ok), l, g), g => code(d, k, U32.inc(i), vs, w, m, size, hs, ws, m2, fits, K.and.r(Code.is_known(a), Code.is_known(d), ok), l, g))

# The dispatch of the machine on both
# -----------------------------------

def loop.last(b: Bool, +t: Sh.Exp, +vs: Words(), +x: U32, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +ws: Words(), +m2: Mm.Buffers, +fits: Sc.Yes(N.fits(Nu.n32(), size)), +okt: Sc.Yes(Exp.is_known(t)), +l: Like(w, m, size, hs), +e: {U32.is_ne(x, 0) == b : Bool}, +p: R.Is(t, vs, m, x),
  r: {Bool.pick(Maybe<&2, Me.St>, b, None{}, Some{Me.St{vs, m}}) == Some{Me.St{ws, m2}} : R.End()}) -> Fol(T.Exp.touches(t, 0, vs, m), Maybe.bind(&2, U32, Me.St, Me.Exp.eval(t, 0, vs, w), x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, w}})), w, m2, size, hs, ws):
  match b:
    case True{}:
      K.none.some(Me.St, Fol(T.Exp.touches(t, 0, vs, m), Maybe.bind(&2, U32, Me.St, Me.Exp.eval(t, 0, vs, w), x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, w}})), w, m2, size, hs, ws), Me.St{ws, m2}, r)
    case False{}:
      +f => (%Equal.sym(Words(), Touches.left(T.Exp.touches(t, 0, vs, m), hs), hs, left.exp(t, 0, vs, m, hs)) : Ran(Maybe.bind(&2, U32, Me.St, Me.Exp.eval(t, 0, vs, w), x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, w}})), w, m2, size, _, ws);
        %Equal.sym(MU(), Me.Exp.eval(t, 0, vs, w), Some{x}, exp(t, vs, w, m, size, hs, x, fits, okt, l, f, p)) : Ran(Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, w}})), w, m2, size, hs, ws);
        %Equal.sym(Bool, U32.is_ne(x, 0), False{}, e) : Ran(Bool.pick(Maybe<&2, Me.St>, _, None{}, Some{Me.St{vs, w}}), w, m2, size, hs, ws);
        fol.end(vs, w, m, m2, size, hs, ws, l, K.some.inj(Me.St, Me.St{vs, m}, Me.St{ws, m2}, r))({==}))

# LEMMA: so does the loop
def loop(k: Nat, +t: Sh.Exp, +b: Sh.Code, +vs: Words(), +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +ws: Words(), +m2: Mm.Buffers, +fits: Sc.Yes(N.fits(Nu.n32(), size)), +okt: Sc.Yes(Exp.is_known(t)), +okb: Sc.Yes(Code.is_known(b)), +l: Like(w, m, size, hs),
  run: {Lo.Loop.run(k, t, b, 0, vs, m) == Some{Me.St{ws, m2}} : R.End()}) -> Fol(T.Loop.touches(k, t, b, 0, vs, m), Lo.Loop.run(k, t, b, 0, vs, w), w, m2, size, hs, ws):
  match k:
    case 0n:
      X.given(U32, Me.St, Fol(T.Exp.touches(t, 0, vs, m), Lo.Loop.run(0n, t, b, 0, vs, w), w, m2, size, hs, ws), Me.Exp.eval(t, 0, vs, m), x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}}), Me.St{ws, m2}, run, x => +p => r =>
        loop.last(U32.is_ne(x, 0), t, vs, x, w, m, size, hs, ws, m2, fits, okt, l, {==}, p, r))
    case 1n++n:
      X.given(U32, Me.St, Fol(T.Loop.touches(1n+n, t, b, 0, vs, m), Lo.Loop.run(1n+n, t, b, 0, vs, w), w, m2, size, hs, ws), Me.Exp.eval(t, 0, vs, m),
        x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, 0, 0, 0, vs, m), us => cs => Lo.Loop.run(n, t, b, 0, us, cs)), Some{Me.St{vs, m}}), Me.St{ws, m2}, run, x => +p => r =>
        fol.exp(t, vs, x, T.Next(Me.Exp.eval(t, 0, vs, m), x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, 0, 0, 0, vs, m), T.After(Me.Code.run(b, 0, 0, 0, vs, m), us => cs => T.Loop.touches(n, t, b, 0, us, cs))), Nil{})),
          Lo.Loop.run(1n+n, t, b, 0, vs, w), w, m, m2, size, hs, ws, fits, okt, l, p, q =>
          (%Equal.sym(MU(), Me.Exp.eval(t, 0, vs, m), Some{x}, p) : Fol(T.Next(_, x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, 0, 0, 0, vs, m), T.After(Me.Code.run(b, 0, 0, 0, vs, m), us => cs => T.Loop.touches(n, t, b, 0, us, cs))), Nil{})),
              Lo.Loop.run(1n+n, t, b, 0, vs, w), w, m2, size, hs, ws);
            %Equal.sym(MU(), Me.Exp.eval(t, 0, vs, w), Some{x}, q) : Fol(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, 0, 0, 0, vs, m), T.After(Me.Code.run(b, 0, 0, 0, vs, m), us => cs => T.Loop.touches(n, t, b, 0, us, cs))), Nil{}),
              Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, 0, 0, 0, vs, w), us => cs => Lo.Loop.run(n, t, b, 0, us, cs)), Some{Me.St{vs, w}})), w, m2, size, hs, ws);
            fol.pick(U32.is_ne(x, 0), T.Both(T.Code.touches(b, 0, 0, 0, vs, m), T.After(Me.Code.run(b, 0, 0, 0, vs, m), us => cs => T.Loop.touches(n, t, b, 0, us, cs))), Nil{}, Me.St.then(Me.Code.run(b, 0, 0, 0, vs, w), us => cs => Lo.Loop.run(n, t, b, 0, us, cs)), Some{Me.St{vs, w}},
              Me.St.then(Me.Code.run(b, 0, 0, 0, vs, m), us => cs => Lo.Loop.run(n, t, b, 0, us, cs)), Some{Me.St{vs, m}}, w, m2, size, hs, ws, r,
              g => C.ran(Fol(T.Both(T.Code.touches(b, 0, 0, 0, vs, m), T.After(Me.Code.run(b, 0, 0, 0, vs, m), us => cs => T.Loop.touches(n, t, b, 0, us, cs))), Me.St.then(Me.Code.run(b, 0, 0, 0, vs, w), us => cs => Lo.Loop.run(n, t, b, 0, us, cs)), w, m2, size, hs, ws),
                Me.Code.run(b, 0, 0, 0, vs, m), us => cs => Lo.Loop.run(n, t, b, 0, us, cs), Me.St{ws, m2}, g, us => m1 => +p2 => r2 =>
                  (%Equal.sym(R.End(), Me.Code.run(b, 0, 0, 0, vs, m), Some{Me.St{us, m1}}, p2) : Fol(T.Both(T.Code.touches(b, 0, 0, 0, vs, m), T.After(_, us => cs => T.Loop.touches(n, t, b, 0, us, cs))), Me.St.then(Me.Code.run(b, 0, 0, 0, vs, w), us => cs => Lo.Loop.run(n, t, b, 0, us, cs)), w, m2, size, hs, ws);
                    fol.then(T.Code.touches(b, 0, 0, 0, vs, m), T.Loop.touches(n, t, b, 0, us, m1), Me.Code.run(b, 0, 0, 0, vs, w), us => cs => Lo.Loop.run(n, t, b, 0, us, cs), w, m1, m2, size, hs, us, ws,
                      code(b, 0, 0, vs, w, m, size, hs, us, m1, fits, okb, l, p2), w1 => l1 => loop(n, t, b, us, w1, m1, size, Touches.left(T.Code.touches(b, 0, 0, 0, vs, m), hs), ws, m2, fits, okt, okb, l1, r2)))),
              g => fol.end(vs, w, m, m2, size, hs, ws, l, K.some.inj(Me.St, Me.St{vs, m}, Me.St{ws, m2}, g))))))

# Before the machine
# ------------------

# m has the word i, which is before the word 64
def there.of(+m: Mm.Buffers, +i: U32, h: Sigma<&2, &2, Mm.Buffer, d => K.P2({Mm.Buffers.at(m, 0) == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, i) == True{} : Bool})>) -> Sigma<&2, &2, U32, x => Has(m, i, x)>:
  (+d, h1) = h
  (a, g) = h1
  (U32{Mm.Buffer.word(d, i)}, (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 0), Some{d}, a) : {W.Read.at(_, i) == Some{U32{Mm.Buffer.word(d, i)}} : MU()};
    %Equal.sym(Bool, Me.Has(d, i), True{}, g) : {Bool.pick(MU(), _, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == Some{U32{Mm.Buffer.word(d, i)}} : MU()}; {==}))

def low(+i: Nat, +size: Nat, +fits: Sc.Yes(N.fits(Nu.n30(), size)), +room: {Nat.is_le(64n, size) == True{} : Bool}, +fi: Sc.Yes(N.fits(Nu.n32(), i)), +f30: Sc.Yes(N.fits(Nu.n30(), i)), h: {Nat.is_lt(i, 64n) == True{} : Bool}) -> {Bool.and(U32.is_lt(Gr.U(i), 1073741824), U32.is_lt(Gr.U(i), Gr.U(size))) == True{} : Bool}:
  K.and.i(U32.is_lt(Gr.U(i), 1073741824), U32.is_lt(Gr.U(i), Gr.U(size)), Fr.lt.pow30(i, f30), Sv.u.lt(i, size, fi, N.fits.more(Nu.n30(), 2n, size, fits), K.lt.le.lt(i, 64n, size, h, room)))

def In(+w: Mm.Buffers, +i: U32) -> Data:
  W.In(w, 0, i)

def in.low(+w: Mm.Buffers, +i: Nat, +size: Nat, +fits: Sc.Yes(N.fits(Nu.n30(), size)), +room: {Nat.is_le(64n, size) == True{} : Bool}, s: {W.Size(w, 0) == Some{Gr.U(size)} : MU()}, fi: Sc.Yes(N.fits(Nu.n32(), i)), f30: Sc.Yes(N.fits(Nu.n30(), i)), h: {Nat.is_lt(i, 64n) == True{} : Bool}) -> In(w, Gr.U(i)):
  in.size(w, size, Gr.U(i), s, low(i, size, fits, room, fi, f30, h))

def there(+w: Mm.Buffers, +i: U32, h: In(w, i)) -> Sigma<&2, &2, U32, x => Has(w, i, x)>:
  (+n, h1) = h
  (e, l) = h1
  there.of(w, i, W.in.of(Mm.Buffers.at(w, 0), i, n, e, l))

# w after it got the word j alone: what is like m, and each other word is as it was
def Alone(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +j: U32, +x: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, w2 => K.P2({Me.Write(w, 0, j, x) == Some{w2} : Maybe<&2, Mm.Buffers>}, Like(w2, m, size, hs))>

def alone.at(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +j: U32, +x: U32, +w2: Mm.Buffers, +g: {Me.Write(w, 0, j, x) == Some{w2} : Maybe<&2, Mm.Buffers>}, l: Like(w, m, size, hs)) -> Like(w2, m, size, Con{j, hs}):
  (ws, l1) = l
  (sw, l2) = l1
  (sm, l3) = l2
  (s1, l4) = l3
  (s2, s3) = l4
  (alone.words(size, w, m, hs, j, x, w2, g, ws), (Equal.trans(MU(), W.Size(w2, 0), W.Size(w, 0), Some{Gr.U(size)}, W.size(w, 0, j, x, w2, 0, g), sw), (sm, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w2, 1), Mm.Buffers.at(w, 1), Mm.Buffers.at(m, 1), Sc.buffer.keep(w, 0, j, x, w2, 1, {==}, g), s1), (
    Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w2, 2), Mm.Buffers.at(w, 2), Mm.Buffers.at(m, 2), Sc.buffer.keep(w, 0, j, x, w2, 2, {==}, g), s2), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w2, 3), Mm.Buffers.at(w, 3), Mm.Buffers.at(m, 3), Sc.buffer.keep(w, 0, j, x, w2, 3, {==}, g), s3))))))

def alone.of(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +j: U32, +x: U32, l: Like(w, m, size, hs), c: W.Can(w, 0, j, x)) -> Alone(w, m, size, Con{j, hs}, j, x):
  (+w2, +g) = c
  (w2, (g, alone.at(w, m, size, hs, j, x, w2, g, l)))

def heal.of(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +j: U32, +x: U32, l: Like(w, m, size, hs), h: Has(m, j, x), c: W.Can(w, 0, j, x)) -> Alone(w, m, size, Words.less(hs, j), j, x):
  (ws, l1) = l
  (sw, l2) = l1
  (sm, l3) = l2
  (s1, l4) = l3
  (s2, s3) = l4
  (+w2, +g) = c
  (w2, (g, (heal.words(size, w, m, hs, j, x, w2, g, h, ws), (Equal.trans(MU(), W.Size(w2, 0), W.Size(w, 0), Some{Gr.U(size)}, W.size(w, 0, j, x, w2, 0, g), sw), (sm, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w2, 1), Mm.Buffers.at(w, 1), Mm.Buffers.at(m, 1), Sc.buffer.keep(w, 0, j, x, w2, 1, {==}, g), s1), (
    Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w2, 2), Mm.Buffers.at(w, 2), Mm.Buffers.at(m, 2), Sc.buffer.keep(w, 0, j, x, w2, 2, {==}, g), s2), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w2, 3), Mm.Buffers.at(w, 3), Mm.Buffers.at(m, 3), Sc.buffer.keep(w, 0, j, x, w2, 3, {==}, g), s3))))))))

# j is in hs already
def in.word(b: Bool, +hs: Words(), +j: U32, +i: U32, -d: Data, +e: {U32.is_eq(j, i) == b : Bool}, +h: {Words.has(hs, j) == True{} : Bool}, s: Only(Bool.not(b || Words.has(hs, i)), d)) -> Only(Bool.not(Words.has(hs, i)), d):
  match b:
    case True{}:
      %Q.eq.of(j, i, e) : Only(Bool.not(Words.has(hs, _)), d)
      %Equal.sym(Bool, Words.has(hs, j), True{}, h) : Only(Bool.not(_), d)
      Unit{}
    case False{}:
      s

def in.words(n: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +hs: Words(), +j: U32, +h: {Words.has(hs, j) == True{} : Bool}, l: Words.like(n, w, m, Con{j, hs})) -> Words.like(n, w, m, hs):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (s, rest) = l
      (in.word(U32.is_eq(j, Gr.U(p)), hs, j, Gr.U(p), {Me.Read(w, 0, Gr.U(p)) == Me.Read(m, 0, Gr.U(p)) : MU()}, {==}, h, s), in.words(p, w, m, hs, j, h, rest))

def like.in(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +j: U32, h: {Words.has(hs, j) == True{} : Bool}, l: Like(w, m, size, Con{j, hs})) -> Like(w, m, size, hs):
  (ws, r) = l
  (in.words(size, w, m, hs, j, h, ws), r)

def not.or(a: Bool, -b: Bool, +c: Bool, o: {(a || b) == False{} : Bool}, r: {b == False{} : Bool} -> {c == False{} : Bool}) -> {(a || c) == False{} : Bool}:
  match a:
    case True{}:
      K.ft({True{} == False{} : Bool}, o)
    case False{}:
      r(o)

# a word that is the same in both stays so
def less.not.if(b: Bool, +h: U32, +q: U32, +i: U32, +rest: Words(), o: {(U32.is_eq(h, q) || Words.has(rest, q)) == False{} : Bool}, r: {Words.has(rest, q) == False{} : Bool} -> {Words.has(Words.less(rest, i), q) == False{} : Bool}) -> {Words.has(Bool.pick(Words(), b, Words.less(rest, i), Con{h, Words.less(rest, i)}), q) == False{} : Bool}:
  match b:
    case True{}:
      r(or.r(U32.is_eq(h, q), Words.has(rest, q), o))
    case False{}:
      not.or(U32.is_eq(h, q), Words.has(rest, q), Words.has(Words.less(rest, i), q), o, r)

def less.not(hs: Words(), +i: U32, +q: U32, +o: {Words.has(hs, q) == False{} : Bool}) -> {Words.has(Words.less(hs, i), q) == False{} : Bool}:
  match hs:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      less.not.if(U32.is_eq(h, i), h, q, i, rest, o, g => less.not(rest, i, q, g))

def touch.not.if(z: Bool, +i: U32, +hs: Words(), +q: U32, +o: {Words.has(hs, q) == False{} : Bool}) -> {Words.has(Bool.pick(Words(), z, Words.less(hs, i), hs), q) == False{} : Bool}:
  match z:
    case True{}:
      less.not(hs, i, q, o)
    case False{}:
      o

def touch.not(+t: T.Touch, +hs: Words(), +q: U32, +o: {Words.has(hs, q) == False{} : Bool}) -> {Words.has(Touch.left(t, hs), q) == False{} : Bool}:
  match t:
    case T.Touch{False{}, +b, +i}:
      o
    case T.Touch{True{}, +b, +i}:
      touch.not.if(U32.is_eq(b, 0), i, hs, q, o)

def left.not(ts: T.Touches(), +hs: Words(), +q: U32, +o: {Words.has(hs, q) == False{} : Bool}) -> {Words.has(Touches.left(ts, hs), q) == False{} : Bool}:
  match ts:
    case Nil{}:
      o
    case Con{+t, +rest}:
      left.not(rest, Touch.left(t, hs), q, touch.not(t, hs, q, o))

def left.word(b: Bool, +ts: T.Touches(), +hs: Words(), +i: U32, -d: Data, +e: {Words.has(hs, i) == b : Bool}, s: Only(Bool.not(Words.has(Touches.left(ts, hs), i)), d)) -> Only(Bool.not(b), d):
  match b:
    case True{}:
      Unit{}
    case False{}:
      only.get(d, Bool.not(Words.has(Touches.left(ts, hs), i)), s, not.i(Words.has(Touches.left(ts, hs), i), left.not(ts, hs, i, e)))

def left.words(n: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +ts: T.Touches(), +hs: Words(), l: Words.like(n, w, m, Touches.left(ts, hs))) -> Words.like(n, w, m, hs):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (s, rest) = l
      (left.word(Words.has(hs, Gr.U(p)), ts, hs, Gr.U(p), {Me.Read(w, 0, Gr.U(p)) == Me.Read(m, 0, Gr.U(p)) : MU()}, {==}, s), left.words(p, w, m, ts, hs, rest))

def like.left(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +ts: T.Touches(), +hs: Words(), l: Like(w, m, size, Touches.left(ts, hs))) -> Like(w, m, size, hs):
  (ws, r) = l
  (left.words(size, w, m, ts, hs, ws), r)

# another word of w is as it was
def still(+w: Mm.Buffers, +j: U32, +x: U32, +w2: Mm.Buffers, +i: U32, +y: U32, g: {Me.Write(w, 0, j, x) == Some{w2} : Maybe<&2, Mm.Buffers>}, n: {U32.is_eq(i, j) == False{} : Bool}, h: Has(w, i, y)) -> Has(w2, i, y):
  Equal.trans(MU(), Me.Read(w2, 0, i), Me.Read(w, 0, i), Some{y}, W.other(w, 0, j, x, w2, 0, i, g, Sc.apart.word(0, j, i, n)), h)

def size.of(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), l: Like(w, m, size, hs)) -> {W.Size(w, 0) == Some{Gr.U(size)} : MU()}:
  (_, l1) = l
  (s, _) = l1
  s

def size.m(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), l: Like(w, m, size, hs)) -> {W.Size(m, 0) == Some{Gr.U(size)} : MU()}:
  (_, l1) = l
  (_, l2) = l1
  (s, _) = l2
  s

# size words of control, with the first 64
def Room(+size: Nat) -> Data:
  K.P2(Sc.Yes(N.fits(Nu.n30(), size)), {Nat.is_le(64n, size) == True{} : Bool})

def room.in(+w: Mm.Buffers, +i: Nat, +size: Nat, r: Room(size), s: {W.Size(w, 0) == Some{Gr.U(size)} : MU()}, fi: Sc.Yes(N.fits(Nu.n32(), i)), f30: Sc.Yes(N.fits(Nu.n30(), i)), h: {Nat.is_lt(i, 64n) == True{} : Bool}) -> In(w, Gr.U(i)):
  (f, q) = r
  in.low(w, i, size, f, q, s, fi, f30, h)

# only w gets the word j; and w gets back the word j of m
def alone(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +i: Nat, +x: U32, +r: Room(size), +l: Like(w, m, size, hs), fi: Sc.Yes(N.fits(Nu.n32(), i)), f30: Sc.Yes(N.fits(Nu.n30(), i)), h: {Nat.is_lt(i, 64n) == True{} : Bool}) -> Alone(w, m, size, Con{Gr.U(i), hs}, Gr.U(i), x):
  alone.of(w, m, size, hs, Gr.U(i), x, l, W.can(w, 0, Gr.U(i), x, room.in(w, i, size, r, size.of(w, m, size, hs, l), fi, f30, h)))

def heal(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +hs: Words(), +i: Nat, +x: U32, +r: Room(size), +l: Like(w, m, size, hs), a: Has(m, Gr.U(i), x), fi: Sc.Yes(N.fits(Nu.n32(), i)), f30: Sc.Yes(N.fits(Nu.n30(), i)), h: {Nat.is_lt(i, 64n) == True{} : Bool}) -> Alone(w, m, size, Words.less(hs, Gr.U(i)), Gr.U(i), x):
  heal.of(w, m, size, hs, Gr.U(i), x, l, a, W.can(w, 0, Gr.U(i), x, room.in(w, i, size, r, size.of(w, m, size, hs, l), fi, f30, h)))

def Word0(+i: U32) -> Sh.Exp:
  Sh.Exp.at{0, Ma.K(i)}

def word0(+i: U32, +vs: Words(), +w: Mm.Buffers, +x: U32, h: Has(w, i, x)) -> R.Is(Word0(i), vs, w, x):
  R.at(0, Ma.K(i), vs, w, i, x, {==}, h)

def then.put(+i: U32, +e: Sh.Exp, +d: Sh.Code, +vs: Words(), +w: Mm.Buffers, +x: U32, +w1: Mm.Buffers, +ws: Words(), +w2: Mm.Buffers, h: R.Is(e, vs, w, x), g: {Me.Write(w, 0, i, x) == Some{w1} : Maybe<&2, Mm.Buffers>}, r: Gt.Runs(d, 0, 0, vs, w1, ws, w2)) -> Gt.Runs(Ma.Put(0, Ma.K(i), e, d), 0, 0, vs, w, ws, w2):
  R.put(q => {q == Some{Me.St{ws, w2}} : R.End()}, 0, Ma.K(i), e, d, 0, 0, vs, w, i, x, w1, {==}, h, g, r)

# w1 is w when Wait.start has run
def Begun(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words()) -> Data:
  Sigma<&2, &2, Mm.Buffers, w1 => K.P2(Gt.Runs(G.Wait.start(), 0, 0, vs, w, vs, w1), K.P2(Like(w1, m, size, Asks()), K.P2(Has(w1, 49, 0), Keeps(w1, 46, w, 46))))>

def Gave() -> Sh.Code:
  Ma.Put(0, Ma.K(49), Ma.K(0), Ma.Put(0, Ma.K(1), Word0(4), Ma.Put(0, Ma.K(4), Word0(47), Ma.Put(0, Ma.K(5), Word0(48), Ma.End()))))

def begun.five(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +a5: U32, +c: U32, +w3: Mm.Buffers, +k48: Has(w3, 48, a5), +k49: Has(w3, 49, 0), +k46: Has(w3, 46, c), a: Alone(w3, m, size, [1, 49, 1, 3, 46, 47, 48, 49], 5, a5)) ->
  Sigma<&2, &2, Mm.Buffers, w1 => K.P2(Gt.Runs(Ma.Put(0, Ma.K(5), Word0(48), Ma.End()), 0, 0, vs, w3, vs, w1), K.P2(Like(w1, m, size, Asks()), K.P2(Has(w1, 49, 0), Has(w1, 46, c))))>:
  (+w4, a1) = a
  (+g, l) = a1
  (w4, (then.put(5, Word0(48), Ma.End(), vs, w3, a5, w4, vs, w4, word0(48, vs, w3, a5, k48), g, {==}),
    (like.in(w4, m, size, Asks(), 49, {==}, like.in(w4, m, size, Con{49, Asks()}, 1, {==}, l)), (still(w3, 5, a5, w4, 49, 0, g, {==}, k49), still(w3, 5, a5, w4, 46, c, g, {==}, k46)))))

def Tail(+d: Sh.Code, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +c: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, w1 => K.P2(Gt.Runs(d, 0, 0, vs, w, vs, w1), K.P2(Like(w1, m, size, Asks()), K.P2(Has(w1, 49, 0), Has(w1, 46, c))))>

def tail.put(+i: U32, +e: Sh.Exp, +d: Sh.Code, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +c: U32, +x: U32, +w1: Mm.Buffers, h: R.Is(e, vs, w, x), g: {Me.Write(w, 0, i, x) == Some{w1} : Maybe<&2, Mm.Buffers>}, t: Tail(d, w1, m, size, vs, c)) -> Tail(Ma.Put(0, Ma.K(i), e, d), w, m, size, vs, c):
  (+w2, t1) = t
  (r, t2) = t1
  (w2, (then.put(i, e, d, vs, w, x, w1, vs, w2, h, g, r), t2))

def begun.four(+m: Mm.Buffers, +size: Nat, +vs: Words(), +a4: U32, +a5: U32, +c: U32, +w2: Mm.Buffers, +r: Room(size), +m5: Has(m, 5, a5), +k47: Has(w2, 47, a4), +k48: Has(w2, 48, a5), +k49: Has(w2, 49, 0), +k46: Has(w2, 46, c), a: Alone(w2, m, size, [1, 49, 5, 1, 3, 46, 47, 48, 49], 4, a4)) ->
  Tail(Ma.Put(0, Ma.K(4), Word0(47), Ma.Put(0, Ma.K(5), Word0(48), Ma.End())), w2, m, size, vs, c):
  (+w3, a1) = a
  (+g, +l) = a1
  tail.put(4, Word0(47), Ma.Put(0, Ma.K(5), Word0(48), Ma.End()), w2, m, size, vs, c, a4, w3, word0(47, vs, w2, a4, k47), g,
    begun.five(w2, m, size, vs, a5, c, w3, still(w2, 4, a4, w3, 48, a5, g, {==}, k48), still(w2, 4, a4, w3, 49, 0, g, {==}, k49), still(w2, 4, a4, w3, 46, c, g, {==}, k46), heal(w3, m, size, [1, 49, 5, 1, 3, 46, 47, 48, 49], 5n, a5, r, l, m5, {==}, {==}, {==})))

def begun.one(+m: Mm.Buffers, +size: Nat, +vs: Words(), +y: U32, +a4: U32, +a5: U32, +c: U32, +w1: Mm.Buffers, +r: Room(size), +m4: Has(m, 4, a4), +m5: Has(m, 5, a5), +k4: Has(w1, 4, y), +k47: Has(w1, 47, a4), +k48: Has(w1, 48, a5), +k49: Has(w1, 49, 0), +k46: Has(w1, 46, c), a: Alone(w1, m, size, [1, 49, 4, 5, 1, 3, 46, 47, 48, 49], 1, y)) ->
  Tail(Ma.Put(0, Ma.K(1), Word0(4), Ma.Put(0, Ma.K(4), Word0(47), Ma.Put(0, Ma.K(5), Word0(48), Ma.End()))), w1, m, size, vs, c):
  (+w2, a1) = a
  (+g, +l) = a1
  tail.put(1, Word0(4), Ma.Put(0, Ma.K(4), Word0(47), Ma.Put(0, Ma.K(5), Word0(48), Ma.End())), w1, m, size, vs, c, y, w2, word0(4, vs, w1, y, k4), g,
    begun.four(m, size, vs, a4, a5, c, w2, r, m5, still(w1, 1, y, w2, 47, a4, g, {==}, k47), still(w1, 1, y, w2, 48, a5, g, {==}, k48), still(w1, 1, y, w2, 49, 0, g, {==}, k49), still(w1, 1, y, w2, 46, c, g, {==}, k46),
      heal(w2, m, size, [1, 49, 4, 5, 1, 3, 46, 47, 48, 49], 4n, a4, r, l, m4, {==}, {==}, {==})))

def begun.none(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +y: U32, +a4: U32, +a5: U32, +c: U32, +r: Room(size), +m4: Has(m, 4, a4), +m5: Has(m, 5, a5), +k4: Has(w, 4, y), +k47: Has(w, 47, a4), +k48: Has(w, 48, a5), +k46: Has(w, 46, c), a: Alone(w, m, size, [49, 4, 5, 1, 3, 46, 47, 48, 49], 49, 0)) ->
  Tail(Gave(), w, m, size, vs, c):
  (+w1, a1) = a
  (+g, +l) = a1
  tail.put(49, Ma.K(0), Ma.Put(0, Ma.K(1), Word0(4), Ma.Put(0, Ma.K(4), Word0(47), Ma.Put(0, Ma.K(5), Word0(48), Ma.End()))), w, m, size, vs, c, 0, w1, {==}, g,
    begun.one(m, size, vs, y, a4, a5, c, w1, r, m4, m5, still(w, 49, 0, w1, 4, y, g, {==}, k4), still(w, 49, 0, w1, 47, a4, g, {==}, k47), still(w, 49, 0, w1, 48, a5, g, {==}, k48), W.there(w, 0, 49, 0, w1, g), still(w, 49, 0, w1, 46, c, g, {==}, k46),
      alone(w1, m, size, [49, 4, 5, 1, 3, 46, 47, 48, 49], 1n, y, r, l, {==}, {==}, {==})))

def begun.gave(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +c: U32, +k49: Has(w, 49, 1), +k46: Has(w, 46, c), t: Tail(Gave(), w, m, size, vs, c)) -> Begun(w, m, size, vs):
  (+w1, t1) = t
  (r, t2) = t1
  (l, t3) = t2
  (z, h) = t3
  (w1, (Gt.take(Word0(49), Gave(), 0, 0, vs, w, 1, vs, w1, word0(49, vs, w, 1, k49), {==}, r), (l, (z, Equal.trans(MU(), Me.Read(w1, 0, 46), Some{c}, Me.Read(w, 0, 46), h, Equal.sym(MU(), Me.Read(w, 0, 46), Some{c}, k46))))))

def begun.asked(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +r: Room(size), +l: Like(w, m, size, Con{4, Con{5, Asks()}}), +k49: Has(w, 49, 1), k47: Keeps(w, 47, m, 4), k48: Keeps(w, 48, m, 5),
  y: Sigma<&2, &2, U32, x => Has(w, 4, x)>, a4: Sigma<&2, &2, U32, x => Has(m, 4, x)>, a5: Sigma<&2, &2, U32, x => Has(m, 5, x)>, c: Sigma<&2, &2, U32, x => Has(w, 46, x)>) -> Begun(w, m, size, vs):
  (+y0, +ky) = y
  (+x4, +k4) = a4
  (+x5, +k5) = a5
  (+c0, +kc) = c
  begun.gave(w, m, size, vs, c0, k49, kc, begun.none(w, m, size, vs, y0, x4, x5, c0, r, k4, k5, ky, Equal.trans(MU(), Me.Read(w, 0, 47), Me.Read(m, 0, 4), Some{x4}, k47, k4), Equal.trans(MU(), Me.Read(w, 0, 48), Me.Read(m, 0, 5), Some{x5}, k48, k5), kc,
    alone(w, m, size, Con{4, Con{5, Asks()}}, 49n, 0, r, l, {==}, {==}, {==})))

def begun(a: Bool, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +r: Room(size), s: Start(w, m, size, a)) -> Begun(w, m, size, vs):
  match a:
    case False{}:
      (l, +z) = s
      (w, (Gt.leave(Word0(49), Gave(), 0, 0, vs, w, 0, word0(49, vs, w, 0, z), {==}), (l, (z, {==}))))
    case True{}:
      (+l, s1) = s
      (k49, s2) = s1
      (k47, k48) = s2
      +sw = size.of(w, m, size, Con{4, Con{5, Asks()}}, l)
      +sm = size.m(w, m, size, Con{4, Con{5, Asks()}}, l)
      begun.asked(w, m, size, vs, r, l, k49, k47, k48, there(w, 4, room.in(w, 4n, size, r, sw, {==}, {==}, {==})), there(m, 4, room.in(m, 4n, size, r, sm, {==}, {==}, {==})), there(m, 5, room.in(m, 5n, size, r, sm, {==}, {==}, {==})), there(w, 46, room.in(w, 46n, size, r, sw, {==}, {==}, {==})))

# After the machine
# -----------------

def and.zero.l(n: Nat, w: Word(n)) -> {Word.and(n, Word.zero(n), w) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{b, t}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, Word.zero(p), t), Word.zero(p), and.zero.l(p, t))

def zero.and(x: U32) -> {U32.and(0, x) == 0 : U32}:
  match x:
    case U32{w}:
      Equal.cong(Word(Nu.n32()), U32, z => U32{z}, Word.and(Nu.n32(), Word.zero(Nu.n32()), w), Word.zero(Nu.n32()), and.zero.l(Nu.n32(), w))

# it asks only with the status 0
def asks.status(b: Bool, +r: U32, +t: U32, h: {U32.is_ne(U32.and(U32.and(Me.Bit(b), Me.Bit(U32.is_eq(r, 0))), t), 0) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({False{} == True{} : Bool}, (%zero.and(t) : {U32.is_ne(_, 0) == True{} : Bool}; %zero.and(Me.Bit(U32.is_eq(r, 0))) : {U32.is_ne(U32.and(_, t), 0) == True{} : Bool}; h))

def Test() -> Sh.Exp:
  Ma.And(Ma.And(Ma.Eq(Word0(0), Ma.K(0)), Ma.Eq(Word0(1), Ma.K(0))), Ma.And(Word0(52), Ma.Eq(Ma.And(Word0(46), Ma.K(7)), Ma.K(0))))

def Test.of(s: U32, r: U32, wide: U32, c: U32) -> U32:
  U32.and(U32.and(Me.Bit(U32.is_eq(s, 0)), Me.Bit(U32.is_eq(r, 0))), U32.and(wide, Me.Bit(U32.is_eq(U32.and(c, 7), 0))))

def test(+vs: Words(), +w: Mm.Buffers, +s: U32, +r: U32, +wide: U32, +c: U32, a: Has(w, 0, s), b: Has(w, 1, r), d: Has(w, 52, wide), e: Has(w, 46, c)) -> R.Is(Test(), vs, w, Test.of(s, r, wide, c)):
  +x = Me.Bit(U32.is_eq(s, 0))
  +y = Me.Bit(U32.is_eq(r, 0))
  +z = Me.Bit(U32.is_eq(U32.and(c, 7), 0))
  R.bin(Sh.Bin.and{}, Ma.And(Ma.Eq(Word0(0), Ma.K(0)), Ma.Eq(Word0(1), Ma.K(0))), Ma.And(Word0(52), Ma.Eq(Ma.And(Word0(46), Ma.K(7)), Ma.K(0))), vs, w, U32.and(x, y), U32.and(wide, z), Test.of(s, r, wide, c),
    R.bin(Sh.Bin.and{}, Ma.Eq(Word0(0), Ma.K(0)), Ma.Eq(Word0(1), Ma.K(0)), vs, w, x, y, U32.and(x, y), R.bin(Sh.Bin.eq{}, Word0(0), Ma.K(0), vs, w, s, 0, x, word0(0, vs, w, s, a), {==}, {==}), R.bin(Sh.Bin.eq{}, Word0(1), Ma.K(0), vs, w, r, 0, y, word0(1, vs, w, r, b), {==}, {==}), {==}),
    R.bin(Sh.Bin.and{}, Word0(52), Ma.Eq(Ma.And(Word0(46), Ma.K(7)), Ma.K(0)), vs, w, wide, z, U32.and(wide, z), word0(52, vs, w, wide, d),
      R.bin(Sh.Bin.eq{}, Ma.And(Word0(46), Ma.K(7)), Ma.K(0), vs, w, U32.and(c, 7), 0, z, R.bin(Sh.Bin.and{}, Word0(46), Ma.K(7), vs, w, c, 7, U32.and(c, 7), word0(46, vs, w, c, e), {==}, {==}), {==}, {==}), {==}), {==})

def Asking() -> Sh.Code:
  Ma.Put(0, Ma.K(47), Word0(4), Ma.Put(0, Ma.K(48), Word0(5), Ma.Put(0, Ma.K(49), Ma.K(1), Ma.Put(0, Ma.K(3), Ma.K(1), Ma.Put(0, Ma.K(0), Ma.K(7), Ma.End())))))

# what the question leaves: a4 and a5 are the words that are kept, c the count and r the next module
def Quest(+d: Sh.Code, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +a4: U32, +a5: U32, +c: U32, +r: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, w1 => K.P2(Gt.Runs(d, 0, 0, vs, w, vs, w1), K.P2(Like(w1, m, size, Con{0, Asks()}), K.P2(K.P2(Has(w1, 0, 7), Has(w1, 3, 1)), K.P2(K.P2(Has(w1, 49, 1), K.P2(Has(w1, 47, a4), Has(w1, 48, a5))), K.P2(Has(w1, 46, c), Has(w1, 1, r))))))>

def quest.put(+i: U32, +e: Sh.Exp, +d: Sh.Code, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +a4: U32, +a5: U32, +c: U32, +r: U32, +x: U32, +w1: Mm.Buffers, h: R.Is(e, vs, w, x), g: {Me.Write(w, 0, i, x) == Some{w1} : Maybe<&2, Mm.Buffers>}, t: Quest(d, w1, m, size, vs, a4, a5, c, r)) ->
  Quest(Ma.Put(0, Ma.K(i), e, d), w, m, size, vs, a4, a5, c, r):
  (+w2, t1) = t
  (q, t2) = t1
  (w2, (then.put(i, e, d, vs, w, x, w1, vs, w2, h, g, q), t2))

def quest.status(+m: Mm.Buffers, +size: Nat, +vs: Words(), +a4: U32, +a5: U32, +c: U32, +r: U32, +w: Mm.Buffers, +k3: Has(w, 3, 1), +k49: Has(w, 49, 1), +k47: Has(w, 47, a4), +k48: Has(w, 48, a5), +k46: Has(w, 46, c), +k1: Has(w, 1, r), a: Alone(w, m, size, Con{0, Asks()}, 0, 7)) -> Quest(Ma.Put(0, Ma.K(0), Ma.K(7), Ma.End()), w, m, size, vs, a4, a5, c, r):
  (+w1, a1) = a
  (+g, l) = a1
  (w1, (then.put(0, Ma.K(7), Ma.End(), vs, w, 7, w1, vs, w1, {==}, g, {==}), (l, ((W.there(w, 0, 0, 7, w1, g), still(w, 0, 7, w1, 3, 1, g, {==}, k3)), ((still(w, 0, 7, w1, 49, 1, g, {==}, k49), (still(w, 0, 7, w1, 47, a4, g, {==}, k47), still(w, 0, 7, w1, 48, a5, g, {==}, k48))), (still(w, 0, 7, w1, 46, c, g, {==}, k46), still(w, 0, 7, w1, 1, r, g, {==}, k1)))))))

def quest.module(+m: Mm.Buffers, +size: Nat, +vs: Words(), +a4: U32, +a5: U32, +c: U32, +r: U32, +w: Mm.Buffers, +ro: Room(size), +k49: Has(w, 49, 1), +k47: Has(w, 47, a4), +k48: Has(w, 48, a5), +k46: Has(w, 46, c), +k1: Has(w, 1, r), a: Alone(w, m, size, Con{3, Asks()}, 3, 1)) -> Quest(Ma.Put(0, Ma.K(3), Ma.K(1), Ma.Put(0, Ma.K(0), Ma.K(7), Ma.End())), w, m, size, vs, a4, a5, c, r):
  (+w1, a1) = a
  (+g, l) = a1
  quest.put(3, Ma.K(1), Ma.Put(0, Ma.K(0), Ma.K(7), Ma.End()), w, m, size, vs, a4, a5, c, r, 1, w1, {==}, g,
    quest.status(m, size, vs, a4, a5, c, r, w1, W.there(w, 0, 3, 1, w1, g), still(w, 3, 1, w1, 49, 1, g, {==}, k49), still(w, 3, 1, w1, 47, a4, g, {==}, k47), still(w, 3, 1, w1, 48, a5, g, {==}, k48), still(w, 3, 1, w1, 46, c, g, {==}, k46), still(w, 3, 1, w1, 1, r, g, {==}, k1),
      alone(w1, m, size, Asks(), 0n, 7, ro, like.in(w1, m, size, Asks(), 3, {==}, l), {==}, {==}, {==})))

def quest.asked(+m: Mm.Buffers, +size: Nat, +vs: Words(), +a4: U32, +a5: U32, +c: U32, +r: U32, +w: Mm.Buffers, +ro: Room(size), +k47: Has(w, 47, a4), +k48: Has(w, 48, a5), +k46: Has(w, 46, c), +k1: Has(w, 1, r), a: Alone(w, m, size, Con{49, Asks()}, 49, 1)) ->
  Quest(Ma.Put(0, Ma.K(49), Ma.K(1), Ma.Put(0, Ma.K(3), Ma.K(1), Ma.Put(0, Ma.K(0), Ma.K(7), Ma.End()))), w, m, size, vs, a4, a5, c, r):
  (+w1, a1) = a
  (+g, l) = a1
  quest.put(49, Ma.K(1), Ma.Put(0, Ma.K(3), Ma.K(1), Ma.Put(0, Ma.K(0), Ma.K(7), Ma.End())), w, m, size, vs, a4, a5, c, r, 1, w1, {==}, g,
    quest.module(m, size, vs, a4, a5, c, r, w1, ro, W.there(w, 0, 49, 1, w1, g), still(w, 49, 1, w1, 47, a4, g, {==}, k47), still(w, 49, 1, w1, 48, a5, g, {==}, k48), still(w, 49, 1, w1, 46, c, g, {==}, k46), still(w, 49, 1, w1, 1, r, g, {==}, k1),
      alone(w1, m, size, Asks(), 3n, 1, ro, like.in(w1, m, size, Asks(), 49, {==}, l), {==}, {==}, {==})))

def quest.kept(+m: Mm.Buffers, +size: Nat, +vs: Words(), +a4: U32, +a5: U32, +c: U32, +r: U32, +w: Mm.Buffers, +ro: Room(size), +k5: Has(w, 5, a5), +k47: Has(w, 47, a4), +k46: Has(w, 46, c), +k1: Has(w, 1, r), a: Alone(w, m, size, Con{48, Asks()}, 48, a5)) ->
  Quest(Ma.Put(0, Ma.K(48), Word0(5), Ma.Put(0, Ma.K(49), Ma.K(1), Ma.Put(0, Ma.K(3), Ma.K(1), Ma.Put(0, Ma.K(0), Ma.K(7), Ma.End())))), w, m, size, vs, a4, a5, c, r):
  (+w1, a1) = a
  (+g, l) = a1
  quest.put(48, Word0(5), Ma.Put(0, Ma.K(49), Ma.K(1), Ma.Put(0, Ma.K(3), Ma.K(1), Ma.Put(0, Ma.K(0), Ma.K(7), Ma.End()))), w, m, size, vs, a4, a5, c, r, a5, w1, word0(5, vs, w, a5, k5), g,
    quest.asked(m, size, vs, a4, a5, c, r, w1, ro, still(w, 48, a5, w1, 47, a4, g, {==}, k47), W.there(w, 0, 48, a5, w1, g), still(w, 48, a5, w1, 46, c, g, {==}, k46), still(w, 48, a5, w1, 1, r, g, {==}, k1),
      alone(w1, m, size, Asks(), 49n, 1, ro, like.in(w1, m, size, Asks(), 48, {==}, l), {==}, {==}, {==})))

def quest(+m: Mm.Buffers, +size: Nat, +vs: Words(), +a4: U32, +a5: U32, +c: U32, +r: U32, +w: Mm.Buffers, +ro: Room(size), +k4: Has(w, 4, a4), +k5: Has(w, 5, a5), +k46: Has(w, 46, c), +k1: Has(w, 1, r), a: Alone(w, m, size, Con{47, Asks()}, 47, a4)) -> Quest(Asking(), w, m, size, vs, a4, a5, c, r):
  (+w1, a1) = a
  (+g, l) = a1
  quest.put(47, Word0(4), Ma.Put(0, Ma.K(48), Word0(5), Ma.Put(0, Ma.K(49), Ma.K(1), Ma.Put(0, Ma.K(3), Ma.K(1), Ma.Put(0, Ma.K(0), Ma.K(7), Ma.End())))), w, m, size, vs, a4, a5, c, r, a4, w1, word0(4, vs, w, a4, k4), g,
    quest.kept(m, size, vs, a4, a5, c, r, w1, ro, still(w, 47, a4, w1, 5, a5, g, {==}, k5), W.there(w, 0, 47, a4, w1, g), still(w, 47, a4, w1, 46, c, g, {==}, k46), still(w, 47, a4, w1, 1, r, g, {==}, k1),
      alone(w1, m, size, Asks(), 48n, a5, ro, like.in(w1, m, size, Asks(), 47, {==}, l), {==}, {==}, {==})))

# w1 is w when Wait.end has run. c: the count before
def Ended(+w0: Mm.Buffers, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +ts: T.Touches()) -> Data:
  Sigma<&2, &2, Mm.Buffers, w1 => K.P2(Gt.Runs(G.Wait.end(), 0, 0, vs, w, vs, w1), Ends(w0, w1, m, size, ts))>

def Counted() -> Sh.Exp:
  Ma.Add(Word0(46), Ma.K(1))

def ended.put(+w: Mm.Buffers, +vs: Words(), +c: U32, +w1: Mm.Buffers, +w2: Mm.Buffers, k: Has(w, 46, c), g: {Me.Write(w, 0, 46, U32.add(c, 1)) == Some{w1} : Maybe<&2, Mm.Buffers>}, r: Gt.Runs(G.When(Test(), Asking()), 0, 0, vs, w1, vs, w2)) -> Gt.Runs(G.Wait.end(), 0, 0, vs, w, vs, w2):
  then.put(46, Counted(), G.When(Test(), Asking()), vs, w, U32.add(c, 1), w1, vs, w2, R.bin(Sh.Bin.add{}, Word0(46), Ma.K(1), vs, w, c, 1, U32.add(c, 1), word0(46, vs, w, c, k), {==}, {==}), g, r)

def ended.yes(+w0: Mm.Buffers, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +ts: T.Touches(), +c: U32, +s: U32, +r: U32, +wide: U32, +a4: U32, +a5: U32, +w1: Mm.Buffers, +g: {Me.Write(w, 0, 46, U32.add(c, 1)) == Some{w1} : Maybe<&2, Mm.Buffers>},
  +k0: Has(w0, 46, c), +kc: Has(w, 46, c), +m0: Has(m, 0, s), +mw: Has(m, 52, wide), +m4: Has(m, 4, a4), +m5: Has(m, 5, a5), +t: R.Is(Test(), vs, w1, Test.of(s, r, wide, U32.add(c, 1))), +e: {Is.asking(s, r, wide, U32.add(c, 1)) == True{} : Bool}, q: Quest(Asking(), w1, m, size, vs, a4, a5, U32.add(c, 1), r)) ->
  Ended(w0, w, m, size, vs, ts):
  (+w2, q1) = q
  (run, q2) = q1
  (l, q3) = q2
  (q4, q5) = q3
  (h0, h3) = q4
  (q6, q7) = q5
  (h49, q8) = q6
  (h47, h48) = q8
  (h46, h1) = q7
  +zero = Q.eq.of(s, 0, asks.status(U32.is_eq(s, 0), r, U32.and(wide, Me.Bit(U32.is_eq(U32.and(U32.add(c, 1), 7), 0))), e))
  (w2, (ended.put(w, vs, c, w1, w2, kc, g, Gt.take(Test(), Asking(), 0, 0, vs, w1, Test.of(s, r, wide, U32.add(c, 1)), vs, w2, t, e, run)), (c, (s, (r, (wide, (k0, (h46, (m0, (h1, (mw,
    (%Equal.sym(Bool, Is.asking(s, r, wide, U32.add(c, 1)), True{}, e) : Ends.if(_, w2, m, size, Con{46, Touches.left(ts, Asks())});
      (l, ((%zero : Has(m, 0, _); m0), (h0, (h3, (h49, (Equal.trans(MU(), Me.Read(w2, 0, 47), Some{a4}, Me.Read(m, 0, 4), h47, Equal.sym(MU(), Me.Read(m, 0, 4), Some{a4}, m4)), Equal.trans(MU(), Me.Read(w2, 0, 48), Some{a5}, Me.Read(m, 0, 5), h48, Equal.sym(MU(), Me.Read(m, 0, 5), Some{a5}, m5))))))))))))))))))))

def ended.if(b: Bool, +w0: Mm.Buffers, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +ts: T.Touches(), +c: U32, +s: U32, +r: U32, +wide: U32, +a4: U32, +a5: U32, +w1: Mm.Buffers, +ro: Room(size), +g: {Me.Write(w, 0, 46, U32.add(c, 1)) == Some{w1} : Maybe<&2, Mm.Buffers>},
  +k0: Has(w0, 46, c), +kc: Has(w, 46, c), +m0: Has(m, 0, s), +mw: Has(m, 52, wide), +m4: Has(m, 4, a4), +m5: Has(m, 5, a5), +t: R.Is(Test(), vs, w1, Test.of(s, r, wide, U32.add(c, 1))), +e: {Is.asking(s, r, wide, U32.add(c, 1)) == b : Bool},
  +l: Like(w1, m, size, Con{46, Touches.left(ts, Asks())}), +l2: Like(w1, m, size, Asks()), +h1: Has(w1, 1, r), +h4: Has(w1, 4, a4), +h5: Has(w1, 5, a5), +h49: Has(w1, 49, 0)) -> Ended(w0, w, m, size, vs, ts):
  match b:
    case True{}:
      ended.yes(w0, w, m, size, vs, ts, c, s, r, wide, a4, a5, w1, g, k0, kc, m0, mw, m4, m5, t, e, quest(m, size, vs, a4, a5, U32.add(c, 1), r, w1, ro, h4, h5, W.there(w, 0, 46, U32.add(c, 1), w1, g), h1, alone(w1, m, size, Asks(), 47n, a4, ro, l2, {==}, {==}, {==})))
    case False{}:
      (w1, (ended.put(w, vs, c, w1, w1, kc, g, Gt.leave(Test(), Asking(), 0, 0, vs, w1, Test.of(s, r, wide, U32.add(c, 1)), t, e)), (c, (s, (r, (wide, (k0, (W.there(w, 0, 46, U32.add(c, 1), w1, g), (m0, (h1, (mw,
        (%Equal.sym(Bool, Is.asking(s, r, wide, U32.add(c, 1)), False{}, e) : Ends.if(_, w1, m, size, Con{46, Touches.left(ts, Asks())}); (l, h49)))))))))))))

def shared(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +ts: T.Touches(), +i: U32, +x: U32, r: Room(size), l: Like(w, m, size, Touches.left(ts, Asks())), o: {Words.has(Asks(), i) == False{} : Bool}, h: Has(m, i, x)) -> Has(w, i, x):
  (f, _) = r
  like.read(w, m, size, Touches.left(ts, Asks()), i, x, N.fits.more(Nu.n30(), 2n, size, f), l, left.not(ts, Asks(), i, o), h)

def ended.go(+w0: Mm.Buffers, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +ts: T.Touches(), +c: U32, +s: U32, +r: U32, +wide: U32, +a4: U32, +a5: U32, +ro: Room(size), +l: Like(w, m, size, Touches.left(ts, Asks())), +k49: Has(w, 49, 0), +k0: Has(w0, 46, c), +kc: Has(w, 46, c), +ks: Has(m, 0, s), +kr: Has(w, 1, r), +kd: Has(m, 52, wide), +k4: Has(m, 4, a4), +k5: Has(m, 5, a5), g: W.Can(w, 0, 46, U32.add(c, 1))) -> Ended(w0, w, m, size, vs, ts):
  (+w1, +g1) = g
  +n = U32.add(c, 1)
  +h1 = still(w, 46, n, w1, 1, r, g1, {==}, kr)
  ended.if(Is.asking(s, r, wide, n), w0, w, m, size, vs, ts, c, s, r, wide, a4, a5, w1, ro, g1, k0, kc, ks, kd, k4, k5,
    test(vs, w1, s, r, wide, n, still(w, 46, n, w1, 0, s, g1, {==}, shared(w, m, size, ts, 0, s, ro, l, {==}, ks)), h1, still(w, 46, n, w1, 52, wide, g1, {==}, shared(w, m, size, ts, 52, wide, ro, l, {==}, kd)), W.there(w, 0, 46, n, w1, g1)), {==},
    alone.at(w, m, size, Touches.left(ts, Asks()), 46, n, w1, g1, l), like.in(w1, m, size, Asks(), 46, {==}, alone.at(w, m, size, Asks(), 46, n, w1, g1, like.left(w, m, size, ts, Asks(), l))),
    h1, still(w, 46, n, w1, 4, a4, g1, {==}, shared(w, m, size, ts, 4, a4, ro, l, {==}, k4)), still(w, 46, n, w1, 5, a5, g1, {==}, shared(w, m, size, ts, 5, a5, ro, l, {==}, k5)), still(w, 46, n, w1, 49, 0, g1, {==}, k49))

def ended.of(+w0: Mm.Buffers, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +ts: T.Touches(), +ro: Room(size), +l: Like(w, m, size, Touches.left(ts, Asks())), +k49: Has(w, 49, 0), k46: Keeps(w, 46, w0, 46), c: Sigma<&2, &2, U32, x => Has(w, 46, x)>,
  s: Sigma<&2, &2, U32, x => Has(m, 0, x)>, r: Sigma<&2, &2, U32, x => Has(w, 1, x)>, wide: Sigma<&2, &2, U32, x => Has(m, 52, x)>, a4: Sigma<&2, &2, U32, x => Has(m, 4, x)>, a5: Sigma<&2, &2, U32, x => Has(m, 5, x)>, w1: @+x: U32 -> W.Can(w, 0, 46, x)) -> Ended(w0, w, m, size, vs, ts):
  (+c0, +kc) = c
  (+s0, +ks) = s
  (+r0, +kr) = r
  (+d0, +kd) = wide
  (+x4, +k4) = a4
  (+x5, +k5) = a5
  ended.go(w0, w, m, size, vs, ts, c0, s0, r0, d0, x4, x5, ro, l, k49, Equal.trans(MU(), Me.Read(w0, 0, 46), Me.Read(w, 0, 46), Some{c0}, Equal.sym(MU(), Me.Read(w, 0, 46), Me.Read(w0, 0, 46), k46), kc), kc, ks, kr, kd, k4, k5, w1(U32.add(c0, 1)))

def ended(+w0: Mm.Buffers, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +ts: T.Touches(), +ro: Room(size), +l: Like(w, m, size, Touches.left(ts, Asks())), k49: Has(w, 49, 0), k46: Keeps(w, 46, w0, 46)) -> Ended(w0, w, m, size, vs, ts):
  +sw = size.of(w, m, size, Touches.left(ts, Asks()), l)
  +sm = size.m(w, m, size, Touches.left(ts, Asks()), l)
  ended.of(w0, w, m, size, vs, ts, ro, l, k49, k46, there(w, 46, room.in(w, 46n, size, ro, sw, {==}, {==}, {==})), there(m, 0, room.in(m, 0n, size, ro, sm, {==}, {==}, {==})), there(w, 1, room.in(w, 1n, size, ro, sw, {==}, {==}, {==})), there(m, 52, room.in(m, 52n, size, ro, sm, {==}, {==}, {==})),
    there(m, 4, room.in(m, 4n, size, ro, sm, {==}, {==}, {==})), there(m, 5, room.in(m, 5n, size, ro, sm, {==}, {==}, {==})), x => W.can(w, 0, 46, x, room.in(w, 46n, size, ro, sw, {==}, {==}, {==})))

# The whole shader
# ----------------

def Ended.code() -> Sh.Code:
  Sh.Code.if{Sh.Exp.lane{}, Ma.End(), Ma.Machine.save(), Ma.End()}

def Begin.code() -> Sh.Code:
  Sh.Code.if{Sh.Exp.lane{}, Ma.End(), Ma.Machine.resume(Word0(2)), Ma.End()}

def Closing(+vs: Words(), +w: Mm.Buffers) -> R.End():
  R.Run(Sh.Code.if{Sh.Exp.lane{}, Ma.End(), G.Seq(Ma.Machine.save(), G.Wait.end()), Ma.End()}, 0, 0, vs, w)

def last.id(y: R.End()) -> {R.Then(y, Ma.End(), 0, 0) == y : R.End()}:
  match y:
    case None{}:
      {==}
    case Some{Me.St{vs, w}}:
      {==}

def closing.if(y: R.End()) -> {R.Then(R.Then(y, G.Wait.end(), 0, 0), Ma.End(), 0, 0) == R.Then(R.Then(y, Ma.End(), 0, 0), G.Wait.end(), 0, 0) : R.End()}:
  match y:
    case None{}:
      {==}
    case Some{Me.St{+vs, +w}}:
      last.id(R.Run(G.Wait.end(), 0, 0, vs, w))

def closing(+vs: Words(), +w: Mm.Buffers) -> {Closing(vs, w) == R.Then(R.Run(Ended.code(), 0, 0, vs, w), G.Wait.end(), 0, 0) : R.End()}:
  closing.if(R.Run(Ma.Machine.save(), 0, 0, vs, w))

def whole.if(y: R.End()) -> {Me.St.then(y, vs => w => Closing(vs, w)) == R.Then(Me.St.then(y, vs => w => R.Run(Ended.code(), 0, 0, vs, w)), G.Wait.end(), 0, 0) : R.End()}:
  match y:
    case None{}:
      {==}
    case Some{Me.St{+vs, +w}}:
      closing(vs, w)

def Loops(+k: Nat, +vs: Words(), +w: Mm.Buffers) -> R.End():
  Lo.Loop.run(k, Ma.V(Ma.Run()), Ma.Turn(), 0, vs, w)

def Zeros() -> Words():
  S.Zeros(U32.to_nat(Ma.Vars.count()))

def opening(+w: Mm.Buffers, +w1: Mm.Buffers, r: Gt.Runs(G.Wait.start(), 0, 0, Zeros(), w, Zeros(), w1)) -> {R.Run(Sh.Code.if{Sh.Exp.lane{}, Ma.End(), G.Seq(G.Wait.start(), Ma.Machine.resume(Word0(2))), Ma.End()}, 0, 0, Zeros(), w) == R.Run(Begin.code(), 0, 0, Zeros(), w1) : R.End()}:
  Equal.cong(R.End(), R.End(), y => R.Then(R.Then(y, Ma.Machine.resume(Word0(2)), 0, 0), Ma.End(), 0, 0), R.Run(G.Wait.start(), 0, 0, Zeros(), w), Some{Me.St{Zeros(), w1}}, r)

# Wait.shader on w is the machine on w1, and then Wait.end
def whole(+k: Nat, +w: Mm.Buffers, +w1: Mm.Buffers, r: Gt.Runs(G.Wait.start(), 0, 0, Zeros(), w, Zeros(), w1)) -> {S.Shader.run(G.Wait.shader(), k, 0, w) == R.Then(S.Shader.run(Ma.Machine.shader(), k, 0, w1), G.Wait.end(), 0, 0) : R.End()}:
  +a = R.Run(Sh.Code.if{Sh.Exp.lane{}, Ma.End(), G.Seq(G.Wait.start(), Ma.Machine.resume(Word0(2))), Ma.End()}, 0, 0, Zeros(), w)
  +b = R.Run(Begin.code(), 0, 0, Zeros(), w1)
  Equal.trans(R.End(), Me.St.then(Me.St.then(a, vs => u => Loops(k, vs, u)), vs => u => Closing(vs, u)), Me.St.then(Me.St.then(b, vs => u => Loops(k, vs, u)), vs => u => Closing(vs, u)),
    R.Then(Me.St.then(Me.St.then(b, vs => u => Loops(k, vs, u)), vs => u => R.Run(Ended.code(), 0, 0, vs, u)), G.Wait.end(), 0, 0),
    Equal.cong(R.End(), R.End(), y => Me.St.then(Me.St.then(y, vs => u => Loops(k, vs, u)), vs => u => Closing(vs, u)), a, b, opening(w, w1, r)), whole.if(Me.St.then(b, vs => u => Loops(k, vs, u))))

def Parts(+k: Nat, +us: Words(), +m1: Mm.Buffers, +vs: Words(), +m2: Mm.Buffers, +m: Mm.Buffers) -> T.Touches():
  T.Both(T.Code.touches(Begin.code(), 0, 0, 0, Zeros(), m), T.Both(T.Loop.touches(k, Ma.V(Ma.Run()), Ma.Turn(), 0, us, m1), T.Code.touches(Ended.code(), 0, 0, 0, vs, m2)))

def touched(+k: Nat, +m: Mm.Buffers, +us: Words(), +m1: Mm.Buffers, +vs: Words(), +m2: Mm.Buffers, a: Gt.Runs(Begin.code(), 0, 0, Zeros(), m, us, m1), b: {Loops(k, us, m1) == Some{Me.St{vs, m2}} : R.End()}) -> {Touched(k, m) == Parts(k, us, m1, vs, m2, m) : T.Touches()}:
  %Equal.sym(R.End(), R.Run(Begin.code(), 0, 0, Zeros(), m), Some{Me.St{us, m1}}, a) :
    {T.Both(T.Code.touches(Begin.code(), 0, 0, 0, Zeros(), m), T.Both(T.After(_, ws => bs => T.Loop.touches(k, Ma.V(Ma.Run()), Ma.Turn(), 0, ws, bs)), T.After(Me.St.then(_, ws => bs => Loops(k, ws, bs)), ws => bs => T.Code.touches(Ended.code(), 0, 0, 0, ws, bs)))) == Parts(k, us, m1, vs, m2, m) : T.Touches()}
  %Equal.sym(R.End(), Loops(k, us, m1), Some{Me.St{vs, m2}}, b) :
    {T.Both(T.Code.touches(Begin.code(), 0, 0, 0, Zeros(), m), T.Both(T.Loop.touches(k, Ma.V(Ma.Run()), Ma.Turn(), 0, us, m1), T.After(_, ws => bs => T.Code.touches(Ended.code(), 0, 0, 0, ws, bs)))) == Parts(k, us, m1, vs, m2, m) : T.Touches()}
  {==}

def turn.known() -> Sc.Yes(Code.is_known(Ma.Turn())):
  {==}

def assoc.if(y: R.End(), +k: Nat) -> {Me.St.then(Me.St.then(y, vs => u => Loops(k, vs, u)), vs => u => R.Run(Ended.code(), 0, 0, vs, u)) == Me.St.then(y, us => cs => Me.St.then(Loops(k, us, cs), vs => u => R.Run(Ended.code(), 0, 0, vs, u))) : R.End()}:
  match y:
    case None{}:
      {==}
    case Some{Me.St{us, cs}}:
      {==}

def machine.of(+k: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +ws: Words(), +m2: Mm.Buffers, +us: Words(), +ma: Mm.Buffers, +vs: Words(), +mb: Mm.Buffers, +fits: Sc.Yes(N.fits(Nu.n32(), size)), +l: Like(w, m, size, Asks()), +a: Gt.Runs(Begin.code(), 0, 0, Zeros(), m, us, ma), +b: {Loops(k, us, ma) == Some{Me.St{vs, mb}} : R.End()},
  +c: Gt.Runs(Ended.code(), 0, 0, vs, mb, ws, m2), +e: {Touched(k, m) == Parts(k, us, ma, vs, mb, m) : T.Touches()}, fine: Sc.Yes(Touches.are_fine(Touched(k, m), Asks()))) -> Ran(S.Shader.run(Ma.Machine.shader(), k, 0, w), w, m2, size, Touches.left(Touched(k, m), Asks()), ws):
  +ta = T.Code.touches(Begin.code(), 0, 0, 0, Zeros(), m)
  +tl = T.Loop.touches(k, Ma.V(Ma.Run()), Ma.Turn(), 0, us, ma)
  +tc = T.Code.touches(Ended.code(), 0, 0, 0, vs, mb)
  +f2 = {(%e : Sc.Yes(Touches.are_fine(_, Asks())); fine) : Sc.Yes(Touches.are_fine(Parts(k, us, ma, vs, mb, m), Asks()))}
  %Equal.sym(T.Touches(), Touched(k, m), Parts(k, us, ma, vs, mb, m), e) : Ran(S.Shader.run(Ma.Machine.shader(), k, 0, w), w, m2, size, Touches.left(_, Asks()), ws)
  %Equal.sym(R.End(), Me.St.then(Me.St.then(R.Run(Begin.code(), 0, 0, Zeros(), w), vs => u => Loops(k, vs, u)), vs => u => R.Run(Ended.code(), 0, 0, vs, u)), Me.St.then(R.Run(Begin.code(), 0, 0, Zeros(), w), us => cs => Me.St.then(Loops(k, us, cs), vs => u => R.Run(Ended.code(), 0, 0, vs, u))), assoc.if(R.Run(Begin.code(), 0, 0, Zeros(), w), k)) :
    Ran(_, w, m2, size, Touches.left(Parts(k, us, ma, vs, mb, m), Asks()), ws)
  fol.then(ta, T.Both(tl, tc), R.Run(Begin.code(), 0, 0, Zeros(), w), us => cs => Me.St.then(Loops(k, us, cs), vs => u => R.Run(Ended.code(), 0, 0, vs, u)), w, ma, m2, size, Asks(), us, ws,
    code(Begin.code(), 0, 0, Zeros(), w, m, size, Asks(), us, ma, fits, {==}, l, a),
    w1 => l1 => fol.then(tl, tc, Loops(k, us, w1), vs => u => R.Run(Ended.code(), 0, 0, vs, u), w1, mb, m2, size, Touches.left(ta, Asks()), vs, ws, loop(k, Ma.V(Ma.Run()), Ma.Turn(), us, w1, ma, size, Touches.left(ta, Asks()), vs, mb, fits, {==}, turn.known(), l1, b),
      w2 => l2 => code(Ended.code(), 0, 0, vs, w2, mb, size, Touches.left(tl, Touches.left(ta, Asks())), ws, m2, fits, {==}, l2, c)))(f2)

# LEMMA: the machine does the same on w as on m
def machine(+k: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +ws: Words(), +m2: Mm.Buffers, +fits: Sc.Yes(N.fits(Nu.n32(), size)), +l: Like(w, m, size, Asks()), +fine: Sc.Yes(Touches.are_fine(Touched(k, m), Asks())), run: {S.Shader.run(Ma.Machine.shader(), k, 0, m) == Some{Me.St{ws, m2}} : R.End()}) ->
  Ran(S.Shader.run(Ma.Machine.shader(), k, 0, w), w, m2, size, Touches.left(Touched(k, m), Asks()), ws):
  C.ran(Ran(S.Shader.run(Ma.Machine.shader(), k, 0, w), w, m2, size, Touches.left(Touched(k, m), Asks()), ws), Me.St.then(R.Run(Begin.code(), 0, 0, Zeros(), m), vs => u => Loops(k, vs, u)), vs => u => R.Run(Ended.code(), 0, 0, vs, u), Me.St{ws, m2}, run, vs => mb => q => r =>
    C.ran(Ran(S.Shader.run(Ma.Machine.shader(), k, 0, w), w, m2, size, Touches.left(Touched(k, m), Asks()), ws), R.Run(Begin.code(), 0, 0, Zeros(), m), vs => u => Loops(k, vs, u), Me.St{vs, mb}, q, us => ma => +a => +b =>
      machine.of(k, w, m, size, ws, m2, us, ma, vs, mb, fits, l, a, b, r, touched(k, m, us, ma, vs, mb, a, b), fine)))

def Waited(+k: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +m2: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, w2 => K.P2({S.Shader.run(G.Wait.shader(), k, 0, w) == Some{Me.St{vs, w2}} : R.End()}, Ends(w, w2, m2, size, Touched(k, m)))>

def waited(+k: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +m2: Mm.Buffers, +w1: Mm.Buffers, +wb: Mm.Buffers, r: Gt.Runs(G.Wait.start(), 0, 0, Zeros(), w, Zeros(), w1), h: {S.Shader.run(Ma.Machine.shader(), k, 0, w1) == Some{Me.St{vs, wb}} : R.End()}, e: Ended(w, wb, m2, size, vs, Touched(k, m))) -> Waited(k, w, m, size, vs, m2):
  (+w2, e1) = e
  (g, e2) = e1
  (w2, (K.trans3(R.End(), S.Shader.run(G.Wait.shader(), k, 0, w), R.Then(S.Shader.run(Ma.Machine.shader(), k, 0, w1), G.Wait.end(), 0, 0), R.Run(G.Wait.end(), 0, 0, vs, wb), Some{Me.St{vs, w2}}, whole(k, w, w1, r),
    R.then(q => {q == R.Run(G.Wait.end(), 0, 0, vs, wb) : R.End()}, S.Shader.run(Ma.Machine.shader(), k, 0, w1), G.Wait.end(), 0, 0, vs, wb, h, {==}), g), e2))

def waited.of(+k: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +m2: Mm.Buffers, +w1: Mm.Buffers, +ro: Room(size), r: Gt.Runs(G.Wait.start(), 0, 0, Zeros(), w, Zeros(), w1), z: Has(w1, 49, 0), c: Keeps(w1, 46, w, 46), g: Ran(S.Shader.run(Ma.Machine.shader(), k, 0, w1), w1, m2, size, Touches.left(Touched(k, m), Asks()), vs)) -> Waited(k, w, m, size, vs, m2):
  (+wb, g1) = g
  (h, g2) = g1
  (l, o) = g2
  (_, o1) = o
  (o46, o2) = o1
  (_, o3) = o2
  (_, o4) = o3
  (o49, _) = o4
  waited(k, w, m, size, vs, m2, w1, wb, r, h, ended(w, wb, m2, size, vs, Touched(k, m), ro, l, Equal.trans(MU(), Me.Read(wb, 0, 49), Me.Read(w1, 0, 49), Some{0}, o49, z), Equal.trans(MU(), Me.Read(wb, 0, 46), Me.Read(w1, 0, 46), Me.Read(w, 0, 46), o46, c)))

def wait.of(+k: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: Words(), +m2: Mm.Buffers, +ro: Room(size), +fine: Sc.Yes(Touches.are_fine(Touched(k, m), Asks())), b: Begun(w, m, size, Zeros()), run: {S.Shader.run(Ma.Machine.shader(), k, 0, m) == Some{Me.St{vs, m2}} : R.End()}) -> Waited(k, w, m, size, vs, m2):
  (+w1, b1) = b
  (r, b2) = b1
  (l, b3) = b2
  (z, c) = b3
  waited.of(k, w, m, size, vs, m2, w1, ro, r, z, c, machine(k, w1, m, size, vs, m2, N.fits.more(Nu.n30(), 2n, size, K.p2.fst(Sc.Yes(N.fits(Nu.n30(), size)), {Nat.is_le(64n, size) == True{} : Bool}, ro)), l, fine, run))

# LEMMA B1: when a dispatch of the machine ends, and touches no word of the question but to write its request, one of Wait.shader ends with the same variables and like it
def wait(+k: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +a: Bool, +vs: List<&2, U32>, +m2: Mm.Buffers, +fits: Sc.Yes(N.fits(Nu.n30(), size)), +room: {Nat.is_le(64n, size) == True{} : Bool}, +start: Start(w, m, size, a),
  +fine: Sc.Yes(Touches.are_fine(Touched(k, m), Asks())), run: {S.Shader.run(Ma.Machine.shader(), k, 0, m) == Some{Me.St{vs, m2}} : R.End()}) ->
  Sigma<&2, &2, Mm.Buffers, w2 => K.P2({S.Shader.run(G.Wait.shader(), k, 0, w) == Some{Me.St{vs, w2}} : R.End()}, Ends(w, w2, m2, size, Touched(k, m)))>:
  wait.of(k, w, m, size, vs, m2, (fits, room), fine, begun(a, w, m, size, Zeros(), (fits, room), start), run)

# The other lanes
# ---------------

def idle(k: Nat, +n: U32, +w: Mm.Buffers) -> {Lo.Loop.run(k, Ma.V(Ma.Run()), Ma.Turn(), n, Zeros(), w) == Some{Me.St{Zeros(), w}} : R.End()}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      {==}

# LEMMA: each lane but the first one touches nothing in Wait.shader, as in the machine
def others(+k: Nat, +n: U32, +w: Mm.Buffers, +h: {U32.is_ne(n, 0) == True{} : Bool}) -> {S.Shader.run(G.Wait.shader(), k, n, w) == Some{Me.St{Zeros(), w}} : R.End()}:
  +a = G.Seq(G.Wait.start(), Ma.Machine.resume(Word0(2)))
  +c = G.Seq(Ma.Machine.save(), G.Wait.end())
  %Equal.sym(Bool, U32.is_ne(n, 0), True{}, h) :
    {Me.St.then(Me.St.then(Me.St.then(Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(Ma.End(), n, 0, 0, Zeros(), w), Me.Code.run(a, n, 0, 0, Zeros(), w)), us => cs => Me.Code.run(Ma.End(), n, 0, 0, us, cs)), vs => bs => Lo.Loop.run(k, Ma.V(Ma.Run()), Ma.Turn(), n, vs, bs)),
      vs => bs => Me.Code.run(Sh.Code.if{Sh.Exp.lane{}, Ma.End(), c, Ma.End()}, n, 0, 0, vs, bs)) == Some{Me.St{Zeros(), w}} : R.End()}
  %Equal.sym(R.End(), Lo.Loop.run(k, Ma.V(Ma.Run()), Ma.Turn(), n, Zeros(), w), Some{Me.St{Zeros(), w}}, idle(k, n, w)) : {Me.St.then(_, vs => bs => Me.Code.run(Sh.Code.if{Sh.Exp.lane{}, Ma.End(), c, Ma.End()}, n, 0, 0, vs, bs)) == Some{Me.St{Zeros(), w}} : R.End()}
  %Equal.sym(Bool, U32.is_ne(n, 0), True{}, h) : {Me.St.then(Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(Ma.End(), n, 0, 0, Zeros(), w), Me.Code.run(c, n, 0, 0, Zeros(), w)), us => cs => Me.Code.run(Ma.End(), n, 0, 0, us, cs)) == Some{Me.St{Zeros(), w}} : R.End()}
  {==}

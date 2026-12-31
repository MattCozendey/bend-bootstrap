import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./bulk_slide.bend as Bs
import ./lets.bend as L
import ./spares.bend as Sp
import ./together_writes.bend as Tw
import ./top.bend as Tp
import ./top_text.bend as Y
import ./writes.bend as Wr

# Top once more
# =============
#
# Top of ../group.bend writes two words and sets the variables of the last entry. Right after it, a second one changes nothing: neither a variable nor a word.

def Xs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# The same words again
# --------------------

def word.twice(d: Mm.Buffer, +i: U32, +x: Word(32n), +y: Word(32n)) -> {Mm.Buffer.with_word(Mm.Buffer.with_word(d, i, x), i, y) == Mm.Buffer.with_word(d, i, y) : Mm.Buffer}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      Equal.cong(Tr.Tree<Word(32n)>, Mm.Buffer, z => Mm.Buffer{n, z, cs}, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), ws, i, x), i, y), Tr.Tree.set(Word(32n), ws, i, y), Tw.twice(Word(32n), i, y, x, ws))

def put.same(q: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +b: U32, +i: U32, +x: Word(32n), +e: {Mm.Buffers.at(m, b) == q : Maybe<&2, Mm.Buffer>}) -> {Tw.Put(Tw.Put(m, b, i, x), b, i, x) == Tw.Put(m, b, i, x) : Mm.Buffers}:
  match q:
    case None{}:
      Equal.trans(Mm.Buffers, Tw.Put(Tw.Put(m, b, i, x), b, i, x), m, Tw.Put(m, b, i, x), Tw.puts.none(m, b, i, i, x, x, e), Equal.sym(Mm.Buffers, Tw.Put(m, b, i, x), m, Tw.put.none(m, b, i, x, e)))
    case Some{+d}:
      K.trans3(Mm.Buffers, Tw.Put(Tw.Put(m, b, i, x), b, i, x), Mm.Buffers.with(m, b, Mm.Buffer.with_word(Mm.Buffer.with_word(d, i, x), i, x)), Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, i, x)), Tw.Put(m, b, i, x), Tw.puts.one(m, b, i, i, x, x, d, e),
        Equal.cong(Mm.Buffer, Mm.Buffers, z => Mm.Buffers.with(m, b, z), Mm.Buffer.with_word(Mm.Buffer.with_word(d, i, x), i, x), Mm.Buffer.with_word(d, i, x), word.twice(d, i, x, x)), Equal.sym(Mm.Buffers, Tw.Put(m, b, i, x), Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, i, x)), Tw.put.some(m, b, i, x, d, e)))

def put.pick(z: Bool, +m: Mm.Buffers, +n: Mm.Buffers, +w: Mm.Buffers, h: {Bool.pick(Maybe<&2, Mm.Buffers>, z, Some{w}, None{}) == Some{n} : Maybe<&2, Mm.Buffers>}) -> {n == w : Mm.Buffers}:
  match z:
    case True{}:
      Equal.sym(Mm.Buffers, w, n, K.some.inj(Mm.Buffers, w, n, h))
    case False{}:
      K.none.some(Mm.Buffers, {n == w : Mm.Buffers}, n, h)

# a write is a Put
def put.of(q: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +n: Mm.Buffers, h: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, q, c => Me.Write.of(m, b, i, x, c)) == Some{n} : Maybe<&2, Mm.Buffers>}) -> {n == Tw.Put.at(q, m, b, i, Me.Word.of(x)) : Mm.Buffers}:
  match q:
    case None{}:
      K.none.some(Mm.Buffers, {n == m : Mm.Buffers}, n, h)
    case Some{+c}:
      put.pick(Me.Has(c, i), m, n, Mm.Buffers.with(m, b, Mm.Buffer.with_word(c, i, Me.Word.of(x))), h)

def Wrote(+m: Mm.Buffers, +i: U32, +x: U32, +n: Mm.Buffers) -> Data:
  {Me.Write(m, 1, i, x) == Some{n} : Maybe<&2, Mm.Buffers>}

def put(+m: Mm.Buffers, +i: U32, +x: U32, +n: Mm.Buffers, h: Wrote(m, i, x, n)) -> {n == Tw.Put(m, 1, i, Me.Word.of(x)) : Mm.Buffers}:
  put.of(Mm.Buffers.at(m, 1), m, 1, i, x, n, h)

# two words, and then the same two again
def both(+m: Mm.Buffers, +i: U32, +j: U32, +x: U32, +y: U32, +a: Mm.Buffers, +b: Mm.Buffers, +c: Mm.Buffers, +d: Mm.Buffers, +ne: {U32.is_eq(j, i) == False{} : Bool}, h1: Wrote(m, i, x, a), h2: Wrote(a, j, y, b), h3: Wrote(b, i, x, c), h4: Wrote(c, j, y, d)) -> {d == b : Mm.Buffers}:
  +p = Me.Word.of(x)
  +q = Me.Word.of(y)
  +e1 = put(m, i, x, a, h1)
  +e2 = put(a, j, y, b, h2)
  +e3 = put(b, i, x, c, h3)
  +e4 = put(c, j, y, d, h4)
  +t = Tw.Put(m, 1, j, q)
  +e5 = {Equal.trans(Mm.Buffers, b, Tw.Put(Tw.Put(m, 1, i, p), 1, j, q), Tw.Put(t, 1, i, p), Equal.trans(Mm.Buffers, b, Tw.Put(a, 1, j, q), Tw.Put(Tw.Put(m, 1, i, p), 1, j, q), e2, Equal.cong(Mm.Buffers, Mm.Buffers, z => Tw.Put(z, 1, j, q), a, Tw.Put(m, 1, i, p), e1)),
    Tw.swap.one(Mm.Buffers.at(m, 1), m, 1, i, j, p, q, {==}, ne)) : {b == Tw.Put(t, 1, i, p) : Mm.Buffers}}
  +e6 = {K.trans3(Mm.Buffers, c, Tw.Put(b, 1, i, p), Tw.Put(Tw.Put(t, 1, i, p), 1, i, p), b, e3, Equal.cong(Mm.Buffers, Mm.Buffers, z => Tw.Put(z, 1, i, p), b, Tw.Put(t, 1, i, p), e5),
    Equal.trans(Mm.Buffers, Tw.Put(Tw.Put(t, 1, i, p), 1, i, p), Tw.Put(t, 1, i, p), b, put.same(Mm.Buffers.at(t, 1), t, 1, i, p, {==}), Equal.sym(Mm.Buffers, b, Tw.Put(t, 1, i, p), e5))) : {c == b : Mm.Buffers}}
  K.trans3(Mm.Buffers, d, Tw.Put(c, 1, j, q), Tw.Put(Tw.Put(a, 1, j, q), 1, j, q), b, e4, Equal.cong(Mm.Buffers, Mm.Buffers, z => Tw.Put(z, 1, j, q), c, Tw.Put(a, 1, j, q), Equal.trans(Mm.Buffers, c, b, Tw.Put(a, 1, j, q), e6, e2)),
    Equal.trans(Mm.Buffers, Tw.Put(Tw.Put(a, 1, j, q), 1, j, q), Tw.Put(a, 1, j, q), b, put.same(Mm.Buffers.at(a, 1), a, 1, j, q, {==}), Equal.sym(Mm.Buffers, b, Tw.Put(a, 1, j, q), e2)))

# The same variables again
# ------------------------

def over.if(z: Bool, us: L.Sets(), +i: U32, +k: U32, +a: U32, +c: U32, +v: Xs(), +w: Xs(), +e: {U32.is_eq(i, k) == z : Bool}, +ih: {Me.With(U32, w, i, 0, a) == Me.With(U32, L.Puts(us, v), i, 0, a) : Xs()}) ->
    {Me.With(U32, Me.With(U32, w, k, 0, c), i, 0, a) == Me.With(U32, Me.With(U32, L.Puts(us, v), k, 0, c), i, 0, a) : Xs()}:
  match z:
    case True{}:
      %No.eq.of(i, k, e) : {Me.With(U32, Me.With(U32, w, _, 0, c), i, 0, a) == Me.With(U32, Me.With(U32, L.Puts(us, v), _, 0, c), i, 0, a) : Xs()}
      K.trans3(Xs(), Me.With(U32, Me.With(U32, w, i, 0, c), i, 0, a), Me.With(U32, w, i, 0, a), Me.With(U32, L.Puts(us, v), i, 0, a), Me.With(U32, Me.With(U32, L.Puts(us, v), i, 0, c), i, 0, a), Bs.with.twice(w, i, 0, c, a), ih,
        Equal.sym(Xs(), Me.With(U32, Me.With(U32, L.Puts(us, v), i, 0, c), i, 0, a), Me.With(U32, L.Puts(us, v), i, 0, a), Bs.with.twice(L.Puts(us, v), i, 0, c, a)))
    case False{}:
      +p = L.Puts(us, v)
      K.trans3(Xs(), Me.With(U32, Me.With(U32, w, k, 0, c), i, 0, a), Me.With(U32, Me.With(U32, w, i, 0, a), k, 0, c), Me.With(U32, Me.With(U32, p, i, 0, a), k, 0, c), Me.With(U32, Me.With(U32, p, k, 0, c), i, 0, a), Equal.sym(Xs(), Me.With(U32, Me.With(U32, w, i, 0, a), k, 0, c), Me.With(U32, Me.With(U32, w, k, 0, c), i, 0, a), Bs.with.comm(w, i, k, 0, a, c, e)),
        Equal.cong(Xs(), Xs(), q => Me.With(U32, q, k, 0, c), Me.With(U32, w, i, 0, a), Me.With(U32, p, i, 0, a), ih), Bs.with.comm(p, i, k, 0, a, c, e))

# what is set last counts
def over(us: L.Sets(), +i: U32, +a: U32, +c: U32, +v: Xs()) -> {Me.With(U32, L.Puts(us, Me.With(U32, v, i, 0, c)), i, 0, a) == Me.With(U32, L.Puts(us, v), i, 0, a) : Xs()}:
  match us:
    case Nil{}:
      Bs.with.twice(v, i, 0, c, a)
    case Con{L.Known{+k, +x}, +rest}:
      over.if(U32.is_eq(i, k), rest, i, k, a, x, v, L.Puts(rest, Me.With(U32, v, i, 0, c)), {==}, over(rest, i, a, c, v))

def puts.twice(us: L.Sets(), +v: Xs()) -> {L.Puts(us, L.Puts(us, v)) == L.Puts(us, v) : Xs()}:
  match us:
    case Nil{}:
      {==}
    case Con{L.Known{+i, +x}, +rest}:
      +p = L.Puts(rest, v)
      Equal.trans(Xs(), Me.With(U32, L.Puts(rest, Me.With(U32, p, i, 0, x)), i, 0, x), Me.With(U32, L.Puts(rest, p), i, 0, x), Me.With(U32, p, i, 0, x), over(rest, i, x, x, p), Equal.cong(Xs(), Xs(), q => Me.With(U32, q, i, 0, x), L.Puts(rest, p), p, puts.twice(rest, v)))

# What Top makes of a number, it makes of that one again
# ------------------------------------------------------

def Spec(+n: Nat, +sp: U32) -> U32:
  Me.Pick(Me.Bit(U32.is_ge(U32.from_nat(n), sp)), sp, 0)

def pick.same(z: Bool, +x: U32) -> {Me.Pick(Me.Bit(z), x, x) == x : U32}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def less.if(z: Bool, +m: U32, +x: U32, +e: {U32.is_lt(m, x) == z : Bool}) -> {Me.Pick(Me.Bit(U32.is_lt(m, Me.Pick(Me.Bit(z), m, x))), m, Me.Pick(Me.Bit(z), m, x)) == Me.Pick(Me.Bit(z), m, x) : U32}:
  match z:
    case True{}:
      pick.same(U32.is_lt(m, m), m)
    case False{}:
      %Equal.sym(Bool, U32.is_lt(m, x), False{}, e) : {Me.Pick(Me.Bit(_), m, x) == x : U32}
      {==}

def less(+n: Nat, +x: U32) -> {Y.Less(n, Y.Less(n, x)) == Y.Less(n, x) : U32}:
  less.if(U32.is_lt(U32.from_nat(n), x), U32.from_nat(n), x, {==})

def spec.if(z: Bool, +m: U32, +x: U32, +e: {U32.is_ge(m, x) == z : Bool}) -> {Me.Pick(Me.Bit(U32.is_ge(m, Me.Pick(Me.Bit(z), x, 0))), Me.Pick(Me.Bit(z), x, 0), 0) == Me.Pick(Me.Bit(z), x, 0) : U32}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_ge(m, x), True{}, e) : {Me.Pick(Me.Bit(_), x, 0) == x : U32}
      {==}
    case False{}:
      pick.same(U32.is_ge(m, 0), 0)

def spec(+n: Nat, +x: U32) -> {Spec(n, Spec(n, x)) == Spec(n, x) : U32}:
  spec.if(U32.is_ge(U32.from_nat(n), x), U32.from_nat(n), x, {==})

def bit.and(a: Bool, b: Bool) -> {Bool.and(Bool.and(a, b), b) == Bool.and(a, b) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def word.and(n: Nat, x: Word(n), y: Word(n)) -> {Word.and(n, Word.and(n, x, y), y) == Word.and(n, x, y) : Word(n)}:
  match n x y:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+a, +r} WCon{+b, +q}:
      %Equal.sym(Bool, Bool.and(Bool.and(a, b), b), Bool.and(a, b), bit.and(a, b)) : {WCon{_, Word.and(p, Word.and(p, r, q), q)} == WCon{Bool.and(a, b), Word.and(p, r, q)} : Word(1n+p)}
      %Equal.sym(Word(p), Word.and(p, Word.and(p, r, q), q), Word.and(p, r, q), word.and(p, r, q)) : {WCon{Bool.and(a, b), _} == WCon{Bool.and(a, b), Word.and(p, r, q)} : Word(1n+p)}
      {==}

def mask(x: U32, y: U32) -> {U32.and(U32.and(x, y), y) == U32.and(x, y) : U32}:
  match x y:
    case U32{+a} U32{+b}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, Word.and(32n, a, b), b), Word.and(32n, a, b), word.and(32n, a, b))

def Cut5(+rd: U32, +sp: U32, +rp: U32, +fc: U32, +ag: U32) -> V.Facts():
  [V.Fact{G.Phase(), A.Num{0}}, V.Fact{G.Watch(), A.Num{4294967295}}, V.Fact{G.Ready(), A.Num{rd}}, V.Fact{G.Spec(), A.Num{sp}}, V.Fact{G.Ripe(), A.Num{rp}}, V.Fact{G.Fc(), A.Num{fc}}, V.Fact{G.Aged(), A.Num{ag}}]

# what Top sets
def Us(+n: Nat, +q: Bool, +w: A.Val, +ph: A.Val, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32) -> V.Facts():
  Y.Watched(n, q, w, ph, Y.Cut(n, ag, fc, rp, sp, rd))

def us.same(+n: Nat, +w: A.Val, +ph: A.Val, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32) -> {Us(n, U32.is_eq(U32.from_nat(n), Y.Less(n, Y.Less(n, fc))), w, ph, Y.Less(n, ag), Y.Less(n, fc), Y.Less(n, rp), Spec(n, sp), U32.and(rd, Y.Mask(n))) == Us(n, U32.is_eq(U32.from_nat(n), Y.Less(n, fc)), w, ph, ag, fc, rp, sp, rd) : V.Facts()}:
  +q = U32.is_eq(U32.from_nat(n), Y.Less(n, fc))
  +cut = {Y.Cut(n, ag, fc, rp, sp, rd) : V.Facts()}
  %Equal.sym(U32, Y.Less(n, Y.Less(n, fc)), Y.Less(n, fc), less(n, fc)) : {Y.Watched(n, U32.is_eq(U32.from_nat(n), _), w, ph, Cut5(U32.and(U32.and(rd, Y.Mask(n)), Y.Mask(n)), Spec(n, Spec(n, sp)), Y.Less(n, Y.Less(n, rp)), _, Y.Less(n, Y.Less(n, ag)))) == Y.Watched(n, q, w, ph, cut) : V.Facts()}
  %Equal.sym(U32, Y.Less(n, Y.Less(n, ag)), Y.Less(n, ag), less(n, ag)) : {Y.Watched(n, q, w, ph, Cut5(U32.and(U32.and(rd, Y.Mask(n)), Y.Mask(n)), Spec(n, Spec(n, sp)), Y.Less(n, Y.Less(n, rp)), Y.Less(n, fc), _)) == Y.Watched(n, q, w, ph, cut) : V.Facts()}
  %Equal.sym(U32, Y.Less(n, Y.Less(n, rp)), Y.Less(n, rp), less(n, rp)) : {Y.Watched(n, q, w, ph, Cut5(U32.and(U32.and(rd, Y.Mask(n)), Y.Mask(n)), Spec(n, Spec(n, sp)), _, Y.Less(n, fc), Y.Less(n, ag))) == Y.Watched(n, q, w, ph, cut) : V.Facts()}
  %Equal.sym(U32, Spec(n, Spec(n, sp)), Spec(n, sp), spec(n, sp)) : {Y.Watched(n, q, w, ph, Cut5(U32.and(U32.and(rd, Y.Mask(n)), Y.Mask(n)), _, Y.Less(n, rp), Y.Less(n, fc), Y.Less(n, ag))) == Y.Watched(n, q, w, ph, cut) : V.Facts()}
  %Equal.sym(U32, U32.and(U32.and(rd, Y.Mask(n)), Y.Mask(n)), U32.and(rd, Y.Mask(n)), mask(rd, Y.Mask(n))) : {Y.Watched(n, q, w, ph, Cut5(_, Spec(n, sp), Y.Less(n, rp), Y.Less(n, fc), Y.Less(n, ag))) == Y.Watched(n, q, w, ph, cut) : V.Facts()}
  {==}

# The variables after it
# ----------------------

def facts(+links: Nat, +a: Nat, +s: U32, n: Nat, q: Bool, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +w: A.Val, +ph: A.Val, +vs: Xs(), +r: L.Room(vs), h: L.Has.all(V.Un(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs)) -> L.Has.all(V.Un(Y.Facts(s, n, me, md, Y.Less(n, ag), Y.Less(n, fc), Y.Less(n, rp), Spec(n, sp), U32.and(rd, Y.Mask(n))), Y.Areas(links, a)), L.Puts(V.Un(Us(n, q, w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs)):
  match n q h:
    case 0n +q Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, _}}}}}:
      L.looks(V.Un(Y.Facts(s, 0n, me, md, Y.Less(0n, ag), Y.Less(0n, fc), Y.Less(0n, rp), Spec(0n, sp), U32.and(rd, Y.Mask(0n))), Y.Areas(links, a)), V.Un(Us(0n, q, w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs, r, {==}, (h1, (h2, (h3, (h4, (h5, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))
    case 1n+(+k) True{} Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, _}}}}}:
      L.looks(V.Un(Y.Facts(s, 1n+k, me, md, Y.Less(1n+k, ag), Y.Less(1n+k, fc), Y.Less(1n+k, rp), Spec(1n+k, sp), U32.and(rd, Y.Mask(1n+k))), Y.Areas(links, a)), V.Un(Us(1n+k, True{}, w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs, r, {==}, (h1, (h2, (h3, (h4, (h5, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))
    case 1n+(+k) False{} Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, _}}}}}:
      L.looks(V.Un(Y.Facts(s, 1n+k, me, md, Y.Less(1n+k, ag), Y.Less(1n+k, fc), Y.Less(1n+k, rp), Spec(1n+k, sp), U32.and(rd, Y.Mask(1n+k))), Y.Areas(links, a)), V.Un(Us(1n+k, False{}, w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs, r, {==}, (h1, (h2, (h3, (h4, (h5, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))

# The run
# -------

def Next(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.put{_, _, _, d}:
      d
    case d:
      d

def Where(c: Sh.Code) -> Sh.Exp:
  match c:
    case Sh.Code.put{_, a, _, _}:
      a
    case _:
      Sh.Exp.k{0}

def What(c: Sh.Code) -> Sh.Exp:
  match c:
    case Sh.Code.put{_, _, e, _}:
      e
    case _:
      Sh.Exp.k{0}

def One() -> Sh.Code:
  Next(G.Top())

def Rest() -> Sh.Code:
  Next(One())

def top.is() -> {G.Top() == Sh.Code.put{1, Where(G.Top()), What(G.Top()), One()} : Sh.Code}:
  {==}

def one.is() -> {One() == Sh.Code.put{1, Where(One()), What(One()), Rest()} : Sh.Code}:
  {==}

# a write of the word q of the watched frames. x: the value
def Wrs(+links: Nat, +a: Nat, +s: U32, +q: U32, +x: U32, +bs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  Wrote(bs, A.Addr(Y.Areas(links, a), s, 2n, q), x, ds)

def addr(+u: Sh.Exp, +t: U32, +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +q: U32, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(Nil{}, vs, fs, ps, bs, rs, s), +h: {V.Sx(u, Nil{}, fs, ps, rs) == Some{v} : Maybe<&2, A.Val>}, +g: {V.Place(v, 1, rs) == Some{V.Spot{2n, q}} : Maybe<&2, V.Spot>}) -> V.Aimed(1, V.At(1, u, t, vs, bs), rs, s, V.Spot{2n, q}):
  V.at.place(V.Spot{2n, q}, 1, u, t, vs, bs, rs, s, v, R.base(Nil{}, vs, fs, ps, bs, rs, s, r, su), R.value(u, t, Nil{}, vs, fs, ps, bs, rs, s, v, r, fi, su, h), V.place(v, 1, rs, s, V.Spot{2n, q}, g))

def aimed(+m: Maybe<&2, U32>, +rs: A.Areas(), +s: U32, +q: U32, h: V.Aimed(1, m, rs, s, V.Spot{2n, q})) -> {m == Some{A.Addr(rs, s, 2n, q)} : Maybe<&2, U32>}:
  (_, (_, g)) = h
  g

def Steps(+links: Nat, +a: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +t: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, d => Sigma<&2, &2, Mm.Buffers, e => K.P2(Wrs(links, a, s, 0, U32.from_nat(n), bs, d), K.P2(Wrs(links, a, s, 1918, Y.Keeps(me, md), d, e), {T.Code(G.Top(), t, vs, bs) == T.Code(Rest(), t, vs, e) : End()}))>>

def second(+links: Nat, +a: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Xs(), +bs: Mm.Buffers, +d: Mm.Buffers, +hn: {Nat.is_lt(n, 9n) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs), +w1: Wrs(links, a, s, 0, U32.from_nat(n), bs, d), +run: {T.Code(G.Top(), t, vs, bs) == T.Code(One(), t, vs, d) : End()}, +al: V.All(Y.Words(n, U32.from_nat(n), o1, w, ph), Y.Areas(links, a), s, d), ca: Wr.Can(d, 1, A.Addr(Y.Areas(links, a), s, 2n, 1918), Y.Keeps(me, md))) -> Steps(links, a, s, n, me, md, ag, fc, rp, sp, rd, t, vs, bs):
  match ca:
    case Tuple{+e, +w2}:
      +su = {(ha, ({==}, (V.known(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), vs, G.Base(), A.Num{s}, Y.Areas(links, a), ha, {==}), al))) : R.Sure(Nil{}, vs, Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Words(n, U32.from_nat(n), o1, w, ph), d, Y.Areas(links, a), s)}
      +go = R.aim(1, Where(One()), What(One()), Rest(), t, Nil{}, vs, d, e, Y.Areas(links, a), s, 2n, 1918, A.Num{Y.Keeps(me, md)}, {==}, aimed(V.At(1, Where(One()), t, vs, d), Y.Areas(links, a), s, 1918, addr(Where(One()), t, vs, Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Words(n, U32.from_nat(n), o1, w, ph), d, Y.Areas(links, a), s, 1918, A.Wrd{2n, 1918}, r, fi, su, {==}, {==})), R.value(What(One()), t, Nil{}, vs, Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Words(n, U32.from_nat(n), o1, w, ph), d, Y.Areas(links, a), s, A.Num{Y.Keeps(me, md)}, r, fi, su, {==}), w2)
      (d, (e, (w1, (w2, Equal.trans(End(), T.Code(G.Top(), t, vs, bs), T.Code(One(), t, vs, d), T.Code(Rest(), t, vs, e), run, go)))))

def there(+ps: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +q: U32, +o: U32, +x: U32, +al: V.All(ps, rs, s, bs), +f: {V.Find(ps, 2n, q) == Some{A.Num{o}} : Maybe<&2, A.Val>}) -> Wr.Can(bs, A.Buf(rs, 2n), A.Addr(rs, s, 2n, q), x):
  R.can(bs, A.Buf(rs, 2n), A.Addr(rs, s, 2n, q), o, x, K.p2.fst({Me.Read(bs, A.Buf(rs, 2n), A.Addr(rs, s, 2n, q)) == Some{o} : Maybe<&2, U32>}, {A.Has(rs, 2n, q) == True{} : Bool}, V.find(ps, 2n, q, A.Num{o}, rs, s, bs, al, f)))

def shift(k: Nat, h: {Nat.is_lt(k, 8n) == True{} : Bool}) -> {U32.is_eq(U32.add(2, U32.shln(U32.from_nat(k), 1n)), 0) == False{} : Bool}:
  match k h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n+(+p) h:
      K.lt.zero({U32.is_eq(U32.add(2, U32.shln(U32.from_nat(8n+p), 1n)), 0) == False{} : Bool}, p, h)

def lasts(n: Nat, +w: A.Val, +ph: A.Val, +o0: U32, +o1: U32, +x: U32, +hn: {Nat.is_lt(n, 9n) == True{} : Bool}) -> {V.Upd(Y.Words(n, o0, o1, w, ph), 2n, 0, A.Num{x}) == Y.Words(n, x, o1, w, ph) : V.Cells()}:
  match n:
    case 0n:
      {==}
    case 1n+(+k):
      %Equal.sym(Bool, U32.is_eq(U32.add(2, U32.shln(U32.from_nat(k), 1n)), 0), False{}, shift(k, hn)) : {Con{V.Cell{0n, G.Reg.base(), A.Ptr{2n, 1920}}, Con{V.Cell{2n, 0, A.Num{x}}, Con{V.Cell{2n, 1918, A.Num{o1}}, [V.Cell{2n, U32.add(2, U32.shln(U32.from_nat(k), 1n)), Bool.pick(A.Val, _, A.Num{x}, w)}, V.Cell{1n, U32.add(65, U32.shln(U32.from_nat(k), 1n)), ph}]}}} == Y.Words(1n+k, x, o1, w, ph) : V.Cells()}
      {==}

def first(+links: Nat, +a: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Xs(), +bs: Mm.Buffers, +hn: {Nat.is_lt(n, 9n) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs), +al: V.All(Y.Words(n, o0, o1, w, ph), Y.Areas(links, a), s, bs), ca: Wr.Can(bs, 1, A.Addr(Y.Areas(links, a), s, 2n, 0), U32.from_nat(n))) -> Steps(links, a, s, n, me, md, ag, fc, rp, sp, rd, t, vs, bs):
  match ca:
    case Tuple{+d, +w1}:
      +su = {(ha, ({==}, (V.known(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), vs, G.Base(), A.Num{s}, Y.Areas(links, a), ha, {==}), al))) : R.Sure(Nil{}, vs, Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Words(n, o0, o1, w, ph), bs, Y.Areas(links, a), s)}
      +go = R.aim(1, Where(G.Top()), What(G.Top()), One(), t, Nil{}, vs, bs, d, Y.Areas(links, a), s, 2n, 0, A.Num{U32.from_nat(n)}, {==}, aimed(V.At(1, Where(G.Top()), t, vs, bs), Y.Areas(links, a), s, 0, addr(Where(G.Top()), t, vs, Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Words(n, o0, o1, w, ph), bs, Y.Areas(links, a), s, 0, A.Wrd{2n, 0}, r, fi, su, {==}, {==})), R.value(What(G.Top()), t, Nil{}, vs, Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Words(n, o0, o1, w, ph), bs, Y.Areas(links, a), s, A.Num{U32.from_nat(n)}, r, fi, su, {==}), w1)
      +al1 = {(%lasts(n, w, ph, o0, o1, U32.from_nat(n), hn) : V.All(_, Y.Areas(links, a), s, d); R.upd(Y.Words(n, o0, o1, w, ph), 2n, 0, A.Num{U32.from_nat(n)}, Y.Areas(links, a), s, bs, d, fi, {==}, w1, al)) : V.All(Y.Words(n, U32.from_nat(n), o1, w, ph), Y.Areas(links, a), s, d)}
      second(links, a, s, n, me, md, ag, fc, rp, sp, rd, o1, w, ph, t, vs, bs, d, hn, fi, r, ha, w1, go, al1, there(Y.Words(n, U32.from_nat(n), o1, w, ph), Y.Areas(links, a), s, d, 1918, o1, Y.Keeps(me, md), al1, {==}))

def steps(+links: Nat, +a: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Xs(), +bs: Mm.Buffers, +hn: {Nat.is_lt(n, 9n) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs), +al: V.All(Y.Words(n, o0, o1, w, ph), Y.Areas(links, a), s, bs)) -> Steps(links, a, s, n, me, md, ag, fc, rp, sp, rd, t, vs, bs):
  first(links, a, s, n, me, md, ag, fc, rp, sp, rd, o0, o1, w, ph, t, vs, bs, hn, fi, r, ha, al, there(Y.Words(n, o0, o1, w, ph), Y.Areas(links, a), s, bs, 0, o0, U32.from_nat(n), al, {==}))

def rest.stays(+t: U32, +vs: Xs(), +e: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, h: {T.Code(Rest(), t, vs, e) == Some{Me.St{ws, cs}} : End()}) -> {cs == e : Mm.Buffers}:
  Sp.quiet(Rest(), {==})(t)(vs)(e)(ws)(cs)(h)

def not.no(z: Bool, h: {Bool.not(z) == True{} : Bool}) -> {z == False{} : Bool}:
  match z:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def apart(+links: Nat, +a: Nat, +s: U32, +fi: A.Areas.fine(Y.Areas(links, a))) -> {U32.is_eq(A.Addr(Y.Areas(links, a), s, 2n, 1918), A.Addr(Y.Areas(links, a), s, 2n, 0)) == False{} : Bool}:
  not.no(U32.is_eq(A.Addr(Y.Areas(links, a), s, 2n, 1918), A.Addr(Y.Areas(links, a), s, 2n, 0)), R.apart(Y.Areas(links, a), s, 2n, 0, 2n, 1918, fi, {==}, {==}, {==}))

# the second run is as the first one. ws: its variables
def again.of(+links: Nat, +a: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +t: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ys: Xs(), +ws: Xs(), +es: Mm.Buffers, +fi: A.Areas.fine(Y.Areas(links, a)), +r1: {T.Code(G.Top(), t, vs, bs) == Some{Me.St{ys, cs}} : End()}, +r2: {T.Code(G.Top(), t, ys, cs) == Some{Me.St{ws, es}} : End()},
    g: Steps(links, a, s, n, me, md, ag, fc, rp, sp, rd, t, vs, bs), h: Steps(links, a, s, n, me, md, ag, fc, rp, sp, rd, t, ys, cs)) -> {es == cs : Mm.Buffers}:
  match g h:
    case Tuple{+d1, Tuple{+e1, Tuple{+w1, Tuple{+w2, +go1}}}} Tuple{+d2, Tuple{+e2, Tuple{+w3, Tuple{+w4, +go2}}}}:
      +q1 = rest.stays(t, vs, e1, ys, cs, Equal.trans(End(), T.Code(Rest(), t, vs, e1), T.Code(G.Top(), t, vs, bs), Some{Me.St{ys, cs}}, Equal.sym(End(), T.Code(G.Top(), t, vs, bs), T.Code(Rest(), t, vs, e1), go1), r1))
      +q2 = rest.stays(t, ys, e2, ws, es, Equal.trans(End(), T.Code(Rest(), t, ys, e2), T.Code(G.Top(), t, ys, cs), Some{Me.St{ws, es}}, Equal.sym(End(), T.Code(G.Top(), t, ys, cs), T.Code(Rest(), t, ys, e2), go2), r2))
      Equal.trans(Mm.Buffers, es, e2, cs, q2, both(bs, A.Addr(Y.Areas(links, a), s, 2n, 0), A.Addr(Y.Areas(links, a), s, 2n, 1918), U32.from_nat(n), Y.Keeps(me, md), d1, cs, d2, e2, apart(links, a, s, fi), w1, (%Equal.sym(Mm.Buffers, cs, e1, q1) : Wrs(links, a, s, 1918, Y.Keeps(me, md), d1, _); w2), w3, w4))

def last(+links: Nat, +a: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Xs(), +cs: Mm.Buffers, +hn: {Nat.is_lt(n, 9n) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(links, a)), +ys: Xs(), +ey: {L.Puts(V.Un(Us(n, U32.is_eq(U32.from_nat(n), Y.Less(n, fc)), w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs) == ys : Xs()}, x: R.Ends(T.Code(G.Top(), t, ys, cs), Y.Topped(n, me, md, Y.Less(n, ag), Y.Less(n, fc), Y.Less(n, rp), Spec(n, sp), U32.and(rd, Y.Mask(n)), w, ph), ys, Y.Facts(s, n, me, md, Y.Less(n, ag), Y.Less(n, fc), Y.Less(n, rp), Spec(n, sp), U32.and(rd, Y.Mask(n))), cs, Y.Areas(links, a), s, 2, 0)) ->
    Sigma<&2, &2, Mm.Buffers, es => {T.Code(G.Top(), t, ys, cs) == Some{Me.St{ys, es}} : End()}>:
  match x:
    case Tuple{+es, Tuple{+go, _}}:
      +us = V.Un(Us(n, U32.is_eq(U32.from_nat(n), Y.Less(n, fc)), w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a))
      +same = {(%us.same(n, w, ph, ag, fc, rp, sp, rd) : {T.Code(G.Top(), t, ys, cs) == Some{Me.St{L.Puts(V.Un(_, Y.Areas(links, a)), ys), es}} : End()}; go) : {T.Code(G.Top(), t, ys, cs) == Some{Me.St{L.Puts(us, ys), es}} : End()}}
      +e2 = {(%ey : {L.Puts(us, _) == _ : Xs()}; puts.twice(us, vs)) : {L.Puts(us, ys) == ys : Xs()}}
      (es, (%e2 : {T.Code(G.Top(), t, ys, cs) == Some{Me.St{_, es}} : End()}; same))

def close(+links: Nat, +a: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +hn: {Nat.is_lt(n, 9n) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs), +al: V.All(Y.Words(n, o0, o1, w, ph), Y.Areas(links, a), s, bs), +ys: Xs(), +ey: {L.Puts(V.Un(Us(n, U32.is_eq(U32.from_nat(n), Y.Less(n, fc)), w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs) == ys : Xs()}, +r1: {T.Code(G.Top(), t, vs, bs) == Some{Me.St{ys, cs}} : End()}, +ry: L.Room(ys),
    +hy: L.Has.all(V.Un(Y.Facts(s, n, me, md, Y.Less(n, ag), Y.Less(n, fc), Y.Less(n, rp), Spec(n, sp), U32.and(rd, Y.Mask(n))), Y.Areas(links, a)), ys), +ac: V.All(Y.Words(n, U32.from_nat(n), Y.Keeps(me, md), w, ph), Y.Areas(links, a), s, cs), x: Sigma<&2, &2, Mm.Buffers, es => {T.Code(G.Top(), t, ys, cs) == Some{Me.St{ys, es}} : End()}>) -> {T.Code(G.Top(), t, ys, cs) == Some{Me.St{ys, cs}} : End()}:
  match x:
    case Tuple{+es, +r2}:
      %again.of(links, a, s, n, me, md, ag, fc, rp, sp, rd, t, vs, bs, cs, ys, ys, es, fi, r1, r2, steps(links, a, s, n, me, md, ag, fc, rp, sp, rd, o0, o1, w, ph, t, vs, bs, hn, fi, r, ha, al), steps(links, a, s, n, me, md, Y.Less(n, ag), Y.Less(n, fc), Y.Less(n, rp), Spec(n, sp), U32.and(rd, Y.Mask(n)), U32.from_nat(n), Y.Keeps(me, md), w, ph, t, ys, cs, hn, fi, ry, hy, ac)) : {T.Code(G.Top(), t, ys, cs) == Some{Me.St{ys, _}} : End()}
      r2

# LEMMA. x: what ./top.bend says of the first run. After it Top changes nothing
def again(+links: Nat, +a: Nat, +s: U32, +n: Nat, +me: U32, +md: U32, +ag: U32, +fc: U32, +rp: U32, +sp: U32, +rd: U32, +o0: U32, +o1: U32, +w: A.Val, +ph: A.Val, +t: U32, +vs: Xs(), +bs: Mm.Buffers, +hn: {Nat.is_lt(n, 9n) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(links, a)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, n, me, md, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs), +al: V.All(Y.Words(n, o0, o1, w, ph), Y.Areas(links, a), s, bs), +ys: Xs(), +cs: Mm.Buffers, +ey: {L.Puts(V.Un(Us(n, U32.is_eq(U32.from_nat(n), Y.Less(n, fc)), w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a)), vs) == ys : Xs()}, +ac: V.All(Y.Words(n, U32.from_nat(n), Y.Keeps(me, md), w, ph), Y.Areas(links, a), s, cs), +r1: {T.Code(G.Top(), t, vs, bs) == Some{Me.St{ys, cs}} : End()}) ->
    {T.Code(G.Top(), t, ys, cs) == Some{Me.St{ys, cs}} : End()}:
  +us = V.Un(Us(n, U32.is_eq(U32.from_nat(n), Y.Less(n, fc)), w, ph, ag, fc, rp, sp, rd), Y.Areas(links, a))
  +ry = {(%ey : L.Room(_); L.room.puts(us, vs, r)) : L.Room(ys)}
  +hy = {(%ey : L.Has.all(V.Un(Y.Facts(s, n, me, md, Y.Less(n, ag), Y.Less(n, fc), Y.Less(n, rp), Spec(n, sp), U32.and(rd, Y.Mask(n))), Y.Areas(links, a)), _); facts(links, a, s, n, U32.is_eq(U32.from_nat(n), Y.Less(n, fc)), me, md, ag, fc, rp, sp, rd, w, ph, vs, r, ha)) : L.Has.all(V.Un(Y.Facts(s, n, me, md, Y.Less(n, ag), Y.Less(n, fc), Y.Less(n, rp), Spec(n, sp), U32.and(rd, Y.Mask(n))), Y.Areas(links, a)), ys)}
  close(links, a, s, n, me, md, ag, fc, rp, sp, rd, o0, o1, w, ph, t, vs, bs, cs, hn, fi, r, ha, al, ys, ey, r1, ry, hy, ac, last(links, a, s, n, me, md, ag, fc, rp, sp, rd, w, ph, t, vs, cs, hn, fi, ys, ey,
    Tp.tops()(ys)(cs)(links)(a)(t)(s)(n)(me)(md)(Y.Less(n, ag))(Y.Less(n, fc))(Y.Less(n, rp))(Spec(n, sp))(U32.and(rd, Y.Mask(n)))(U32.from_nat(n))(Y.Keeps(me, md))(w)(ph)(2)(0)(hn)(fi)(ry)(hy)(ac)(Sp.misses(Y.Words(n, U32.from_nat(n), Y.Keeps(me, md), w, ph), Y.Areas(links, a), s))))

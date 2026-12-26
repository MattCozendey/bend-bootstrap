import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/word.bend as W
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/access.bend as A
import ../../Core/proofs/array.bend as Ar
import ../../Core/proofs/places.bend as P
import ../../Core/proofs/top_nums.bend as Tn
import ../../Core/proofs/eval_store.bend as Es
import ../../Core/proofs/conv_table.bend as Ct
import ../protocol.bend as Pr
import ./turns.bend as L
import ./bytewise.bend as R
import ./tokens.bend as Nu
import ../reader.bend as J
import ./table.bend as T

# ../reader.bend reads the book
# =============================
#
# law_reader is Law.Reader of it.

def Items() -> Data:
  List<&2, Bk.Item>

def Numbers() -> Data:
  List<&2, U32>

# Numbers and their items
# -----------------------

# N is the number of the next new part. The number u is of a part that is there
def Old(N: Nat, u: U32) -> Data:
  {Nat.is_lt(U32.to_nat(u), N) == True{} : Bool}

def Olds(N: Nat, ns: Numbers()) -> Data:
  match ns:
    case Nil{}:
      Unit
    case Con{u, ns}:
      Ar.Both<Old(N, u), Olds(N, ns)>

# d is 23, but a checker counts up to 2^d when it knows that
def Small(d: Nat, u: U32) -> Data:
  Old(P.Pow(d), u)

def Fits(d: Nat, n: Nat) -> Data:
  {Nat.is_lt(n, P.Pow(d)) == True{} : Bool}

def pow_fits(+d: Nat, +ed: {23n == d : Nat}) -> {N.fits(32n, P.Pow(d)) == True{} : Bool}:
  Tn.pow_fits(d, (%ed : {Nat.is_le(_, 24n) == True{} : Bool}; {==} : {Nat.is_le(d, 24n) == True{} : Bool}))

def room_u(+d: Nat, +ed: {23n == d : Nat}) -> {J.ROOM() == U.U(P.Pow(d)) : U32}:
  +shifted = {(%ed : {J.ROOM() == U32.shln(U.U(1n), _) : U32}; {==}) : {J.ROOM() == U32.shln(U.U(1n), d) : U32}}
  %Equal.sym(Nat, P.Pow(d), Q.times2(d, 1n), Tn.pow_times(d)) : {J.ROOM() == U.U(_) : U32}
  Equal.trans(U32, J.ROOM(), U32.shln(U.U(1n), d), U.U(Q.times2(d, 1n)), shifted, Q.u32.shl(d, 1n))

def room(+d: Nat, +ed: {23n == d : Nat}) -> {U32.to_nat(J.ROOM()) == P.Pow(d) : Nat}:
  Equal.trans(Nat, U32.to_nat(J.ROOM()), U32.to_nat(U.U(P.Pow(d))), P.Pow(d),
    Equal.cong(U32, Nat, u => U32.to_nat(u), J.ROOM(), U.U(P.Pow(d)), room_u(d, ed)), Ix.to.from(P.Pow(d), pow_fits(d, ed)))

def fits(+d: Nat, +ed: {23n == d : Nat}, +n: Nat, h: Fits(d, n)) -> {N.fits(32n, n) == True{} : Bool}:
  N.fits.le(32n, n, P.Pow(d), K.lt.weak(n, P.Pow(d), h), pow_fits(d, ed))

# the U32 of a small n counts to n
def nat_is(+d: Nat, +ed: {23n == d : Nat}, +n: Nat, h: Fits(d, n)) -> {U32.to_nat(U.U(n)) == n : Nat}:
  Ix.to.from(n, fits(d, ed, n, h))

def olds_up(ns: Numbers(), +N: Nat, o: Olds(N, ns)) -> Olds(1n+N, ns):
  match ns o:
    case Nil{} o:
      o
    case Con{u, ns} Ar.Both{a, b}:
      Ar.Both{K.lt.succ(U32.to_nat(u), N, a), olds_up(ns, N, b)}

def olds_tail(ps: Numbers(), -ns: Numbers(), -N: Nat, o: Olds(N, List.append(&2, U32, ps, ns))) -> Olds(N, ns):
  match ps o:
    case Nil{} o:
      o
    case Con{_, ps} Ar.Both{_, b}:
      olds_tail(ps, ns, N, b)

def olds_head(ps: Numbers(), -ns: Numbers(), -N: Nat, o: Olds(N, List.append(&2, U32, ps, ns))) -> Olds(N, ps):
  match ps o:
    case Nil{} o:
      Unit{}
    case Con{_, ps} Ar.Both{a, b}:
      Ar.Both{a, olds_head(ps, ns, N, b)}

def Put(N: Nat, x: Bk.Item, t: J.Table) -> J.Table:
  J.Table.put(12n, U.U(N), x, t)

def far(+d: Nat, +ed: {23n == d : Nat}, +u: U32, h: Small(d, u), f: {N.fits(32n, U32.to_nat(u)) == True{} : Bool}) -> {U32.shrn(u, 24n) == 0 : U32}:
  %Equal.sym(Nat, 23n, d, ed) : {U32.shrn(u, 1n+_) == 0 : U32}
  T.far(d, u, h, f)

def apart_if(+d: Nat, +ed: {23n == d : Nat}, b: Bool, +N: Nat, +j: U32, h: Fits(d, N), +o: Old(N, j), +e: {T.Same(12n, U.U(N), j) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +hn = h
      +hj = K.lt.le.lt(U32.to_nat(j), N, P.Pow(d), o, K.lt.weak(N, P.Pow(d), hn))
      +i = U.U(N)
      +ei = nat_is(d, ed, N, hn)
      +same = T.same(12n, i, j,
        Equal.trans(U32, U32.shrn(i, 24n), 0, U32.shrn(j, 24n),
          far(d, ed, i, (%Equal.sym(Nat, U32.to_nat(i), N, ei) : Fits(d, _); hn : Small(d, i)), A.fits.u32(i)),
          Equal.sym(U32, U32.shrn(j, 24n), 0, far(d, ed, j, hj, A.fits.u32(j)))), e)
      Ar.no({True{} == False{} : Bool},
        Equal.trans(Bool, False{}, Nat.is_eq(N, N), True{},
          Equal.sym(Bool, Nat.is_eq(N, N), False{}, K.lt.ne(N, N, (%ei : {Nat.is_lt(_, N) == True{} : Bool}; %Equal.sym(U32, i, j, same) : {Nat.is_lt(U32.to_nat(_), N) == True{} : Bool}; o : {Nat.is_lt(N, N) == True{} : Bool}))),
          K.eq.refl(N)))

# an old number keeps its item
def keep(+d: Nat, +ed: {23n == d : Nat}, +N: Nat, +j: U32, +x: Bk.Item, +t: J.Table, h: Fits(d, N), o: Old(N, j)) -> {J.Table.get(12n, j, Put(N, x, t)) == J.Table.get(12n, j, t) : Bk.Item}:
  T.get_other(12n, U.U(N), j, x, t, apart_if(d, ed, T.Same(12n, U.U(N), j), N, j, h, o, {==}))

def items_keep(+d: Nat, +ed: {23n == d : Nat}, ns: Numbers(), +N: Nat, +x: Bk.Item, +t: J.Table, +base: Items(), +h: Fits(d, N), o: Olds(N, ns)) -> {J.Table.items(ns, Put(N, x, t), base) == J.Table.items(ns, t, base) : Items()}:
  match ns o:
    case Nil{} _:
      {==}
    case Con{+u, +ns} Ar.Both{a, b}:
      %Equal.sym(Bk.Item, J.Table.get(12n, u, Put(N, x, t)), J.Table.get(12n, u, t), keep(d, ed, N, u, x, t, h, a)) : {Con{_, J.Table.items(ns, Put(N, x, t), base)} == Con{J.Table.get(12n, u, t), J.Table.items(ns, t, base)} : Items()}
      Equal.cong(Items(), Items(), l => Con{J.Table.get(12n, u, t), l}, J.Table.items(ns, Put(N, x, t), base), J.Table.items(ns, t, base), items_keep(d, ed, ns, N, x, t, base, h, b))

def items_app(ps: Numbers(), +ns: Numbers(), +t: J.Table, +base: Items()) -> {J.Table.items(List.append(&2, U32, ps, ns), t, base) == K.app(Bk.Item, J.Table.items(ps, t, Nil{}), J.Table.items(ns, t, base)) : Items()}:
  match ps:
    case Nil{}:
      {==}
    case Con{+u, +ps}:
      Equal.cong(Items(), Items(), l => Con{J.Table.get(12n, u, t), l}, J.Table.items(List.append(&2, U32, ps, ns), t, base), K.app(Bk.Item, J.Table.items(ps, t, Nil{}), J.Table.items(ns, t, base)), items_app(ps, ns, t, base))

# Rows
# ----

def TagOf(u: U32) -> Word(8n):
  match u:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, _}}}}}}}}}}}}}}}}}:
      WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}

def LowOf(u: U32) -> Word(8n):
  match u:
    case U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, _}}}}}}}}}:
      WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}

def tag_of(tag: Word(8n), w: Word(8n)) -> {TagOf(J.Token.key(tag, w)) == tag : Word(8n)}:
  match tag w:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WNil{}}}}}}}}} WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}:
      W.or.zero(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}})

def low_of(tag: Word(8n), w: Word(8n)) -> {LowOf(J.Token.key(tag, w)) == w : Word(8n)}:
  match tag w:
    case WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}:
      {==}

def key_tag(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), e: {J.Token.key(a, b) == J.Token.key(c, d) : U32}) -> {a == c : Word(8n)}:
  T.across(Word(8n), a, TagOf(J.Token.key(a, b)), TagOf(J.Token.key(c, d)), c, tag_of(a, b), Equal.cong(U32, Word(8n), u => TagOf(u), J.Token.key(a, b), J.Token.key(c, d), e), tag_of(c, d))

def key_low(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), e: {J.Token.key(a, b) == J.Token.key(c, d) : U32}) -> {b == d : Word(8n)}:
  T.across(Word(8n), b, LowOf(J.Token.key(a, b)), LowOf(J.Token.key(c, d)), d, low_of(a, b), Equal.cong(U32, Word(8n), u => LowOf(u), J.Token.key(a, b), J.Token.key(c, d), e), low_of(c, d))

type Four<-k: U32, -a: U32, -b: U32, -c: U32, -k2: U32, -a2: U32, -b2: U32, -c2: U32> is Data:
  Four{ek: {k == k2 : U32}, ea: {a == a2 : U32}, eb: {b == b2 : U32}, ec: {c == c2 : U32}}

# a row that is found has the four numbers
def four(+k2: U32, +a2: U32, +b2: U32, +c2: U32, -next: U32, +k: U32, +a: U32, +b: U32, +c: U32, +e: {J.Row.is(J.Row{k2, a2, b2, c2, next}, k, a, b, c) == True{} : Bool}) -> Four<k, a, b, c, k2, a2, b2, c2>:
  +x = U32.or(U32.xor(k, k2), U32.xor(a, a2))
  +y = U32.or(U32.xor(b, b2), U32.xor(c, c2))
  +l = Ct.u_or_l(x, y, e)
  +r = Ct.u_or_r(x, y, e)
  Four{
    Ct.u_xor(k, k2, Ct.u_or_l(U32.xor(k, k2), U32.xor(a, a2), l)), Ct.u_xor(a, a2, Ct.u_or_r(U32.xor(k, k2), U32.xor(a, a2), l)),
    Ct.u_xor(b, b2, Ct.u_or_l(U32.xor(b, b2), U32.xor(c, c2), r)), Ct.u_xor(c, c2, Ct.u_or_r(U32.xor(b, b2), U32.xor(c, c2), r))}

def Parts(tag: Word(8n)) -> Nat:
  J.Tag.parts(Word.to_nat(8n, tag))

# the n parts a, b and c, the last one first
def Shape(n: Nat, a: U32, b: U32, c: U32) -> Numbers():
  match n:
    case 1n:
      [a]
    case 2n:
      [b, a]
    case 3n:
      [c, b, a]
    case _:
      Nil{}

def Step(st: Items(), tag: Word(8n), w: Word(8n)) -> Maybe<List<&2, Bk.Item>>:
  Bk.Book.read.step(Some{st}, tag, w)

def Zero() -> J.Row:
  J.Row{0, 0, 0, 0, 0}

def IsZero(r: J.Row) -> Data:
  {r == Zero() : J.Row}

# How the rows and the table came to be: from the start, each part with its row, one after the other
type Hist<-d: Nat, -tr: Ar.Tree<J.Row>, -t: J.Table, -N: Nat> is Data:
  Hist.start{tr1: Ar.Tree<J.Row>, z: Ar.All<J.Row, IsZero, tr1>, f: P.Full(J.Row, d, tr), e1: {tr == tr1 : Ar.Tree<J.Row>}, et: {t == J.Table.start() : J.Table}, en: {N == 33n : Nat}}
  Hist.more{tr0: Ar.Tree<J.Row>, t0: J.Table, N0: Nat, tag: Word(8n), w: Word(8n), a: U32, b: U32, c: U32, next: U32, x: Bk.Item, h: Hist<d, tr0, t0, N0>, small: Fits(d, N0),
    o: Olds(N0, Shape(Parts(tag), a, b, c)), made: {Step(J.Table.items(Shape(Parts(tag), a, b, c), t0, Nil{}), tag, w) == Some{Con{x, Nil{}}} : Maybe<List<&2, Bk.Item>>},
    er: {tr == P.With(J.Row, tr0, U.U(N0), J.Row{J.Token.key(tag, w), a, b, c, next}) : Ar.Tree<J.Row>}, et: {t == Put(N0, x, t0) : J.Table}, en: {N == 1n+N0 : Nat}}

def full(+d: Nat, +ed: {23n == d : Nat}, -tr: Ar.Tree<J.Row>, -t: J.Table, -N: Nat, h: Hist<d, tr, t, N>) -> P.Full(J.Row, d, tr):
  match h:
    case Hist.start{_, _, f, _, _, _}:
      f
    case Hist.more{+tr0, +t0, +N0, tag, w, a, b, c, next, x, h, _, _, _, er, _, _}:
      %Equal.sym(Ar.Tree<J.Row>, tr, P.With(J.Row, tr0, U.U(N0), J.Row{J.Token.key(tag, w), a, b, c, next}), er) : P.Full(J.Row, d, _)
      P.with_full(J.Row, d, tr0, U.U(N0), J.Row{J.Token.key(tag, w), a, b, c, next}, full(d, ed, tr0, t0, N0, h))

def begun(+d: Nat, +ed: {23n == d : Nat}, -tr: Ar.Tree<J.Row>, -t: J.Table, -N: Nat, h: Hist<d, tr, t, N>) -> {Nat.is_le(33n, N) == True{} : Bool}:
  match h:
    case Hist.start{_, _, _, _, _, en}:
      %Equal.sym(Nat, N, 33n, en) : {Nat.is_le(33n, _) == True{} : Bool}
      {==}
    case Hist.more{tr0, t0, +N0, _, _, _, _, _, _, _, h, _, _, _, _, _, en}:
      %Equal.sym(Nat, N, 1n+N0, en) : {Nat.is_le(33n, _) == True{} : Bool}
      K.le.succ(33n, N0, begun(d, ed, tr0, t0, N0, h))

# the first numbers keep their items
def fixed(+d: Nat, +ed: {23n == d : Nat}, -tr: Ar.Tree<J.Row>, -t: J.Table, -N: Nat, h: Hist<d, tr, t, N>, +j: U32, +o: Old(33n, j)) -> {J.Table.get(12n, j, t) == J.Table.get(12n, j, J.Table.start()) : Bk.Item}:
  match h:
    case Hist.start{_, _, _, _, et, _}:
      Equal.cong(J.Table, Bk.Item, u => J.Table.get(12n, j, u), t, J.Table.start(), et)
    case Hist.more{tr0, +t0, +N0, _, _, _, _, _, _, +x, +h, small, _, _, _, et, _}:
      %Equal.sym(J.Table, t, Put(N0, x, t0), et) : {J.Table.get(12n, j, _) == J.Table.get(12n, j, J.Table.start()) : Bk.Item}
      Equal.trans(Bk.Item, J.Table.get(12n, j, Put(N0, x, t0)), J.Table.get(12n, j, t0), J.Table.get(12n, j, J.Table.start()),
        keep(d, ed, N0, j, x, t0, small, K.lt.le.lt(U32.to_nat(j), 33n, N0, o, begun(d, ed, tr0, t0, N0, h))), fixed(d, ed, tr0, t0, N0, h, j, o))

# the item of i is what the token makes of the items of the parts ps
type Hit<-t: J.Table, -N: Nat, -i: U32, -tag: Word(8n), -w: Word(8n), -ps: Numbers()> is Data:
  Hit{g: {Nat.is_le(33n, U32.to_nat(i)) == True{} : Bool}, oi: Old(N, i), o: Olds(N, ps), made: {Step(J.Table.items(ps, t, Nil{}), tag, w) == Some{Con{J.Table.get(12n, i, t), Nil{}}} : Maybe<List<&2, Bk.Item>>}}

def hit_up(+d: Nat, +ed: {23n == d : Nat}, -t: J.Table, +t0: J.Table, +N0: Nat, +x: Bk.Item, +i: U32, +tag: Word(8n), +w: Word(8n), +ps: Numbers(), +small: Fits(d, N0), m: Hit<t0, N0, i, tag, w, ps>) -> Hit<Put(N0, x, t0), 1n+N0, i, tag, w, ps>:
  match m:
    case Hit{g, +oi, +o, made}:
      Hit{g, K.lt.succ(U32.to_nat(i), N0, oi), olds_up(ps, N0, o),
        (%Equal.sym(Items(), J.Table.items(ps, Put(N0, x, t0), Nil{}), J.Table.items(ps, t0, Nil{}), items_keep(d, ed, ps, N0, x, t0, Nil{}, small, o)) : {Step(_, tag, w) == Some{Con{J.Table.get(12n, i, Put(N0, x, t0)), Nil{}}} : Maybe<List<&2, Bk.Item>>};
         %Equal.sym(Bk.Item, J.Table.get(12n, i, Put(N0, x, t0)), J.Table.get(12n, i, t0), keep(d, ed, N0, i, x, t0, small, oi)) : {Step(J.Table.items(ps, t0, Nil{}), tag, w) == Some{Con{_, Nil{}}} : Maybe<List<&2, Bk.Item>>};
         made : {Step(J.Table.items(ps, Put(N0, x, t0), Nil{}), tag, w) == Some{Con{J.Table.get(12n, i, Put(N0, x, t0)), Nil{}}} : Maybe<List<&2, Bk.Item>>})}

# the new part
def hit_new(+d: Nat, +ed: {23n == d : Nat}, +t0: J.Table, +N0: Nat, +x: Bk.Item, +tag: Word(8n), +w: Word(8n), +ps: Numbers(), g: {Nat.is_le(33n, N0) == True{} : Bool}, +small: Fits(d, N0), +o: Olds(N0, ps), made: {Step(J.Table.items(ps, t0, Nil{}), tag, w) == Some{Con{x, Nil{}}} : Maybe<List<&2, Bk.Item>>}) ->
  Hit<Put(N0, x, t0), 1n+N0, U.U(N0), tag, w, ps>:
  +e = Equal.sym(Nat, U32.to_nat(U.U(N0)), N0, nat_is(d, ed, N0, small))
  Hit{(%e : {Nat.is_le(33n, _) == True{} : Bool}; g : {Nat.is_le(33n, U32.to_nat(U.U(N0))) == True{} : Bool}), (%e : {Nat.is_lt(_, 1n+N0) == True{} : Bool}; K.le.lt(N0, 1n+N0, K.le.refl(1n+N0)) : Old(1n+N0, U.U(N0))), olds_up(ps, N0, o),
    (%Equal.sym(Items(), J.Table.items(ps, Put(N0, x, t0), Nil{}), J.Table.items(ps, t0, Nil{}), items_keep(d, ed, ps, N0, x, t0, Nil{}, small, o)) : {Step(_, tag, w) == Some{Con{J.Table.get(12n, U.U(N0), Put(N0, x, t0)), Nil{}}} : Maybe<List<&2, Bk.Item>>};
     %Equal.sym(Bk.Item, J.Table.get(12n, U.U(N0), Put(N0, x, t0)), x, T.get_same(12n, U.U(N0), x, t0)) : {Step(J.Table.items(ps, t0, Nil{}), tag, w) == Some{Con{_, Nil{}}} : Maybe<List<&2, Bk.Item>>};
     made : {Step(J.Table.items(ps, Put(N0, x, t0), Nil{}), tag, w) == Some{Con{J.Table.get(12n, U.U(N0), Put(N0, x, t0)), Nil{}}} : Maybe<List<&2, Bk.Item>>})}

# the token looks for its row: the parts are the ones of the row
def hit_four(-t: J.Table, -N: Nat, -i: U32, +tag0: Word(8n), +w0: Word(8n), +a0: U32, +b0: U32, +c0: U32, +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32, m: Hit<t, N, i, tag0, w0, Shape(Parts(tag0), a0, b0, c0)>,
  f: Four<J.Token.key(tag, w), a, b, c, J.Token.key(tag0, w0), a0, b0, c0>) -> Hit<t, N, i, tag, w, Shape(Parts(tag), a, b, c)>:
  match f:
    case Four{+ek, ea, eb, ec}:
      %Equal.sym(U32, a, a0, ea) : Hit<t, N, i, tag, w, Shape(Parts(tag), _, b, c)>
      %Equal.sym(U32, b, b0, eb) : Hit<t, N, i, tag, w, Shape(Parts(tag), a0, _, c)>
      %Equal.sym(U32, c, c0, ec) : Hit<t, N, i, tag, w, Shape(Parts(tag), a0, b0, _)>
      %Equal.sym(Word(8n), tag, tag0, key_tag(tag, w, tag0, w0, ek)) : Hit<t, N, i, _, w, Shape(Parts(_), a0, b0, c0)>
      %Equal.sym(Word(8n), w, w0, key_low(tag, w, tag0, w0, ek)) : Hit<t, N, i, tag0, _, Shape(Parts(tag0), a0, b0, c0)>
      m

def Found(tr: Ar.Tree<J.Row>, i: U32, tag: Word(8n), w: Word(8n), a: U32, b: U32, c: U32) -> Data:
  {J.Row.is(P.At(J.Row, tr, i), J.Token.key(tag, w), a, b, c) == True{} : Bool}

# a token with parts has no row of zeros
def zeros_no(-G: Type, +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32, some: {Nat.is_eq(Parts(tag), 0n) == False{} : Bool}, f: Four<J.Token.key(tag, w), a, b, c, 0, 0, 0, 0>) -> G:
  match f:
    case Four{ek, _, _, _}:
      Ar.no(G, Equal.trans(Bool, False{}, Nat.is_eq(Parts(tag), 0n), True{}, Equal.sym(Bool, Nat.is_eq(Parts(tag), 0n), False{}, some),
        Equal.cong(Word(8n), Bool, u => Nat.is_eq(Parts(u), 0n), tag, Word.zero(8n), key_tag(tag, w, Word.zero(8n), Word.zero(8n), ek))))

def lookup_more(+d: Nat, +ed: {23n == d : Nat}, b: Bool, +tr0: Ar.Tree<J.Row>, +t0: J.Table, +N0: Nat, +tag0: Word(8n), +w0: Word(8n), +a0: U32, +b0: U32, +c0: U32, +next: U32, +x: Bk.Item, +h: Hist<d, tr0, t0, N0>, +small: Fits(d, N0),
  o: Olds(N0, Shape(Parts(tag0), a0, b0, c0)), made: {Step(J.Table.items(Shape(Parts(tag0), a0, b0, c0), t0, Nil{}), tag0, w0) == Some{Con{x, Nil{}}} : Maybe<List<&2, Bk.Item>>},
  +i: U32, +hi: Small(d, i), +tag: Word(8n), +w: Word(8n), +a: U32, +b2: U32, +c: U32, +e: {Nat.is_eq(N0, U32.to_nat(i)) == b : Bool},
  hit: Found(P.With(J.Row, tr0, U.U(N0), J.Row{J.Token.key(tag0, w0), a0, b0, c0, next}), i, tag, w, a, b2, c), ih: @q: Found(tr0, i, tag, w, a, b2, c) -> Hit<t0, N0, i, tag, w, Shape(Parts(tag), a, b2, c)>) ->
  Hit<Put(N0, x, t0), 1n+N0, i, tag, w, Shape(Parts(tag), a, b2, c)>:
  match b:
    case True{}:
      +row = {J.Row{J.Token.key(tag0, w0), a0, b0, c0, next} : J.Row}
      +ei = Equal.trans(U32, U.U(N0), U.U(U32.to_nat(i)), i, Equal.cong(Nat, U32, n => U.U(n), N0, U32.to_nat(i), K.eq.nat(N0, U32.to_nat(i), e)), Es.from_to(i))
      hit_four(Put(N0, x, t0), 1n+N0, i, tag0, w0, a0, b0, c0, tag, w, a, b2, c,
        (%ei : Hit<Put(N0, x, t0), 1n+N0, _, tag0, w0, Shape(Parts(tag0), a0, b0, c0)>; hit_new(d, ed, t0, N0, x, tag0, w0, Shape(Parts(tag0), a0, b0, c0), begun(d, ed, tr0, t0, N0, h), small, o, made) : Hit<Put(N0, x, t0), 1n+N0, i, tag0, w0, Shape(Parts(tag0), a0, b0, c0)>),
        four(J.Token.key(tag0, w0), a0, b0, c0, next, J.Token.key(tag, w), a, b2, c,
          (%P.with_same(J.Row, tr0, U.U(N0), row) : {J.Row.is(_, J.Token.key(tag, w), a, b2, c) == True{} : Bool};
           %Equal.sym(U32, U.U(N0), i, ei) : {J.Row.is(P.At(J.Row, P.With(J.Row, tr0, U.U(N0), row), _), J.Token.key(tag, w), a, b2, c) == True{} : Bool};
           hit : {J.Row.is(row, J.Token.key(tag, w), a, b2, c) == True{} : Bool})))
    case False{}:
      +row = {J.Row{J.Token.key(tag0, w0), a0, b0, c0, next} : J.Row}
      +n = U32.to_nat(i)
      hit_up(d, ed, t0, t0, N0, x, i, tag, w, Shape(Parts(tag), a, b2, c), small, ih(
        (%Es.from_to(i) : Found(tr0, _, tag, w, a, b2, c);
         %P.with_other(J.Row, d, tr0, N0, n, row, full(d, ed, tr0, t0, N0, h), pow_fits(d, ed), small, hi, e) : {J.Row.is(_, J.Token.key(tag, w), a, b2, c) == True{} : Bool};
         %Equal.sym(U32, U.U(n), i, Es.from_to(i)) : Found(P.With(J.Row, tr0, U.U(N0), row), _, tag, w, a, b2, c);
         hit : Found(tr0, i, tag, w, a, b2, c))))

# a row that is found is the row of an old part, and the part is what the token makes
def lookup(+d: Nat, +ed: {23n == d : Nat}, -tr: Ar.Tree<J.Row>, -t: J.Table, -N: Nat, h: Hist<d, tr, t, N>, +i: U32, +hi: Small(d, i), +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32, +some: {Nat.is_eq(Parts(tag), 0n) == False{} : Bool}, hit: Found(tr, i, tag, w, a, b, c)) ->
  Hit<t, N, i, tag, w, Shape(Parts(tag), a, b, c)>:
  match h:
    case Hist.start{+tr1, z, _, +e1, _, _}:
      zeros_no(Hit<t, N, i, tag, w, Shape(Parts(tag), a, b, c)>, tag, w, a, b, c, some, four(0, 0, 0, 0, 0, J.Token.key(tag, w), a, b, c,
        (%P.at_all(J.Row, IsZero, tr1, i, z) : {J.Row.is(_, J.Token.key(tag, w), a, b, c) == True{} : Bool}; %e1 : {J.Row.is(P.At(J.Row, _, i), J.Token.key(tag, w), a, b, c) == True{} : Bool}; hit : {J.Row.is(Zero(), J.Token.key(tag, w), a, b, c) == True{} : Bool})))
    case Hist.more{+tr0, +t0, +N0, +tag0, +w0, +a0, +b0, +c0, +next, +x, +h, small, o, made, +er, et, en}:
      %Equal.sym(J.Table, t, Put(N0, x, t0), et) : Hit<_, N, i, tag, w, Shape(Parts(tag), a, b, c)>
      %Equal.sym(Nat, N, 1n+N0, en) : Hit<Put(N0, x, t0), _, i, tag, w, Shape(Parts(tag), a, b, c)>
      lookup_more(d, ed, Nat.is_eq(N0, U32.to_nat(i)), tr0, t0, N0, tag0, w0, a0, b0, c0, next, x, h, small, o, made, i, hi, tag, w, a, b, c, {==},
        (%er : Found(_, i, tag, w, a, b, c); hit : Found(P.With(J.Row, tr0, U.U(N0), J.Row{J.Token.key(tag0, w0), a0, b0, c0, next}), i, tag, w, a, b, c)),
        q => lookup(d, ed, tr0, t0, N0, h, i, hi, tag, w, a, b, c, some, q))

def zero_hit(-t: J.Table, -N: Nat, -tag: Word(8n), -w: Word(8n), -ps: Numbers(), -G: Type, m: Hit<t, N, 0, tag, w, ps>) -> G:
  match m:
    case Hit{g, _, _, _}:
      Ar.no(G, g)

# no part has the number 0
def lookup_zero(+d: Nat, +ed: {23n == d : Nat}, -tr: Ar.Tree<J.Row>, -t: J.Table, -N: Nat, -G: Type, h: Hist<d, tr, t, N>, +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32, +some: {Nat.is_eq(Parts(tag), 0n) == False{} : Bool}, hit: Found(tr, 0, tag, w, a, b, c)) -> G:
  zero_hit(t, N, tag, w, Shape(Parts(tag), a, b, c), G, lookup(d, ed, tr, t, N, h, 0, P.pow_pos(d), tag, w, a, b, c, some, hit))

# A step
# ------

def NextSmall(d: Nat, r: J.Row) -> Data:
  match r:
    case J.Row{_, _, _, _, next}:
      Small(d, next)

# the rows, the finder and the table, when N is the number of the next new part
type Kept<-d: Nat, -tr: Ar.Tree<J.Row>, -hd: Ar.Tree<U32>, -t: J.Table, -N: Nat> is Data:
  Kept{h: Hist<d, tr, t, N>, nx: Ar.All<J.Row, r => NextSmall(d, r), tr>, sm: Ar.All<U32, u => Small(d, u), hd>, le: {Nat.is_le(N, P.Pow(d)) == True{} : Bool}}

def kept_hist(-d: Nat, -tr: Ar.Tree<J.Row>, -hd: Ar.Tree<U32>, -t: J.Table, -N: Nat, k: Kept<d, tr, hd, t, N>) -> Hist<d, tr, t, N>:
  match k:
    case Kept{h, _, _, _}:
      h

def kept_next(-d: Nat, -tr: Ar.Tree<J.Row>, -hd: Ar.Tree<U32>, -t: J.Table, -N: Nat, k: Kept<d, tr, hd, t, N>) -> Ar.All<J.Row, r => NextSmall(d, r), tr>:
  match k:
    case Kept{_, nx, _, _}:
      nx

def kept_heads(-d: Nat, -tr: Ar.Tree<J.Row>, -hd: Ar.Tree<U32>, -t: J.Table, -N: Nat, k: Kept<d, tr, hd, t, N>) -> Ar.All<U32, u => Small(d, u), hd>:
  match k:
    case Kept{_, _, sm, _}:
      sm

def kept_le(-d: Nat, -tr: Ar.Tree<J.Row>, -hd: Ar.Tree<U32>, -t: J.Table, -N: Nat, k: Kept<d, tr, hd, t, N>) -> {Nat.is_le(N, P.Pow(d)) == True{} : Bool}:
  match k:
    case Kept{_, _, _, le}:
      le

def both_l(-A: Data, -B: Data, x: Ar.Both<A, B>) -> A:
  match x:
    case Ar.Both{a, _}:
      a

def both_r(-A: Data, -B: Data, x: Ar.Both<A, B>) -> B:
  match x:
    case Ar.Both{_, b}:
      b

def S(tr: Ar.Tree<J.Row>, hd: Ar.Tree<U32>, N: Nat, t: J.Table, ns: Numbers(), base: Items()) -> J.State:
  J.State{Ar.arr(J.Row, tr), Ar.arr(U32, hd), U.U(N), t, ns, base}

# the state s is as far as the stack x of Bk.Book.read
type Ends<-s: J.State, -x: Maybe<List<&2, Bk.Item>>> is Data:
  Ends.state{d: Nat, ed: {23n == d : Nat}, tr: Ar.Tree<J.Row>, hd: Ar.Tree<U32>, N: Nat, t: J.Table, ns: Numbers(), base: Items(), k: Kept<d, tr, hd, t, N>, o: Olds(N, ns), es: {s == S(tr, hd, N, t, ns, base) : J.State}, ex: {x == Some{J.Table.items(ns, t, base)} : Maybe<List<&2, Bk.Item>>}}
  Ends.plain{es: {s == J.State.plain{x} : J.State}}

def slow_end(r: Maybe<List<&2, Bk.Item>>, +d: Nat, +ed: {23n == d : Nat}, +tr: Ar.Tree<J.Row>, +hd: Ar.Tree<U32>, +N: Nat, +t: J.Table, k: Kept<d, tr, hd, t, N>) -> Ends<J.Slow.end(r, Ar.arr(J.Row, tr), Ar.arr(U32, hd), U.U(N), t), r>:
  match r:
    case Some{+b}:
      Ends.state{d, ed, tr, hd, N, t, Nil{}, b, k, Unit{}, {==}, {==}}
    case None{}:
      Ends.plain{{==}}

def slow(+d: Nat, +ed: {23n == d : Nat}, +tr: Ar.Tree<J.Row>, +hd: Ar.Tree<U32>, +N: Nat, +t: J.Table, +ns: Numbers(), +base: Items(), +tag: Word(8n), +w: Word(8n), k: Kept<d, tr, hd, t, N>) ->
  Ends<J.Slow(tag, w, Ar.arr(J.Row, tr), Ar.arr(U32, hd), U.U(N), t, ns, base), Step(J.Table.items(ns, t, base), tag, w)>:
  slow_end(Step(J.Table.items(ns, t, base), tag, w), d, ed, tr, hd, N, t, k)

# the token takes the parts ps off the stack, and puts the number i
def push(+t: J.Table, -N: Nat, +i: U32, +tag: Word(8n), +w: Word(8n), +ps: Numbers(), +ns: Numbers(), +base: Items(), m: Hit<t, N, i, tag, w, ps>) -> {Step(J.Table.items(List.append(&2, U32, ps, ns), t, base), tag, w) == Some{J.Table.items(Con{i, ns}, t, base)} : Maybe<List<&2, Bk.Item>>}:
  match m:
    case Hit{_, _, _, made}:
      %Equal.sym(Items(), J.Table.items(List.append(&2, U32, ps, ns), t, base), K.app(Bk.Item, J.Table.items(ps, t, Nil{}), J.Table.items(ns, t, base)), items_app(ps, ns, t, base)) : {Step(_, tag, w) == Some{J.Table.items(Con{i, ns}, t, base)} : Maybe<List<&2, Bk.Item>>}
      Nu.token_on(Word.to_nat(8n, tag), J.Table.items(ps, t, Nil{}), w, Con{J.Table.get(12n, i, t), Nil{}}, J.Table.items(ns, t, base), made)

def pushed(+d: Nat, +ed: {23n == d : Nat}, +tr: Ar.Tree<J.Row>, +hd: Ar.Tree<U32>, +N: Nat, +t: J.Table, +i: U32, +tag: Word(8n), +w: Word(8n), +ps: Numbers(), +ns: Numbers(), +base: Items(), k: Kept<d, tr, hd, t, N>, o: Olds(N, ns), oi: Old(N, i), m: Hit<t, N, i, tag, w, ps>) ->
  Ends<S(tr, hd, N, t, Con{i, ns}, base), Step(J.Table.items(List.append(&2, U32, ps, ns), t, base), tag, w)>:
  Ends.state{d, ed, tr, hd, N, t, Con{i, ns}, base, k, Ar.Both{oi, o}, {==}, push(t, N, i, tag, w, ps, ns, base, m)}

def hit_old(-t: J.Table, -N: Nat, -i: U32, -tag: Word(8n), -w: Word(8n), -ps: Numbers(), m: Hit<t, N, i, tag, w, ps>) -> Old(N, i):
  match m:
    case Hit{_, oi, _, _}:
      oi

# A new part
# ----------

# r is the room, which a checker counts up to when it knows it
def fits_most(+d: Nat, +ed: {23n == d : Nat}, +N: Nat, +r: U32, +er: {U32.to_nat(r) == P.Pow(d) : Nat}, +le: {Nat.is_le(N, P.Pow(d)) == True{} : Bool}, h: {U32.is_lt(U.U(N), r) == True{} : Bool}) -> Fits(d, N):
  %er : {Nat.is_lt(N, _) == True{} : Bool}
  %Ix.to.from(N, N.fits.le(32n, N, P.Pow(d), le, pow_fits(d, ed))) : {Nat.is_lt(_, U32.to_nat(r)) == True{} : Bool}
  Q.lt.nat(U.U(N), r, h)

def fits_room(+d: Nat, +ed: {23n == d : Nat}, +N: Nat, +le: {Nat.is_le(N, P.Pow(d)) == True{} : Bool}, h: {U32.is_lt(U.U(N), J.ROOM()) == True{} : Bool}) -> Fits(d, N):
  fits_most(d, ed, N, J.ROOM(), room(d, ed), le, h)

def added(+d: Nat, +ed: {23n == d : Nat}, +tr: Ar.Tree<J.Row>, +hd: Ar.Tree<U32>, +N: Nat, +t: J.Table, +x: Bk.Item, +h1: U32, +first: U32, +hf: Small(d, first), +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32, +ns: Numbers(), +base: Items(), k: Kept<d, tr, hd, t, N>, +o: Olds(N, List.append(&2, U32, Shape(Parts(tag), a, b, c), ns)), +small: Fits(d, N),
  +made: {Step(J.Table.items(Shape(Parts(tag), a, b, c), t, Nil{}), tag, w) == Some{Con{x, Nil{}}} : Maybe<List<&2, Bk.Item>>}) ->
  Ends<J.State{Array.set(J.Row, Ar.arr(J.Row, tr), U.U(N), J.Row{J.Token.key(tag, w), a, b, c, first}), Array.set(U32, Ar.arr(U32, hd), h1, U.U(N)), U32.inc(U.U(N)), J.Table.put(J.LEVELS(), U.U(N), x, t), Con{U.U(N), ns}, base}, Step(J.Table.items(List.append(&2, U32, Shape(Parts(tag), a, b, c), ns), t, base), tag, w)>:
  match k:
    case Kept{+h, nx, sm, le}:
      +ps = Shape(Parts(tag), a, b, c)
      +row = {J.Row{J.Token.key(tag, w), a, b, c, first} : J.Row}
      +n = U.U(N)
      +en = Equal.sym(Nat, U32.to_nat(n), N, nat_is(d, ed, N, small))
      +op = olds_head(ps, ns, N, o)
      +all = List.append(&2, U32, ps, ns)
      %Equal.sym(Array<J.Row>, Array.set(J.Row, Ar.arr(J.Row, tr), n, row), Ar.arr(J.Row, P.With(J.Row, tr, n, row)), P.set_is(J.Row, tr, n, row)) : Ends<J.State{_, Array.set(U32, Ar.arr(U32, hd), h1, n), U32.inc(n), Put(N, x, t), Con{n, ns}, base}, Step(J.Table.items(all, t, base), tag, w)>
      %Equal.sym(Array<U32>, Array.set(U32, Ar.arr(U32, hd), h1, n), Ar.arr(U32, P.With(U32, hd, h1, n)), P.set_is(U32, hd, h1, n)) : Ends<J.State{Ar.arr(J.Row, P.With(J.Row, tr, n, row)), _, U32.inc(n), Put(N, x, t), Con{n, ns}, base}, Step(J.Table.items(all, t, base), tag, w)>
      %items_keep(d, ed, all, N, x, t, base, small, o) : Ends<J.State{Ar.arr(J.Row, P.With(J.Row, tr, n, row)), Ar.arr(U32, P.With(U32, hd, h1, n)), U32.inc(n), Put(N, x, t), Con{n, ns}, base}, Step(_, tag, w)>
      pushed(d, ed, P.With(J.Row, tr, n, row), P.With(U32, hd, h1, n), 1n+N, Put(N, x, t), n, tag, w, ps, ns, base,
        Kept{Hist.more{tr, t, N, tag, w, a, b, c, first, x, h, small, op, made, {==}, {==}, {==}},
          P.with_all(J.Row, r => NextSmall(d, r), tr, n, row, nx, hf),
          P.with_all(U32, u => Small(d, u), hd, h1, n, sm, (%en : {Nat.is_lt(_, P.Pow(d)) == True{} : Bool}; small : Small(d, n))),
          K.lt.le(N, P.Pow(d), small)},
        olds_up(ns, N, olds_tail(ps, ns, N, o)), (%en : {Nat.is_lt(_, 1n+N) == True{} : Bool}; K.le.lt(N, 1n+N, K.le.refl(1n+N)) : Old(1n+N, n)),
        hit_new(d, ed, t, N, x, tag, w, ps, begun(d, ed, tr, t, N, h), small, op, made))

def new(r: Maybe<List<&2, Bk.Item>>, room: Bool, +d: Nat, +ed: {23n == d : Nat}, +tr: Ar.Tree<J.Row>, +hd: Ar.Tree<U32>, +N: Nat, +t: J.Table, +h1: U32, +first: U32, +hf: Small(d, first), +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32, +ns: Numbers(), +base: Items(), +k: Kept<d, tr, hd, t, N>, +le: {Nat.is_le(N, P.Pow(d)) == True{} : Bool}, +o: Olds(N, List.append(&2, U32, Shape(Parts(tag), a, b, c), ns)),
  +er: {Step(J.Table.items(Shape(Parts(tag), a, b, c), t, Nil{}), tag, w) == r : Maybe<List<&2, Bk.Item>>}, +ef: {U32.is_lt(U.U(N), J.ROOM()) == room : Bool}) ->
  Ends<J.Part.new(r, room, tag, w, Ar.arr(J.Row, tr), Ar.arr(U32, hd), U.U(N), t, h1, first, J.Token.key(tag, w), a, b, c, Shape(Parts(tag), a, b, c), ns, base), Step(J.Table.items(List.append(&2, U32, Shape(Parts(tag), a, b, c), ns), t, base), tag, w)>:
  match r room:
    case Some{Con{+x, Nil{}}} True{}:
      added(d, ed, tr, hd, N, t, x, h1, first, hf, tag, w, a, b, c, ns, base, k, o, fits_room(d, ed, N, le, ef), er)
    case Some{Con{x, Nil{}}} False{}:
      slow(d, ed, tr, hd, N, t, List.append(&2, U32, Shape(Parts(tag), a, b, c), ns), base, tag, w, k)
    case Some{Con{x, Con{y, z}}} room:
      slow(d, ed, tr, hd, N, t, List.append(&2, U32, Shape(Parts(tag), a, b, c), ns), base, tag, w, k)
    case Some{Nil{}} room:
      slow(d, ed, tr, hd, N, t, List.append(&2, U32, Shape(Parts(tag), a, b, c), ns), base, tag, w, k)
    case None{} room:
      slow(d, ed, tr, hd, N, t, List.append(&2, U32, Shape(Parts(tag), a, b, c), ns), base, tag, w, k)

# The finder
# ----------

# what the finder gives: no number, or a row with the parts
type Row.Got<-d: Nat, -tr: Ar.Tree<J.Row>, -i: U32, -tag: Word(8n), -w: Word(8n), -a: U32, -b: U32, -c: U32> is Data:
  Got.no{e: {i == 0 : U32}}
  Got.row{hi: Small(d, i), hit: Found(tr, i, tag, w, a, b, c)}

def Got.when(end: Bool, d: Nat, tr: Ar.Tree<J.Row>, i: U32, tag: Word(8n), w: Word(8n), a: U32, b: U32, c: U32) -> Data:
  match end:
    case True{}:
      Row.Got<d, tr, i, tag, w, a, b, c>
    case False{}:
      Unit

type Sought<-d: Nat, -tr: Ar.Tree<J.Row>, -tag: Word(8n), -w: Word(8n), -a: U32, -b: U32, -c: U32, -s: J.Seek> is Data:
  Sought{i: U32, end: Bool, g: Row.Got<d, tr, i, tag, w, a, b, c>, e: {s == J.Seek{Ar.arr(J.Row, tr), i, end} : J.Seek}}

def when_zero(z: Bool, -d: Nat, -tr: Ar.Tree<J.Row>, +i: U32, -tag: Word(8n), -w: Word(8n), -a: U32, -b: U32, -c: U32, e: {U32.is_zero(i) == z : Bool}) -> Got.when(z, d, tr, i, tag, w, a, b, c):
  match z:
    case True{}:
      Got.no{U.zero.eq(i, e)}
    case False{}:
      Unit{}

# the seek from any place gives what it owes
def Seeks(m: Nat, d: Nat, +tr: Ar.Tree<J.Row>, +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32) -> Type:
  @+i: U32 -> @+end: Bool -> @+hi: Small(d, i) -> @+g: Got.when(end, d, tr, i, tag, w, a, b, c) -> Sought<d, tr, tag, w, a, b, c, J.Seek.go(m, J.Seek{Ar.arr(J.Row, tr), i, end}, J.Token.key(tag, w), a, b, c)>

def seek_hit(hit: Bool, -m: Nat, -d: Nat, +tr: Ar.Tree<J.Row>, +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32, +i: U32, +hi: Small(d, i), +next: U32, +hn: Small(d, next), +e: {J.Row.is(P.At(J.Row, tr, i), J.Token.key(tag, w), a, b, c) == hit : Bool}, ih: Seeks(m, d, tr, tag, w, a, b, c)) ->
  Sought<d, tr, tag, w, a, b, c, J.Seek.go(m, J.Seek{Ar.arr(J.Row, tr), Bool.pick(U32, hit, i, next), Bool.or(hit, U32.is_zero(next))}, J.Token.key(tag, w), a, b, c)>:
  match hit:
    case True{}:
      ih(i)(True{})(hi)(Got.row{hi, e})
    case False{}:
      ih(next)(U32.is_zero(next))(hn)(when_zero(U32.is_zero(next), d, tr, next, tag, w, a, b, c, {==}))

def seek_row(r: J.Row, -m: Nat, -d: Nat, +tr: Ar.Tree<J.Row>, +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32, +i: U32, +hi: Small(d, i), hn: NextSmall(d, r), +e: {P.At(J.Row, tr, i) == r : J.Row}, ih: Seeks(m, d, tr, tag, w, a, b, c)) ->
  Sought<d, tr, tag, w, a, b, c, J.Seek.go(m, J.Seek.at((Ar.arr(J.Row, tr), r), i, J.Token.key(tag, w), a, b, c), J.Token.key(tag, w), a, b, c)>:
  match r:
    case J.Row{+k2, +a2, +b2, +c2, +next}:
      seek_hit(J.Row.is(J.Row{k2, a2, b2, c2, next}, J.Token.key(tag, w), a, b, c), m, d, tr, tag, w, a, b, c, i, hi, next, hn,
        Equal.cong(J.Row, Bool, x => J.Row.is(x, J.Token.key(tag, w), a, b, c), P.At(J.Row, tr, i), J.Row{k2, a2, b2, c2, next}, e), ih)

def seek_end(end: Bool, -m: Nat, -d: Nat, +tr: Ar.Tree<J.Row>, +nx: Ar.All<J.Row, r => NextSmall(d, r), tr>, +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32, +i: U32, +hi: Small(d, i), g: Got.when(end, d, tr, i, tag, w, a, b, c), ih: Seeks(m, d, tr, tag, w, a, b, c)) ->
  Sought<d, tr, tag, w, a, b, c, J.Seek.go(1n+m, J.Seek{Ar.arr(J.Row, tr), i, end}, J.Token.key(tag, w), a, b, c)>:
  match end:
    case True{}:
      Sought{i, True{}, g, {==}}
    case False{}:
      %Equal.sym(Array<J.Row> & J.Row, Array.get(J.Row, Ar.arr(J.Row, tr), i), (Ar.arr(J.Row, tr), P.At(J.Row, tr, i)), P.get_is(J.Row, tr, i)) : Sought<d, tr, tag, w, a, b, c, J.Seek.go(m, J.Seek.at(_, i, J.Token.key(tag, w), a, b, c), J.Token.key(tag, w), a, b, c)>
      seek_row(P.At(J.Row, tr, i), m, d, tr, tag, w, a, b, c, i, hi, P.at_all(J.Row, r => NextSmall(d, r), tr, i, nx), {==}, ih)

def seek(m: Nat, +d: Nat, +tr: Ar.Tree<J.Row>, +nx: Ar.All<J.Row, r => NextSmall(d, r), tr>, +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32) -> Seeks(m, d, tr, tag, w, a, b, c):
  match m:
    case 0n:
      +i => +end => +hi => +g => Sought{0, True{}, Got.no{{==}}, {==}}
    case 1n++m:
      +i => +end => +hi => +g => seek_end(end, m, d, tr, nx, tag, w, a, b, c, i, hi, g, seek(m, d, tr, nx, tag, w, a, b, c))

# The part of a token
# -------------------

# what a token makes of the parts and the stack below them
def Goal(s: J.State, tag: Word(8n), w: Word(8n), a: U32, b: U32, c: U32, ns: Numbers(), t: J.Table, base: Items()) -> Data:
  Ends<s, Step(J.Table.items(List.append(&2, U32, Shape(Parts(tag), a, b, c), ns), t, base), tag, w)>

def old_part(+d: Nat, +ed: {23n == d : Nat}, +tr: Ar.Tree<J.Row>, +hd: Ar.Tree<U32>, +N: Nat, +t: J.Table, +i: U32, +hi: Small(d, i), +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32, +ns: Numbers(), +base: Items(), +k: Kept<d, tr, hd, t, N>, +o: Olds(N, List.append(&2, U32, Shape(Parts(tag), a, b, c), ns)), some: {Nat.is_eq(Parts(tag), 0n) == False{} : Bool}, hit: Found(tr, i, tag, w, a, b, c)) ->
  Goal(S(tr, hd, N, t, Con{i, ns}, base), tag, w, a, b, c, ns, t, base):
  +ps = Shape(Parts(tag), a, b, c)
  +m = {lookup(d, ed, tr, t, N, kept_hist(d, tr, hd, t, N, k), i, hi, tag, w, a, b, c, some, hit) : Hit<t, N, i, tag, w, ps>}
  pushed(d, ed, tr, hd, N, t, i, tag, w, ps, ns, base, k, olds_tail(ps, ns, N, o), hit_old(t, N, i, tag, w, ps, m), m)

def part_found(z: Bool, +d: Nat, +ed: {23n == d : Nat}, +tr: Ar.Tree<J.Row>, +hd: Ar.Tree<U32>, +N: Nat, +t: J.Table, +h1: U32, +first: U32, +hf: Small(d, first), +i: U32, +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32, +ns: Numbers(), +base: Items(), +k: Kept<d, tr, hd, t, N>, +o: Olds(N, List.append(&2, U32, Shape(Parts(tag), a, b, c), ns)), +some: {Nat.is_eq(Parts(tag), 0n) == False{} : Bool}, g: Row.Got<d, tr, i, tag, w, a, b, c>, +e: {U32.is_zero(i) == z : Bool}) ->
  Goal(J.Part.found(z, i, tag, w, Ar.arr(J.Row, tr), Ar.arr(U32, hd), U.U(N), t, h1, first, J.Token.key(tag, w), a, b, c, Shape(Parts(tag), a, b, c), ns, base), tag, w, a, b, c, ns, t, base):
  match z g:
    case True{} _:
      new(Step(J.Table.items(Shape(Parts(tag), a, b, c), t, Nil{}), tag, w), U32.is_lt(U.U(N), J.ROOM()), d, ed, tr, hd, N, t, h1, first, hf, tag, w, a, b, c, ns, base, k, kept_le(d, tr, hd, t, N, k), o, {==}, {==})
    case False{} Got.row{+hi, hit}:
      old_part(d, ed, tr, hd, N, t, i, hi, tag, w, a, b, c, ns, base, k, o, some, hit)
    case False{} Got.no{ei}:
      Ar.no(Goal(S(tr, hd, N, t, Con{i, ns}, base), tag, w, a, b, c, ns, t, base), Equal.trans(Bool, False{}, U32.is_zero(i), True{}, Equal.sym(Bool, U32.is_zero(i), False{}, e), Equal.cong(U32, Bool, u => U32.is_zero(u), i, 0, ei)))

def part_sought(-s: J.Seek, +d: Nat, +ed: {23n == d : Nat}, +tr: Ar.Tree<J.Row>, +hd: Ar.Tree<U32>, +N: Nat, +t: J.Table, +h1: U32, +first: U32, +hf: Small(d, first), +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32, +ns: Numbers(), +base: Items(), +k: Kept<d, tr, hd, t, N>, +o: Olds(N, List.append(&2, U32, Shape(Parts(tag), a, b, c), ns)), +some: {Nat.is_eq(Parts(tag), 0n) == False{} : Bool}, q: Sought<d, tr, tag, w, a, b, c, s>) ->
  Goal(J.Part.sought(s, tag, w, Ar.arr(U32, hd), U.U(N), t, h1, first, J.Token.key(tag, w), a, b, c, Shape(Parts(tag), a, b, c), ns, base), tag, w, a, b, c, ns, t, base):
  match q:
    case Sought{+i, end, g, es}:
      %Equal.sym(J.Seek, s, J.Seek{Ar.arr(J.Row, tr), i, end}, es) : Goal(J.Part.sought(_, tag, w, Ar.arr(U32, hd), U.U(N), t, h1, first, J.Token.key(tag, w), a, b, c, Shape(Parts(tag), a, b, c), ns, base), tag, w, a, b, c, ns, t, base)
      part_found(U32.is_zero(i), d, ed, tr, hd, N, t, h1, first, hf, i, tag, w, a, b, c, ns, base, k, o, some, g, {==})

def part_look(+d: Nat, +ed: {23n == d : Nat}, +tr: Ar.Tree<J.Row>, +hd: Ar.Tree<U32>, +N: Nat, +t: J.Table, +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32, +ns: Numbers(), +base: Items(), +k: Kept<d, tr, hd, t, N>, +o: Olds(N, List.append(&2, U32, Shape(Parts(tag), a, b, c), ns)), +some: {Nat.is_eq(Parts(tag), 0n) == False{} : Bool}) ->
  Goal(J.Part.look(J.Token.key(tag, w), tag, w, Ar.arr(J.Row, tr), Ar.arr(U32, hd), U.U(N), t, a, b, c, Shape(Parts(tag), a, b, c), ns, base), tag, w, a, b, c, ns, t, base):
  +h1 = J.Part.hash(J.Token.key(tag, w), a, b, c)
  +first = P.At(U32, hd, h1)
  +hf = {P.at_all(U32, u => Small(d, u), hd, h1, kept_heads(d, tr, hd, t, N, k)) : Small(d, first)}
  %Equal.sym(Array<U32> & U32, Array.get(U32, Ar.arr(U32, hd), h1), (Ar.arr(U32, hd), first), P.get_is(U32, hd, h1)) : Goal(J.Part.first(_, tag, w, Ar.arr(J.Row, tr), U.U(N), t, h1, J.Token.key(tag, w), a, b, c, Shape(Parts(tag), a, b, c), ns, base), tag, w, a, b, c, ns, t, base)
  part_sought(J.Seek.go(U32.to_nat(U.U(N)), J.Seek{Ar.arr(J.Row, tr), first, U32.is_zero(first)}, J.Token.key(tag, w), a, b, c), d, ed, tr, hd, N, t, h1, first, hf, tag, w, a, b, c, ns, base, k, o, some,
    seek(U32.to_nat(U.U(N)), d, tr, kept_next(d, tr, hd, t, N, k), tag, w, a, b, c)(first)(U32.is_zero(first))(hf)(when_zero(U32.is_zero(first), d, tr, first, tag, w, a, b, c, {==})))

# The row after the last part
# ---------------------------

def le_same(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: {Nat.is_le(b, a) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+b:
      Ar.no({0n == 1n+b : Nat}, g)
    case 1n+a 0n:
      Ar.no({1n+a == 0n : Nat}, h)
    case 1n+a 1n+b:
      Equal.cong(Nat, Nat, n => 1n+n, a, b, le_same(a, b, h, g))

# the place 2^d is the place 0
def at_top(+d: Nat, +ed: {23n == d : Nat}, +tr: Ar.Tree<J.Row>, f: P.Full(J.Row, d, tr)) -> {P.At(J.Row, tr, U.U(P.Pow(d))) == P.At(J.Row, tr, 0) : J.Row}:
  +n = P.Size(J.Row, tr)
  +er = room_u(d, ed)
  %er : {P.At(J.Row, tr, _) == P.At(J.Row, tr, 0) : J.Row}
  %Equal.sym(U32, n, J.ROOM(), Equal.trans(U32, n, U.U(P.Pow(d)), J.ROOM(), P.full_size(J.Row, d, tr, f), Equal.sym(U32, J.ROOM(), U.U(P.Pow(d)), er))) :
    {Ar.Look(J.Row, tr, _, P.Wrap(_, J.ROOM()), P.First(_, P.Wrap(_, J.ROOM()))) == Ar.Look(J.Row, tr, _, P.Wrap(_, 0), P.First(_, P.Wrap(_, 0))) : J.Row}
  {==}

def guess_hit(b: Bool, +d: Nat, +ed: {23n == d : Nat}, +tr: Ar.Tree<J.Row>, +hd: Ar.Tree<U32>, +N: Nat, +t: J.Table, +n: Nat, +hn: {Nat.is_lt(n, N) == True{} : Bool}, +tag: Word(8n), +w: Word(8n), +a: U32, +b2: U32, +c: U32, +ns: Numbers(), +base: Items(), +k: Kept<d, tr, hd, t, N>, +o: Olds(N, List.append(&2, U32, Shape(Parts(tag), a, b2, c), ns)), +some: {Nat.is_eq(Parts(tag), 0n) == False{} : Bool}, hit: Found(tr, U.U(1n+n), tag, w, a, b2, c), +e: {Nat.is_lt(1n+n, P.Pow(d)) == b : Bool}) ->
  Goal(S(tr, hd, N, t, Con{U.U(1n+n), ns}, base), tag, w, a, b2, c, ns, t, base):
  match b:
    case True{}:
      old_part(d, ed, tr, hd, N, t, U.U(1n+n), (%Equal.sym(Nat, U32.to_nat(U.U(1n+n)), 1n+n, nat_is(d, ed, 1n+n, e)) : {Nat.is_lt(_, P.Pow(d)) == True{} : Bool}; e : Small(d, U.U(1n+n))), tag, w, a, b2, c, ns, base, k, o, some, hit)
    case False{}:
      +et = le_same(1n+n, P.Pow(d), K.le.trans(1n+n, N, P.Pow(d), K.lt.le(n, N, hn), kept_le(d, tr, hd, t, N, k)), K.lt.not(1n+n, P.Pow(d), e))
      +h = kept_hist(d, tr, hd, t, N, k)
      lookup_zero(d, ed, tr, t, N, Goal(S(tr, hd, N, t, Con{U.U(1n+n), ns}, base), tag, w, a, b2, c, ns, t, base), h, tag, w, a, b2, c, some,
        (%at_top(d, ed, tr, full(d, ed, tr, t, N, h)) : {J.Row.is(_, J.Token.key(tag, w), a, b2, c) == True{} : Bool};
         %et : Found(tr, U.U(_), tag, w, a, b2, c);
         hit : Found(tr, 0, tag, w, a, b2, c)))

def part_guessed(hit: Bool, +d: Nat, +ed: {23n == d : Nat}, +tr: Ar.Tree<J.Row>, +hd: Ar.Tree<U32>, +N: Nat, +t: J.Table, +n: Nat, +hn: {Nat.is_lt(n, N) == True{} : Bool}, +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32, +ns: Numbers(), +base: Items(), +k: Kept<d, tr, hd, t, N>, +o: Olds(N, List.append(&2, U32, Shape(Parts(tag), a, b, c), ns)), +some: {Nat.is_eq(Parts(tag), 0n) == False{} : Bool}, e: {J.Row.is(P.At(J.Row, tr, U.U(1n+n)), J.Token.key(tag, w), a, b, c) == hit : Bool}) ->
  Goal(J.Part.guessed(hit, U.U(1n+n), J.Token.key(tag, w), tag, w, Ar.arr(J.Row, tr), Ar.arr(U32, hd), U.U(N), t, a, b, c, Shape(Parts(tag), a, b, c), ns, base), tag, w, a, b, c, ns, t, base):
  match hit:
    case True{}:
      guess_hit(Nat.is_lt(1n+n, P.Pow(d)), d, ed, tr, hd, N, t, n, hn, tag, w, a, b, c, ns, base, k, o, some, e, {==})
    case False{}:
      part_look(d, ed, tr, hd, N, t, tag, w, a, b, c, ns, base, k, o, some)

def part_make(+last: U32, +d: Nat, +ed: {23n == d : Nat}, +tr: Ar.Tree<J.Row>, +hd: Ar.Tree<U32>, +N: Nat, +t: J.Table, +ol: Old(N, last), +tag: Word(8n), +w: Word(8n), +a: U32, +b: U32, +c: U32, +ns: Numbers(), +base: Items(), +k: Kept<d, tr, hd, t, N>, +o: Olds(N, List.append(&2, U32, Shape(Parts(tag), a, b, c), ns)), +some: {Nat.is_eq(Parts(tag), 0n) == False{} : Bool}) ->
  Goal(J.Part.make(last, tag, w, Ar.arr(J.Row, tr), Ar.arr(U32, hd), U.U(N), t, a, b, c, Shape(Parts(tag), a, b, c), ns, base), tag, w, a, b, c, ns, t, base):
  +n = U32.to_nat(last)
  +i = U.U(1n+n)
  %Es.from_to(last) : Goal(J.Part.make(_, tag, w, Ar.arr(J.Row, tr), Ar.arr(U32, hd), U.U(N), t, a, b, c, Shape(Parts(tag), a, b, c), ns, base), tag, w, a, b, c, ns, t, base)
  %Equal.sym(Array<J.Row> & J.Row, Array.get(J.Row, Ar.arr(J.Row, tr), i), (Ar.arr(J.Row, tr), P.At(J.Row, tr, i)), P.get_is(J.Row, tr, i)) : Goal(J.Part.guess(_, i, J.Token.key(tag, w), tag, w, Ar.arr(U32, hd), U.U(N), t, a, b, c, Shape(Parts(tag), a, b, c), ns, base), tag, w, a, b, c, ns, t, base)
  part_guessed(J.Row.is(P.At(J.Row, tr, i), J.Token.key(tag, w), a, b, c), d, ed, tr, hd, N, t, n, ol, tag, w, a, b, c, ns, base, k, o, some, {==})

# Tokens without parts
# --------------------

# m is the tag of a token without parts: its item is there from the start
def first_token(m: Nat, +s: Items(), +w: Word(8n), e: {J.Tag.parts(m) == 0n : Nat}) -> Ar.Both<{Nat.is_lt(1n+m, 33n) == True{} : Bool}, {Bk.Book.read.token(m, s, w) == Some{Con{J.Table.get(12n, U.U(1n+m), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>:
  match m:
    case 0n:
      Ar.Both{{==}, {==}}
    case 1n:
      Ar.Both{{==}, {==}}
    case 2n:
      Ar.Both{{==}, {==}}
    case 3n:
      Ar.Both{{==}, {==}}
    case 4n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+4n, 33n) == True{} : Bool}, {Bk.Book.read.token(4n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+4n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 0n, Equal.sym(Nat, 1n, 0n, e))
    case 5n:
      Ar.Both{{==}, {==}}
    case 6n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+6n, 33n) == True{} : Bool}, {Bk.Book.read.token(6n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+6n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 0n, Equal.sym(Nat, 1n, 0n, e))
    case 7n:
      Ar.Both{{==}, {==}}
    case 8n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+8n, 33n) == True{} : Bool}, {Bk.Book.read.token(8n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+8n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 1n, Equal.sym(Nat, 2n, 0n, e))
    case 9n:
      Ar.Both{{==}, {==}}
    case 10n:
      Ar.Both{{==}, {==}}
    case 11n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+11n, 33n) == True{} : Bool}, {Bk.Book.read.token(11n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+11n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 3n, Equal.sym(Nat, 4n, 0n, e))
    case 12n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+12n, 33n) == True{} : Bool}, {Bk.Book.read.token(12n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+12n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 3n, Equal.sym(Nat, 4n, 0n, e))
    case 13n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+13n, 33n) == True{} : Bool}, {Bk.Book.read.token(13n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+13n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 3n, Equal.sym(Nat, 4n, 0n, e))
    case 14n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+14n, 33n) == True{} : Bool}, {Bk.Book.read.token(14n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+14n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 0n, Equal.sym(Nat, 1n, 0n, e))
    case 15n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+15n, 33n) == True{} : Bool}, {Bk.Book.read.token(15n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+15n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 0n, Equal.sym(Nat, 1n, 0n, e))
    case 16n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+16n, 33n) == True{} : Bool}, {Bk.Book.read.token(16n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+16n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 1n, Equal.sym(Nat, 2n, 0n, e))
    case 17n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+17n, 33n) == True{} : Bool}, {Bk.Book.read.token(17n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+17n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 2n, Equal.sym(Nat, 3n, 0n, e))
    case 18n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+18n, 33n) == True{} : Bool}, {Bk.Book.read.token(18n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+18n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 0n, Equal.sym(Nat, 1n, 0n, e))
    case 19n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+19n, 33n) == True{} : Bool}, {Bk.Book.read.token(19n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+19n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 1n, Equal.sym(Nat, 2n, 0n, e))
    case 20n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+20n, 33n) == True{} : Bool}, {Bk.Book.read.token(20n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+20n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 2n, Equal.sym(Nat, 3n, 0n, e))
    case 21n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+21n, 33n) == True{} : Bool}, {Bk.Book.read.token(21n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+21n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 1n, Equal.sym(Nat, 2n, 0n, e))
    case 22n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+22n, 33n) == True{} : Bool}, {Bk.Book.read.token(22n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+22n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 2n, Equal.sym(Nat, 3n, 0n, e))
    case 23n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+23n, 33n) == True{} : Bool}, {Bk.Book.read.token(23n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+23n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 2n, Equal.sym(Nat, 3n, 0n, e))
    case 24n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+24n, 33n) == True{} : Bool}, {Bk.Book.read.token(24n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+24n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 2n, Equal.sym(Nat, 3n, 0n, e))
    case 25n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+25n, 33n) == True{} : Bool}, {Bk.Book.read.token(25n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+25n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 0n, Equal.sym(Nat, 1n, 0n, e))
    case 26n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+26n, 33n) == True{} : Bool}, {Bk.Book.read.token(26n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+26n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 0n, Equal.sym(Nat, 1n, 0n, e))
    case 27n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+27n, 33n) == True{} : Bool}, {Bk.Book.read.token(27n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+27n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 0n, Equal.sym(Nat, 1n, 0n, e))
    case 28n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+28n, 33n) == True{} : Bool}, {Bk.Book.read.token(28n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+28n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 2n, Equal.sym(Nat, 3n, 0n, e))
    case 29n:
      Ar.Both{{==}, {==}}
    case 30n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+30n, 33n) == True{} : Bool}, {Bk.Book.read.token(30n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+30n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 2n, Equal.sym(Nat, 3n, 0n, e))
    case 31n:
      Ar.Both{{==}, {==}}
    case 32n:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+32n, 33n) == True{} : Bool}, {Bk.Book.read.token(32n, s, w) == Some{Con{J.Table.get(12n, U.U(1n+32n), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 2n, Equal.sym(Nat, 3n, 0n, e))
    case 33n+m:
      K.zero.succ(Ar.Both<{Nat.is_lt(1n+33n+m, 33n) == True{} : Bool}, {Bk.Book.read.token(33n+m, s, w) == Some{Con{J.Table.get(12n, U.U(1n+33n+m), J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}>, 3n, Equal.sym(Nat, 4n, 0n, e))

def tag_nat(+tag: Word(8n)) -> {U.U(Word.to_nat(8n, tag)) == Sd.Byte.to_u32(tag) : U32}:
  %N.to.pad(8n, 24n, tag) : {U.U(_) == Sd.Byte.to_u32(tag) : U32}
  Es.from_to(Sd.Byte.to_u32(tag))

def token_first(+d: Nat, +ed: {23n == d : Nat}, +tr: Ar.Tree<J.Row>, +hd: Ar.Tree<U32>, +N: Nat, +t: J.Table, +tag: Word(8n), +w: Word(8n), +ns: Numbers(), +base: Items(), +k: Kept<d, tr, hd, t, N>, o: Olds(N, ns), e: {Parts(tag) == 0n : Nat}) ->
  Ends<S(tr, hd, N, t, Con{U32.inc(Sd.Byte.to_u32(tag)), ns}, base), Step(J.Table.items(ns, t, base), tag, w)>:
  +m = Word.to_nat(8n, tag)
  +s = J.Table.items(ns, t, base)
  +u = U.U(1n+m)
  +h = kept_hist(d, tr, hd, t, N, k)
  +f = first_token(m, s, w, e)
  +lt = {(%Equal.sym(Nat, U32.to_nat(u), 1n+m, Ix.to.from(1n+m, N.fits.le(32n, 1n+m, 33n, K.lt.weak(1n+m, 33n, both_l({Nat.is_lt(1n+m, 33n) == True{} : Bool}, {Bk.Book.read.token(m, s, w) == Some{Con{J.Table.get(12n, u, J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}, f)), {==}))) : {Nat.is_lt(_, 33n) == True{} : Bool};
      both_l({Nat.is_lt(1n+m, 33n) == True{} : Bool}, {Bk.Book.read.token(m, s, w) == Some{Con{J.Table.get(12n, u, J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}, f)) : Old(33n, u)}
  %tag_nat(tag) : Ends<S(tr, hd, N, t, Con{U32.inc(_), ns}, base), Step(s, tag, w)>
  Ends.state{d, ed, tr, hd, N, t, Con{u, ns}, base, k, Ar.Both{K.lt.le.lt(U32.to_nat(u), 33n, N, lt, begun(d, ed, tr, t, N, h)), o}, {==},
    (%Equal.sym(Bk.Item, J.Table.get(12n, u, t), J.Table.get(12n, u, J.Table.start()), fixed(d, ed, tr, t, N, h, u, lt)) : {Step(s, tag, w) == Some{Con{_, s}} : Maybe<List<&2, Bk.Item>>};
     both_r({Nat.is_lt(1n+m, 33n) == True{} : Bool}, {Bk.Book.read.token(m, s, w) == Some{Con{J.Table.get(12n, u, J.Table.start()), s}} : Maybe<List<&2, Bk.Item>>}, f))}

# Each token
# ----------

def token(parts: Nat, +d: Nat, +ed: {23n == d : Nat}, +tr: Ar.Tree<J.Row>, +hd: Ar.Tree<U32>, +N: Nat, +t: J.Table, ns: Numbers(), +base: Items(), +tag: Word(8n), +w: Word(8n), +k: Kept<d, tr, hd, t, N>, +o: Olds(N, ns), +e: {Parts(tag) == parts : Nat}) ->
  Ends<J.Token.of(parts, tag, w, Ar.arr(J.Row, tr), Ar.arr(U32, hd), U.U(N), t, ns, base), Step(J.Table.items(ns, t, base), tag, w)>:
  match parts ns:
    case 0n +ns:
      token_first(d, ed, tr, hd, N, t, tag, w, ns, base, k, o, e)
    case 1n Nil{}:
      slow(d, ed, tr, hd, N, t, Nil{}, base, tag, w, k)
    case 1n Con{+a, +ns}:
      %e : Ends<J.Part.make(a, tag, w, Ar.arr(J.Row, tr), Ar.arr(U32, hd), U.U(N), t, a, 0, 0, Shape(_, a, 0, 0), ns, base), Step(J.Table.items(List.append(&2, U32, Shape(_, a, 0, 0), ns), t, base), tag, w)>
      part_make(a, d, ed, tr, hd, N, t, both_l(Old(N, a), Olds(N, ns), o), tag, w, a, 0, 0, ns, base, k, (%Equal.sym(Nat, Parts(tag), 1n, e) : Olds(N, List.append(&2, U32, Shape(_, a, 0, 0), ns)); o), (%Equal.sym(Nat, Parts(tag), 1n, e) : {Nat.is_eq(_, 0n) == False{} : Bool}; {==}))
    case 2n Nil{}:
      slow(d, ed, tr, hd, N, t, Nil{}, base, tag, w, k)
    case 2n Con{+u, Nil{}}:
      slow(d, ed, tr, hd, N, t, Con{u, Nil{}}, base, tag, w, k)
    case 2n Con{+b, Con{+a, +ns}}:
      %e : Ends<J.Part.make(b, tag, w, Ar.arr(J.Row, tr), Ar.arr(U32, hd), U.U(N), t, a, b, 0, Shape(_, a, b, 0), ns, base), Step(J.Table.items(List.append(&2, U32, Shape(_, a, b, 0), ns), t, base), tag, w)>
      part_make(b, d, ed, tr, hd, N, t, both_l(Old(N, b), Olds(N, Con{a, ns}), o), tag, w, a, b, 0, ns, base, k, (%Equal.sym(Nat, Parts(tag), 2n, e) : Olds(N, List.append(&2, U32, Shape(_, a, b, 0), ns)); o), (%Equal.sym(Nat, Parts(tag), 2n, e) : {Nat.is_eq(_, 0n) == False{} : Bool}; {==}))
    case 3n Nil{}:
      slow(d, ed, tr, hd, N, t, Nil{}, base, tag, w, k)
    case 3n Con{+u, Nil{}}:
      slow(d, ed, tr, hd, N, t, Con{u, Nil{}}, base, tag, w, k)
    case 3n Con{+u, Con{+v, Nil{}}}:
      slow(d, ed, tr, hd, N, t, Con{u, Con{v, Nil{}}}, base, tag, w, k)
    case 3n Con{+c, Con{+b, Con{+a, +ns}}}:
      %e : Ends<J.Part.make(c, tag, w, Ar.arr(J.Row, tr), Ar.arr(U32, hd), U.U(N), t, a, b, c, Shape(_, a, b, c), ns, base), Step(J.Table.items(List.append(&2, U32, Shape(_, a, b, c), ns), t, base), tag, w)>
      part_make(c, d, ed, tr, hd, N, t, both_l(Old(N, c), Olds(N, Con{b, Con{a, ns}}), o), tag, w, a, b, c, ns, base, k, (%Equal.sym(Nat, Parts(tag), 3n, e) : Olds(N, List.append(&2, U32, Shape(_, a, b, c), ns)); o), (%Equal.sym(Nat, Parts(tag), 3n, e) : {Nat.is_eq(_, 0n) == False{} : Bool}; {==}))
    case 4n+p +ns:
      slow(d, ed, tr, hd, N, t, ns, base, tag, w, k)

def step(-s: J.State, -x: Maybe<List<&2, Bk.Item>>, +tag: Word(8n), +w: Word(8n), m: Ends<s, x>) -> Ends<J.State.step(s, tag, w), Bk.Book.read.step(x, tag, w)>:
  match m:
    case Ends.state{+d, +ed, +tr, +hd, +N, +t, +ns, +base, +k, +o, es, ex}:
      %Equal.sym(J.State, s, S(tr, hd, N, t, ns, base), es) : Ends<J.State.step(_, tag, w), Bk.Book.read.step(x, tag, w)>
      %Equal.sym(Maybe<List<&2, Bk.Item>>, x, Some{J.Table.items(ns, t, base)}, ex) : Ends<J.State.step(S(tr, hd, N, t, ns, base), tag, w), Bk.Book.read.step(_, tag, w)>
      token(Parts(tag), d, ed, tr, hd, N, t, ns, base, tag, w, k, o, {==})
    case Ends.plain{es}:
      %Equal.sym(J.State, s, J.State.plain{x}, es) : Ends<J.State.step(_, tag, w), Bk.Book.read.step(x, tag, w)>
      Ends.plain{{==}}

# The start
# ---------

def new_is(-T: Data, d: Nat, +x: T) -> {Array.new(T, d, x) == Ar.arr(T, Ar.Fill(T, d, x)) : Array<T>}:
  match d:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Array<T>, Array.new(T, p, x), Ar.arr(T, Ar.Fill(T, p, x)), new_is(T, p, x)) : {ANode{_, _} == ANode{Ar.arr(T, Ar.Fill(T, p, x)), Ar.arr(T, Ar.Fill(T, p, x))} : Array<T>}
      {==}

def full_fill(-T: Data, d: Nat, +x: T) -> P.Full(T, d, Ar.Fill(T, d, x)):
  match d:
    case 0n:
      Unit{}
    case 1n++p:
      Ar.Both{full_fill(T, p, x), full_fill(T, p, x)}

def most_33(+d: Nat, +r: U32, +er: {U32.to_nat(r) == P.Pow(d) : Nat}, h: {U32.is_lt(33, r) == True{} : Bool}) -> {Nat.is_le(33n, P.Pow(d)) == True{} : Bool}:
  %er : {Nat.is_le(33n, _) == True{} : Bool}
  K.lt.weak(33n, U32.to_nat(r), Q.lt.nat(33, r, h))

def start(+d: Nat, +ed: {23n == d : Nat}) -> Ends<J.State.start(d), Some{Nil{}}>:
  +tr = Ar.Fill(J.Row, d, Zero())
  +hd = Ar.Fill(U32, d, 0)
  Ends.state{d, ed, tr, hd, 33n, J.Table.start(), Nil{}, Nil{},
    Kept{Hist.start{tr, Ar.new_all(J.Row, IsZero, d, Zero(), {==}), full_fill(J.Row, d, Zero()), {==}, {==}, {==}}, Ar.new_all(J.Row, r => NextSmall(d, r), d, Zero(), P.pow_pos(d)), Ar.new_all(U32, u => Small(d, u), d, 0, P.pow_pos(d)), most_33(d, J.ROOM(), room(d, ed), {==})},
    Unit{},
    (%Equal.sym(Array<J.Row>, Array.new(J.Row, d, Zero()), Ar.arr(J.Row, tr), new_is(J.Row, d, Zero())) : {J.State{_, Array.new(U32, d, 0), 33, J.Table.start(), Nil{}, Nil{}} == S(tr, hd, 33n, J.Table.start(), Nil{}, Nil{}) : J.State};
     %Equal.sym(Array<U32>, Array.new(U32, d, 0), Ar.arr(U32, hd), new_is(U32, d, 0)) : {J.State{Ar.arr(J.Row, tr), _, 33, J.Table.start(), Nil{}, Nil{}} == S(tr, hd, 33n, J.Table.start(), Nil{}, Nil{}) : J.State};
     {==} : {J.State.start(d) == S(tr, hd, 33n, J.Table.start(), Nil{}, Nil{}) : J.State}),
    {==}}

# Pieces
# ------

# the reader r is as far as the reader x of ./bytewise.bend
def Means(r: J.Reader, x: R.Reader) -> Type:
  match r x:
    case J.Reader.new{d} R.Reader{y, tag2}:
      Ar.Both<{23n == d : Nat}, Ar.Both<{Some{Nil{}} == y : Maybe<List<&2, Bk.Item>>}, {None{} == tag2 : Maybe<&2, Word(8n)>}>>
    case J.Reader{s, tag} R.Reader{y, tag2}:
      Ar.Both<Ends<s, y>, {tag == tag2 : Maybe<&2, Word(8n)>}>

def begins() -> Means(J.Reader.start(), R.Reader.start()):
  Ar.Both{{==}, Ar.Both{{==}, {==}}}

def go(bs: List<&2, Word(8n)>, -s: J.State, -y: Maybe<List<&2, Bk.Item>>, m: Ends<s, y>) -> Means(J.Reader.go(bs, s), R.Reader.go(bs, y)):
  match bs:
    case Nil{}:
      Ar.Both{m, {==}}
    case Con{tag, Nil{}}:
      Ar.Both{m, {==}}
    case Con{+tag, Con{+w, rest}}:
      go(rest, J.State.step(s, tag, w), Bk.Book.read.step(y, tag, w), step(s, y, tag, w, m))

def takes(r: J.Reader, x: R.Reader, +p: Pr.Bytes(), m: Means(r, x)) -> Means(J.Reader.take(r, p), R.Reader.take(x, p)):
  match r x m:
    case J.Reader.new{+d} R.Reader{y, tag2} Ar.Both{+ed, Ar.Both{ey, et}}:
      %ey : Means(J.Reader.go(p, J.State.start(d)), R.Reader.take(R.Reader{_, tag2}, p))
      %et : Means(J.Reader.go(p, J.State.start(d)), R.Reader.take(R.Reader{Some{Nil{}}, _}, p))
      go(p, J.State.start(d), Some{Nil{}}, start(d, ed))
    case J.Reader{s, None{}} R.Reader{y, None{}} Ar.Both{e, _}:
      go(p, s, y, e)
    case J.Reader{s, Some{+tag}} R.Reader{y, Some{+tag2}} Ar.Both{e, et}:
      %et : Means(J.Reader.go(Con{tag, p}, s), R.Reader.take(R.Reader{y, _}, p))
      go(Con{tag, p}, s, y, e)
    case J.Reader{s, None{}} R.Reader{y, Some{tag2}} Ar.Both{e, et}:
      Empty.absurd(Means(J.Reader.go(p, s), R.Reader.go(Con{tag2, p}, y)), K.none.some(Word(8n), Empty, tag2, et))
    case J.Reader{s, Some{tag}} R.Reader{y, None{}} Ar.Both{e, et}:
      Empty.absurd(Means(J.Reader.go(Con{tag, p}, s), R.Reader.go(p, y)), K.none.some(Word(8n), Empty, tag, Equal.sym(Maybe<&2, Word(8n)>, Some{tag}, None{}, et)))

def Same(-s: J.State, -y: Maybe<List<&2, Bk.Item>>, -tag: Maybe<&2, Word(8n)>) -> Type:
  {J.Reader.done(J.Reader{s, tag}) == R.Reader.done(R.Reader{y, tag}) : Maybe<List<&2, Bk.Def>>}

def end(tag: Maybe<&2, Word(8n)>, -s: J.State, -y: Maybe<List<&2, Bk.Item>>, m: Ends<s, y>) -> Same(s, y, tag):
  match tag m:
    case None{} Ends.state{d, ed, tr, hd, N, t, ns, base, _, _, es, ex}:
      %Equal.sym(J.State, s, S(tr, hd, N, t, ns, base), es) : Same(_, y, None{})
      %Equal.sym(Maybe<List<&2, Bk.Item>>, y, Some{J.Table.items(ns, t, base)}, ex) : Same(S(tr, hd, N, t, ns, base), _, None{})
      {==}
    case None{} Ends.plain{es}:
      %Equal.sym(J.State, s, J.State.plain{y}, es) : Same(_, y, None{})
      {==}
    case Some{b} Ends.state{d, ed, tr, hd, N, t, ns, base, _, _, es, _}:
      %Equal.sym(J.State, s, S(tr, hd, N, t, ns, base), es) : Same(_, y, Some{b})
      {==}
    case Some{b} Ends.plain{es}:
      %Equal.sym(J.State, s, J.State.plain{y}, es) : Same(_, y, Some{b})
      {==}

def ends(r: J.Reader, x: R.Reader, m: Means(r, x)) -> {J.Reader.done(r) == R.Reader.done(x) : Maybe<List<&2, Bk.Def>>}:
  match r x m:
    case J.Reader.new{_} R.Reader{y, tag2} Ar.Both{_, Ar.Both{ey, et}}:
      %ey : {Bk.Book.read.done(Some{Nil{}}) == R.Reader.done(R.Reader{_, tag2}) : Maybe<List<&2, Bk.Def>>}
      %et : {Bk.Book.read.done(Some{Nil{}}) == R.Reader.done(R.Reader{Some{Nil{}}, _}) : Maybe<List<&2, Bk.Def>>}
      {==}
    case J.Reader{s, tag} R.Reader{y, tag2} Ar.Both{e, et}:
      %et : {J.Reader.done(J.Reader{s, tag}) == R.Reader.done(R.Reader{y, _}) : Maybe<List<&2, Bk.Def>>}
      end(tag, s, y, e)

# law_reader at the pieces ps. The match keeps the name of this proof in the arguments of the templates that take law_reader
def reader_at(+ps: List<&2, List<&2, Word(8n)>>) -> {J.Reader.done(L.Fed(~J.Reader, ~J.Reader.start(), ~J.Reader.take, ps)) == Bk.Book.read(L.Joined(ps)) : Maybe<List<&2, Bk.Def>>}:
  match ps:
    case Nil{}:
      Nu.law_from(~J.Reader, ~J.Reader.start(), ~J.Reader.take, ~J.Reader.done, ~Means, ~begins(), ~(r => x => +p => m => takes(r, x, p, m)), ~(r => x => m => ends(r, x, m)))(Nil{})
    case Con{+p, +rest}:
      Nu.law_from(~J.Reader, ~J.Reader.start(), ~J.Reader.take, ~J.Reader.done, ~Means, ~begins(), ~(r => x => +p => m => takes(r, x, p, m)), ~(r => x => m => ends(r, x, m)))(Con{p, rest})

def law_reader() -> L.Law.Reader(~J.Reader, ~J.Reader.start(), ~J.Reader.take, ~J.Reader.done):
  +ps => reader_at(ps)

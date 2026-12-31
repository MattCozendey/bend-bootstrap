# What the first lane does before the first call changes nothing for the lanes without work
# ==========================================================================================
#
# As lanes_boots_act.bend, for a whole run of the first lane in place of an act of the host: the words of control from its links on are as before, in all slices (Tail), and it may write its own slice before them, the memory and the arrays.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Sw
import ../../Machine/proofs/wait_host.bend as Wh
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ../../Link/proofs/rel.bend as Lr
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh

# The words that stay
# -------------------

# all words of the slices from the links of the first one on
def Tail(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  S.Words.both(Nat.sub(Nat.mul(N.Lanes.most(), Sl.Slice.size(two)), Sl.Slice.links(two)), bs, 0, Sl.Slice.links(two), cs, 0, Sl.Slice.links(two))

# the first lane has a view still
def First(+two: Nat, +cs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, 0n, two, u)>

# the word i of them
def same(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +t: Tail(two, bs, cs), +i: Nat, +a: Gc.Le(Sl.Slice.links(two), i), +b: Gc.Le(1n+i, Nat.mul(64n, Sl.Slice.size(two)))) -> {Me.Read(cs, 0, Gr.U(i)) == Me.Read(bs, 0, Gr.U(i)) : Maybe<&2, U32>}:
  +o = Sl.Slice.links(two)
  +n = Nat.mul(64n, Sl.Slice.size(two))
  +j = Nat.sub(i, o)
  +e : {Nat.add(o, j) == i : Nat} = K.le.sub(o, i, a)
  %e : {Me.Read(cs, 0, Gr.U(_)) == Me.Read(bs, 0, Gr.U(_)) : Maybe<&2, U32>}
  Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, Gr.U(Nat.add(o, j))), Me.Read(cs, 0, Gr.U(Nat.add(o, j))), Bh.both.at(Nat.sub(n, o), j, bs, 0, o, cs, Na.sub.lt(o, i, Nat.sub(n, o), a, (%Equal.sym(Nat, Nat.add(o, Nat.sub(n, o)), n, K.le.sub(o, n, K.le.trans(o, i, n, a, K.lt.weak(i, n, K.le.lt(i, n, b))))) : {Nat.is_lt(i, _) == True{} : Bool}; K.le.lt(i, n, b))), t))

def slice.word(+l: Nat, +p: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +t: Tail(two, bs, cs), +f: A.Fits(two), +hl: Gc.Le(2n+l, 64n), +hp: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}) ->
  {Me.Read(cs, 0, U32.add(Gr.U(Nat.mul(1n+l, Sl.Slice.size(two))), Gr.U(p))) == Me.Read(bs, 0, U32.add(Gr.U(Nat.mul(1n+l, Sl.Slice.size(two))), Gr.U(p))) : Maybe<&2, U32>}:
  +s = Sl.Slice.size(two)
  +i = Nat.add(Nat.mul(1n+l, s), p)
  %Equal.sym(U32, U32.add(Gr.U(Nat.mul(1n+l, s)), Gr.U(p)), Gr.U(i), Gr.add.nat(Nat.mul(1n+l, s), p)) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>}
  same(two, bs, cs, t, i, K.le.trans(Sl.Slice.links(two), s, i, A.link.all(two), K.le.trans(s, Nat.mul(1n+l, s), i, K.le.add(s, Nat.mul(l, s)), K.le.add(Nat.mul(1n+l, s), p))), A.inside(1n+l, p, s, hl, K.lt.le(p, s, hp)))

def link.word(+i: U32, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +t: Tail(two, bs, cs), +f: A.Fits(two), +j: S.Yes(Nat.is_lt(U32.to_nat(i), 128n))) -> {S.Link(cs, two, i) == S.Link(bs, two, i) : Maybe<&2, U32>}:
  +o = Sl.Slice.links(two)
  +k = U32.to_nat(i)
  %Na.from.to(i) : {Me.Read(cs, 0, U32.add(Gr.U(o), _)) == Me.Read(bs, 0, U32.add(Gr.U(o), _)) : Maybe<&2, U32>}
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), Nm.u32.from(k)) : {Me.Read(cs, 0, U32.add(Gr.U(o), _)) == Me.Read(bs, 0, U32.add(Gr.U(o), _)) : Maybe<&2, U32>}
  %Equal.sym(U32, U32.add(Gr.U(o), Gr.U(k)), Gr.U(Nat.add(o, k)), Gr.add.nat(o, k)) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>}
  same(two, bs, cs, t, Nat.add(o, k), K.le.add(o, k), K.le.trans(1n+Nat.add(o, k), Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)),
    (%K.add.succ(o, k) : Gc.Le(_, Sl.Slice.size(two)); %Equal.sym(Nat, Sl.Slice.size(two), Nat.add(o, 128n), K.add.comm(128n, o)) : Gc.Le(Nat.add(o, 1n+k), _); K.le.mono(o, 1n+k, 128n, K.lt.le(k, 128n, j))), K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two)))))

# The view of another lane
# ------------------------

def view.words(n: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +fine: Tail(two, bs, cs), +f: A.Fits(two), +hl: Gc.Le(2n+l, 64n), +hn: Gc.Le(n, Sl.Slice.size(two)), +e: {Mm.Buffers.at(u, 0) == Mm.Buffers.at(v, 0) : Maybe<&2, Mm.Buffer>},
  w: Sc.Words.same(n, v, bs, Gr.U(Nat.mul(1n+l, Sl.Slice.size(two))))) -> Sc.Words.same(n, u, cs, Gr.U(Nat.mul(1n+l, Sl.Slice.size(two)))):
  match n w:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, rest}:
      +q = U32.add(Gr.U(Nat.mul(1n+l, Sl.Slice.size(two))), Gr.U(p))
      +lt = K.le.lt(p, Sl.Slice.size(two), hn)
      (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(cs, 0, q), A.read.at(v, u, e, Gr.U(p)),
        Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(p)), Me.Read(bs, 0, q), Me.Read(cs, 0, q), x, Equal.sym(Maybe<&2, U32>, Me.Read(cs, 0, q), Me.Read(bs, 0, q), slice.word(l, p, two, bs, cs, fine, f, hl, lt)))),
        view.words(p, bs, cs, l, two, v, u, fine, f, hl, K.lt.weak(p, Sl.Slice.size(two), lt), e, rest))

def View.new(+bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, u => Gc.And(S.View.of(cs, 1n+l, two, u), A.Alike(v, u))>

def view.of(m: Maybe<&2, Mm.Buffer>, +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +em: {Mm.Buffers.at(v, 0) == m : Maybe<&2, Mm.Buffer>}, +fine: Tail(two, bs, cs), +f: A.Fits(two), +hl: Gc.Le(2n+l, 64n), w: Sc.Words.same(Sl.Slice.size(two), v, bs, Gr.U(Nat.mul(1n+l, Sl.Slice.size(two)))),
  +z: {W.Size.of(m) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}) -> View.new(bs, cs, l, two, v):
  match m em:
    case None{} _:
      K.none.some(U32, View.new(bs, cs, l, two, v), Gr.U(Sl.Slice.size(two)), z)
    case Some{+d} +ed:
      +u = Mm.Buffers.with(cs, 0, d)
      +e : A.Alike(v, u) = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 0), Some{d}, Mm.Buffers.at(v, 0), W.with.same(cs, 0, d), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 0), Some{d}, ed))
      (u, ((view.words(Sl.Slice.size(two), bs, cs, l, two, v, u, fine, f, hl, K.le.refl(Sl.Slice.size(two)), e, w),
        ((%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 0), Some{d}, W.with.same(cs, 0, d)) : {W.Size.of(_) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}; z),
          (W.with.other(cs, 0, d, 1, {==}), (W.with.other(cs, 0, d, 2, {==}), W.with.other(cs, 0, d, 3, {==}))))), e))

def view(+bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +fine: Tail(two, bs, cs), +f: A.Fits(two), +hl: Gc.Le(2n+l, 64n), h: S.View.of(bs, 1n+l, two, v)) -> View.new(bs, cs, l, two, v):
  match h:
    case Tuple{w, Tuple{z, _}}:
      view.of(Mm.Buffers.at(v, 0), bs, cs, l, two, v, {==}, fine, f, hl, w, z)

def root(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +fine: Tail(two, bs, cs), +f: A.Fits(two), +j: S.Yes(Nat.is_lt(U32.to_nat(i), 128n)), h: S.Link.is(bs, two, i, x)) -> S.Link.is(cs, two, i, x):
  Equal.trans(Maybe<&2, U32>, S.Link(cs, two, i), S.Link(bs, two, i), Some{x}, link.word(i, two, bs, cs, fine, f, j), h)

# LEMMA: the lanes from 1 to k are as they were
def quiet.lane(+n: Lr.Nums, +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +e: U32, +v: Mm.Buffers, h: A.Ages(v, two, e), c: A.Sound(n, v), nw: View.new(bs, cs, l, two, v)) -> Sigma<&2, &2, Mm.Buffers, u => Gc.And(Gc.And(S.View.of(cs, 1n+l, two, u), A.Sound(n, u)), A.Ages(u, two, e))>:
  (+u, (w, +s)) = nw
  (u, ((w, A.sound.at(n, v, u, s, c)), A.ages.at(v, u, two, e, s, h)))

def quiet(k: Nat, +n: Lr.Nums, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +e: U32, +fine: Tail(two, bs, cs), +f: A.Fits(two), +hk: Gc.Le(1n+k, 64n), h: A.Quiet(k, n, two, e, bs)) -> A.Quiet(k, n, two, e, cs):
  match k h:
    case 0n _:
      Unit{}
    case 1n++l Tuple{Tuple{+v, Tuple{Tuple{+w, c}, x}}, rest}:
      (quiet.lane(n, bs, cs, l, two, e, v, x, c, view(bs, cs, l, two, v, fine, f, hk, w)), quiet(l, n, bs, cs, two, e, fine, f, A.below(l, hk), rest))

def board.lane(+bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +r: U32, +e: U32, +v: Mm.Buffers, h: A.Shows.none(v, two, r, e), n: View.new(bs, cs, l, two, v)) -> N.Board.quiet(cs, two, r, e, 1n+l):
  (+w, (x, y)) = h
  (+u, (z, +s)) = n
  (u, (z, (w, (A.link.at(v, u, two, U32.add(109, U32.mul(5, r)), w, s, x), y))))

# the first lane shows nothing: its word is the same in control, before and after
def view.word(+cs: Mm.Buffers, +two: Nat, +u: Mm.Buffers, +i: U32, +x: U32, +f: A.Fits(two), +j: S.Yes(Nat.is_lt(U32.to_nat(i), 128n)), w: S.View.of(cs, 0n, two, u), h: S.Link.is(cs, two, i, x)) -> S.Link.is(u, two, i, x):
  +o = Sl.Slice.links(two)
  +k = U32.to_nat(i)
  +q = Nat.add(o, k)
  +e : {U32.add(Gr.U(o), i) == Gr.U(q) : U32} = Equal.trans(U32, U32.add(Gr.U(o), i), U32.add(Gr.U(o), Gr.U(k)), Gr.U(q), Equal.cong(U32, U32, y => U32.add(Gr.U(o), y), i, Gr.U(k), Equal.trans(U32, i, U32.from_nat(k), Gr.U(k), Equal.sym(U32, U32.from_nat(k), i, Na.from.to(i)), Nm.u32.from(k))), Gr.add.nat(o, k))
  %Equal.sym(U32, U32.add(Gr.U(o), i), Gr.U(q), e) : {Me.Read(u, 0, _) == Some{x} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(q)), Me.Read(cs, 0, U32.add(Gr.U(0n), Gr.U(q))), Some{x}, Sc.words.at(Sl.Slice.size(two), u, cs, Gr.U(0n), q, (%Equal.sym(Nat, Sl.Slice.size(two), Nat.add(o, 128n), K.add.comm(128n, o)) : {Nat.is_lt(q, _) == True{} : Bool}; K.le.lt(q, Nat.add(o, 128n), (%K.add.succ(o, k) : Gc.Le(_, Nat.add(o, 128n)); K.le.mono(o, 1n+k, 128n, K.lt.le(k, 128n, j))))),
    K.p2.fst(Sc.Words.same(Sl.Slice.size(two), u, cs, Gr.U(0n)), K.P2({W.Size(u, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, Sc.Shared.same(u, cs)), w)),
    (%Equal.sym(U32, U32.add(Gr.U(0n), Gr.U(q)), Gr.U(q), A.zero.add(Gr.U(q))) : {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>}; %e : {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>}; h))

def board.first(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +v: Mm.Buffers, +fine: Tail(two, bs, cs), +f: A.Fits(two), +hr: S.Yes(U32.is_lt(r, 2)), h: A.Shows.none(v, two, r, e), z: S.View.of(bs, 0n, two, v), y: First(two, cs)) -> N.Board.quiet(cs, two, r, e, 0n):
  (+w, (x, q)) = h
  (+u, +p) = y
  +i = U32.add(109, U32.mul(5, r))
  (u, (p, (w, (view.word(cs, two, u, i, w, f, A.near.board(r, hr), p, root(bs, cs, two, i, w, fine, f, A.near.board(r, hr), A.view.read(v, bs, two, U32.add(Gr.U(Sl.Slice.links(two)), i), w, f, z, x))), q))))

def boards(k: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +fine: Tail(two, bs, cs), +f: A.Fits(two), +hr: S.Yes(U32.is_lt(r, 2)), +hk: Gc.Le(k, 64n), +z: First(two, cs), h: N.Boards.quiet(k, bs, two, r, e)) -> N.Boards.quiet(k, cs, two, r, e):
  match k h:
    case 0n _:
      Unit{}
    case 1n Tuple{Tuple{+v, Tuple{+w, x}}, _}:
      (board.first(bs, cs, two, r, e, v, fine, f, hr, x, w, z), Unit{})
    case 2n++l Tuple{Tuple{+v, Tuple{+w, x}}, rest}:
      (board.lane(bs, cs, l, two, r, e, v, x, view(bs, cs, l, two, v, fine, f, hk, w)), boards(1n+l, bs, cs, two, r, e, fine, f, hr, A.below(l, hk), z, rest))

def bank.lane(+bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: U32, +v: Mm.Buffers, +fine: Tail(two, bs, cs), +f: A.Fits(two), +c: A.Near.link(U32.add(G.At.away(), S.Class(1n+l))),
  h: Sigma<&2, &2, U32, x => Sigma<&2, &2, U32, y => Gc.And(S.Link.is(v, two, G.At.parity(), x), Gc.And(S.Link.is(bs, two, U32.add(G.At.away(), S.Class(1n+l)), y), {U32.xor(x, y) == b : U32}))>>, n: View.new(bs, cs, l, two, v)) -> S.Bank.of(cs, two, b, 1n+l):
  (+x, (+y, (p, (q, z)))) = h
  (+u, (w, +s)) = n
  (u, (w, (x, (y, (A.link.at(v, u, two, G.At.parity(), x, s, p), (root(bs, cs, two, U32.add(G.At.away(), S.Class(1n+l)), y, fine, f, c, q), z))))))

def banks.next(k: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +r: U32, +o: Nat, +w: Nat, +fine: Tail(two, bs, cs), +f: A.Fits(two), +hk: Gc.Le(1n+k, 64n), +hc: S.Yes(A.Classes(k)), h: N.Banks.next(k, bs, two, r, o, w)) -> N.Banks.next(k, cs, two, r, o, w):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Tuple{+v, Tuple{+z, x}}, rest}:
      +small = Nat.is_lt(U32.to_nat(U32.add(G.At.away(), S.Class(1n+p))), 128n)
      (bank.lane(bs, cs, p, two, N.Bank.next(r, o, w, 1n+p), v, fine, f, K.and.l(small, A.Classes(p), hc), x, view(bs, cs, p, two, v, fine, f, hk, z)), banks.next(p, bs, cs, two, r, o, w, fine, f, A.below(p, hk), K.and.r(small, A.Classes(p), hc), rest))

def banks(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +r: U32, +o: Nat, +w: Nat, +fine: Tail(two, bs, cs), +f: A.Fits(two), h: N.Banks.now(bs, two, r, o, w)) -> N.Banks.now(cs, two, r, o, w):
  (lt, (p, n)) = h
  (lt, (root(bs, cs, two, G.At.parity(), N.Bank.next(r, o, w, 0n), fine, f, {==}, p), banks.next(63n, bs, cs, two, r, o, w, fine, f, {==}, {==}, n)))

def first.width(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +r: U32, +w: Nat, +fine: Tail(two, bs, cs), +f: A.Fits(two), +hr: S.Yes(U32.is_lt(r, 2)), h: A.First.width(bs, two, r, w)) -> A.First.width(cs, two, r, w):
  match h:
    case Inl{Tuple{m, Tuple{+x, Tuple{l, n}}}}:
      Inl{(m, (x, (root(bs, cs, two, U32.add(G.At.width(), r), x, fine, f, A.near.width(r, hr), l), n)))}
    case Inr{l}:
      Inr{root(bs, cs, two, U32.add(G.At.width(), r), Gr.U(w), fine, f, A.near.width(r, hr), l)}

def firsts(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +w: Nat, +fine: Tail(two, bs, cs), +f: A.Fits(two), +hr: S.Yes(U32.is_lt(r, 2)), h: N.Firsts(bs, two, r, e, w, 0, 0, 0, 0)) -> N.Firsts(cs, two, r, e, w, 0, 0, 0, 0):
  (x, (y, z)) = h
  (root(bs, cs, two, U32.add(G.At.epochs(), r), e, fine, f, A.near.epochs(r, hr), x), (first.width(bs, cs, two, r, w, fine, f, hr, y), root(bs, cs, two, U32.add(G.At.pieces(), r), N.Pieces.word(0, 0, 0, 0), fine, f, A.near.pieces(r, hr), z)))

# LEMMA: such a run keeps all that Boots says of the other lanes
def rest(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +fine: Tail(N.Prog.two(g), bs, cs), +z: First(N.Prog.two(g), cs), h: A.Rest(g, r, e, w, bs)) -> A.Rest(g, r, e, w, cs):
  (((+f, +hw), (ls, b)), (fs, (+lt, ks))) = h
  +two = N.Prog.two(g)
  (((f, hw), (quiet(63n, N.Prog.nums(g), bs, cs, two, e, fine, f, {==}, ls), boards(w, bs, cs, two, r, e, fine, f, lt, hw, z, b))), (firsts(bs, cs, two, r, e, w, fine, f, lt, fs), banks(bs, cs, two, r, w, w, fine, f, (lt, ks))))

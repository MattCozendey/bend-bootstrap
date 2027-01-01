# What the first lane says, and the boards, when the end of a lane changed only its words
# ========================================================================================
#
# On top of lanes_still_state.bend: the boards that this end does not write, the checkpoint and the pieces, a stop, and the words that the first lane says to all others.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/banks.bend as Bk
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boards.bend as B
import ./lanes_control.bend as Co
import ./lanes_words.bend as Lw
import ./lanes_sees.bend as Se
import ./lanes_still.bend as Q
import ./lanes_still_lane.bend as L
import ./lanes_still_task.bend as T
import ./lanes_still_state.bend as A
import ./lanes_used.bend as Us

# The boards
# ----------

# the board of the lane i in the bank c is none that the lane l writes: it is in the other bank, or it is of another lane
def Other(+l: Nat, +r: Bool, +i: Nat, +c: Bool) -> Data:
  Gc.Alt({c == Bool.not(r) : Bool}, {Nat.is_eq(i, l) == False{} : Bool})

def far.bank(r: Bool, k: Nat, h: Gc.Le(1n+k, 5n)) -> {Q.Is.link(r, Bt.Place(Bool.not(r), k)) == False{} : Bool}:
  match r k h:
    case True{} 0n _:
      {==}
    case False{} 0n _:
      {==}
    case +r 1n+k h:
      A.record.word(r, k, h)

def far(+l: Nat, +r: Bool, +i: Nat, +c: Bool, +k: Nat, +hk: Gc.Le(1n+k, 5n), h: Other(l, r, i, c)) -> {Nat.is_eq(i, l) && Q.Is.link(r, Bt.Place(c, k)) == False{} : Bool}:
  match h:
    case Inl{e}:
      %Equal.sym(Bool, c, Bool.not(r), e) : {Nat.is_eq(i, l) && Q.Is.link(r, Bt.Place(_, k)) == False{} : Bool}
      Q.loose.no(Nat.is_eq(i, l), Q.Is.link(r, Bt.Place(Bool.not(r), k)), far.bank(r, k, hk))
    case Inr{e}:
      %Equal.sym(Bool, Nat.is_eq(i, l), False{}, e) : {_ && Q.Is.link(r, Bt.Place(c, k)) == False{} : Bool}
      {==}

def low(c: Bool, +k: Nat, +hk: Gc.Le(1n+k, 5n)) -> Gc.Le(1n+Bt.Place(c, k), 128n):
  match c:
    case True{}:
      K.le.trans(1n+k, 5n, 14n, hk, {==})
    case False{}:
      K.le.trans(1n+k, 5n, 19n, hk, {==})

# the word k of the board
def board.word(+l: Nat, +r: Bool, +two: Nat, +i: Nat, +c: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, +x: U32, +m: Q.Sim(Nat.is_eq(i, l), r, two, v, u), +f: Other(l, r, i, c), +hk: Gc.Le(1n+k, 5n), h: S.Link.is(v, two, Gr.U(Bt.Place(c, k)), x)) -> S.Link.is(u, two, Gr.U(Bt.Place(c, k)), x):
  Q.link.at(Nat.is_eq(i, l), r, two, v, u, Bt.Place(c, k), x, m, low(c, k, hk), far(l, r, i, c, k, hk, f), h)

def board.head(+l: Nat, +r: Bool, +two: Nat, +i: Nat, +c: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +x: U32, +m: Q.Sim(Nat.is_eq(i, l), r, two, v, u), +f: Other(l, r, i, c), h: S.Link.is(v, two, U32.add(109, U32.mul(5, Me.Bit(c))), x)) -> S.Link.is(u, two, U32.add(109, U32.mul(5, Me.Bit(c))), x):
  +e = B.place.zero(c)
  %Equal.sym(U32, U32.add(109, U32.mul(5, Me.Bit(c))), Gr.U(Bt.Place(c, 0n)), e) : S.Link.is(u, two, _, x)
  board.word(l, r, two, i, c, v, u, 0n, x, m, f, {==}, (%e : S.Link.is(v, two, _, x); h))

def inc(+c: Bool, +j: Nat) -> {U32.inc(Gr.U(Bt.Place(c, 1n+j))) == Gr.U(Bt.Place(c, 2n+j)) : U32}:
  Equal.trans(U32, U32.inc(Gr.U(Bt.Place(c, 1n+j))), Gr.U(1n+Bt.Place(c, 1n+j)), Gr.U(Bt.Place(c, 2n+j)), B.next(Bt.Place(c, 1n+j)), Equal.sym(U32, Gr.U(Bt.Place(c, 2n+j)), Gr.U(1n+Bt.Place(c, 1n+j)), B.place.next(c, 1n+j)))

def records(ids: List<&2, Nat>, +j: Nat, +l: Nat, +r: Bool, +two: Nat, +i: Nat, +c: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(Nat.is_eq(i, l), r, two, v, u), +f: Other(l, r, i, c), +hj: Gc.Le(Nat.add(j, List.length(&2, Nat, ids)), 4n), h: S.Board.records(ids, v, two, Gr.U(Bt.Place(c, 1n+j)))) -> S.Board.records(ids, u, two, Gr.U(Bt.Place(c, 1n+j))):
  match ids hj h:
    case Nil{} _ _:
      Unit{}
    case Con{+id, +rest} +hj Tuple{a, more}:
      +hk = {(%K.add.succ(j, List.length(&2, Nat, rest)) : Gc.Le(_, 4n); hj) : Gc.Le(1n+Nat.add(j, List.length(&2, Nat, rest)), 4n)}
      (board.word(l, r, two, i, c, v, u, 1n+j, S.Bytes(id), m, f, K.le.trans(1n+j, 1n+Nat.add(j, List.length(&2, Nat, rest)), 4n, K.le.add(j, List.length(&2, Nat, rest)), hk), a),
        (%Equal.sym(U32, U32.inc(Gr.U(Bt.Place(c, 1n+j))), Gr.U(Bt.Place(c, 2n+j)), inc(c, j)) : S.Board.records(rest, u, two, _); records(rest, 1n+j, l, r, two, i, c, v, u, m, f, hk, (%inc(c, j) : S.Board.records(rest, v, two, _); more))))

def records.one(+ids: List<&2, Nat>, +l: Nat, +r: Bool, +two: Nat, +i: Nat, +c: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(Nat.is_eq(i, l), r, two, v, u), +f: Other(l, r, i, c), +hj: Gc.Le(List.length(&2, Nat, ids), 4n), h: S.Board.records(ids, v, two, U32.add(110, U32.mul(5, Me.Bit(c))))) -> S.Board.records(ids, u, two, U32.add(110, U32.mul(5, Me.Bit(c)))):
  +e = B.place.one(c)
  %Equal.sym(U32, U32.add(110, U32.mul(5, Me.Bit(c))), Gr.U(Bt.Place(c, 1n)), e) : S.Board.records(ids, u, two, _)
  records(ids, 0n, l, r, two, i, c, v, u, m, f, hj, (%e : S.Board.records(ids, v, two, _); h))

# what a board says
def Board(+two: Nat, +c: Bool, +e: U32, +ts: A.Tasks(), +i: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, U32.add(109, U32.mul(5, Me.Bit(c))), w), Gc.Alt(Gc.And(N.Board.epoch(w, U32.sub(e, 1)), S.Yes(U32.is_lt(0, e))), Gc.And(N.Board.epoch(w, e), Hp.Ex(S.Board, x => Gc.And({w == S.Board.word(x, e) : U32}, Gc.And(Gc.And(S.Board.ids.fine(x, ts, i), N.Board.small(x)),
    S.Board.records(S.Board.offers(x), v, two, U32.add(110, U32.mul(5, Me.Bit(c)))))))))))

def board.of(+l: Nat, +r: Bool, +two: Nat, +i: Nat, +c: Bool, +e: U32, +ts: A.Tasks(), +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(Nat.is_eq(i, l), r, two, v, u), +f: Other(l, r, i, c), h: Board(two, c, e, ts, i, v)) -> Board(two, c, e, ts, i, u):
  match h:
    case Tuple{+w, Tuple{a, Inl{a1}}}:
      (w, (board.head(l, r, two, i, c, v, u, w, m, f, a), Inl{a1}))
    case Tuple{+w, Tuple{a, Inr{Tuple{a1, Tuple{+x, Tuple{a2, Tuple{Tuple{+a3, a4}, a5}}}}}}}:
      (w, (board.head(l, r, two, i, c, v, u, w, m, f, a), Inr{(a1, (x, (a2, ((a3, a4), records.one(S.Board.offers(x), l, r, two, i, c, v, u, m, f, B.ids.few(x, ts, i, a3), a5)))))}))

def board.seen(+l: Nat, +r: Bool, +two: Nat, +i: Nat, +c: Bool, +e: U32, +ts: A.Tasks(), +v: Mm.Buffers, +cs: Mm.Buffers, +f: Other(l, r, i, c), h: Board(two, c, e, ts, i, v), z: Q.Seen(Nat.is_eq(i, l), r, i, two, v, cs)) -> N.Board.now(cs, two, Me.Bit(c), e, ts, i):
  match z:
    case (+u, (vw, +m)):
      (u, (vw, board.of(l, r, two, i, c, e, ts, v, u, m, f, h)))

def board(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: Nat, +c: Bool, +e: U32, +ts: A.Tasks(), +n: A.Ended(l, r, two, bs, cs), +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, +f: Other(l, r, i, c), h: N.Board.now(bs, two, Me.Bit(c), e, ts, i)) -> N.Board.now(cs, two, Me.Bit(c), e, ts, i):
  match h:
    case (+v, (+vw, a)):
      board.seen(l, r, two, i, c, e, ts, v, cs, f, a, A.seen(l, r, two, bs, cs, n, i, v, hi, vw))

# whether the first k boards of the bank c are such ones
def Others(+l: Nat, +r: Bool, +k: Nat, +c: Bool) -> Data:
  Gc.Alt({c == Bool.not(r) : Bool}, Gc.Le(k, l))

def before(l: Nat, i: Nat, h: Gc.Le(1n+i, l)) -> {Nat.is_eq(i, l) == False{} : Bool}:
  match l i h:
    case 0n i h:
      K.ff(({Nat.is_eq(i, 0n) == False{} : Bool}), h)
    case 1n+_ 0n _:
      {==}
    case 1n+l 1n+i h:
      before(l, i, h)

def others.one(+l: Nat, +r: Bool, +i: Nat, +c: Bool, h: Others(l, r, 1n+i, c)) -> Other(l, r, i, c):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{before(l, i, e)}

def others.less(+l: Nat, +r: Bool, +i: Nat, +c: Bool, h: Others(l, r, 1n+i, c)) -> Others(l, r, i, c):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{+e}:
      Inr{K.le.trans(i, 1n+i, l, K.le.succ(i, i, K.le.refl(i)), e)}

def boards(k: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +c: Bool, +e: U32, +ts: A.Tasks(), +n: A.Ended(l, r, two, bs, cs), +hk: Gc.Le(k, 64n), +f: Others(l, r, k, c), h: N.Boards.now(k, bs, two, Me.Bit(c), e, ts)) -> N.Boards.now(k, cs, two, Me.Bit(c), e, ts):
  match k hk f h:
    case 0n _ _ _:
      Unit{}
    case 1n++i +hk +f Tuple{a, more}:
      (board(l, r, two, bs, cs, i, c, e, ts, n, K.le.lt(i, 64n, hk), others.one(l, r, i, c, f), a), boards(i, l, r, two, bs, cs, c, e, ts, n, K.le.trans(i, 1n+i, 64n, K.le.succ(i, i, K.le.refl(i)), hk), others.less(l, r, i, c, f), more))

def quiet.seen(+l: Nat, +r: Bool, +two: Nat, +i: Nat, +c: Bool, +v: Mm.Buffers, +cs: Mm.Buffers, +w: U32, -X: Data, +f: Other(l, r, i, c), h: S.Link.is(v, two, U32.add(109, U32.mul(5, Me.Bit(c))), w), x: X, z: Q.Seen(Nat.is_eq(i, l), r, i, two, v, cs)) -> Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, i, two, u), Gc.And(S.Link.is(u, two, U32.add(109, U32.mul(5, Me.Bit(c))), w), X))):
  match z:
    case (+u, (vw, +m)):
      (u, (vw, (board.head(l, r, two, i, c, v, u, w, m, f, h), x)))

def Low(+e: U32, +w: U32) -> Data:
  Gc.Alt(Gc.And(N.Board.epoch(w, U32.sub(e, 1)), S.Yes(U32.is_lt(0, e))), Gc.And(N.Board.epoch(w, e), {U32.and(w, 29) == 0 : U32}))

def with(+cs: Mm.Buffers, +two: Nat, +i: Nat, +q: U32, +w: U32, -X: U32 -> Data, h: Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, i, two, u), Gc.And(S.Link.is(u, two, q, w), X(w))))) -> Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, i, two, u), Hp.Ex(U32, w => Gc.And(S.Link.is(u, two, q, w), X(w))))):
  match h:
    case (+u, (vw, (a, x))):
      (u, (vw, (w, (a, x))))

def quiet(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: Nat, +c: Bool, +e: U32, +n: A.Ended(l, r, two, bs, cs), +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, +f: Other(l, r, i, c), h: N.Board.quiet(bs, two, Me.Bit(c), e, i)) -> N.Board.quiet(cs, two, Me.Bit(c), e, i):
  match h:
    case (+v, (+vw, (+w, (a, x)))):
      with(cs, two, i, U32.add(109, U32.mul(5, Me.Bit(c))), w, w => Low(e, w), quiet.seen(l, r, two, i, c, v, cs, w, Low(e, w), f, a, x, A.seen(l, r, two, bs, cs, n, i, v, hi, vw)))

def quiets(k: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +c: Bool, +e: U32, +n: A.Ended(l, r, two, bs, cs), +hk: Gc.Le(k, 64n), +f: Others(l, r, k, c), h: N.Boards.quiet(k, bs, two, Me.Bit(c), e)) -> N.Boards.quiet(k, cs, two, Me.Bit(c), e):
  match k hk f h:
    case 0n _ _ _:
      Unit{}
    case 1n++i +hk +f Tuple{a, more}:
      (quiet(l, r, two, bs, cs, i, c, e, n, K.le.lt(i, 64n, hk), others.one(l, r, i, c, f), a), quiets(i, l, r, two, bs, cs, c, e, n, K.le.trans(i, 1n+i, 64n, K.le.succ(i, i, K.le.refl(i)), hk), others.less(l, r, i, c, f), more))

def Known(+e: U32, +w: U32) -> Data:
  N.Board.epoch(w, e)

def knowns(k: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +c: Bool, +e: U32, +n: A.Ended(l, r, two, bs, cs), +hk: Gc.Le(1n+k, 64n), +f: Others(l, r, 1n+k, c), h: N.Boards.known(k, bs, two, Me.Bit(c), e)) -> N.Boards.known(k, cs, two, Me.Bit(c), e):
  match k hk f h:
    case 0n _ _ _:
      Unit{}
    case 1n++i +hk +f Tuple{Tuple{+v, Tuple{+vw, Tuple{+w, Tuple{a, x}}}}, more}:
      (with(cs, two, 1n+i, U32.add(109, U32.mul(5, Me.Bit(c))), w, w => Known(e, w), quiet.seen(l, r, two, 1n+i, c, v, cs, w, Known(e, w), others.one(l, r, 1n+i, c, f), a, x, A.seen(l, r, two, bs, cs, n, 1n+i, v, K.le.lt(1n+i, 64n, hk), vw))),
        knowns(i, l, r, two, bs, cs, c, e, n, K.le.trans(1n+i, 2n+i, 64n, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), hk), others.less(l, r, 1n+i, c, f), more))

def Paged(+e: U32, +ks: S.Cells, +p: U32, +k: U32, +c: U32, +l: Nat, +w: U32) -> Data:
  Gc.Alt(Gc.And(Gc.And(N.Board.epoch(w, U32.sub(e, 1)), S.Yes(U32.is_lt(0, e))), N.Piece.free(l, ks, p, k, c)),
    Gc.And(Gc.And(N.Board.epoch(w, e), Gc.Alt(Gc.Le(1n+l, U32.to_nat(k)), Gc.And({U32.and(w, 1) == 0 : U32}, {U32.and(U32.shrn(w, 5n), 2047) == 0 : U32}))), Gc.And(Gc.Le(U32.to_nat(U32.and(U32.shrn(w, 5n), 2047)), N.Piece.pages(c)), Gc.Alt({S.Spaces.of(N.Cells.lanes(ks), 1n+l) == None{} : Maybe<&2, S.Space>}, Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), 1n+l) == Some{s} : Maybe<&2, S.Space>},
      Gc.Le(N.Space.old(s), Nat.add(Nat.mul(U32.to_nat(U32.and(U32.shrn(w, 5n), 2047)), N.Page.words()), N.Spot.start(N.Piece.spot(l, p, c))))))))))

def paged(+cs: Mm.Buffers, +two: Nat, +i: Nat, +q: U32, +w: U32, -X: U32 -> Data, h: Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, i, two, u), Gc.And(S.Link.is(u, two, q, w), X(w))))) -> Hp.Ex(U32, w => Gc.And(N.Lane.link(cs, two, i, q, w), X(w))):
  match h:
    case (+u, (vw, (a, x))):
      (w, ((u, (vw, a)), x))

def pages(k: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +c: Bool, +e: U32, +ks: S.Cells, +p: U32, +m: U32, +cl: U32, +n: A.Ended(l, r, two, bs, cs), +hk: Gc.Le(1n+k, 64n), +f: Others(l, r, 1n+k, c), h: N.Boards.pages(k, bs, two, Me.Bit(c), e, ks, p, m, cl)) -> N.Boards.pages(k, cs, two, Me.Bit(c), e, ks, p, m, cl):
  match k hk f h:
    case 0n _ _ _:
      Unit{}
    case 1n++i +hk +f Tuple{Tuple{+w, Tuple{Tuple{+v, Tuple{+vw, a}}, x}}, more}:
      (paged(cs, two, 1n+i, U32.add(109, U32.mul(5, Me.Bit(c))), w, w => Paged(e, ks, p, m, cl, i, w), quiet.seen(l, r, two, 1n+i, c, v, cs, w, Paged(e, ks, p, m, cl, i, w), others.one(l, r, 1n+i, c, f), a, x, A.seen(l, r, two, bs, cs, n, 1n+i, v, K.le.lt(1n+i, 64n, hk), vw))),
        pages(i, l, r, two, bs, cs, c, e, ks, p, m, cl, n, K.le.trans(1n+i, 2n+i, 64n, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), hk), others.less(l, r, 1n+i, c, f), more))

# The first lane
# --------------

def asks(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: N.Root.now(v, two)) -> N.Root.now(u, two):
  match h:
    case ((+x, (a, c)), ((+y, (d, e)), (ls, us))):
      ((x, (Q.link(b, r, two, v, u, 123n, x, m, {==}, {==}, a), c)), ((y, (Q.link(b, r, two, v, u, 100n, y, m, {==}, {==}, d), e)), (Us.less(two, v, u, +z => z0 => Q.link(b, r, two, v, u, 57n, z, m, {==}, {==}, z0), ls), Us.used(two, v, u, +z => z0 => Q.link(b, r, two, v, u, 49n, z, m, {==}, {==}, z0), +z => z0 => Q.link(b, r, two, v, u, 80n, z, m, {==}, {==}, z0), +z => z0 => Q.link(b, r, two, v, u, 84n, z, m, {==}, {==}, z0), us))))

def pieces(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +z: U32, +p: U32, +k: U32, +c: U32, +ks: S.Cells, +m: Q.Sim(b, r, two, v, u), h: N.Pieces.are(v, two, z, p, k, c, ks)) -> N.Pieces.are(u, two, z, p, k, c, ks):
  match h:
    case Inl{Tuple{a, Tuple{a1, Tuple{a2, Tuple{a3, a4}}}}}:
      Inl{(a, (Q.link(b, r, two, v, u, 54n, p, m, {==}, {==}, a1), (Q.link(b, r, two, v, u, 55n, k, m, {==}, {==}, a2), (Q.link(b, r, two, v, u, 100n, c, m, {==}, {==}, a3), a4))))}
    case Inr{a}:
      Inr{a}

def root.idle(+g: N.Prog, +ts: A.Tasks(), +ks: S.Cells, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, N.Prog.two(g), v, u), h: N.Root.idle(g, ts, ks, v)) -> N.Root.idle(g, ts, ks, u):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{Tuple{a, Tuple{c, d}}, Tuple{+x, Tuple{a1, a2}}}}:
      Inr{((Q.link(b, r, N.Prog.two(g), v, u, 17n, 0, m, {==}, {==}, a), (Q.link(b, r, N.Prog.two(g), v, u, 44n, 0, m, {==}, {==}, c), Q.link(b, r, N.Prog.two(g), v, u, 45n, 0, m, {==}, {==}, d))), (x, (a1, T.rests(N.Prog.nums(g), ks, b, r, N.Prog.two(g), v, u, x, m, a2))))}

def ends(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +end: Nat, +m: Q.Sim(b, r, two, v, u), h: N.Check.ends(v, end)) -> N.Check.ends(u, end):
  match h:
    case (+e, (a, c)):
      (e, (L.adr(b, r, two, v, u, 14n, 28n, e, {==}, {==}, m, {==}, {==}, {==}, a), c))

def check.regs(+y: Rt.Layout, +b: Bool, +r: Bool, +two: Nat, h: Ss.Here, +v: Mm.Buffers, +u: Mm.Buffers, +k: List<&2, Nt.Wd>, +e: Nat, +m: Q.Sim(b, r, two, v, u), x: N.Check.regs(y, two, h, v, k, e)) -> N.Check.regs(y, two, h, u, k, e):
  match h x:
    case Ss.Here{_, Gc.Regs{_, _, +from, +to, +top, +full, +end, _}, _, _, _} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, Tuple{a7, Tuple{a8, Tuple{a9, a10}}}}}}}}}:
      (a1, (a2, (a3, (a4, (Q.link(b, r, two, v, u, 60n, S.Bytes(Gc.Wd.place(from)), m, {==}, {==}, a5), (Q.link(b, r, two, v, u, 61n, S.Bytes(Gc.Wd.place(to)), m, {==}, {==}, a6), (Q.link(b, r, two, v, u, 62n, S.Bytes(top), m, {==}, {==}, a7), (Q.link(b, r, two, v, u, 63n, S.Bytes(full), m, {==}, {==}, a8), (a9, ends(b, r, two, v, u, end, m, a10))))))))))

def check.at(g: N.Prog, +q: Ss.Fix, ks: S.Cells, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, ck: Maybe<&2, Ss.Call>, +e: Nat, +m: Q.Sim(b, r, N.Prog.two(g), v, u), h: N.Check.at(g, q, ks, v, ck, e)) -> N.Check.at(g, q, ks, u, ck, e):
  match g ks ck m h:
    case N.Prog{_, _, _, _, +two, _} S.Cells{_, _, _, _} None{} +m h:
      Q.link(b, r, two, v, u, 124n, 0, m, {==}, {==}, h)
    case N.Prog{_, _, +y, _, +two, _} S.Cells{+k, _, _, _} Some{_} +m Tuple{+h, Tuple{+a, Tuple{+at, Tuple{+ws, Tuple{Tuple{a1, a2}, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, Tuple{a7, Tuple{a8, Tuple{a9, Tuple{c1, c2}}}}}}}}}}}}}:
      (h, (a, (at, (ws, ((Q.link(b, r, two, v, u, 124n, S.Bytes(e), m, {==}, {==}, a1), a2), (Q.link(b, r, two, v, u, 58n, S.Bytes(a), m, {==}, {==}, a3), (Q.link(b, r, two, v, u, 59n, at, m, {==}, {==}, a4), (a5, (a6, (a7, (a8, (a9, (check.regs(y, b, r, two, h, v, u, k, e, m, c1), c2)))))))))))))

def hole(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: Nat, +z: U32, ks: S.Cells, +m: Q.Sim(b, r, two, v, u), h: N.Hole.now(v, two, e, z, ks)) -> N.Hole.now(u, two, e, z, ks):
  match ks h:
    case S.Cells{_, _, _, _} Tuple{+x, Tuple{a, c}}:
      (x, (Q.link(b, r, two, v, u, 125n, S.Bytes(x), m, {==}, {==}, a), c))

def rests(ss: List<&2, S.Lane>, +y: Rt.Layout, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +z: U32, +ck: Maybe<&2, Ss.Call>, +e: Nat, +m: Q.Sim(b, r, two, v, u), h: N.Root.rests(ss, y, two, v, z, ck, e)) -> N.Root.rests(ss, y, two, u, z, ck, e):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{_, _}, _} Inl{a}:
      Inl{a}
    case Con{S.Lane{_, _}, _} Inr{Tuple{+x, Tuple{a, c}}}:
      Inr{(x, (Q.link(b, r, two, v, u, 100n, x, m, {==}, {==}, a), c))}

def room(ck: Maybe<&2, Ss.Call>, ss: List<&2, S.Lane>, +y: Rt.Layout, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: Nat, +m: Q.Sim(b, r, two, v, u), h: N.Root.room(ck, ss, y, two, v, e)) -> N.Root.room(ck, ss, y, two, u, e):
  match ck ss h:
    case Some{_} Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, _} Tuple{+x, Tuple{a, c}}:
      (x, (Q.link(b, r, two, v, u, 100n, x, m, {==}, {==}, a), c))
    case Some{_} Nil{} _:
      Unit{}
    case None{} _ _:
      Unit{}

def told.check(ck: Maybe<&2, Ss.Call>, g: N.Prog, ks: S.Cells, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +mo: U32, +e: Nat, +m: Q.Sim(b, r, N.Prog.two(g), v, u), h: N.Check.told(ck, g, ks, v, mo, e)) -> N.Check.told(ck, g, ks, u, mo, e):
  match ck g ks m h:
    case None{} N.Prog{_, _, _, _, _, _} S.Cells{_, _, _, _} _ h0:
      h0
    case Some{_} N.Prog{_, +n, +y, _, +two, +ms} S.Cells{+k, _, _, _} +m Tuple{+t, Tuple{a, Tuple{c, d}}}:
      (t, (Q.link(b, r, two, v, u, 62n, S.Bytes(t), m, {==}, {==}, a), (c, Co.words1(Hp.Mem.words(Nat.sub(t, Rt.Layout.old(y)), k, Rt.Layout.old(y)), v, u, Q.memory(b, r, two, v, u, m), Lw.Marked(n, ms), Rt.Layout.old(y), d))))

# a program that made no offer yet, and one that asked for the memory of the pieces
def new(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +z: U32, +m: Q.Sim(b, r, two, v, u), h: N.New.now(v, two, z)) -> N.New.now(u, two, z):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, Tuple{Tuple{c, d}, Tuple{e, f}}}}:
      Inr{(Q.link(b, r, two, v, u, 124n, 0, m, {==}, {==}, a), ((Q.link(b, r, two, v, u, 20n, 0, m, {==}, {==}, c), Q.link(b, r, two, v, u, 21n, 0, m, {==}, {==}, d)), (Q.link(b, r, two, v, u, 44n, 0, m, {==}, {==}, e), Q.link(b, r, two, v, u, 45n, 0, m, {==}, {==}, f))))}

def asked(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +z: U32, +m: Q.Sim(b, r, two, v, u), h: N.Asked.now(v, two, z)) -> N.Asked.now(u, two, z):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{+x, Tuple{+n, Tuple{+k, Tuple{Tuple{a, c}, d}}}}}:
      Inr{(x, (n, (k, ((Q.link(b, r, two, v, u, 55n, x, m, {==}, {==}, a), Q.link(b, r, two, v, u, 57n, n, m, {==}, {==}, c)), d))))}

def memory(+g: N.Prog, +q: Ss.Fix, +ks: S.Cells, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +z: U32, +ck: Maybe<&2, Ss.Call>, +m: Q.Sim(b, r, N.Prog.two(g), v, u), h: N.Memory.now(g, q, ks, v, z, ck)) -> N.Memory.now(g, q, ks, u, z, ck):
  match h:
    case ((+e, (a1, (a2, (a3, (a4, (a5, (a6, a7))))))), c):
      ((e, (check.at(g, q, ks, b, r, v, u, ck, e, m, a1), (a2, (hole(b, r, N.Prog.two(g), v, u, e, z, ks, m, a3), (Q.link(b, r, N.Prog.two(g), v, u, 127n, 0, m, {==}, {==}, a4), (rests(N.Cells.lanes(ks), N.Prog.layout(g), b, r, N.Prog.two(g), v, u, z, ck, e, m, a5), (room(ck, N.Cells.lanes(ks), N.Prog.layout(g), b, r, N.Prog.two(g), v, u, e, m, a6), told.check(ck, g, ks, b, r, v, u, z, e, m, a7)))))))), c)

# A stop
# ------

def held.of(+j: Nat, +ps: List<&2, Gc.Spot>, +b: Bool, +r: Bool, +two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), e: Sc.Shared.same(u, v), h: N.Halted.held(j, ps, w, v, two)) -> N.Halted.held(j, ps, w, u, two):
  match e h:
    case _ Inl{a}:
      Inl{L.view.same(0n, b, r, two, w, v, u, m, a)}
    case Tuple{+e1, Tuple{+e2, +e3}} Inr{Tuple{z, Tuple{p, Tuple{c, Tuple{x2, Tuple{x3, k}}}}}}:
      Inr{(z, (Se.spots.moved(ps, w, v, u, L.back(v, u, 1, e1), p), (Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(v, 1), W.Size(w, 1), Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, d => W.Size.of(d), Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), e1), c),
        (L.buffer(w, v, u, 2, e2, x2), (L.buffer(w, v, u, 3, e3, x3), L.machine(Nat.sub(Sl.Slice.links(two), 16n), b, r, two, w, v, u, m, L.rest(two), k))))))}

def held(+j: Nat, +ps: List<&2, Gc.Spot>, +b: Bool, +r: Bool, +two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: N.Halted.held(j, ps, w, v, two)) -> N.Halted.held(j, ps, w, u, two):
  held.of(j, ps, b, r, two, w, v, u, m, Q.shared(b, r, two, v, u, m), h)

# what the walk to the stop says of the lane
def Halts(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +w: Mm.Buffers, +j: Nat, +last: Bool, +ps: List<&2, Gc.Spot>, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(N.Calls.in(o, N.Prog.two(g)), N.Halted.at(g, q, c, ck, x, o, ps)), Gc.And(N.Collects.on(j, N.Prog.two(g), x, o, z, w, last), Gc.And(Gc.And(S.Cpu.stands(z, v), Gc.And(Gc.And(N.Status.now(0n, N.Prog.two(g), w, v), N.Unread(last, w, v)), N.Stop.links(v, N.Prog.two(g)))), Gc.And(N.Halted.held(j, ps, w, v, N.Prog.two(g)), N.Scan.same(w, v, N.Prog.two(g))))))

def halts.in(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +w: Mm.Buffers, +j: Nat, +last: Bool, +ps: List<&2, Gc.Spot>, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, N.Prog.two(g), v, u), an: Gc.Alt(T.Reads(v, u), {last == False{} : Bool}), ow: T.Own(0n, N.Prog.two(g), v, u), h: Halts(g, q, c, ck, x, z, o, w, j, last, ps, v)) -> Halts(g, q, c, ck, x, z, o, w, j, last, ps, u):
  match h:
    case (a1, (a2, ((a3, ((a4, a5), (p0, (n1, (n2, (((+l, (l1, l2)), j1), (+ep, (+la, (le, (ll, (lb, (+gd, (lg, ne))))))))))))), (a6, a7)))):
      +two = {N.Prog.two(g) : Nat}
      (a1, (a2, ((L.stands(z, b, r, two, v, u, m, a3), ((T.status(0n, two, w, v, u, Q.status(b, r, two, v, u, m), ow, +x => a => Q.link(b, r, two, v, u, 123n, x, m, {==}, {==}, a), a4), T.unread(last, w, v, u, an, a5)), (Q.link(b, r, two, v, u, 119n, 0, m, {==}, {==}, p0), (Q.link(b, r, two, v, u, 44n, 0, m, {==}, {==}, n1), (Q.link(b, r, two, v, u, 45n, 0, m, {==}, {==}, n2), (((l, (Q.link(b, r, two, v, u, 20n, l, m, {==}, {==}, l1), l2)), Q.link(b, r, two, v, u, 21n, 0, m, {==}, {==}, j1)), (ep, (la, (Q.link(b, r, two, v, u, U32.to_nat(G.At.epoch()), ep, m, {==}, {==}, le), (Q.link(b, r, two, v, u, U32.to_nat(G.At.last()), la, m, {==}, {==}, ll), (lb, (gd, (Q.link(b, r, two, v, u, U32.to_nat(G.At.ground()), gd, m, {==}, {==}, lg), ne))))))))))))),
        (held(j, ps, b, r, two, w, v, u, m, a6), L.scan.same(b, r, two, w, v, u, m, a7)))))

def halts(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, N.Prog.two(g), v, u), an: T.Answer(ix, 0n, N.Prog.two(g), v, u), h: N.Halts.at.far(ix, g, q, c, ck, v)) -> N.Halts.at.far(ix, g, q, c, ck, u):
  match an h:
    case Tuple{an, +ow} Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+j, Tuple{+last, Tuple{+ps, a}}}}}}}:
      (x, (z, (o, (w, (j, (last, (ps, T.asked.done(ix, 0n, N.Far.on{False{}, j, last}, T.Reads(v, u), Halts(g, q, c, ck, x, z, o, w, j, last, ps, v), Halts(g, q, c, ck, x, z, o, w, j, last, ps, u), an, d => t => halts.in(g, q, c, ck, x, z, o, w, j, last, ps, b, r, v, u, m, d, ow, t), a))))))))

def halts.seen(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +l: Nat, +r: Bool, +bs: Mm.Buffers, +v: Mm.Buffers, +cs: Mm.Buffers, +vw: S.View.of(bs, 0n, N.Prog.two(g), v), +an: A.Answer(ix, l, N.Prog.two(g), bs, cs), +n: A.Ended(l, r, N.Prog.two(g), bs, cs), h: N.Halts.at.far(ix, g, q, c, ck, v), z: Q.Seen(Nat.is_eq(0n, l), r, 0n, N.Prog.two(g), v, cs)) ->
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, 0n, N.Prog.two(g), u), N.Halts.at.far(ix, g, q, c, ck, u))):
  match z:
    case (+u, (+uw, +m)):
      (u, (uw, halts(ix, g, q, c, ck, Nat.is_eq(0n, l), r, v, u, m, A.answer(ix, l, 0n, r, N.Prog.two(g), bs, cs, v, u, vw, uw, an, m, n), h)))

def halts.all(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, l, N.Prog.two(g), bs, cs), h: Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, N.Prog.two(g), v), N.Halts.at.far(ix, g, q, c, ck, v)))) -> Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, 0n, N.Prog.two(g), u), N.Halts.at.far(ix, g, q, c, ck, u))):
  match h:
    case (+v, (+vw, a)):
      halts.seen(ix, g, q, c, ck, l, r, bs, v, cs, vw, an, n, a, A.seen(l, r, N.Prog.two(g), bs, cs, n, 0n, v, {==}, vw))

def back(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +e: U32, +c: Ss.Call, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: A.Ended(l, r, N.Prog.two(g), bs, cs), +an: A.Answer(ix, l, N.Prog.two(g), bs, cs), h: N.Root.back.far(ix, g, q, e, c, bs)) -> N.Root.back.far(ix, g, q, e, c, cs):
  match h:
    case Tuple{+k, Tuple{+x, Tuple{Tuple{Tuple{Tuple{a1, Tuple{a2, a0}}, +a3}, Tuple{a4, a5}}, Tuple{a6, a7}}}}:
      +two = {N.Prog.two(g) : Nat}
      +ks = {S.Cells{k, Nil{}, Nil{}, [S.Lane{0n, x}]} : S.Cells}
      +m = A.first(l, r, two, bs, cs, n)
      (k, (x, ((((a1, (A.real(N.Prog.layout(g), ks, bs, cs, A.memory(l, r, two, bs, cs, n), a2), Se.cells.same(N.Prog.nums(g), N.Prog.marks(g), bs, cs, ks, L.back(bs, cs, 1, A.memory(l, r, two, bs, cs, n)), a0))), a3), (Q.link(Nat.is_eq(0n, l), r, two, bs, cs, 104n, 0, m, {==}, {==}, a4), A.goes(ix, g, e, Nil{}, ks, l, r, bs, cs, S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}, n, an, ({==}, Unit{}), a5))),
        (memory(g, q, ks, Nat.is_eq(0n, l), r, bs, cs, G.Mode.off(), None{}, m, a6), a7))))

# The words that the first lane says to all others
# ------------------------------------------------

# the word is one of the other bank, or the first lane does not end
def Said(+l: Nat, +r: Bool, +c: Bool) -> Data:
  Gc.Alt({c == Bool.not(r) : Bool}, {Nat.is_eq(0n, l) == False{} : Bool})

# a word that there is for each bank: q for the bank 0, and the next one for the bank 1
def Two(+q: Nat, +c: Bool) -> Nat:
  Bool.pick(Nat, c, 1n+q, q)

def said.nl(+l: Nat, r: Bool, +q: Nat, c: Bool, h: Said(l, r, c), +e0: {Q.Is.link(True{}, q) == False{} : Bool}, +e1: {Q.Is.link(False{}, 1n+q) == False{} : Bool}) -> {Nat.is_eq(0n, l) && Q.Is.link(r, Two(q, c)) == False{} : Bool}:
  match r c h:
    case True{} True{} Inl{e}:
      K.ff(({Nat.is_eq(0n, l) && Q.Is.link(True{}, 1n+q) == False{} : Bool}), Equal.sym(Bool, True{}, False{}, e))
    case True{} False{} Inl{_}:
      Q.loose.no(Nat.is_eq(0n, l), Q.Is.link(True{}, q), e0)
    case False{} True{} Inl{_}:
      Q.loose.no(Nat.is_eq(0n, l), Q.Is.link(False{}, 1n+q), e1)
    case False{} False{} Inl{e}:
      K.ff(({Nat.is_eq(0n, l) && Q.Is.link(False{}, q) == False{} : Bool}), e)
    case +r +c Inr{e}:
      %Equal.sym(Bool, Nat.is_eq(0n, l), False{}, e) : {_ && Q.Is.link(r, Two(q, c)) == False{} : Bool}
      {==}

def two.low(+q: Nat, c: Bool, +hq: Gc.Le(2n+q, 128n)) -> Gc.Le(1n+Two(q, c), 128n):
  match c:
    case True{}:
      hq
    case False{}:
      K.le.trans(1n+q, 2n+q, 128n, K.le.succ(1n+q, 1n+q, K.le.refl(1n+q)), hq)

def told(+l: Nat, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +i: U32, +c: Bool, +x: U32, +m: Q.Sim(Nat.is_eq(0n, l), r, two, v, u), +f: Said(l, r, c), +e: {U32.add(i, Me.Bit(c)) == Gr.U(Two(q, c)) : U32}, +hq: Gc.Le(2n+q, 128n), +e0: {Q.Is.link(True{}, q) == False{} : Bool}, +e1: {Q.Is.link(False{}, 1n+q) == False{} : Bool},
  h: S.Link.is(v, two, U32.add(i, Me.Bit(c)), x)) -> S.Link.is(u, two, U32.add(i, Me.Bit(c)), x):
  %Equal.sym(U32, U32.add(i, Me.Bit(c)), Gr.U(Two(q, c)), e) : S.Link.is(u, two, _, x)
  Q.link.at(Nat.is_eq(0n, l), r, two, v, u, Two(q, c), x, m, two.low(q, c, hq), said.nl(l, r, q, c, f, e0, e1), (%e : S.Link.is(v, two, _, x); h))

def at.epochs(c: Bool) -> {U32.add(G.At.epochs(), Me.Bit(c)) == Gr.U(Two(50n, c)) : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def at.pieces(c: Bool) -> {U32.add(G.At.pieces(), Me.Bit(c)) == Gr.U(Two(52n, c)) : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def at.width(c: Bool) -> {U32.add(G.At.width(), Me.Bit(c)) == Gr.U(Two(82n, c)) : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def firsts(+l: Nat, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +c: Bool, +e: U32, +w: Nat, +z: U32, +p: U32, +k: U32, +cl: U32, +m: Q.Sim(Nat.is_eq(0n, l), r, two, v, u), +f: Said(l, r, c), h: N.Firsts(v, two, Me.Bit(c), e, w, z, p, k, cl)) -> N.Firsts(u, two, Me.Bit(c), e, w, z, p, k, cl):
  match h:
    case Tuple{a1, Tuple{Inl{Tuple{a2, Tuple{+x, Tuple{a3, a4}}}}, a5}}:
      (told(l, r, two, v, u, 50n, G.At.epochs(), c, e, m, f, at.epochs(c), {==}, {==}, {==}, a1), (Inl{(a2, (x, (told(l, r, two, v, u, 82n, G.At.width(), c, x, m, f, at.width(c), {==}, {==}, {==}, a3), a4)))}, told(l, r, two, v, u, 52n, G.At.pieces(), c, N.Pieces.word(z, p, k, cl), m, f, at.pieces(c), {==}, {==}, {==}, a5)))
    case Tuple{a1, Tuple{Inr{a3}, a5}}:
      (told(l, r, two, v, u, 50n, G.At.epochs(), c, e, m, f, at.epochs(c), {==}, {==}, {==}, a1), (Inr{told(l, r, two, v, u, 82n, G.At.width(), c, Gr.U(w), m, f, at.width(c), {==}, {==}, {==}, a3)}, told(l, r, two, v, u, 52n, G.At.pieces(), c, N.Pieces.word(z, p, k, cl), m, f, at.pieces(c), {==}, {==}, {==}, a5)))

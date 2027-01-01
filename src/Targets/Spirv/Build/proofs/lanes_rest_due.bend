# What stays of the state: who takes what
# ========================================
#
# See ./lanes_rest.bend: u and cs are before the turn of the lane l, w and cs2 after it. LEMMA waits: a lane that has not the turn waits as before (N.Lane.waits). LEMMA deal: Deal.law of ./lanes_rest_boards.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_make_numbers.bend as Mn
import ./lanes_enter_numbers.bend as En
import ./lanes_boots_act.bend as Ac
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_held.bend as He
import ./lanes_rest_told.bend as Wo
import ./lanes_rest_pieces.bend as Pi
import ./lanes_rest_record.bend as Rd
import ./lanes_rest_boards.bend as Bo
import ./lanes_rest_first.bend as Fi
import ./lanes_rest_lines.bend as Ln
import ./lanes_rest_room.bend as Rm
import ./lanes_rest_others.bend as Ot

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# The word of the pieces
# ----------------------

def small(+p: U32, +k: U32, +c: U32, +hp: Gc.Le(U32.to_nat(p), U32.to_nat(65535)), +hk: Gc.Le(U32.to_nat(k), 63n), +hc: Gc.Le(U32.to_nat(c), 3n)) -> En.Small(p, k, c):
  (Nu.fits.le(Nm.n16(), U32.to_nat(p), U32.to_nat(65535), hp, {==}), (Nu.fits.le(8n, U32.to_nat(k), 63n, hk, {==}), Mn.class(c, (%Equal.sym(Bool, U32.is_lt(c, 4), Nat.is_lt(U32.to_nat(c), 4n), Na.lt.to(c, 4)) : {_ == True{} : Bool}; K.le.lt(U32.to_nat(c), 4n, hc)))))

def or.no(b: Bool) -> {b == Bool.or(b, False{}) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Bits(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool) -> U32:
  En.Byte(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}})

def bits(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool) -> {Bits(Bool.or(b0, False{}), Bool.or(b1, False{}), Bool.or(b2, False{}), Bool.or(b3, False{}), Bool.or(b4, False{}), Bool.or(b5, False{}), Bool.or(b6, False{}), Bool.or(b7, False{})) == Bits(b0, b1, b2, b3, b4, b5, b6, b7) : U32}:
  %or.no(b0) : {Bits(_, Bool.or(b1, False{}), Bool.or(b2, False{}), Bool.or(b3, False{}), Bool.or(b4, False{}), Bool.or(b5, False{}), Bool.or(b6, False{}), Bool.or(b7, False{})) == Bits(b0, b1, b2, b3, b4, b5, b6, b7) : U32}
  %or.no(b1) : {Bits(b0, _, Bool.or(b2, False{}), Bool.or(b3, False{}), Bool.or(b4, False{}), Bool.or(b5, False{}), Bool.or(b6, False{}), Bool.or(b7, False{})) == Bits(b0, b1, b2, b3, b4, b5, b6, b7) : U32}
  %or.no(b2) : {Bits(b0, b1, _, Bool.or(b3, False{}), Bool.or(b4, False{}), Bool.or(b5, False{}), Bool.or(b6, False{}), Bool.or(b7, False{})) == Bits(b0, b1, b2, b3, b4, b5, b6, b7) : U32}
  %or.no(b3) : {Bits(b0, b1, b2, _, Bool.or(b4, False{}), Bool.or(b5, False{}), Bool.or(b6, False{}), Bool.or(b7, False{})) == Bits(b0, b1, b2, b3, b4, b5, b6, b7) : U32}
  %or.no(b4) : {Bits(b0, b1, b2, b3, _, Bool.or(b5, False{}), Bool.or(b6, False{}), Bool.or(b7, False{})) == Bits(b0, b1, b2, b3, b4, b5, b6, b7) : U32}
  %or.no(b5) : {Bits(b0, b1, b2, b3, b4, _, Bool.or(b6, False{}), Bool.or(b7, False{})) == Bits(b0, b1, b2, b3, b4, b5, b6, b7) : U32}
  %or.no(b6) : {Bits(b0, b1, b2, b3, b4, b5, _, Bool.or(b7, False{})) == Bits(b0, b1, b2, b3, b4, b5, b6, b7) : U32}
  %or.no(b7) : {Bits(b0, b1, b2, b3, b4, b5, b6, _) == Bits(b0, b1, b2, b3, b4, b5, b6, b7) : U32}
  {==}

def count.zero(a: Word(Nm.n16()), b: Word(8n)) -> {U32.and(255, O.Right(U32.or(En.Half(a), En.Rest(b, 0)), 16n)) == En.Byte(b) : U32}:
  match a b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}} WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      bits(b0, b1, b2, b3, b4, b5, b6, b7)

def count.one(a: Word(Nm.n16()), b: Word(8n)) -> {U32.and(255, O.Right(U32.or(En.Half(a), En.Rest(b, 1)), 16n)) == En.Byte(b) : U32}:
  match a b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}} WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      bits(b0, b1, b2, b3, b4, b5, b6, b7)

def count.two(a: Word(Nm.n16()), b: Word(8n)) -> {U32.and(255, O.Right(U32.or(En.Half(a), En.Rest(b, 2)), 16n)) == En.Byte(b) : U32}:
  match a b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}} WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      bits(b0, b1, b2, b3, b4, b5, b6, b7)

def count.three(a: Word(Nm.n16()), b: Word(8n)) -> {U32.and(255, O.Right(U32.or(En.Half(a), En.Rest(b, 3)), 16n)) == En.Byte(b) : U32}:
  match a b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}} WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      bits(b0, b1, b2, b3, b4, b5, b6, b7)

def count(+a: Word(Nm.n16()), +b: Word(8n), +c: U32, h: Mn.Class(c)) -> {U32.and(255, O.Right(U32.or(En.Half(a), En.Rest(b, c)), 16n)) == En.Byte(b) : U32}:
  match h:
    case Inl{e}:
      %Equal.sym(U32, c, 0, e) : {U32.and(255, O.Right(U32.or(En.Half(a), En.Rest(b, _)), 16n)) == En.Byte(b) : U32}
      count.zero(a, b)
    case Inr{Inl{e}}:
      %Equal.sym(U32, c, 1, e) : {U32.and(255, O.Right(U32.or(En.Half(a), En.Rest(b, _)), 16n)) == En.Byte(b) : U32}
      count.one(a, b)
    case Inr{Inr{Inl{e}}}:
      %Equal.sym(U32, c, 2, e) : {U32.and(255, O.Right(U32.or(En.Half(a), En.Rest(b, _)), 16n)) == En.Byte(b) : U32}
      count.two(a, b)
    case Inr{Inr{Inr{e}}}:
      %Equal.sym(U32, c, 3, e) : {U32.and(255, O.Right(U32.or(En.Half(a), En.Rest(b, _)), 16n)) == En.Byte(b) : U32}
      count.three(a, b)

# LEMMA: the word says how many pieces there are
def many(+p: U32, +k: U32, +c: U32, h: En.Small(p, k, c)) -> {U32.and(255, O.Right(En.Word.of(p, k, c), 16n)) == k : U32}:
  (+hp, (+hk, +hc)) = h
  +a = Nu.from(Nm.n16(), U32.to_nat(p))
  +b = Nu.from(8n, U32.to_nat(k))
  %Equal.sym(U32, p, En.Half(a), En.half.of(p, hp)) : {U32.and(255, O.Right(U32.or(_, U32.or(U32.shln(k, 16n), U32.shln(c, 24n))), 16n)) == k : U32}
  %Equal.sym(U32, k, En.Byte(b), En.byte.of(k, hk)) : {U32.and(255, O.Right(U32.or(En.Half(a), U32.or(U32.shln(_, 16n), U32.shln(c, 24n))), 16n)) == _ : U32}
  count(a, b, c, hc)

def same.first(+p: U32, +k: U32, +c: U32, +p0: U32, +k0: U32, +c0: U32, +s: En.Small(p, k, c), +s0: En.Small(p0, k0, c0), +e: {En.Word.of(p, k, c) == En.Word.of(p0, k0, c0) : U32}) -> {p == p0 : U32}:
  K.trans3(U32, p, U32.and(En.Word.of(p, k, c), 65535), U32.and(En.Word.of(p0, k0, c0), 65535), p0, Equal.sym(U32, U32.and(En.Word.of(p, k, c), 65535), p, En.first(p, k, c, s)), Equal.cong(U32, U32, x => U32.and(x, 65535), En.Word.of(p, k, c), En.Word.of(p0, k0, c0), e), En.first(p0, k0, c0, s0))

def same.class(+p: U32, +k: U32, +c: U32, +p0: U32, +k0: U32, +c0: U32, +s: En.Small(p, k, c), +s0: En.Small(p0, k0, c0), +e: {En.Word.of(p, k, c) == En.Word.of(p0, k0, c0) : U32}) -> {c == c0 : U32}:
  K.trans3(U32, c, U32.and(O.Right(En.Word.of(p, k, c), 24n), 31), U32.and(O.Right(En.Word.of(p0, k0, c0), 24n), 31), c0, Equal.sym(U32, U32.and(O.Right(En.Word.of(p, k, c), 24n), 31), c, En.kind(p, k, c, s)), Equal.cong(U32, U32, x => U32.and(O.Right(x, 24n), 31), En.Word.of(p, k, c), En.Word.of(p0, k0, c0), e), En.kind(p0, k0, c0, s0))

# a word that says of no piece is not the word of a lane that has a piece
def some.not(-X: Data, +i: Nat, +p: U32, +k: U32, +c: U32, +y: U32, +s: En.Small(p, k, c), +le: Gc.Le(1n+i, U32.to_nat(k)), +e: {En.Word.of(p, k, c) == y : U32}, +z: {U32.and(255, O.Right(y, 16n)) == 0 : U32}) -> X:
  +q = {K.trans3(U32, k, U32.and(255, O.Right(En.Word.of(p, k, c), 16n)), U32.and(255, O.Right(y, 16n)), 0, Equal.sym(U32, U32.and(255, O.Right(En.Word.of(p, k, c), 16n)), k, many(p, k, c, s)), Equal.cong(U32, U32, x => U32.and(255, O.Right(x, 16n)), En.Word.of(p, k, c), y, e), z) : {k == 0 : U32}}
  K.ff(X, (%q : Gc.Le(1n+i, U32.to_nat(_)); le))

# What a turn needs
# -----------------

def ids(rs: Re.Recs()) -> Re.Nats():
  match rs:
    case Nil{}:
      Nil{}
    case Con{Re.Rec{+id, _, _}, rest}:
      Con{id, ids(rest)}

def or.true(b: Bool) -> S.Yes(b || True{}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def known.more(rs: Re.Recs(), +a: Nat, +js: Re.Nats(), h: Re.Recs.known(rs, js)) -> Re.Recs.known(rs, Con{a, js}):
  match rs h:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+id, _, _}, +rest} Tuple{Inl{e}, r}:
      (Inl{(%Equal.sym(Bool, S.Nats.has(js, id), True{}, e) : S.Yes(Nat.is_eq(id, a) || _); or.true(Nat.is_eq(id, a)))}, known.more(rest, a, js, r))
    case Con{Re.Rec{_, _, _}, +rest} Tuple{Inr{e}, r}:
      (Inr{e}, known.more(rest, a, js, r))

def known.all(rs: Re.Recs()) -> Re.Recs.known(rs, ids(rs)):
  match rs:
    case Nil{}:
      Unit{}
    case Con{Re.Rec{+id, _, _}, +rest}:
      (Inl{(%Equal.sym(Bool, Nat.is_eq(id, id), True{}, K.eq.refl(id)) : S.Yes(_ || S.Nats.has(ids(rest), id)); {==})}, known.more(rest, id, ids(rest), known.all(rest)))

def Pre(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Ot.Pre(g, l, rs, ls, gone, cs, cs2, u, w, ids(rs))

def pre(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), mb: Re.Links.boards(ls)) -> Pre(g, l, rs, ls, gone, cs, cs2, u, w):
  Ot.pre(g, l, rs, ls, gone, cs, cs2, u, w, ids(rs), st, re, known.all(rs), mb)

# A lane that waits
# -----------------

def Still(+two: Nat, +n: Nat, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, n, two, v), N.Lane.still(n, v, two)))

def still.of(+n: Nat, +two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, s: N.Lane.still(n, v, two), y: Hp.Ex(Mm.Buffers, x => Gc.And(V.New(v, w, x), S.View.of(w, n, two, x)))) -> Still(two, n, w):
  match y:
    case Tuple{+x, Tuple{Tuple{+ex, _}, y}}:
      (x, (y, Ln.still(n, v, x, two, ex, s)))

def still(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), +hi: Gc.Le(2n+i, 64n), +pr: Pre(g, l, rs, ls, gone, cs, cs2, u, w), h: Still(N.Prog.two(g), 1n+i, u)) -> Still(N.Prog.two(g), 1n+i, w):
  match h:
    case Tuple{+v, Tuple{+y, s}}:
      still.of(1n+i, N.Prog.two(g), w, v, s, Ot.new.view(i, g, l, rs, ls, gone, cs, cs2, u, w, ids(rs), ne, hi, pr, v, y))

def rests(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), +t: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +ei: {S.Spaces.of(N.Cells.lanes(cs), 1n+i) == Some{t} : Maybe<&2, S.Space>}, +sv: Sc.Shared.same(v, u), new: V.New(v, w, x), pr: Pre(g, l, rs, ls, gone, cs, cs2, u, w), +a: N.Room.rests(N.Prog.nums(g), cs, v, t)) -> N.Room.rests(N.Prog.nums(g), cs2, x, t):
  match new pr:
    case Tuple{+e, +sx} Tuple{Tuple{+kn, +pa}, _}:
      Rm.rests(g, l, rs, ls, gone, cs, cs2, u, w, 1n+i, t, v, x, Fi.eq.flip(1n+i, l, ne), ei, kn, pa, He.one(v, u, sv), He.one(x, w, sx), Ot.idle(v, x, e, N.Prog.nums(g), t, Fi.idle.in(g, cs, v, t, Rm.rests.in(cs, N.Prog.nums(g), v, t, a))), a)

def room.at(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), +e: U32, +pr: Pre(g, l, rs, ls, gone, cs, cs2, u, w), +v: Mm.Buffers, +sv: Sc.Shared.same(v, u), h: N.Room.idle(N.Prog.nums(g), N.Prog.two(g), e, 1n+i, cs, v), y: Hp.Ex(Mm.Buffers, x => Gc.And(V.New(v, w, x), S.View.of(w, 1n+i, N.Prog.two(g), x)))) -> N.Room.at(1n+i, N.Prog.nums(g), N.Prog.two(g), e, cs2, w):
  match h y:
    case Inl{Tuple{a, b}} Tuple{+x, Tuple{Tuple{+ex, _}, y}}:
      (x, (y, Inl{(Ot.made(v, x, ex, N.Prog.two(g), e, a), Ot.blank(v, x, ex, N.Prog.nums(g), Nt.Wd.raw{Nil{}}, b))}))
    case Inr{Tuple{+t, Tuple{+ei, +r}}} Tuple{+x, Tuple{+new, y}}:
      (x, (y, Inr{(t, (Ot.space.is(g, l, rs, ls, gone, cs, cs2, u, w, ids(rs), i, ne, Some{t}, pr, ei), rests(g, l, rs, ls, gone, cs, cs2, u, w, i, ne, t, v, x, ei, sv, new, pr, r)))}))

def room(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), +hi: Gc.Le(2n+i, 64n), +e: U32, +pr: Pre(g, l, rs, ls, gone, cs, cs2, u, w), h: N.Room.at(1n+i, N.Prog.nums(g), N.Prog.two(g), e, cs, u)) -> N.Room.at(1n+i, N.Prog.nums(g), N.Prog.two(g), e, cs2, w):
  match h:
    case Tuple{+v, Tuple{+y, r}}:
      room.at(g, l, rs, ls, gone, cs, cs2, u, w, i, ne, e, pr, v, Ot.shared(u, 1n+i, N.Prog.two(g), v, y), r, Ot.new.view(i, g, l, rs, ls, gone, cs, cs2, u, w, ids(rs), ne, hi, pr, v, y))

def word.same(+u: Mm.Buffers, +two: Nat, +i: U32, +p: U32, +k: U32, +c: U32, +y: U32, a: S.Link.is(u, two, i, N.Pieces.word(G.Mode.many(), p, k, c)), b: S.Link.is(u, two, i, y)) -> {En.Word.of(p, k, c) == y : U32}:
  Pi.same.word(u, two, i, En.Word.of(p, k, c), y, a, b)

# a note of the piece of another lane stays
def keep(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), +p: U32, +c: U32, pr: Pre(g, l, rs, ls, gone, cs, cs2, u, w), +cl: N.Class.now(u, N.Prog.two(g)), +hb: S.Link.is(u, N.Prog.two(g), G.At.base(), p), +hk: S.Link.is(u, N.Prog.two(g), G.At.class(), c), h: N.Notes.have(N.Cells.notes(cs), N.Piece.spot(i, p, c))) -> N.Notes.have(N.Cells.notes(cs2), N.Piece.spot(i, p, c)):
  match pr:
    case Tuple{_, Tuple{+cst, Tuple{+gr, _}}}:
      Bo.note.if(cs2, gone, i, p, c, Pi.note(N.Prog.layout(g), l, rs, gone, cs, cs2, Pi.At(i, p, c), Pi.Size(c), cst, Pi.have.has(N.Cells.notes(cs), Pi.At(i, p, c), Pi.Size(c), h)), q => Ot.gone.not(l, g, gone, cs, u, i, p, c, Pi.Size(c), ne, Bo.few.pages(u, N.Prog.two(g), c, cl, hk), hb, hk, gr, q))

# the piece of the word is the one that the first lane has
def note(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), +b: U32, +m: U32, +p: U32, +k: U32, +c: U32, +pr: Pre(g, l, rs, ls, gone, cs, cs2, u, w), mo: Ot.Many(g, cs, u, m, p, k, c), rp: N.Read.pieces(u, N.Prog.two(g), b, p, k, c, cs),
  +p0: U32, +k0: U32, +c0: U32, +s0: En.Small(p0, k0, c0), +le: Gc.Le(1n+i, U32.to_nat(k0)), +wo: S.Link.is(u, N.Prog.two(g), U32.add(G.At.pieces(), b), N.Pieces.word(G.Mode.many(), p0, k0, c0)), +h: N.Notes.have(N.Cells.notes(cs), N.Piece.spot(i, p0, c0))) -> N.Notes.have(N.Cells.notes(cs2), N.Piece.spot(i, p0, c0)):
  match mo rp:
    case _ Inr{Tuple{z, _}}:
      some.not(N.Notes.have(N.Cells.notes(cs2), N.Piece.spot(i, p0, c0)), i, p0, k0, c0, 0, s0, le, word.same(u, N.Prog.two(g), U32.add(G.At.pieces(), b), p0, k0, c0, 0, wo, z), {==})
    case Tuple{Inr{Tuple{_, Tuple{+kz, _}}}, _} Inl{Tuple{a, Tuple{+hp, Tuple{+hk, +hc}}}}:
      some.not(N.Notes.have(N.Cells.notes(cs2), N.Piece.spot(i, p0, c0)), i, p0, k0, c0, En.Word.of(p, k, c), s0, le, word.same(u, N.Prog.two(g), U32.add(G.At.pieces(), b), p0, k0, c0, En.Word.of(p, k, c), wo, a), Equal.trans(U32, U32.and(255, O.Right(En.Word.of(p, k, c), 16n)), k, 0, many(p, k, c, small(p, k, c, hp, hk, hc)), kz))
    case Tuple{Inl{Tuple{_, Tuple{+hb, Tuple{_, Tuple{+hl, _}}}}}, +cl} Inl{Tuple{+a, Tuple{+hp, Tuple{+hk, +hc}}}}:
      +s = {small(p, k, c, hp, hk, hc) : En.Small(p, k, c)}
      +e = {word.same(u, N.Prog.two(g), U32.add(G.At.pieces(), b), p0, k0, c0, En.Word.of(p, k, c), wo, a) : {En.Word.of(p0, k0, c0) == En.Word.of(p, k, c) : U32}}
      +ep = {same.first(p0, k0, c0, p, k, c, s0, s, e) : {p0 == p : U32}}
      +ec = {same.class(p0, k0, c0, p, k, c, s0, s, e) : {c0 == c : U32}}
      keep(g, l, rs, ls, gone, cs, cs2, u, w, i, ne, p0, c0, pr, cl, (%Equal.sym(U32, p0, p, ep) : S.Link.is(u, N.Prog.two(g), G.At.base(), _); hb), (%Equal.sym(U32, c0, c, ec) : S.Link.is(u, N.Prog.two(g), G.At.class(), _); hl), h)

def low(+s: Nat, +p: Nat, +x: Nat, h: Gc.Le(Nat.add(s, Nat.add(x, p)), U32.to_nat(65535))) -> Gc.Le(p, U32.to_nat(65535)):
  K.le.trans(p, Nat.add(s, Nat.add(x, p)), U32.to_nat(65535), K.le.trans(p, Nat.add(x, p), Nat.add(s, Nat.add(x, p)), K.le.right(x, p), K.le.right(s, Nat.add(x, p))), h)

def piece(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), +b: U32, +hb: S.Yes(U32.is_lt(b, 2)), +m: U32, +p: U32, +k: U32, +c: U32, +pr: Pre(g, l, rs, ls, gone, cs, cs2, u, w), +wp: Wo.Pre(g, l, rs, ls, gone, cs, u, w), +mo: Ot.Many(g, cs, u, m, p, k, c), +rp: N.Read.pieces(u, N.Prog.two(g), b, p, k, c, cs), h: N.Due.piece(1n+i, N.Prog.layout(g), N.Prog.two(g), b, cs, u)) -> N.Due.piece(1n+i, N.Prog.layout(g), N.Prog.two(g), b, cs2, w):
  match h:
    case Tuple{+p0, Tuple{+k0, Tuple{+c0, Tuple{+wo, Tuple{Tuple{+le, Tuple{+hk, +hc}}, Tuple{+top, Inl{no}}}}}}}:
      (p0, (k0, (c0, (Wo.first(g, l, rs, ls, gone, cs, u, w, U32.add(G.At.pieces(), b), N.Pieces.word(G.Mode.many(), p0, k0, c0), Ac.bit(b, q => Wo.Named(U32.add(G.At.pieces(), q)), hb, {==}, {==}), wp, wo), ((le, (hk, hc)), (top,
        Inl{note(g, l, rs, ls, gone, cs, cs2, u, w, i, ne, b, m, p, k, c, pr, mo, rp, p0, k0, c0, small(p0, k0, c0, low(N.Spare.pages(c0), U32.to_nat(p0), Nat.mul(U32.to_nat(k0), N.Piece.pages(c0)), top), hk, hc), le, wo, no)}))))))
    case Tuple{+p0, Tuple{+k0, Tuple{+c0, Tuple{wo, Tuple{+bo, Tuple{+top, Inr{Tuple{+t, Tuple{+ei, ha}}}}}}}}}:
      (p0, (k0, (c0, (Wo.first(g, l, rs, ls, gone, cs, u, w, U32.add(G.At.pieces(), b), N.Pieces.word(G.Mode.many(), p0, k0, c0), Ac.bit(b, q => Wo.Named(U32.add(G.At.pieces(), q)), hb, {==}, {==}), wp, wo), (bo, (top,
        Inr{(t, (Ot.space.is(g, l, rs, ls, gone, cs, cs2, u, w, ids(rs), i, ne, Some{t}, pr, ei), ha))}))))))

def waits.one(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), +hi: Gc.Le(2n+i, 64n), +b: U32, +hb: S.Yes(U32.is_lt(b, 2)), +e: U32, +m: U32, +p: U32, +k: U32, +c: U32, +pr: Pre(g, l, rs, ls, gone, cs, cs2, u, w), +wp: Wo.Pre(g, l, rs, ls, gone, cs, u, w), +mo: Ot.Many(g, cs, u, m, p, k, c), +rp: N.Read.pieces(u, N.Prog.two(g), b, p, k, c, cs),
  h: N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), b, e, 1n+i, cs, u)) -> N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), b, e, 1n+i, cs2, w):
  match h:
    case Tuple{s, Tuple{r, d}}:
      (still(g, l, rs, ls, gone, cs, cs2, u, w, i, ne, hi, pr, s), (room(g, l, rs, ls, gone, cs, cs2, u, w, i, ne, hi, e, pr, r), piece(g, l, rs, ls, gone, cs, cs2, u, w, i, ne, b, hb, m, p, k, c, pr, wp, mo, rp, d)))

# LEMMA. The lane n behind l waits as before. b is the bank that the lanes read
def waits(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +hb: S.Yes(U32.is_lt(b, 2)), +e: U32, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mb: Re.Links.boards(ls), +re: N.Cells.real(N.Prog.layout(g), u, cs), +pi: N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs), +cl: N.Class.now(u, N.Prog.two(g)), +rp: N.Read.pieces(u, N.Prog.two(g), b, p, k, c, cs),
  n: Nat, +hl: Gc.Le(1n+l, n), +hn: Gc.Le(1n+n, 64n), h: N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), b, e, n, cs, u)) -> N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), b, e, n, cs2, w):
  match n hl hn h:
    case 0n +no _ _:
      K.ff(N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), b, e, 0n, cs2, w), no)
    case 1n+(+i) +hl +hn h:
      waits.one(g, l, rs, ls, gone, cs, cs2, u, w, i, Ot.behind(l, 1n+i, 1n+i, hl, K.le.refl(1n+i)), hn, b, hb, e, m, p, k, c, pre(g, l, rs, ls, gone, cs, cs2, u, w, st, re, mb), Wo.pre(g, l, rs, ls, gone, cs, cs2, u, w, st, mb), (pi, cl), rp, h)

# The task of another lane
# ------------------------

def or.right(a: Bool, +b: Bool, h: S.Yes(b)) -> S.Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def owned.next(b: Bool, own: Maybe<&2, S.Own>, +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +r: Re.Tasks(), +id: Nat, e: S.Yes(S.Nats.has(S.Tasks.owns(r), id))) -> S.Yes(S.Nats.has(S.Tasks.owns(Bool.pick(Re.Tasks(), b, Con{S.Task{own, h, p, es}, r}, r)), id)):
  match b own:
    case False{} _:
      e
    case True{} None{}:
      e
    case True{} Some{S.Own{+i, _, _}}:
      or.right(Nat.is_eq(id, i), S.Nats.has(S.Tasks.owns(r), id), e)

def Mine(+id: Nat, +f: S.Offer, +fs: S.Frames(), +i: Nat, +p: S.Point, +es: List<&2, S.Entry>) -> S.Task:
  S.Task{Some{S.Own{id, f, fs}}, S.Hand.runs{i}, p, es}

def owned.head(+rest: Re.Tasks(), +l: Nat, +id: Nat, +f: S.Offer, +fs: S.Frames(), +i: Nat, +p: S.Point, +es: List<&2, S.Entry>, +ne: {Nat.is_eq(l, i) == False{} : Bool}) -> S.Yes(S.Nats.has(S.Tasks.owns(Re.Tasks.but(Con{Mine(id, f, fs, i, p, es), rest}, l)), id)):
  +r = Re.Tasks.but(rest, l)
  %Equal.sym(Bool, Nat.is_eq(l, i), False{}, ne) : S.Yes(S.Nats.has(S.Tasks.owns(Bool.pick(Re.Tasks(), Bool.not(Bool.or(_, False{})), Con{Mine(id, f, fs, i, p, es), r}, r)), id))
  %Equal.sym(Bool, Nat.is_eq(id, id), True{}, K.eq.refl(id)) : S.Yes(Bool.or(_, S.Nats.has(S.Tasks.owns(r), id)))
  {==}

def owned(ts: Re.Tasks(), +l: Nat, +id: Nat, +f: S.Offer, +fs: S.Frames(), +i: Nat, +p: S.Point, +es: List<&2, S.Entry>, +ne: {Nat.is_eq(l, i) == False{} : Bool}, h: N.Task.in(ts, Mine(id, f, fs, i, p, es))) -> S.Yes(S.Nats.has(S.Tasks.owns(Re.Tasks.but(ts, l)), id)):
  match ts h:
    case Nil{} no:
      Empty.absurd(S.Yes(S.Nats.has(S.Tasks.owns(Nil{}), id)), no)
    case Con{+x, +rest} Inl{e}:
      %Equal.sym(S.Task, x, Mine(id, f, fs, i, p, es), e) : S.Yes(S.Nats.has(S.Tasks.owns(Re.Tasks.but(Con{_, rest}, l)), id))
      owned.head(rest, l, id, f, fs, i, p, es, ne)
    case Con{S.Task{+own, +h, +q, +zs}, +rest} Inr{r}:
      owned.next(Re.Hand.not(Re.Hand.lanes(h), l), own, h, q, zs, Re.Tasks.but(rest, l), id, owned(rest, l, id, f, fs, i, p, es, ne, r))

# what the state says of the pieces
def Has(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +r: U32) -> Data:
  Gc.And(Gc.And(Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), Re.Links.boards(ls)), Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => Gc.And(Gc.And(N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs), N.Class.now(u, N.Prog.two(g))), N.Read.pieces(u, N.Prog.two(g), N.Other(r), p, k, c, cs))))))))

def waits.at(+n: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, n), +hn: Gc.Le(1n+n, 64n), +r: U32, +hr: S.Yes(U32.is_lt(r, 2)), +e: U32, hv: Has(g, l, rs, ls, gone, cs, cs2, u, w, r), h: N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), N.Other(r), e, n, cs, u)) -> N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), N.Other(r), e, n, cs2, w):
  match hv:
    case Tuple{Tuple{+st, +mb}, Tuple{+re, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{Tuple{+pi, +cl}, +rp}}}}}}}:
      waits(g, l, rs, ls, gone, cs, cs2, u, w, N.Other(r), Ln.other(r, hr), e, m, p, k, c, st, mb, re, pi, cl, rp, n, hl, hn, h)

# what the turn of l is for the lanes behind it
def Behind(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks()) -> Data:
  Gc.And(Gc.And(Wo.Pre(g, l, rs, ls, gone, cs, u, w), Re.Recs.harmless(rs, S.Tasks.owns(Re.Tasks.but(ts, l)), u)), Gc.And(Re.Cells.step(N.Prog.layout(g), l, rs, gone, cs, cs2), Gc.And(Re.Gone.right(l, g, gone, cs, u), Re.Recs.now(rs, cs, u, w))))

def due(t: S.Task, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +be: Behind(g, l, rs, ls, gone, cs, u, w, cs2, ts), +hr: S.Yes(U32.is_lt(r, 2)), +hv: Has(g, l, rs, ls, gone, cs, cs2, u, w, r), i: N.Task.in(ts, t), h: N.Task.due(N.Turn{g, q, s, r, e, wd}, o, cs, u, t)) -> N.Task.due(N.Turn{g, q, s, r, e, wd}, o, cs2, w, t):
  match t be h:
    case S.Task{Some{S.Own{+id, +f, +fs}}, S.Hand.runs{+n}, +p, +es} Tuple{Tuple{+st, +ha}, Tuple{+cst, Tuple{+gr, +rn}}} Tuple{Tuple{Tuple{+h0, +h1}, wa}, Tuple{c, Tuple{rec, Tuple{+xs, Tuple{+j, Tuple{+k, Tuple{+hk, Tuple{sh, Tuple{Tuple{+len, wi}, Tuple{+tk, sl}}}}}}}}}}:
      +b = U32.is_eq(N.Other(r), 1)
      +hx = {K.le.trans(List.length(&2, U32, xs), wd, 64n, len, hw) : Gc.Le(List.length(&2, U32, xs), 64n)}
      (((h0, h1), waits.at(n, g, l, rs, ls, gone, cs, cs2, u, w, K.le.trans(1n+l, o, n, ho, h0), K.le.trans(1n+n, wd, 64n, h1, hw), r, hr, e, hv, wa)), (c, (Rd.at(g, l, rs, gone, cs, cs2, u, w, S.Tasks.owns(Re.Tasks.but(ts, l)), id, S.Offer.frame(f), fs, owned(ts, l, id, f, fs, n, p, es, Bo.before(l, n, K.le.trans(1n+l, o, n, ho, h0)), i), ha, cst, gr, rn, rec),
        (xs, (j, (k, (hk, (Bo.shown(xs, g, l, rs, ls, gone, cs, u, w, 0n, b, e, hx, st, sh), (Ln.wide(xs, g, l, rs, ls, gone, cs, u, w, N.Other(r), wd, Ln.other(r, hr), st, (len, wi)), (tk, Bo.place(b, 1n+k, g, l, rs, ls, gone, cs, u, w, j, S.Bytes(id), K.le.trans(1n+j, List.length(&2, U32, xs), 64n, Bo.offer.lane(xs, n, j, k, tk), hx), hk, st, sl)))))))))))
    case S.Task{None{}, _, _, _} _ no:
      no
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _} _ no:
      no
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _} _ no:
      no
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _} _ no:
      no

def takers(n: Nat, +k: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +xs: List<&2, U32>, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +be: Behind(g, l, rs, ls, gone, cs, u, w, cs2, ts), +hr: S.Yes(U32.is_lt(r, 2)), +hv: Has(g, l, rs, ls, gone, cs, cs2, u, w, r), h: N.Takers.now(n, k, N.Turn{g, q, s, r, e, wd}, o, cs, u, xs, ts)) -> N.Takers.now(n, k, N.Turn{g, q, s, r, e, wd}, o, cs2, w, xs, ts):
  match n h:
    case 0n _:
      Unit{}
    case 1n+p Tuple{Inl{a}, c}:
      (Inl{a}, takers(p, 1n+k, g, l, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, xs, ho, hw, be, hr, hv, c))
    case 1n+p Tuple{Inr{Inl{a}}, c}:
      (Inr{Inl{a}}, takers(p, 1n+k, g, l, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, xs, ho, hw, be, hr, hv, c))
    case 1n+p Tuple{Inr{Inr{Tuple{+t, Tuple{+i, Tuple{a, d}}}}}, c}:
      (Inr{Inr{(t, (i, (a, due(t, g, l, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, ho, hw, be, hr, hv, i, d))))}}, takers(p, 1n+k, g, l, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, xs, ho, hw, be, hr, hv, c))

def deal.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +w0: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +be: Behind(g, l, rs, ls, gone, cs, u, w, cs2, ts), +hr: S.Yes(U32.is_lt(r, 2)), +hv: Has(g, l, rs, ls, gone, cs, cs2, u, w, r), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Deal.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, cs, u)) -> N.Deal.now(N.Turn{g, q, s, r, e, wd}, o, w0, ts, cs2, w):
  match h:
    case Tuple{+xs, Tuple{a, Tuple{+c, d}}}:
      +hx = {(%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(wd, w0), c) : Gc.Le(_, 64n); K.le.trans(Nat.min(wd, w0), wd, 64n, Mx.min.l(wd, w0), hw)) : Gc.Le(List.length(&2, U32, xs), 64n)}
      (xs, (Bo.shown(xs, g, l, rs, ls, gone, cs, u, w, 0n, U32.is_eq(N.Other(r), 1), e, hx, st, a), (c, takers(Nat.sub(wd, o), o, g, l, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, xs, ho, hw, be, hr, hv, d))))

def behind(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +cs2: S.Cells, +ts: Re.Tasks(), +pr: Wo.Pre(g, l, rs, ls, gone, cs, u, w), +ha: Re.Recs.harmless(rs, S.Tasks.owns(Re.Tasks.but(ts, l)), u), st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w)) -> Behind(g, l, rs, ls, gone, cs, u, w, cs2, ts):
  match st:
    case Tuple{_, Tuple{_, Tuple{+cst, Tuple{Tuple{+gr, +rn}, _}}}}:
      ((pr, ha), (cst, (gr, rn)))

def deal() -> Bo.Deal.law():
  +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +miss => +o => +w0 => +ts => +ho => _ => +hw => +hr => +ha => +re => +m => +p => +k => +c => +pi => +cl => +rp => h =>
    deal.of(g, l, rs, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, o, w0, ho, hw, behind(g, l, rs, ls, gone, cs, u, w, cs2, ts, Wo.pre(g, l, rs, ls, gone, cs, cs2, u, w, st, miss), ha, st), hr, ((st, miss), (re, (m, (p, (k, (c, ((pi, cl), rp))))))), Wo.pre(g, l, rs, ls, gone, cs, cs2, u, w, st, miss), h)

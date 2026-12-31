import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_bridge.bend as Br

# The boards, as the lanes read them
# ==================================
#
# N.Boards.now says of each lane what it wrote on its board. A dispatch reads a list of words of it (Shows of ./lanes_now.bend), and gives the offers by that list
# (../../Machine/proofs/assign.bend). Here is that list, with what each word of it means: 0, when the board is of the epoch before, or the word of a board of the tasks ts.

# The word of a board
# -------------------

# the bit 0 says whether the lane is free, and the bits 2 to 4 how many offers it has
def Low(+free: Bool, +full: Bool, +n: Nat, +pages: U32, +e: U32) -> U32:
  U32.or(S.Bit(free), U32.or(U32.shln(S.Bit(full), 1n), U32.or(U32.shln(U32.from_nat(n), 2n), U32.or(U32.shln(pages, 5n), U32.shln(e, 16n)))))

def Lows(+free: Bool, +full: Bool, +n: Nat, +pages: U32, +e: U32) -> Data:
  Gc.And({A.Free(Low(free, full, n, pages, e)) == free : Bool}, {A.Open(Low(free, full, n, pages, e)) == n : Nat})

def lows(free: Bool, full: Bool, n: Nat, pages: U32, e: U32, h: Li.Le(n, 4n)) -> Lows(free, full, n, pages, e):
  match free full n pages e h:
    case True{} True{} 0n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case True{} True{} 1n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case True{} True{} 2n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case True{} True{} 3n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case True{} True{} 4n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case True{} False{} 0n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case True{} False{} 1n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case True{} False{} 2n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case True{} False{} 3n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case True{} False{} 4n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case False{} True{} 0n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case False{} True{} 1n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case False{} True{} 2n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case False{} True{} 3n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case False{} True{} 4n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case False{} False{} 0n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case False{} False{} 1n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case False{} False{} 2n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case False{} False{} 3n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case False{} False{} 4n U32{WCon{+p0, WCon{+p1, WCon{+p2, WCon{+p3, WCon{+p4, +q}}}}}} U32{WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, +r}}}}}} _:
      ({==}, {==})
    case +free +full 5n+(+m) +pages +e h:
      K.ff(Lows(free, full, 5n+m, pages, e), h)

# the epoch before is another one in 16 bits
def before.at(+a: U32, +b: U32, e: {U32.is_eq(a, b) == True{} : Bool}) -> {A.Free(a) == A.Free(b) : Bool}:
  Equal.cong(U32, Bool, x => A.Free(x), a, b, No.eq.of(a, b, e))

def before.if(q: Bool, e: U32, h: {U32.is_eq(U32.and(U32.sub(e, 1), 65535), U32.and(e, 65535)) == q : Bool}) -> {q == False{} : Bool}:
  match q e:
    case False{} _:
      {==}
    case True{} U32{WCon{True{}, +t}}:
      +x : U32 = U32{WCon{True{}, t}}
      K.ff(({True{} == False{} : Bool}), before.at(U32.and(U32.sub(x, 1), 65535), U32.and(x, 65535), h))
    case True{} U32{WCon{False{}, +t}}:
      +x : U32 = U32{WCon{False{}, t}}
      K.ft(({True{} == False{} : Bool}), before.at(U32.and(U32.sub(x, 1), 65535), U32.and(x, 65535), h))

def before(+e: U32) -> {U32.is_eq(U32.and(U32.sub(e, 1), 65535), U32.and(e, 65535)) == False{} : Bool}:
  before.if(U32.is_eq(U32.and(U32.sub(e, 1), 65535), U32.and(e, 65535)), e, {==})

# One lane
# --------

# the records of the offers, from the number j of the board on
def Records(ids: List<&2, Nat>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +j: Nat) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+id, rest}:
      Gc.And(Bt.Slot.is(bs, two, l, Bt.Place(b, 1n+j), S.Bytes(id)), Records(rest, bs, two, l, b, 1n+j))

# the word x is that of a board of the tasks ts
def Says(+x: U32, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, y: S.Board) -> Data:
  match y:
    case S.Board{+free, +ids, +full, +pages}:
      Gc.And({x == S.Board.word(S.Board{free, ids, full, pages}, e) : U32}, Gc.And(S.Board.ids.fine(S.Board{free, ids, full, pages}, ts, l), Gc.And({A.Free(x) == free : Bool}, Gc.And({A.Open(x) == List.length(&2, Nat, ids) : Nat}, Records(ids, bs, two, l, b, 0n)))))

# the word x that the lane l shows counts for nothing, or is that of a board
def Seen(+x: U32, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool) -> Data:
  Gc.Alt({x == 0 : U32}, Hp.Ex(S.Board, y => Says(x, e, ts, bs, two, l, b, y)))

def Lane(+l: Nat, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +b: Bool) -> Data:
  Hp.Ex(U32, x => Gc.And(Hp.Ex(U32, w => Gc.And(Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), {x == Bt.Counted(w, e) : U32})), Seen(x, e, ts, bs, two, l, b)))

def next(+n: Nat) -> {U32.inc(Gr.U(n)) == Gr.U(1n+n) : U32}:
  %Nu.u32.from(n) : {U32.inc(_) == Gr.U(1n+n) : U32}
  Nu.u32.from(1n+n)

def place.next(b: Bool, +j: Nat) -> {Gr.U(Bt.Place(b, 1n+j)) == Gr.U(1n+Bt.Place(b, j)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def place.zero(b: Bool) -> {U32.add(109, U32.mul(5, Me.Bit(b))) == Gr.U(Bt.Place(b, 0n)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def place.one(b: Bool) -> {U32.add(110, U32.mul(5, Me.Bit(b))) == Gr.U(Bt.Place(b, 1n)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def records(ids: List<&2, Nat>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +b: Bool, +j: Nat, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, l, two, v), h: S.Board.records(ids, v, two, Gr.U(Bt.Place(b, 1n+j)))) -> Records(ids, bs, two, l, b, j):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +rest} Tuple{a, more}:
      (Sw.link.slot(bs, l, two, v, Bt.Place(b, 1n+j), S.Bytes(id), f, vw, a), records(rest, bs, two, l, v, b, 1n+j, f, vw,
        (%Equal.sym(U32, Gr.U(Bt.Place(b, 2n+j)), Gr.U(1n+Bt.Place(b, 1n+j)), place.next(b, 1n+j)) : S.Board.records(rest, v, two, _); %next(Bt.Place(b, 1n+j)) : S.Board.records(rest, v, two, _); more)))

def counted.yes(+w: U32, +e: U32, h: N.Board.epoch(w, e)) -> {w == Bt.Counted(w, e) : U32}:
  %Equal.sym(U32, U32.shrn(w, 16n), U32.and(e, 65535), h) : {w == Bool.pick(U32, U32.is_eq(_, U32.and(e, 65535)), w, 0) : U32}
  %Equal.sym(Bool, U32.is_eq(U32.and(e, 65535), U32.and(e, 65535)), True{}, No.eq.same(U32.and(e, 65535))) : {w == Bool.pick(U32, _, w, 0) : U32}
  {==}

def counted.no(+w: U32, +e: U32, h: N.Board.epoch(w, U32.sub(e, 1))) -> {0 == Bt.Counted(w, e) : U32}:
  %Equal.sym(U32, U32.shrn(w, 16n), U32.and(U32.sub(e, 1), 65535), h) : {0 == Bool.pick(U32, U32.is_eq(_, U32.and(e, 65535)), w, 0) : U32}
  %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(e, 1), 65535), U32.and(e, 65535)), False{}, before(e)) : {0 == Bool.pick(U32, _, w, 0) : U32}
  {==}

def ids.few(x: S.Board, +ts: List<&2, S.Task>, +l: Nat, h: S.Board.ids.fine(x, ts, l)) -> Gc.Le(List.length(&2, Nat, S.Board.offers(x)), 4n):
  match x h:
    case S.Board{_, _, _, _} Tuple{(a, _), _}:
      a

def says(x: S.Board, +w: U32, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +ew: {w == S.Board.word(x, e) : U32}, +fi: S.Board.ids.fine(x, ts, l), re: Records(S.Board.offers(x), bs, two, l, b, 0n)) -> Says(w, e, ts, bs, two, l, b, x):
  match x fi:
    case S.Board{+free, +ids, +full, +pages} +fi:
      +n = List.length(&2, Nat, ids)
      +z = {lows(free, full, n, pages, e, ids.few(S.Board{free, ids, full, pages}, ts, l, fi)) : Lows(free, full, n, pages, e)}
      +z1 = {K.p2.fst({A.Free(Low(free, full, n, pages, e)) == free : Bool}, {A.Open(Low(free, full, n, pages, e)) == n : Nat}, z) : {A.Free(Low(free, full, n, pages, e)) == free : Bool}}
      +z2 = {K.p2.snd({A.Free(Low(free, full, n, pages, e)) == free : Bool}, {A.Open(Low(free, full, n, pages, e)) == n : Nat}, z) : {A.Open(Low(free, full, n, pages, e)) == n : Nat}}
      (ew, (fi, ((%Equal.sym(U32, w, Low(free, full, n, pages, e), ew) : {A.Free(_) == free : Bool}; z1), ((%Equal.sym(U32, w, Low(free, full, n, pages, e), ew) : {A.Open(_) == n : Nat}; z2), re))))

def lane.alt(+l: Nat, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +v: Mm.Buffers, +w: U32, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, l, two, v), +sl: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w),
    a: Gc.Alt(Gc.And(N.Board.epoch(w, U32.sub(e, 1)), S.Yes(U32.is_lt(0, e))), Gc.And(N.Board.epoch(w, e), Hp.Ex(S.Board, x => Gc.And({w == S.Board.word(x, e) : U32}, Gc.And(Gc.And(S.Board.ids.fine(x, ts, l), N.Board.small(x)), S.Board.records(S.Board.offers(x), v, two, U32.add(110, U32.mul(5, Me.Bit(b)))))))))) -> Lane(l, e, ts, bs, two, b):
  match a:
    case Inl{(+q, _)}:
      (0, ((w, (sl, counted.no(w, e, q))), Inl{{==}}))
    case Inr{(+q, (+x, (+ew, ((+fi, _), re))))}:
      (w, ((w, (sl, counted.yes(w, e, q))), Inr{(x, says(x, w, e, ts, bs, two, l, b, ew, fi, records(S.Board.offers(x), bs, two, l, v, b, 0n, f, vw, (%place.one(b) : S.Board.records(S.Board.offers(x), v, two, _); re))))}))

def lane(+l: Nat, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), h: N.Board.now(bs, two, Me.Bit(b), e, ts, l)) -> Lane(l, e, ts, bs, two, b):
  match h:
    case (+v, (+vw, (+w, (+lk, a)))):
      +sl = {Sw.link.slot(bs, l, two, v, Bt.Place(b, 0n), w, f, vw, (%place.zero(b) : S.Link.is(v, two, _, w); lk)) : Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w)}
      lane.alt(l, e, ts, bs, two, b, v, w, f, vw, sl, a)

# All lanes
# ---------

def All.seen(xs: List<&2, U32>, +l: Nat, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +b: Bool) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And(Seen(x, e, ts, bs, two, l, b), All.seen(rest, 1n+l, e, ts, bs, two, b))

def Listed(+n: Nat, +l: Nat, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +b: Bool) -> Data:
  Hp.Ex(List<&2, U32>, xs => Gc.And({List.length(&2, U32, xs) == n : Nat}, Gc.And(Bt.Shown(xs, l, bs, two, b, e), All.seen(xs, l, e, ts, bs, two, b))))

def at.if(q: Bool, +p: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +ts: List<&2, S.Task>, +eq: {Nat.is_eq(l, p) == q : Bool}, a: N.Board.now(bs, two, r, e, ts, p), h: Li.Le(1n+l, 1n+p), next: Li.Le(1n+l, p) -> N.Board.now(bs, two, r, e, ts, l)) -> N.Board.now(bs, two, r, e, ts, l):
  match q:
    case True{}:
      %Equal.sym(Nat, l, p, K.eq.nat(l, p, eq)) : N.Board.now(bs, two, r, e, ts, _)
      a
    case False{}:
      next(K.lt.le(l, p, K.lt.before(l, p, K.le.lt(l, 1n+p, h), eq)))

def at(k: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +ts: List<&2, S.Task>, a: N.Boards.now(k, bs, two, r, e, ts), h: Li.Le(1n+l, k)) -> N.Board.now(bs, two, r, e, ts, l):
  match k a:
    case 0n _:
      K.ff(N.Board.now(bs, two, r, e, ts, l), h)
    case 1n+(+p) Tuple{b, +more}:
      at.if(Nat.is_eq(l, p), p, l, bs, two, r, e, ts, {==}, b, h, g => at(p, l, bs, two, r, e, ts, more, g))

def listed.next(+n: Nat, +l: Nat, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +b: Bool, a: Lane(l, e, ts, bs, two, b), r: Listed(n, 1n+l, e, ts, bs, two, b)) -> Listed(1n+n, l, e, ts, bs, two, b):
  match a r:
    case Tuple{+x, (s, se)} Tuple{+xs, (len, (sh, al))}:
      (Con{x, xs}, (Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, U32, xs), n, len), ((s, sh), (se, al))))

def listed(n: Nat, +l: Nat, +k: Nat, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +a: N.Boards.now(k, bs, two, Me.Bit(b), e, ts), h: {Nat.add(n, l) == k : Nat}) -> Listed(n, l, e, ts, bs, two, b):
  match n:
    case 0n:
      (Nil{}, ({==}, (Unit{}, Unit{})))
    case 1n+(+p):
      +g = {Equal.trans(Nat, Nat.add(p, 1n+l), 1n+Nat.add(p, l), k, K.add.succ(p, l), h) : {Nat.add(p, 1n+l) == k : Nat}}
      listed.next(p, l, e, ts, bs, two, b, lane(l, e, ts, bs, two, b, f, at(k, l, bs, two, Me.Bit(b), e, ts, a, (%g : Li.Le(1n+l, _); K.le.right(p, 1n+l)))), listed(p, 1n+l, k, e, ts, bs, two, b, f, a, g))

# THE BOARDS OF THE FIRST k LANES are one list of words, as Shows reads it, and each of them is 0 or says what a board of the tasks says
def Boards.law() -> Type:
  @+bs: Mm.Buffers -> @+two: Nat -> @+b: U32 -> @+e: U32 -> @+ts: List<&2, S.Task> -> @+k: Nat -> Sw.Small(two) -> S.Yes(U32.is_lt(b, 2)) -> N.Boards.now(k, bs, two, b, e, ts) ->
    Hp.Ex(List<&2, U32>, xs => Gc.And({List.length(&2, U32, xs) == k : Nat}, Gc.And(N.Shows(xs, bs, two, b, e), All.seen(xs, 0n, e, ts, bs, two, U32.is_eq(b, 1)))))

def boards.of(+bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +ts: List<&2, S.Task>, +k: Nat, sm: Sw.Small(two), +hb: S.Yes(U32.is_lt(b, 2)), a: N.Boards.now(k, bs, two, b, e, ts)) -> Listed(k, 0n, e, ts, bs, two, U32.is_eq(b, 1)):
  match sm:
    case (+f, _):
      listed(k, 0n, k, e, ts, bs, two, U32.is_eq(b, 1), f, (%Equal.sym(U32, Me.Bit(U32.is_eq(b, 1)), b, Br.bit.of(b, hb)) : N.Boards.now(k, bs, two, _, e, ts); a), K.add.zero(k))

def boards() -> Boards.law():
  +bs => +two => +b => +e => +ts => +k => sm => +hb => a => boards.of(bs, two, b, e, ts, k, sm, hb, a)

# What a lane may say
# -------------------

def or.none(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> Gc.And({a == False{} : Bool}, {b == False{} : Bool}):
  match a b:
    case False{} False{}:
      ({==}, {==})
    case True{} +b:
      K.ft((Gc.And({True{} == False{} : Bool}, {b == False{} : Bool})), h)
    case False{} True{}:
      K.ft((Gc.And({False{} == False{} : Bool}, {True{} == False{} : Bool})), h)

def offers.runs(+k: Nat, +l: Nat, +es: List<&2, S.Entry>, h: {Nat.is_eq(l, k) == False{} : Bool}) -> {Bool.pick(List<&2, Nat>, Nat.is_eq(k, l), S.Entries.open(es), Nil{}) == Nil{} : List<&2, Nat>}:
  %No.neq.sym(l, k) : {Bool.pick(List<&2, Nat>, _, S.Entries.open(es), Nil{}) == Nil{} : List<&2, Nat>}
  %Equal.sym(Bool, Nat.is_eq(l, k), False{}, h) : {Bool.pick(List<&2, Nat>, _, S.Entries.open(es), Nil{}) == Nil{} : List<&2, Nat>}
  {==}

# a lane without a task has no offers
def offers.none(ts: List<&2, S.Task>, +l: Nat, h: {S.Nats.has(S.Tasks.lanes(ts), l) == False{} : Bool}) -> {S.Tasks.offers(ts, l) == Nil{} : List<&2, Nat>}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{+o, S.Hand.runs{+k}, +p, +es}, +rest}:
      +q = {or.none(Nat.is_eq(l, k), S.Nats.has(S.Tasks.lanes(rest), l), h) : Gc.And({Nat.is_eq(l, k) == False{} : Bool}, {S.Nats.has(S.Tasks.lanes(rest), l) == False{} : Bool})}
      %Equal.sym(List<&2, Nat>, Bool.pick(List<&2, Nat>, Nat.is_eq(k, l), S.Entries.open(es), Nil{}), Nil{}, offers.runs(k, l, es, K.p2.fst({Nat.is_eq(l, k) == False{} : Bool}, {S.Nats.has(S.Tasks.lanes(rest), l) == False{} : Bool}, q))) : {List.append(&2, Nat, _, S.Tasks.offers(rest, l)) == Nil{} : List<&2, Nat>}
      offers.none(rest, l, K.p2.snd({Nat.is_eq(l, k) == False{} : Bool}, {S.Nats.has(S.Tasks.lanes(rest), l) == False{} : Bool}, q))
    case Con{S.Task{+o, S.Hand.leaves{+k}, +p, +es}, +rest}:
      offers.none(rest, l, K.p2.snd({Nat.is_eq(l, k) == False{} : Bool}, {S.Nats.has(S.Tasks.lanes(rest), l) == False{} : Bool}, or.none(Nat.is_eq(l, k), S.Nats.has(S.Tasks.lanes(rest), l), h)))
    case Con{S.Task{+o, S.Hand.parks{}, +p, +es}, +rest}:
      offers.none(rest, l, h)
    case Con{S.Task{+o, S.Hand.left{}, +p, +es}, +rest}:
      offers.none(rest, l, h)

def Is.nil(xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def start.none(ids: List<&2, Nat>, +ys: List<&2, Nat>, h: {Nil{} == List.append(&2, Nat, ids, ys) : List<&2, Nat>}) -> {List.length(&2, Nat, ids) == 0n : Nat}:
  match ids:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.ff(({1n+List.length(&2, Nat, rest) == 0n : Nat}), Equal.cong(List<&2, Nat>, Bool, zs => Is.nil(zs), Con{x, List.append(&2, Nat, rest, ys)}, Nil{}, Equal.sym(List<&2, Nat>, Nil{}, Con{x, List.append(&2, Nat, rest, ys)}, h)))

# A LANE SHOWS AT MOST 4 OFFERS, AND NONE WHEN IT IS FREE: the premises of ../../Machine/proofs/takes_text.bend
def Few(+x: U32) -> Data:
  Gc.And(Gc.Le(A.Open(x), 4n), {A.Free(x) && Bool.not(Nat.is_eq(A.Open(x), 0n)) == False{} : Bool})

def not.yes(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff(({True{} == False{} : Bool}), h)
    case False{}:
      {==}

def few.free(free: Bool, +ids: List<&2, Nat>, +full: Bool, +pages: U32, +ts: List<&2, S.Task>, +l: Nat, h: S.Board.ids.fine(S.Board{free, ids, full, pages}, ts, l)) -> {free && Bool.not(Nat.is_eq(List.length(&2, Nat, ids), 0n)) == False{} : Bool}:
  match free h:
    case False{} _:
      {==}
    case True{} Tuple{(_, (+ys, eq)), Inl{z}}:
      K.ft(({Bool.not(Nat.is_eq(List.length(&2, Nat, ids), 0n)) == False{} : Bool}), z)
    case True{} Tuple{(_, (+ys, eq)), Inr{z}}:
      %Equal.sym(Nat, List.length(&2, Nat, ids), 0n, start.none(ids, ys, (%offers.none(ts, l, not.yes(S.Nats.has(S.Tasks.lanes(ts), l), z)) : {_ == List.append(&2, Nat, ids, ys) : List<&2, Nat>}; eq))) : {Bool.not(Nat.is_eq(_, 0n)) == False{} : Bool}
      {==}

def few(+x: U32, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, h: Seen(x, e, ts, bs, two, l, b)) -> Few(x):
  match h:
    case Inl{z}:
      %Equal.sym(U32, x, 0, z) : Few(_)
      ({==}, {==})
    case Inr{(S.Board{+free, +ids, +full, +pages}, (_, (+fi, (hf, (+ho, _)))))}:
      %Equal.sym(Nat, A.Open(x), List.length(&2, Nat, ids), ho) : Gc.And(Gc.Le(_, 4n), {A.Free(x) && Bool.not(Nat.is_eq(_, 0n)) == False{} : Bool})
      %Equal.sym(Bool, A.Free(x), free, hf) : Gc.And(Gc.Le(List.length(&2, Nat, ids), 4n), {_ && Bool.not(Nat.is_eq(List.length(&2, Nat, ids), 0n)) == False{} : Bool})
      (ids.few(S.Board{free, ids, full, pages}, ts, l, fi), few.free(free, ids, full, pages, ts, l, fi))

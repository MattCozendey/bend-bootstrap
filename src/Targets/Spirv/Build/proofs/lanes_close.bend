# After the last lane of a dispatch the state is the one between two dispatches
# =============================================================================
#
# Close.law of lanes_main.bend. Most of it is there by the text of lanes_now.bend. Only when the first lane began a new epoch in this dispatch, the others are of the epoch before it: then what
# they did is no more.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/tree_all.bend as Ta
import ../../../../Shared/proofs/u32.bend as Up
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_all_lists.bend as L
import ./lanes_all_proof.bend as Ap
import ./lanes_bridge.bend as Br
import ./lanes_boards.bend as B
import ./lanes_now.bend as N
import ./lanes_epoch_top.bend as Et
import ./lanes_far_plain.bend as Fp
import ./lanes_calm.bend as Cm
import ./lanes_main.bend as M
import ./lanes_over.bend as La
import ./lanes_stood.bend as St
import ./lanes_sole.bend as Ow
import ./lanes_sole_start.bend as Oo

def Lim() -> U32:
  4294967294

# Numbers of epochs
# -----------------

def lt.next(+x: U32, +e: U32, +l: S.Yes(U32.is_lt(e, Lim())), h: S.Yes(U32.is_lt(x, e))) -> S.Yes(U32.is_lt(x, U32.inc(e))):
  %Equal.sym(Bool, U32.is_lt(x, U32.inc(e)), Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.inc(e))), Na.lt.to(x, U32.inc(e))) : S.Yes(_)
  %Equal.sym(Nat, U32.to_nat(U32.inc(e)), 1n+U32.to_nat(e), Na.inc.to(e, Lim(), l)) : S.Yes(Nat.is_lt(U32.to_nat(x), _))
  K.lt.succ(U32.to_nat(x), U32.to_nat(e), (%Na.lt.to(x, e) : S.Yes(_); h))

def lt.self(+e: U32, +l: S.Yes(U32.is_lt(e, Lim()))) -> S.Yes(U32.is_lt(e, U32.inc(e))):
  %Equal.sym(Bool, U32.is_lt(e, U32.inc(e)), Nat.is_lt(U32.to_nat(e), U32.to_nat(U32.inc(e))), Na.lt.to(e, U32.inc(e))) : S.Yes(_)
  %Equal.sym(Nat, U32.to_nat(U32.inc(e)), 1n+U32.to_nat(e), Na.inc.to(e, Lim(), l)) : S.Yes(Nat.is_lt(U32.to_nat(e), _))
  K.lt.next(U32.to_nat(e))

def lt.first(+e: U32, +l: S.Yes(U32.is_lt(e, Lim()))) -> S.Yes(U32.is_lt(0, U32.inc(e))):
  %Equal.sym(Bool, U32.is_lt(0, U32.inc(e)), Nat.is_lt(U32.to_nat(0), U32.to_nat(U32.inc(e))), Na.lt.to(0, U32.inc(e))) : S.Yes(_)
  %Equal.sym(Nat, U32.to_nat(U32.inc(e)), 1n+U32.to_nat(e), Na.inc.to(e, Lim(), l)) : S.Yes(Nat.is_lt(U32.to_nat(0), _))
  {==}

def pred(e: U32) -> {U32.sub(U32.inc(e), 1) == e : U32}:
  match e:
    case U32{+j}:
      Ta.u32.sub_inc(j)

# The others are of an older epoch
# --------------------------------

def older(+x: U32, +e: U32, +l: S.Yes(U32.is_lt(e, Lim())), h: S.Yes(U32.is_lt(x, e))) -> S.Yes(U32.is_lt(x, U32.inc(e))):
  lt.next(x, e, l, h)

def Old(+g: N.Prog, +e: U32, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), x), S.Yes(U32.is_lt(x, e))))

# it used its piece in the epoch e, or before
def made.old(+g: N.Prog, +e: U32, +l: S.Yes(U32.is_lt(U32.inc(e), Lim())), +v: Mm.Buffers, h: N.Made.before(v, N.Prog.two(g), e)) -> N.Made.before(v, N.Prog.two(g), U32.inc(e)):
  match h:
    case (+x, (a, b)):
      (x, (a, older(x, U32.inc(e), l, b)))

def piece.old(+g: N.Prog, +e: U32, +l: S.Yes(U32.is_lt(U32.inc(e), Lim())), +q: Nat, cs: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32, +b: Bool, h: N.Piece.now(g, e, q, cs, bs, v, p, k, c, b)) -> N.Made.before(v, N.Prog.two(g), U32.inc(e)):
  match cs h:
    case S.Cells{_, _, _, _} Inl{((a, _), _)}:
      (U32.inc(e), (a, lt.self(U32.inc(e), l)))
    case S.Cells{_, _, _, _} Inr{(a, _)}:
      made.old(g, e, l, v, a)

def lane.old(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: List<&2, S.Task>, +vs: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +q: Nat, +l: S.Yes(U32.is_lt(e, Lim())), +l2: S.Yes(U32.is_lt(U32.inc(e), Lim())), +v: Mm.Buffers,
  h: Gc.Alt(Gc.And(Old(g, e, v), Gc.And(N.Made.before(v, N.Prog.two(g), e), N.Piece.free(q, cs, p, k, c))), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), N.Lane.has(t, g, e, o, ts, vs, cs, bs, v, p, k, c, q)))) -> Gc.And(Old(g, U32.inc(e), v), N.Made.before(v, N.Prog.two(g), U32.inc(e))):
  match h:
    case Inl{((+x, (+k0, lt)), (m, _))}:
      ((x, (k0, older(x, e, l, lt))), made.old(g, e, l2, v, m))
    case Inr{(+k0, (_, (_, (_, d))))}:
      ((e, (k0, lt.self(e, l))), piece.old(g, e, l2, q, cs, bs, v, p, k, c, S.Nats.has(S.Tasks.lanes(ts), 1n+q), d))

def old.free(+g: N.Prog, +e: U32, +v: Mm.Buffers, +l: Nat, cs: S.Cells, +p: U32, +k: U32, +c: U32, h: Gc.And(Old(g, e, v), N.Made.before(v, N.Prog.two(g), e)), em: Empties(cs, k)) -> Gc.And(Old(g, e, v), Gc.And(N.Made.before(v, N.Prog.two(g), e), N.Piece.free(l, cs, p, k, c))):
  match cs h em:
    case S.Cells{+m, +shown, +notes, +ss} Tuple{a, b} Tuple{ek, Inl{es}}:
      %Equal.sym(U32, k, 0, ek) : Gc.And(Old(g, e, v), Gc.And(N.Made.before(v, N.Prog.two(g), e), N.Piece.free(l, S.Cells{m, shown, notes, ss}, p, _, c)))
      %Equal.sym(List<&2, S.Lane>, ss, Nil{}, es) : Gc.And(Old(g, e, v), Gc.And(N.Made.before(v, N.Prog.two(g), e), N.Piece.free(l, S.Cells{m, shown, notes, _}, p, 0, c)))
      (a, (b, ({==}, Inl{K.le.of_zero(l)})))
    case S.Cells{+m, +shown, +notes, +ss} Tuple{a, b} Tuple{ek, Inr{(+s, es)}}:
      %Equal.sym(U32, k, 0, ek) : Gc.And(Old(g, e, v), Gc.And(N.Made.before(v, N.Prog.two(g), e), N.Piece.free(l, S.Cells{m, shown, notes, ss}, p, _, c)))
      %Equal.sym(List<&2, S.Lane>, ss, [S.Lane{0n, s}], es) : Gc.And(Old(g, e, v), Gc.And(N.Made.before(v, N.Prog.two(g), e), N.Piece.free(l, S.Cells{m, shown, notes, _}, p, 0, c)))
      (a, (b, ({==}, Inl{K.le.of_zero(l)})))

def lanes.old(n: Nat, +t: N.Turn, +t2: N.Turn, +g: N.Prog, +e: U32, +l: S.Yes(U32.is_lt(e, Lim())), +l2: S.Yes(U32.is_lt(U32.inc(e), Lim())), +o: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +o2: Nat, +ts2: List<&2, S.Task>, +said2: List<&2, Nat>, +cs2: S.Cells, +p2: U32, +k2: U32, +c2: U32, +em: Empties(cs2, k2),
  h: N.Lanes.now(n, t, g, e, o, ts, said, cs, bs, p, k, c)) -> N.Lanes.now(n, t2, g, U32.inc(e), o2, ts2, said2, cs2, bs, p2, k2, c2):
  match n h:
    case 0n _:
      Unit{}
    case 1n++q Tuple{Tuple{+v, Tuple{+w, x}}, rest}:
      ((v, (w, Inl{old.free(g, U32.inc(e), v, q, cs2, p2, k2, c2, lane.old(t, g, e, o, ts, said, cs, bs, p, k, c, q, l, l2, v, x), em)})), lanes.old(q, t, t2, g, e, l, l2, o, ts, said, cs, bs, p, k, c, o2, ts2, said2, cs2, p2, k2, c2, em, rest))

# Boards
# ------

def last.epoch(+w: U32, +e: U32, h: N.Board.epoch(w, e)) -> N.Board.epoch(w, U32.sub(U32.inc(e), 1)):
  %Equal.sym(U32, U32.sub(U32.inc(e), 1), e, pred(e)) : N.Board.epoch(w, _)
  h

def boards.quiet(n: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +l: S.Yes(U32.is_lt(e, Lim())), zero: N.Board.quiet(bs, two, r, U32.inc(e), 0n), h: N.Boards.known(n, bs, two, r, e)) -> N.Boards.quiet(1n+n, bs, two, r, U32.inc(e)):
  match n h:
    case 0n _:
      (zero, Unit{})
    case 1n++q Tuple{Tuple{+v, Tuple{+w, Tuple{+x, Tuple{+k, ep}}}}, rest}:
      ((v, (w, (x, (k, Inl{(last.epoch(x, e, ep), lt.first(e, l))})))), boards.quiet(q, bs, two, r, e, l, zero, rest))

def boards.now(n: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +l: S.Yes(U32.is_lt(e, Lim())), +ts: List<&2, S.Task>, zero: N.Board.now(bs, two, r, U32.inc(e), ts, 0n), h: N.Boards.known(n, bs, two, r, e)) -> N.Boards.now(1n+n, bs, two, r, U32.inc(e), ts):
  match n h:
    case 0n _:
      (zero, Unit{})
    case 1n++q Tuple{Tuple{+v, Tuple{+w, Tuple{+x, Tuple{+k, ep}}}}, rest}:
      ((v, (w, (x, (k, Inl{(last.epoch(x, e, ep), lt.first(e, l))})))), boards.now(q, bs, two, r, e, l, ts, zero, rest))

# the word of a board of the epoch e says nothing in the epoch after it
def Low(w: U32) -> Bool:
  match w:
    case U32{WCon{b, _}}:
      b

def low.other(e: U32) -> {Bool.not(Low(U32.and(U32.inc(e), 65535))) == Low(U32.and(e, 65535)) : Bool}:
  match e:
    case U32{WCon{True{}, _}}:
      {==}
    case U32{WCon{False{}, _}}:
      {==}

def not.self(b: Bool, h: {Bool.not(b) == b : Bool}) -> Empty:
  match b:
    case True{}:
      K.ff(Empty, h)
    case False{}:
      K.ft(Empty, h)

def other.if(q: Bool, +a: U32, +b: U32, +e: {U32.is_eq(a, b) == q : Bool}, +o: {Bool.not(Low(b)) == Low(a) : Bool}) -> {q == False{} : Bool}:
  match q:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, not.self(Low(b), (%Up.u32.eq(a, b, e) : {Bool.not(Low(b)) == Low(_) : Bool}; o)))
    case False{}:
      {==}

def other.epoch(+e: U32) -> {U32.is_eq(U32.and(e, 65535), U32.and(U32.inc(e), 65535)) == False{} : Bool}:
  other.if(U32.is_eq(U32.and(e, 65535), U32.and(U32.inc(e), 65535)), U32.and(e, 65535), U32.and(U32.inc(e), 65535), {==}, low.other(e))

def Was(+bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, two, v), Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, U32.add(109, U32.mul(5, r)), w), N.Board.epoch(w, e)))))

def was.if(q: Bool, +p: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +eq: {Nat.is_eq(l, p) == q : Bool}, a: Was(bs, two, r, e, 1n+p), h: Gc.Le(1n+l, 1n+p), next: Gc.Le(1n+l, p) -> Was(bs, two, r, e, 1n+l)) -> Was(bs, two, r, e, 1n+l):
  match q:
    case True{}:
      %Equal.sym(Nat, l, p, K.eq.nat(l, p, eq)) : Was(bs, two, r, e, 1n+_)
      a
    case False{}:
      next(K.lt.le(l, p, K.lt.before(l, p, K.le.lt(l, 1n+p, h), eq)))

def was.at(k: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, a: N.Boards.known(k, bs, two, r, e), h: Gc.Le(1n+l, k)) -> Was(bs, two, r, e, 1n+l):
  match k a:
    case 0n _:
      K.ff(Was(bs, two, r, e, 1n+l), h)
    case 1n+(+p) Tuple{b, +more}:
      was.if(Nat.is_eq(l, p), p, l, bs, two, r, e, {==}, b, h, g => was.at(p, l, bs, two, r, e, more, g))

def lined.old(+bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +l: Nat, +hb: S.Yes(U32.is_lt(r, 2)), h: Was(bs, two, r, e, l)) -> N.Lined(bs, two, r, U32.inc(e), l):
  match h:
    case (+v, (vw, (+w, (+lk, +ep)))):
      +b = U32.is_eq(r, 1)
      +lb = {(%Equal.sym(U32, Me.Bit(b), r, Br.bit.of(r, hb)) : S.Link.is(v, two, U32.add(109, U32.mul(5, _)), w); lk) : S.Link.is(v, two, U32.add(109, U32.mul(5, Me.Bit(b))), w)}
      (v, (vw, (w, ((%B.place.zero(b) : S.Link.is(v, two, _, w); lb), Inl{(%Equal.sym(U32, U32.shrn(w, 16n), U32.and(e, 65535), ep) : {U32.is_eq(_, U32.and(U32.inc(e), 65535)) == False{} : Bool}; other.epoch(e))}))))

def lines.old(n: Nat, +l: Nat, +w: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +hb: S.Yes(U32.is_lt(r, 2)), +k: N.Boards.known(w, bs, two, r, e), +le: Gc.Le(Nat.add(n, l), w)) -> N.Lines(n, 1n+l, bs, two, r, U32.inc(e)):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (lined.old(bs, two, r, e, 1n+l, hb, was.at(w, l, bs, two, r, e, k, K.le.trans(1n+l, 1n+Nat.add(p, l), w, K.le.right(p, l), le))),
        lines.old(p, 1n+l, w, bs, two, r, e, hb, k, (%Equal.sym(Nat, Nat.add(p, 1n+l), 1n+Nat.add(p, l), K.add.succ(p, l)) : Gc.Le(_, w); le)))

def lines(+w: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, bk: N.Banks.now(bs, two, r, 1n+w, 1n+w), a: N.Lined(bs, two, r, U32.inc(e), 0n), +k: N.Boards.known(w, bs, two, r, e)) -> N.Lines(1n+w, 0n, bs, two, r, U32.inc(e)):
  match bk:
    case (+hb, _):
      (a, lines.old(w, 0n, w, bs, two, r, e, hb, k, (%Equal.sym(Nat, Nat.add(w, 0n), w, K.add.zero(w)) : Gc.Le(_, w); K.le.refl(w))))

def sub.zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

# no lane from 1 on has memory in cs, and there are no pieces
def Empties(cs: S.Cells, +k: U32) -> Data:
  match cs:
    case S.Cells{_, _, _, +ss}:
      Gc.And({k == 0 : U32}, Gc.Alt({ss == Nil{} : List<&2, S.Lane>}, Hp.Ex(S.Space, s => {ss == [S.Lane{0n, s}] : List<&2, S.Lane>})))

def free.none(+l: Nat, cs: S.Cells, em: Empties(cs, 0)) -> N.Piece.free(l, cs, 0, 0, 0):
  match cs em:
    case S.Cells{+m, +shown, +notes, +ss} Tuple{_, Inl{es}}:
      %Equal.sym(List<&2, S.Lane>, ss, Nil{}, es) : N.Piece.free(l, S.Cells{m, shown, notes, _}, 0, 0, 0)
      ({==}, Inl{K.le.of_zero(l)})
    case S.Cells{+m, +shown, +notes, +ss} Tuple{_, Inr{(+s, es)}}:
      %Equal.sym(List<&2, S.Lane>, ss, [S.Lane{0n, s}], es) : N.Piece.free(l, S.Cells{m, shown, notes, _}, 0, 0, 0)
      ({==}, Inl{K.le.of_zero(l)})

# the boards of the others are of the epoch before
def pages(n: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +l: S.Yes(U32.is_lt(e, Lim())), +cs: S.Cells, +em: Empties(cs, 0), h: N.Boards.known(n, bs, two, r, e)) -> N.Boards.pages(n, bs, two, r, U32.inc(e), cs, 0, 0, 0):
  match n h:
    case 0n _:
      Unit{}
    case 1n++q Tuple{Tuple{+v, Tuple{+w, Tuple{+x, Tuple{+k, ep}}}}, rest}:
      ((x, ((v, (w, k)), Inl{((last.epoch(x, e, ep), lt.first(e, l)), free.none(q, cs, em))})), pages(q, bs, two, r, e, l, cs, em, rest))

def pages.all(+n: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +l: S.Yes(U32.is_lt(e, Lim())), +cs: S.Cells, +em: Empties(cs, 0), h: N.Boards.known(n, bs, two, r, e)) -> N.Boards.pages(Nat.sub(1n+n, 1n), bs, two, r, U32.inc(e), cs, 0, 0, 0):
  %Equal.sym(Nat, Nat.sub(n, 0n), n, sub.zero(n)) : N.Boards.pages(_, bs, two, r, U32.inc(e), cs, 0, 0, 0)
  pages(n, bs, two, r, e, l, cs, em, h)

# The three cases
# ---------------

def Meant(+g: N.Prog, +s: Fl.Step, +a: S.All) -> Type:
  S.All.fine(N.Prog.blocks(g), s, a) & N.All.real(a, N.Prog.blocks(g), s)

# the task that is left is of the program, as it was
def stop.real(+g: N.Prog, +s: Fl.Step, +ts: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, h: N.All.real(S.All{ts, ss, ck}, N.Prog.blocks(g), s)) -> N.All.real(S.All.stop(S.All{ts, ss, ck}), N.Prog.blocks(g), s):
  match ts h:
    case Nil{} h0:
      h0
    case Con{S.Task{_, _, _, _}, _} Tuple{Tuple{x, _}, _}:
      ((x, Unit{}), Unit{})

def stops(+g: N.Prog, +s: Fl.Step, a: S.All, h: Meant(g, s, a)) -> Meant(g, s, S.All.stop(a)):
  match a h:
    case S.All{+ts, +ss, +ck} Tuple{f, o}:
      (Ap.stop.fine(N.Prog.blocks(g), s, S.All{ts, ss, ck}, f), stop.real(g, s, ts, ss, ck, o))

# LEMMA: as Ap.stop.fine, but the program may still go back to the checkpoint
def halt.fine(+bs: S.Blocks(), +s: Fl.Step, a: S.All, h: S.All.fine(bs, s, a)) -> S.All.fine(bs, s, N.All.halt(a)):
  match a:
    case S.All{Nil{}, +ss, +ck}:
      h
    case S.All{Con{S.Task{+own, +hd, +p, +es}, +rest}, +ss, +ck}:
      ((h0, _), (_, ((c1, _), (h4, k)))) = h
      ((Ap.stop.task(bs, s, own, hd, p, es, h0), Unit{}), (Unit{}, ((Ap.lead.less(own, hd, p, es, rest, c1), (Unit{}, (Ap.lane.once(hd), (Ap.own.once(own, hd, p), Ap.point.once(p))))),
        (Ap.text.to([S.Task{own, hd, p, Nil{}}], Nil{}, L.one.sub(Ap.Named([S.Task{own, hd, p, Nil{}}], Nil{}), Ap.Named(Con{S.Task{own, hd, p, es}, rest}, ss), Ap.stop.names(own, hd, p, es, rest, ss), Ap.text.of(Con{S.Task{own, hd, p, es}, rest}, ss, h4))), k))))

def halt.with(+g: N.Prog, +s: Fl.Step, ts: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, h: Meant(g, s, S.All{ts, ss, ck})) -> Meant(g, s, N.All.halt(S.All{ts, ss, ck})):
  match ts h:
    case Nil{} h0:
      h0
    case Con{S.Task{+own, +hd, +p, +es}, +rest} Tuple{a, Tuple{Tuple{x, _}, k}}:
      (halt.fine(N.Prog.blocks(g), s, S.All{Con{S.Task{own, hd, p, es}, rest}, ss, ck}, a), ((x, Unit{}), k))

def halts.mean(+g: N.Prog, +s: Fl.Step, a: S.All, h: Meant(g, s, a)) -> Meant(g, s, N.All.halt(a)):
  match a:
    case S.All{+ts, +ss, +ck}:
      halt.with(g, s, ts, ss, ck, h)

# the call of the checkpoint is of the program
def back.real(ck: Maybe<&2, Ss.Call>, +g: N.Prog, +s: Fl.Step, +ts: List<&2, S.Task>, +ss: List<&2, S.Said>, h: N.All.real(S.All{ts, ss, ck}, N.Prog.blocks(g), s)) -> N.All.real(S.All.back(S.All{ts, ss, ck}), N.Prog.blocks(g), s):
  match ck h:
    case None{} h0:
      h0
    case Some{+c} Tuple{_, +x}:
      (((Unit{}, x), Unit{}), Unit{})

def goes.back(+g: N.Prog, +s: Fl.Step, a: S.All, h: Meant(g, s, a)) -> Meant(g, s, S.All.back(a)):
  match a h:
    case S.All{+ts, +ss, +ck} Tuple{f, o}:
      (Ap.back.fine(N.Prog.blocks(g), s, S.All{ts, ss, ck}, f), back.real(ck, g, s, ts, ss, o))

# What the end of a dispatch makes of the state a. The checkpoint is there, or there is none
def Grounded(+two: Nat, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers) -> Data:
  Gc.Alt(Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, two, v), N.Epoch.stops(v, two))), Gc.Alt(Hp.Ex(U32, x => Gc.And(S.Link.is(bs, two, G.At.ground(), x), {U32.is_eq(x, 0) == False{} : Bool})), {ck == None{} : Maybe<&2, Ss.Call>}))

# b: the state after it. It is a; or a without its lanes, in a stop; or the program is at its checkpoint again. e: the epoch after it
def Rose(+two: Nat, +a: S.All, +b: S.All, +e: U32, +bs: Mm.Buffers) -> Data:
  Gc.And(S.Yes(U32.is_lt(e, N.Epoch.end())), Gc.Alt(Gc.And({b == a : S.All}, Grounded(two, N.All.check(a), bs)), Gc.Alt(Gc.And(Hp.Ex(Ss.Call, c => {N.All.halt(a) == N.Alone(c, N.All.check(a)) : S.All}), Gc.And({b == N.All.halt(a) : S.All}, Gc.And(S.All.once(a), Grounded(two, N.All.check(a), bs)))),
    Gc.And({b == S.All.back(a) : S.All}, S.Link.is(bs, two, G.At.ground(), 0)))))

def ground.of(g: N.Prog, +q: Ss.Fix, cs: S.Cells, +bs: Mm.Buffers, ck: Maybe<&2, Ss.Call>, +b: Nat, h: N.Check.at(g, q, cs, bs, ck, b)) -> Grounded(N.Prog.two(g), ck, bs):
  match g cs ck h:
    case N.Prog{_, _, _, _, _, _} _ None{} _:
      Inr{Inr{{==}}}
    case N.Prog{_, _, _, _, _, _} S.Cells{_, _, _, _} Some{_} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{l, _}}}}}:
      Inr{Inl{(S.Bytes(b), l)}}

def ground.none(g: N.Prog, +q: Ss.Fix, cs: S.Cells, +bs: Mm.Buffers, +b: Nat, h: N.Check.at(g, q, cs, bs, None{}, b)) -> S.Link.is(bs, N.Prog.two(g), G.At.ground(), 0):
  match g cs h:
    case N.Prog{_, _, _, _, _, _} S.Cells{_, _, _, _} h:
      h

def stops.plain(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, h: N.Halts.at(g, q, c, ck, v)) -> N.Epoch.stops(v, N.Prog.two(g)):
  match h:
    case (_, (_, (_, (_, (_, (_, (_, (_, (_, ((_, (_, (_, (_, (_, (_, e)))))), _)))))))))):
      e

def stops.of(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +k2: Maybe<&2, Ss.Call>, +bs: Mm.Buffers, h: Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, N.Prog.two(g), v), N.Halts.at.far(fr, g, q, c, ck, v)))) -> Grounded(N.Prog.two(g), k2, bs):
  match h:
    case (+v, (vw, k)):
      Inl{(v, (vw, stops.plain(g, q, c, ck, v, Fp.halts(fr, g, q, c, ck, v, k))))}

def Closed(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +w: Nat, +a0: S.All, +bs: Mm.Buffers) -> Type:
  Sigma<U32, e => Sigma<S.All, a => Meant(g, s, a) & Gc.And(N.Between.lanes.far(fr, N.Turn{g, q, s, r, e, w}, a, bs), Gc.And(N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs), Rose(N.Prog.two(g), a0, a, e, bs)))>>

# what the host is asked for fits the tasks that go on
def fit.halt(-p: Data, +two: Nat, +a: S.All, +bs: Mm.Buffers, +mode: S.Link.is(bs, two, G.At.mode(), G.Mode.stop()), h: N.Asks.fit(p, two, a, bs)) -> N.Asks.fit(p, two, N.All.halt(a), bs):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{x}:
      Empty.absurd(N.Asks.fit(p, two, N.All.halt(a), bs), La.stops.not(two, a, bs, mode, x))

def Has(m: Maybe<&2, Ss.Call>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def fit.back(-p: Data, +two: Nat, +a: S.All, +b: S.All, +c: Ss.Call, +bs: Mm.Buffers, +k: {N.All.check(a) == Some{c} : Maybe<&2, Ss.Call>}, h: N.Asks.fit(p, two, a, bs)) -> N.Asks.fit(p, two, b, bs):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{((+v, e), _)}:
      K.ff(N.Asks.fit(p, two, b, bs), Equal.trans(Bool, False{}, Has(N.All.check(a)), True{}, Equal.cong(S.All, Bool, z => Has(N.All.check(z)), N.Alone(Ss.Call.done{v}, None{}), a, Equal.sym(S.All, a, N.Alone(Ss.Call.done{v}, None{}), e)), Equal.cong(Maybe<&2, Ss.Call>, Bool, z => Has(z), N.All.check(a), Some{c}, k)))

def said.first(+w: Nat, -f: Data, h: N.Said.first(1n+w, f)) -> f:
  match h:
    case Inl{e}:
      Empty.absurd(f, K.lt.zero(Empty, w, (%e : S.Yes(Nat.is_lt(w, _)); K.lt.next(w))))
    case Inr{x}:
      x

def on.rose(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: N.Body.far(fr, N.Turn{g, q, s, r, e, w}, o, a, cs, bs, m, p, k, c)) -> Rose(N.Prog.two(g), a, a, e, bs):
  match h:
    case (_, (_, (_, (((+b, (at, _)), _), (_, (_, (_, +lt))))))):
      (Et.end(e, m, N.All.check(a), lt), Inl{({==}, ground.of(g, q, cs, bs, N.All.check(a), b, at))})

def on(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, means: Meant(g, s, a), h: N.Mid.on.far(fr, N.Turn{g, q, s, r, e, 1n+w}, 1n+w, w0, a, bs), fit: N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs)) -> Closed(fr, g, q, s, r, 1n+w, a, bs):
  match h:
    case (+cs, (+m, (+p, (+k, (+c, (+body, ((_, (_, (aw, _))), (first, banks)))))))):
      (e, (a, (means, (Inl{(cs, (m, (p, (k, (c, (body, (said.first(w, N.Firsts(bs, N.Prog.two(g), r, e, 1n+w, m, p, k, c), first), (banks, aw))))))))}, (fit, on.rose(fr, g, q, s, r, e, 1n+w, 1n+w, a, cs, bs, m, p, k, c, body))))))

def stop.rose(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +a: S.All, +bs: Mm.Buffers, h: N.Stop.body.far(fr, N.Turn{g, q, s, r, e, w}, o, a, bs)) -> Rose(N.Prog.two(g), a, a, e, bs):
  match h:
    case ((+c, (+ck, (_, k))), (_, (_, (_, (_, lt))))):
      (lt, Inl{({==}, stops.of(fr, g, q, c, ck, N.All.check(a), bs, k))})

def stop(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, means: Meant(g, s, a), h: N.Mid.stop.far(fr, N.Turn{g, q, s, r, e, 1n+w}, 1n+w, w0, a, bs), fit: N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs)) -> Closed(fr, g, q, s, r, 1n+w, a, bs):
  match h:
    case (+body, (_, (first, banks))):
      (e, (a, (means, (Inr{(body, (said.first(w, N.Firsts(bs, N.Prog.two(g), r, e, 1n+w, G.Mode.stop(), 0, 0, 0), first), banks))}, (fit, stop.rose(fr, g, q, s, r, e, 1n+w, 1n+w, a, bs, body))))))

def Known(+g: N.Prog, +r: U32, +e: U32, +n: Nat, +bs: Mm.Buffers) -> Data:
  N.Boards.known(n, bs, N.Prog.two(g), r, e)

# the first lane has stopped the others: the program goes on alone, in the collection of the stop
def halts(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +bs: Mm.Buffers, means: Meant(g, s, a), +l: S.Yes(U32.is_lt(e, Lim())), +l2: S.Yes(U32.is_lt(U32.inc(e), N.Epoch.end())),
  lanes: N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), N.Turn{g, q, s, r, U32.inc(e), 1n+w}, g, U32.inc(e), 1n+w, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, bs, 0, 0, 0), known: Known(g, r, e, w, bs), zero: N.Board.quiet(bs, N.Prog.two(g), r, U32.inc(e), 0n),
  ep: Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), N.Root.now(bs, N.Prog.two(g))), firsts: N.Firsts(bs, N.Prog.two(g), r, U32.inc(e), 1n+w, 0, 0, 0, 0), banks: N.Banks.now(bs, N.Prog.two(g), r, 1n+w, 1n+w),
  h: Hp.Ex(Ss.Call, c => Gc.And({N.All.halt(a) == N.Alone(c, N.All.check(a)) : S.All}, Gc.And(Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, N.Prog.two(g), v), N.Halts.at.far(fr, g, q, c, N.All.check(a), v))), S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.stop())))), +on: S.All.once(a), fit: N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs)) -> Closed(fr, g, q, s, r, 1n+w, a, bs):
  match h:
    case (+c, (+eq, (+halted, +mode))):
      (U32.inc(e), (N.All.halt(a), (halts.mean(g, s, a, means),
        (Inr{(((c, (N.All.check(a), (eq, halted))), (lanes, (boards.quiet(w, bs, N.Prog.two(g), r, e, l, zero, known), (ep, (mode, l2))))), (firsts, banks))}, (fit.halt(N.Stuck(g, s), N.Prog.two(g), a, bs, mode, fit), (l2, Inr{Inl{((c, eq), ({==}, (on, stops.of(fr, g, q, c, N.All.check(a), N.All.check(a), bs, halted))))}}))))))

# no turn ends at the checkpoint, so nothing is said of the mode
def goes.on(c: Ss.Call, h: N.Call.goes(c)) -> N.Done.mode(N.All.tasks(N.Alone(c, None{})), G.Mode.off()):
  match c h:
    case Ss.Call.done{_} x:
      match x:
    case Ss.Call.block{_, _, _, _} _:
      Unit{}
    case Ss.Call.eval{_, _} _:
      Unit{}
    case Ss.Call.apply{_, _, _, _} _:
      Unit{}
    case Ss.Call.call{_, _, _, _, _} _:
      Unit{}

def back.ground(+g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, h: N.Memory.now(g, q, cs, bs, m, None{})) -> S.Link.is(bs, N.Prog.two(g), G.At.ground(), 0):
  match h:
    case ((+b, (at, _)), _):
      ground.none(g, q, cs, bs, b, at)

# NO LANE OWES A WORD: there are no notes
def owes.free(+t: N.Turn, +o: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +ts: List<&2, S.Task>, +said: List<&2, Nat>, h: N.Echo.now(t, o, two, v, bs, Nil{}, ts, said)) -> S.Link.is(v, two, G.At.echo(), 0):
  match h:
    case Inl{a}:
      a
    case Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{no, _}}}}}}}}:
      Empty.absurd(S.Link.is(v, two, G.At.echo(), 0), no)

def calm(k: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +en: {N.Cells.notes(cs) == Nil{} : List<&2, Gc.Spot>}, +f: S.Link.is(bs, N.Prog.two(g), G.At.echo(), 0), h: N.Lanes.now(k, t, g, e, o, ts, said, cs, bs, p, n, c)) -> Oo.Calm(1n+k, bs, N.Prog.two(g), e):
  match k h:
    case 0n _:
      (Oo.first(bs, N.Prog.two(g), e, f), Unit{})
    case 1n++l Tuple{Tuple{+v, Tuple{Tuple{+w, _}, Inl{Tuple{Tuple{+x, Tuple{+a, +b}}, _}}}}, r}:
      (Oo.older(bs, 1n+l, N.Prog.two(g), v, e, x, w, a, b), calm(l, t, g, e, o, ts, said, cs, bs, p, n, c, en, f, r))
    case 1n++l Tuple{Tuple{+v, Tuple{Tuple{+w, _}, Inr{Tuple{_, Tuple{_, Tuple{a, _}}}}}}, r}:
      (Oo.free(bs, 1n+l, N.Prog.two(g), v, e, w, owes.free(t, o, N.Prog.two(g), v, bs, ts, said, (%en : N.Echo.now(t, o, N.Prog.two(g), v, bs, _, ts, said); a))), calm(l, t, g, e, o, ts, said, cs, bs, p, n, c, en, f, r))

# the program is back at the call of the checkpoint, and has no lanes in this turn any more
def backs(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +p: U32, +k: U32, +c0: U32, +bs: Mm.Buffers, means: Meant(g, s, a), +l: S.Yes(U32.is_lt(e, Lim())), +l2: S.Yes(U32.is_lt(U32.inc(e), N.Epoch.end())),
  others: N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), N.Turn{g, q, s, r, e, 1n+w}, g, e, 1n+w, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, bs, p, k, c0), +known: Known(g, r, e, w, bs), +zero: N.Board.quiet(bs, N.Prog.two(g), r, U32.inc(e), 0n),
  ep: Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), N.Root.now(bs, N.Prog.two(g))), firsts: N.Firsts(bs, N.Prog.two(g), r, U32.inc(e), 1n+w, 0, 0, 0, 0), +banks: N.Banks.now(bs, N.Prog.two(g), r, 1n+w, 1n+w),
  h: Hp.Ex(Ss.Call, c => Gc.And({S.All.back(a) == N.Alone(c, None{}) : S.All}, Gc.And({N.All.check(a) == Some{c} : Maybe<&2, Ss.Call>}, Gc.And(Gc.And(N.Root.back.far(fr, g, q, U32.inc(e), c, bs), Gc.And(N.Board.now(bs, N.Prog.two(g), r, U32.inc(e), N.All.tasks(N.Alone(c, None{})), 0n), N.Lined(bs, N.Prog.two(g), r, U32.inc(e), 0n))),
    S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.off()))))), fit: N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs)) -> Closed(fr, g, q, s, r, 1n+w, a, bs):
  match h:
    case (+c, (+eq, (+ck, (((+m, (+x, (((fine, order), (+echo, goes)), (+check, still)))), (+board, +line)), mode)))):
      +cs2 = {S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]} : S.Cells}
      +ts2 = {N.All.tasks(N.Alone(c, None{})) : List<&2, S.Task>}
      +old = {lanes.old(Nat.sub(N.Lanes.most(), 1n), N.Turn{g, q, s, r, e, 1n+w}, N.Turn{g, q, s, r, U32.inc(e), 1n+w}, g, e, l, Et.small(U32.inc(e), l2), 1n+w, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, bs, p, k, c0, 1n+w, ts2, Nil{}, cs2, 0, 0, 0, ({==}, Inr{(x, {==})}), others) : N.Lanes.now(63n, N.Turn{g, q, s, r, U32.inc(e), 1n+w}, g, U32.inc(e), 1n+w, ts2, Nil{}, cs2, bs, 0, 0, 0)}
      (U32.inc(e), (N.Alone(c, None{}), ((%eq : Meant(g, s, _); goes.back(g, s, a, means)),
        (Inl{(cs2, (G.Mode.off(), (0, (0, (0,
          ((((fine, ((order, ({==}, Unit{})), ({==}, (Unit{}, ({==}, ({==}, {==})))))), ((Inl{goes}, Unit{}), ((Oo.sole(bs, N.Prog.two(g), U32.inc(e), calm(63n, N.Turn{g, q, s, r, U32.inc(e), 1n+w}, g, U32.inc(e), 1n+w, ts2, Nil{}, cs2, bs, 0, 0, 0, {==}, echo, old)), Unit{}), (((Unit{}, Unit{}), (Unit{}, (Unit{}, Unit{}))), (Inl{echo}, old))))),
            (((boards.now(w, bs, N.Prog.two(g), r, e, l, ts2, board, known), lines(w, bs, N.Prog.two(g), r, e, banks, line, known)), pages.all(w, bs, N.Prog.two(g), r, e, l, cs2, ({==}, Inr{(x, {==})}), known)), ((Inr{((Unit{}, {==}), (boards.quiet(w, bs, N.Prog.two(g), r, e, l, zero, known), Cm.start(63n, N.Turn{g, q, s, r, U32.inc(e), 1n+w}, g, U32.inc(e), 1n+w, ts2, Nil{}, m, Nil{}, [S.Lane{0n, x}], bs, 0, 0, 0, Inr{(Unit{}, {==})}, old)))}, (goes.on(c, still), (Inl{{==}}, Inl{{==}}))), (check, ((ep, (Inl{{==}}, Inl{echo})), (mode, (Inr{({==}, ({==}, (x, {==})))}, l2))))))),
            (firsts, (banks, Inr{(K.le.of_zero(w), Unit{})}))))))))}, (fit.back(N.Stuck(g, s), N.Prog.two(g), a, N.Alone(c, None{}), c, bs, ck, fit), (l2, Inr{Inr{(Equal.sym(S.All, S.All.back(a), N.Alone(c, None{}), eq), back.ground(g, q, cs2, bs, G.Mode.off(), check))}}))))))

def off.root(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +p: U32, +k: U32, +c0: U32, +bs: Mm.Buffers, means: Meant(g, s, a), +l: S.Yes(U32.is_lt(e, Lim())), +l2: S.Yes(U32.is_lt(U32.inc(e), N.Epoch.end())),
  +others: N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), N.Turn{g, q, s, r, e, 1n+w}, g, e, 1n+w, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, bs, p, k, c0), +known: Known(g, r, e, w, bs), +zero: N.Board.quiet(bs, N.Prog.two(g), r, U32.inc(e), 0n),
  +ep: Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), N.Root.now(bs, N.Prog.two(g))), +firsts: N.Firsts(bs, N.Prog.two(g), r, U32.inc(e), 1n+w, 0, 0, 0, 0), +banks: N.Banks.now(bs, N.Prog.two(g), r, 1n+w, 1n+w), h: N.Root.new.far(fr, g, q, r, e, a, bs), +on: S.All.once(a), fit: N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs)) -> Closed(fr, g, q, s, r, 1n+w, a, bs):
  match h:
    case Inl{x}:
      halts(fr, g, q, s, r, e, w, a, bs, means, l, l2, lanes.old(Nat.sub(N.Lanes.most(), 1n), N.Turn{g, q, s, r, e, 1n+w}, N.Turn{g, q, s, r, U32.inc(e), 1n+w}, g, e, l, Et.small(U32.inc(e), l2), 1n+w, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, bs, p, k, c0, 1n+w, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, 0, 0, 0, ({==}, Inl{{==}}), others), known, zero, ep, firsts, banks, x, on, fit)
    case Inr{x}:
      backs(fr, g, q, s, r, e, w, w0, a, cs, p, k, c0, bs, means, l, l2, others, known, zero, ep, firsts, banks, x, fit)

def off(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, means: Meant(g, s, a), h: N.Mid.off.far(fr, N.Turn{g, q, s, r, e, 1n+w}, 1n+w, w0, a, bs), fit: N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs)) -> Closed(fr, g, q, s, r, 1n+w, a, bs):
  match h:
    case (+cs, (+p, (+k, (+c, (_, (((_, (_, +on)), (_, (_, (_, (_, +lanes))))), ((+known, +zero), (_, (root, (+ep, (+firsts, (+banks, (+l, +l2))))))))))))):
      +n = {(%sub.zero(w) : N.Boards.known(_, bs, N.Prog.two(g), r, e); known) : Known(g, r, e, w, bs)}
      off.root(fr, g, q, s, r, e, w, w0, a, cs, p, k, c, bs, means, l, l2, lanes, n, zero, ep, firsts, banks, St.new(fr, g, q, r, e, a, cs, bs, root), on, fit)

def loaded(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, +e2: U32, l: N.Loaded(N.Turn{g, q, s, r, e, w}, bs)) -> N.Loaded(N.Turn{g, q, s, r, e2, w}, bs):
  match g:
    case N.Prog{_, _, _, _, _, _}:
      l

# no lane changed the program
def closed(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers, +a0: S.All, h: Closed(fr, g, q, s, r, w, a0, bs), l: N.Loaded(N.Turn{g, q, s, r, e, w}, bs)) -> Sigma<U32, e2 => Sigma<S.All, a => Meant(g, s, a) & Gc.And(N.Between.far(fr, N.Turn{g, q, s, r, e2, w}, a, bs), Rose(N.Prog.two(g), a0, a, e2, bs))>>:
  match h:
    case (+e2, (a, (m, (x, (fit, ro))))):
      (e2, (a, (m, ((x, (loaded(g, q, s, r, e, w, bs, e2, l), fit)), ro))))

def closes.rose(+fr: Maybe<&2, N.Far>, t: N.Turn, +w0: Nat, +a: S.All, +bs: Mm.Buffers, w1: Gc.Le(1n, M.Turn.w(t)), means: N.Means(t, a), h: N.Within.far(fr, t, M.Turn.w(t), w0, a, bs)) -> Sigma<U32, e => Sigma<S.All, a1 => N.Means(t, a1) & Gc.And(N.Between.far(fr, M.Turn.next(t, e), a1, bs), Rose(M.Turn.two(t), a, a1, e, bs))>> & N.Question.now(bs, M.Turn.two(t)):
  match t w1 means h:
    case N.Turn{+g, +q, +s, +r, +e, 0n} z _ _:
      Empty.absurd(Sigma<U32, e2 => Sigma<S.All, a1 => N.Means(N.Turn{g, q, s, r, e, 0n}, a1) & Gc.And(N.Between.far(fr, N.Turn{g, q, s, r, e2, 0n}, a1, bs), Rose(N.Prog.two(g), a, a1, e2, bs))>> & N.Question.now(bs, N.Prog.two(g)), K.lt.zero(Empty, 0n, z))
    case N.Turn{+g, +q, +s, +r, +e, 1n++w} _ m Tuple{Tuple{Inl{x}, +k}, (_, l)}:
      (closed(fr, g, q, s, r, e, 1n+w, bs, a, on(fr, g, q, s, r, e, w, w0, a, bs, m, x, K.p2.snd(N.Question.now(bs, N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs), said.first(w, Gc.And(N.Question.now(bs, N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs)), k))), l), K.p2.fst(N.Question.now(bs, N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs), said.first(w, Gc.And(N.Question.now(bs, N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs)), k)))
    case N.Turn{+g, +q, +s, +r, +e, 1n++w} _ m Tuple{Tuple{Inr{Inl{x}}, +k}, (_, l)}:
      (closed(fr, g, q, s, r, e, 1n+w, bs, a, off(fr, g, q, s, r, e, w, w0, a, bs, m, x, K.p2.snd(N.Question.now(bs, N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs), said.first(w, Gc.And(N.Question.now(bs, N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs)), k))), l), K.p2.fst(N.Question.now(bs, N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs), said.first(w, Gc.And(N.Question.now(bs, N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs)), k)))
    case N.Turn{+g, +q, +s, +r, +e, 1n++w} _ m Tuple{Tuple{Inr{Inr{x}}, +k}, (_, l)}:
      (closed(fr, g, q, s, r, e, 1n+w, bs, a, stop(fr, g, q, s, r, e, w, w0, a, bs, m, x, K.p2.snd(N.Question.now(bs, N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs), said.first(w, Gc.And(N.Question.now(bs, N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs)), k))), l), K.p2.fst(N.Question.now(bs, N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs), said.first(w, Gc.And(N.Question.now(bs, N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs)), k)))

def closes.plain(+fr: Maybe<&2, N.Far>, +t: N.Turn, +a: S.All, +bs: Mm.Buffers, h: Sigma<U32, e => Sigma<S.All, a1 => N.Means(t, a1) & Gc.And(N.Between.far(fr, M.Turn.next(t, e), a1, bs), Rose(M.Turn.two(t), a, a1, e, bs))>> & N.Question.now(bs, M.Turn.two(t))) -> Sigma<U32, e => Sigma<S.All, a1 => N.Means(t, a1) & N.Between.far(fr, M.Turn.next(t, e), a1, bs)>> & N.Question.now(bs, M.Turn.two(t)):
  match h:
    case ((+e, (+a1, (m, (b, _)))), k):
      ((e, (a1, (m, b))), k)

def closes(+fr: Maybe<&2, N.Far>, +t: N.Turn, +w0: Nat, +a: S.All, +bs: Mm.Buffers, w1: Gc.Le(1n, M.Turn.w(t)), means: N.Means(t, a), h: N.Within.far(fr, t, M.Turn.w(t), w0, a, bs)) -> Sigma<U32, e => Sigma<S.All, a1 => N.Means(t, a1) & N.Between.far(fr, M.Turn.next(t, e), a1, bs)>> & N.Question.now(bs, M.Turn.two(t)):
  closes.plain(fr, t, a, bs, closes.rose(fr, t, w0, a, bs, w1, means, h))

# LAW: Close.law of lanes_main.bend
def close() -> M.Close.law():
  +t => +w0 => +a => +bs => +w1 => means => h => closes(None{}, t, w0, a, bs, w1, means, h)

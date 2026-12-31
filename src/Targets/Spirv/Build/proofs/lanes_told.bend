# A lane tells another one that nobody needs the value of an offer
# ================================================================
#
# Drop of ../../Machine/group.bend writes one half of the word 4 or 5 of a record. No cell and no watched frame has this word, so all that the lane holds stays.
# b: where the watched frames of the lane start (its memory starts 960 words later); id: the record; o: whether the half is in the word 5.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/exp.bend as Ex
import ../../Code/impl.bend as Cd
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa
import ./lanes_frame.bend as Fr
import ./lanes_pop.bend as Po
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt

def Space(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay) -> S.Space:
  S.Space{start, lim, Nat.add(960n, b), old, r, y}

# the word of the record that is written
def Place(o: Bool, +id: Nat) -> Nat:
  match o:
    case False{}:
      4n+id
    case True{}:
      5n+id

# as Dropped of lanes_jumps.bend, for the bank bk
def Half(+id: Nat, +bk: U32) -> U32:
  U32.add(Ls.At(id), U32.add(9, J.Other(bk)))

# bk is the bank 0, whose other one is 1, or it is 1
def Bank(o: Bool) -> U32:
  match o:
    case True{}:
      0
    case False{}:
      1

def half(o: Bool, +id: Nat) -> Gc.Alt({Half(id, Bank(o)) == Ls.At(Place(o, id)) : U32}, {Half(id, Bank(o)) == U32.add(Ls.At(Place(o, id)), 1) : U32}):
  match o:
    case True{}:
      Inl{(%Equal.sym(U32, Ls.At(id), Gr.U(Nat.double(id)), Ls.at.u(id)) : {U32.add(_, 10) == Ls.At(5n+id) : U32}; %Equal.sym(U32, Ls.At(5n+id), Gr.U(Nat.double(5n+id)), Ls.at.u(5n+id)) : {U32.add(Gr.U(Nat.double(id)), 10) == _ : U32};
        Gr.eq([id], [], Gr.G.a{Gr.G.n{Li.E.d{Li.E.v{0n}}}, Gr.G.k{10}}, Gr.G.n{Li.E.d{Li.E.a{Li.E.k{5n}, Li.E.v{0n}}}}, {==}))}
    case False{}:
      Inr{(%Equal.sym(U32, Ls.At(id), Gr.U(Nat.double(id)), Ls.at.u(id)) : {U32.add(_, 9) == U32.add(Ls.At(4n+id), 1) : U32}; %Equal.sym(U32, Ls.At(4n+id), Gr.U(Nat.double(4n+id)), Ls.at.u(4n+id)) : {U32.add(Gr.U(Nat.double(id)), 9) == U32.add(_, 1) : U32};
        Gr.eq([id], [], Gr.G.a{Gr.G.n{Li.E.d{Li.E.v{0n}}}, Gr.G.k{9}}, Gr.G.a{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{4n}, Li.E.v{0n}}}}, Gr.G.k{1}}, {==}))}

# Where the record is
# -------------------

def word.in(o: Bool, +id: Nat) -> Gc.And(Gc.Le(id, Place(o, id)), Gc.Le(1n+Place(o, id), 6n+id)):
  match o:
    case True{}:
      (K.le.right(5n, id), K.le.refl(6n+id))
    case False{}:
      (K.le.right(4n, id), K.le.right(1n, 5n+id))

def in.notes.of(+a: Nat, +n: Nat, +rest: H.Spots(), +id: Nat, +o: Bool, h: Gc.Spots.has(Con{Gc.Spot{a, n}, rest}, id, 6n), go: Gc.Spots.has(rest, id, 6n) -> S.In(rest, Place(o, id), 1n)) -> S.In(Con{Gc.Spot{a, n}, rest}, Place(o, id), 1n):
  match h:
    case Inl{Tuple{+e, +f}}:
      Inl{(%Equal.sym(Nat, a, id, e) : Gc.And(Gc.Le(_, Place(o, id)), Gc.Le(1n+Place(o, id), Nat.add(n, _))); %Equal.sym(Nat, n, 6n, f) : Gc.And(Gc.Le(id, Place(o, id)), Gc.Le(1n+Place(o, id), Nat.add(_, id))); word.in(o, id))}
    case Inr{g}:
      Inr{go(g)}

def in.notes(ps: H.Spots(), +id: Nat, +o: Bool, h: Gc.Spots.has(ps, id, 6n)) -> S.In(ps, Place(o, id), 1n):
  match ps:
    case Nil{}:
      Empty.absurd(S.In(Nil{}, Place(o, id), 1n), h)
    case Con{Gc.Spot{+a, +n}, +rest}:
      in.notes.of(a, n, rest, id, o, h, g => in.notes(rest, id, o, g))

# what is apart from the notes is apart from the record
def apart.at(ps: H.Spots(), +ls: H.Spots(), +id: Nat, +n: Nat, h: A.Apart(ps, ls), g: Gc.Spots.has(ps, id, n)) -> Hp.Spots.apart(ls, id, n):
  match ps h g:
    case Nil{} _ e:
      Empty.absurd(Hp.Spots.apart(ls, id, n), e)
    case Con{Gc.Spot{+a, +k}, +rest} Tuple{x, _} Inl{Tuple{+e, +f}}:
      %e : Hp.Spots.apart(ls, _, n)
      %f : Hp.Spots.apart(ls, a, _)
      x
    case Con{Gc.Spot{+a, +k}, +rest} Tuple{_, y} Inr{g0}:
      apart.at(rest, ls, id, n, y, g0)

# LEMMA: what the lane writes in the notes changes no word that it holds
def keeps(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +e: A.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +vs: List<&2, S.Put>, +g: S.Puts.in(vs, notes)) ->
  H.Keeps(m, S.Space.lay(s), shown, S.Puts.on(vs, m), S.Space.lay(s), shown):
  +all = S.Spaces.spans(ss, y)
  +are = A.places.are(y, m, shown, notes, ss, fine)
  +r = A.are.app(shown, A.app(notes, all), are)
  +q = A.are.app(notes, all, Wa.fst(S.Yes(S.Spots.are_apart(A.app(notes, all))), A.Apart(shown, A.app(notes, all)), r))
  +sn = Wa.fst(A.Apart(shown, notes), A.Apart(shown, all), A.apart.right(shown, notes, all, Wa.snd(S.Yes(S.Spots.are_apart(A.app(notes, all))), A.Apart(shown, A.app(notes, all)), r)))
  +ns = A.spans.of(ss, y, l, s, notes, e, Wa.snd(S.Yes(S.Spots.are_apart(all)), A.Apart(notes, all), q))
  +low = Wa.fst(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(all, 0n, 4n), A.apart.app(notes, all, 0n, 4n, Wa.snd(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(A.app(notes, all), 0n, 4n), A.apart.app(shown, A.app(notes, all), 0n, 4n, A.places.low(y, m, shown, notes, ss, fine)))))
  A.keeps.of(m, S.Space.lay(s), shown, shown, notes, A.spans.cells(y, s, notes, Wa.fits(ss, y, l, s, e, Wa.fst(S.Spaces.fit(ss, y), Gc.And(S.Cells.last(y, shown, notes, ss), S.Yes(S.Spots.are_apart(Con{S.Low.words(), A.app(shown, A.app(notes, all))}))), fine)), A.apart.sym(notes, S.Space.spans(y, s), ns)),
    sn, A.one.within(0n, 4n, 4n, Rt.Bottom.frame(), 2n, notes, {==}, {==}, {==}, low), Kp.more.refl(shown), vs, g)

# the record is no part of the watched frames
def aside(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +e: A.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +id: Nat, h: Gc.Spots.has(notes, id, 6n)) -> Hp.Spots.apart(Wa.Area(s), id, 6n):
  +all = S.Spaces.spans(ss, y)
  +r = A.are.app(shown, A.app(notes, all), A.places.are(y, m, shown, notes, ss, fine))
  +q = A.are.app(notes, all, Wa.fst(S.Yes(S.Spots.are_apart(A.app(notes, all))), A.Apart(shown, A.app(notes, all)), r))
  apart.at(notes, Wa.Area(s), id, 6n, Wa.first(y, notes, s, A.spans.of(ss, y, l, s, notes, e, Wa.snd(S.Yes(S.Spots.are_apart(all)), A.Apart(notes, all), q))), h)

# The memory after it
# -------------------

def Quiet() -> Nt.Wd:
  Nt.Wd.raw{Nil{}}

def Puts(q: Bool, +o: Bool, +id: Nat) -> List<&2, S.Put>:
  match q:
    case True{}:
      [S.Put{Place(o, id), Quiet()}]
    case False{}:
      Nil{}

def Mem(+q: Bool, +o: Bool, +id: Nat, +m: H.Mem()) -> H.Mem():
  S.Puts.on(Puts(q, o, id), m)

def Cs(+q: Bool, +o: Bool, +id: Nat) -> St.Stores():
  Po.Told(q, Half(id, Bank(o)))

# the buffer reaches the record
def Long(+id: Nat, +q: Nat) -> Data:
  Gc.Le(6n+id, Q.times2(13n, q))

def reach(+o: Bool, +id: Nat, +q: Nat, le: Long(id, q)) -> Gc.Le(1n+Place(o, id), Q.times2(13n, q)):
  K.le.trans(1n+Place(o, id), 6n+id, Q.times2(13n, q), Wa.snd(Gc.Le(id, Place(o, id)), Gc.Le(1n+Place(o, id), 6n+id), word.in(o, id)), le)

def there.of(+j: U32, +k: Nat, +v: Mm.Buffers, e: Gc.Alt({j == Ls.At(k) : U32}, {j == U32.add(Ls.At(k), 1) : U32}), h: K.P2(W.In(v, 1, Ls.At(k)), W.In(v, 1, U32.add(Ls.At(k), 1)))) -> W.In(v, 1, j):
  match e h:
    case Inl{+a} Tuple{x, _}:
      %Equal.sym(U32, j, Ls.At(k), a) : W.In(v, 1, _)
      x
    case Inr{+a} Tuple{_, y}:
      %Equal.sym(U32, j, U32.add(Ls.At(k), 1), a) : W.In(v, 1, _)
      y

def there(q: Bool, +o: Bool, +id: Nat, +v: Mm.Buffers, +p: Nat, +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Long(id, p)) -> St.There(Cs(q, o, id), v):
  match q:
    case True{}:
      (there.of(Half(id, Bank(o)), Place(o, id), v, half(o, id), Rf.buf.in.slot(v, 1, p, Place(o, id), pg, fq, reach(o, id, p, le))), Unit{})
    case False{}:
      Unit{}

def pages(+cs: St.Stores(), +v: Mm.Buffers, +p: Nat, +t: St.There(cs, v), +pg: Wa.Pages(v, p)) -> Wa.Pages(St.After(cs, v), p):
  Equal.trans(Maybe<&2, U32>, W.Size(St.After(cs, v), 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(p), 16384)}, St.after.size(cs, v, 1, t), pg)

def words(q: Bool, +o: Bool, +id: Nat, +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +p: Nat, +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Long(id, p), h: Lw.Words(m, n, ms, v, 1, 0n)) -> Lw.Words(Mem(q, o, id, m), n, ms, St.After(Cs(q, o, id), v), 1, 0n):
  match q:
    case True{}:
      +cs = {Cs(True{}, o, id) : St.Stores()}
      +t = {there(True{}, o, id, v, p, fq, pg, le) : St.There(cs, v)}
      Wa.put(m, Place(o, id), n, ms, cs, v, p, Quiet(), t, fq, pg, (({==}, half(o, id)), Unit{}), reach(o, id, p, le), Wa.blank(n, ms, St.After(cs, v), p, Place(o, id), fq, pages(cs, v, p, t, pg), reach(o, id, p, le)), h)
    case False{}:
      h

def far.one(+o: Bool, +id: Nat, +k: Nat, h: Gc.Alt(Gc.Le(1n+k, id), Gc.Le(6n+id, k))) -> {Nat.is_eq(Place(o, id), k) == False{} : Bool}:
  match h:
    case Inl{l}:
      Wa.ne.above(k, Place(o, id), K.le.trans(1n+k, id, Place(o, id), l, Wa.fst(Gc.Le(id, Place(o, id)), Gc.Le(1n+Place(o, id), 6n+id), word.in(o, id))))
    case Inr{l}:
      K.lt.ne(Place(o, id), k, K.le.lt(Place(o, id), k, K.le.trans(1n+Place(o, id), 6n+id, k, Wa.snd(Gc.Le(id, Place(o, id)), Gc.Le(1n+Place(o, id), 6n+id), word.in(o, id)), l)))

# the word k is not the one that is written
def far(q: Bool, +o: Bool, +id: Nat, +k: Nat, h: Gc.Alt(Gc.Le(1n+k, id), Gc.Le(6n+id, k))) -> Wa.Miss(Puts(q, o, id), k):
  match q:
    case True{}:
      (far.one(o, id, k, h), Unit{})
    case False{}:
      Unit{}

# the words of the watched frames are aside
def in.area(+b: Nat, +i: Nat, +id: Nat, +hi: Gc.Le(1n+i, 960n), h: Hp.Spots.apart([Gc.Spot{b, 960n}], id, 6n)) -> Gc.Alt(Gc.Le(1n+Nat.add(b, i), id), Gc.Le(6n+id, Nat.add(b, i))):
  match h:
    case Tuple{Inl{+l}, _}:
      Inr{K.le.trans(6n+id, b, Nat.add(b, i), l, K.le.add(b, i))}
    case Tuple{Inr{+l}, _}:
      Inl{K.le.trans(1n+Nat.add(b, i), Nat.add(960n, b), id, Li.le([b, i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{960n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, (hi, Unit{}), {==}), l)}

def misses(c: Nat, +q: Bool, +o: Bool, +id: Nat, +b: Nat, +i: Nat, +hi: Gc.Le(Nat.add(c, i), 960n), +h: Hp.Spots.apart([Gc.Spot{b, 960n}], id, 6n)) -> Wa.Misses(c, Puts(q, o, id), Nat.add(b, i)):
  match c:
    case 0n:
      Unit{}
    case 1n+(+p):
      (far(q, o, id, Nat.add(b, i), in.area(b, i, id, K.le.trans(1n+i, 1n+Nat.add(p, i), 960n, K.le.right(p, i), hi), h)),
        (%K.add.succ(b, i) : Wa.Misses(p, Puts(q, o, id), _); misses(p, q, o, id, b, 1n+i, (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : Gc.Le(_, 960n); hi), h)))

def puts.in(q: Bool, +o: Bool, +id: Nat, +ls: H.Spots(), h: S.In(ls, Place(o, id), 1n)) -> S.Puts.in(Puts(q, o, id), ls):
  match q:
    case True{}:
      (h, Unit{})
    case False{}:
      Unit{}

def in.own(o: Bool, +id: Nat) -> S.In([Gc.Spot{4n+id, 2n}], Place(o, id), 1n):
  match o:
    case True{}:
      Inl{(K.le.right(1n, 4n+id), K.le.refl(6n+id))}
    case False{}:
      Inl{(K.le.refl(4n+id), K.le.right(1n, 5n+id))}

def not.flat(o: Bool, +id: Nat) -> {Nat.is_eq(Place(o, id), Nt.Flat.at()) == False{} : Bool}:
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

def grows(q: Bool, +o: Bool, +id: Nat, +m: H.Mem()) -> Ah.Grows(m, Mem(q, o, id, m)):
  match q:
    case True{}:
      Inl{Wa.get.other(Puts(True{}, o, id), m, Nt.Flat.at(), (not.flat(o, id), Unit{}))}
    case False{}:
      Inl{{==}}

# LEMMA: the frames xs that the lane watches, in the words from b + i on
def watched(+xs: List<&2, S.Frames()>, +q: Bool, +o: Bool, +id: Nat, +y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +e: A.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +has: Gc.Spots.has(notes, id, 6n), +b: Nat, +i: Nat,
  +hi: Gc.Le(Nat.add(List.length(&2, S.Frames(), xs), i), 960n), +ap: Hp.Spots.apart([Gc.Spot{b, 960n}], id, 6n), h: S.Watched.at(xs, m, S.Space.lay(s), shown, Nat.add(b, i))) -> S.Watched.at(xs, Mem(q, o, id, m), S.Space.lay(s), shown, Nat.add(b, i)):
  Wa.stay(xs, m, S.Space.lay(s), shown, Puts(q, o, id), Nat.add(b, i), keeps(y, m, shown, notes, ss, l, s, e, fine, Puts(q, o, id), puts.in(q, o, id, notes, in.notes(notes, id, o, has))), grows(q, o, id, m), misses(List.length(&2, S.Frames(), xs), q, o, id, b, i, hi, ap), h)

# LEMMA: a word of the watched frames
def same(+q: Bool, +o: Bool, +id: Nat, +m: H.Mem(), +b: Nat, +i: Nat, +hi: Gc.Le(1n+i, 960n), +ap: Hp.Spots.apart([Gc.Spot{b, 960n}], id, 6n)) -> {Nt.Mem.get(Mem(q, o, id, m), Nat.add(b, i)) == Nt.Mem.get(m, Nat.add(b, i)) : Nt.Wd}:
  Wa.get.other(Puts(q, o, id), m, Nat.add(b, i), far(q, o, id, Nat.add(b, i), in.area(b, i, id, hi, ap)))

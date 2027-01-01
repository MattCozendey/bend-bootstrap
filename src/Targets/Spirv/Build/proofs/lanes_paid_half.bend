# The half that a lane owed, when it has said it
# ==============================================
#
# The lane l wrote the word that it owed into the word i of the record id, and its word At.echo says still so (Half). Then the values need not wait for it (said), and so do the offers (fresh): an offer that the lane l still had to speak of is given away, or it is none.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_taken.bend as Ta
import ./lanes_counted_proof.bend as Cp
import ./lanes_rest.bend as Re
import ./lanes_rest_fresh.bend as Rf
import ./lanes_rest_echo.bend as E
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_saids.bend as Sd
import ./lanes_sole_rest.bend as Lr
import ./lanes_sole_words.bend as Os

def Nats() -> Data:
  List<&2, Nat>

def Tasks() -> Data:
  List<&2, S.Task>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Two(+i: U32) -> Data:
  Gc.Alt({i == 2 : U32}, {i == 3 : U32})

def Half(+l: Nat, +two: Nat, +bs: Mm.Buffers) -> Data:
  Gc.Alt(Bt.Slot.is(bs, two, l, 104n, 0), Hp.Ex(Nat, id => Hp.Ex(U32, i => Hp.Ex(U32, x => Gc.And(Gc.And(E.Far(id), Two(i)), Gc.And(Bt.Slot.is(bs, two, l, 104n, Os.At(id, i)), Gc.And(Bt.Slot.is(bs, two, l, 105n, x), S.Note.is(bs, id, i, x))))))))

# Addresses
# ---------

def nil(+id: Nat, +i: U32, +f: E.Far(id), +t: Two(i), h: {Os.At(id, i) == 0 : U32}) -> Empty:
  E.not.zero(id, i, f, Rf.shift(i, t), h)

def one(+bs: Mm.Buffers, +two: Nat, +l: Nat, +q: Nat, +x: U32, +y: U32, a: Bt.Slot.is(bs, two, l, q, x), b: Bt.Slot.is(bs, two, l, q, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, Bt.Slot(bs, two, l, q), Some{y}, Equal.sym(Mu(), Bt.Slot(bs, two, l, q), Some{x}, a), b))

def cut(+a: U32, +i: U32, +j: U32, h: {U32.add(a, U32.shln(i, 2n)) == U32.add(a, U32.shln(j, 2n)) : U32}) -> {U32.shln(i, 2n) == U32.shln(j, 2n) : U32}:
  Gr.cancel(U32.shln(i, 2n), U32.shln(j, 2n), a, (%Gr.comm(a, U32.shln(i, 2n)) : {_ == U32.add(U32.shln(j, 2n), a) : U32}; %Gr.comm(a, U32.shln(j, 2n)) : {U32.add(a, U32.shln(i, 2n)) == _ : U32}; h))

def off(-X: Type, h: {8 == 12 : U32}) -> X:
  K.ft(X, (%h : {True{} == U32.is_eq(8, _) : Bool}; {==}))

def half(+i: U32, +j: U32, a: Two(i), b: Two(j), h: {U32.shln(i, 2n) == U32.shln(j, 2n) : U32}) -> {i == j : U32}:
  match a b:
    case Inl{+e} Inl{+f}:
      Equal.trans(U32, i, 2, j, e, Equal.sym(U32, j, 2, f))
    case Inl{+e} Inr{+f}:
      off({i == j : U32}, (%e : {U32.shln(_, 2n) == 12 : U32}; %f : {U32.shln(i, 2n) == U32.shln(_, 2n) : U32}; h))
    case Inr{+e} Inl{+f}:
      off({i == j : U32}, Equal.sym(U32, 12, 8, (%e : {U32.shln(_, 2n) == 8 : U32}; %f : {U32.shln(i, 2n) == U32.shln(_, 2n) : U32}; h)))
    case Inr{+e} Inr{+f}:
      Equal.trans(U32, i, 3, j, e, Equal.sym(U32, j, 3, f))

def same.id(+id: Nat, +i: U32, +a: Nat, +j: U32, +f: E.Far(id), +t: Two(i), +g: E.Far(a), +u: Two(j), +h: {Os.At(id, i) == Os.At(a, j) : U32}) -> {id == a : Nat}:
  Equal.trans(Nat, id, Os.Back(Os.At(id, i)), a, Equal.sym(Nat, Os.Back(Os.At(id, i)), id, Os.back(id, i, f, t)), (%Equal.sym(U32, Os.At(id, i), Os.At(a, j), h) : {Os.Back(_) == a : Nat}; Os.back(a, j, g, u)))

def same.i(+id: Nat, +i: U32, +a: Nat, +j: U32, +t: Two(i), +u: Two(j), +e: {id == a : Nat}, h: {Os.At(id, i) == Os.At(a, j) : U32}) -> {i == j : U32}:
  half(i, j, t, u, cut(S.Bytes(id), i, j, (%Equal.sym(Nat, id, a, e) : {U32.add(S.Bytes(id), U32.shln(i, 2n)) == U32.add(S.Bytes(_), U32.shln(j, 2n)) : U32}; h)))

# The value is there
# ------------------

def put(+bs: Mm.Buffers, +id: Nat, +i: U32, +x: U32, +a: Nat, +j: U32, +y: U32, +e: {id == a : Nat}, +f: {i == j : U32}, +g: {x == y : U32}, h: S.Note.is(bs, a, j, y)) -> S.Note.is(bs, id, i, x):
  %Equal.sym(Nat, id, a, e) : S.Note.is(bs, _, i, x)
  %Equal.sym(U32, i, j, f) : S.Note.is(bs, a, _, x)
  %Equal.sym(U32, x, y, g) : S.Note.is(bs, a, j, _)
  h

# LEMMA: the lane l owes the word x of the half i of the record id, so the word is there
def note(+l: Nat, +two: Nat, +bs: Mm.Buffers, +id: Nat, +i: U32, +x: U32, +f: E.Far(id), +t: Two(i), h: Half(l, two, bs), +a: Bt.Slot.is(bs, two, l, 104n, Os.At(id, i)), +b: Bt.Slot.is(bs, two, l, 105n, x)) -> S.Note.is(bs, id, i, x):
  match h:
    case Inl{z}:
      Empty.absurd(S.Note.is(bs, id, i, x), nil(id, i, f, t, one(bs, two, l, 104n, Os.At(id, i), 0, a, z)))
    case Inr{Tuple{+c, Tuple{+j, Tuple{+y, Tuple{Tuple{+g, +u}, Tuple{+d, Tuple{+e, n}}}}}}}:
      +h1 = {one(bs, two, l, 104n, Os.At(id, i), Os.At(c, j), a, d) : {Os.At(id, i) == Os.At(c, j) : U32}}
      +h2 = {same.id(id, i, c, j, f, t, g, u, h1) : {id == c : Nat}}
      put(bs, id, i, x, c, j, y, h2, same.i(id, i, c, j, t, u, h2, h1), one(bs, two, l, 105n, x, y, b, e), n)

# The offer is given away
# -----------------------

# the record that the lane l owes is no offer that somebody works for; and no offer, or one that somebody gets in this dispatch
def Went(+l: Nat, +t: N.Turn, +o: Nat, +two: Nat, +ts: Tasks(), +bs: Mm.Buffers) -> Data:
  Gc.Alt(Bt.Slot.is(bs, two, l, 104n, 0), Hp.Ex(Nat, id => Hp.Ex(U32, i => Gc.And(Gc.And(E.Far(id), Two(i)), Gc.And(Bt.Slot.is(bs, two, l, 104n, Os.At(id, i)), Gc.And(S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(ts), id))), Gc.Alt(No(S.Nats.has(N.Tasks.open(ts), id)), N.Taken(t, o, bs, id))))))))

def not.no(b: Bool, h: S.Yes(Bool.not(b))) -> No(b):
  match b:
    case True{}:
      K.ff(No(True{}), h)
    case False{}:
      {==}

# an offer of a list that says so
def opened.if(q: Bool, +x: Nat, +more: Bool, +t: N.Turn, +o: Nat, +owns: Nats(), +bs: Mm.Buffers, +id: Nat, +e: {Nat.is_eq(id, x) == q : Bool}, a: Gc.Alt(S.Yes(Bool.not(S.Nats.has(owns, x))), N.Taken(t, o, bs, x)), +b: S.Yes(S.Nats.has(owns, id)), next: S.Yes(S.Nats.has(owns, id)) -> Gc.Alt(No(more), N.Taken(t, o, bs, id))) -> Gc.Alt(No(Bool.or(q, more)), N.Taken(t, o, bs, id)):
  match q a:
    case False{} _:
      next(b)
    case True{} Inl{a}:
      K.ft(Gc.Alt(No(True{}), N.Taken(t, o, bs, id)), (%b : {_ == False{} : Bool}; %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : {S.Nats.has(owns, _) == False{} : Bool}; not.no(S.Nats.has(owns, x), a)))
    case True{} Inr{a}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : Gc.Alt(No(True{}), N.Taken(t, o, bs, _))
      Inr{a}

def opened(os: Nats(), +t: N.Turn, +o: Nat, +owns: Nats(), +bs: Mm.Buffers, +id: Nat, h: N.Opens.now(os, t, o, owns, bs), b: S.Yes(S.Nats.has(owns, id))) -> Gc.Alt(No(S.Nats.has(os, id)), N.Taken(t, o, bs, id)):
  match os h:
    case Nil{} _:
      Inl{{==}}
    case Con{+x, +rest} Tuple{a, more}:
      opened.if(Nat.is_eq(id, x), x, S.Nats.has(rest, id), t, o, owns, bs, id, {==}, a, b, k => opened(rest, t, o, owns, bs, id, more, k))

def shut(+ts: Tasks(), +t: N.Turn, +o: Nat, +bs: Mm.Buffers, +id: Nat, h: Gc.Alt(S.Yes(Bool.not(S.Nats.has(N.Tasks.open(ts), id))), N.Taken(t, o, bs, id))) -> Gc.Alt(No(S.Nats.has(N.Tasks.open(ts), id)), N.Taken(t, o, bs, id)):
  match h:
    case Inl{a}:
      Inl{not.no(S.Nats.has(N.Tasks.open(ts), id), a)}
    case Inr{a}:
      Inr{a}

# LEMMA: the first lane
def went(+g: N.Prog, +cs: S.Cells, +t: N.Turn, +o: Nat, +ts: Tasks(), +said: Nats(), +bs: Mm.Buffers, +sl: Sd.Small(g, cs), op: N.Opens.now(N.Tasks.open(ts), t, o, List.append(&2, Nat, S.Tasks.owns(ts), said), bs), h: N.Echo.now(t, o, N.Prog.two(g), bs, bs, N.Cells.notes(cs), ts, said)) -> Went(0n, t, o, N.Prog.two(g), ts, bs):
  match h:
    case Inl{z}:
      Inl{Lr.root(bs, N.Prog.two(g), 104n, 0, z)}
    case Inr{Tuple{+id, Tuple{+i, Tuple{_, Tuple{a, Tuple{_, Tuple{Tuple{t2, _}, Tuple{sp, Tuple{n, Inl{Tuple{_, b}}}}}}}}}}}:
      Inr{(id, (i, ((Sd.far.small(g, cs, id, sp, sl), t2), (Lr.root(bs, N.Prog.two(g), 104n, Os.At(id, i), a), (n, shut(ts, t, o, bs, id, b))))))}
    case Inr{Tuple{+id, Tuple{+i, Tuple{_, Tuple{a, Tuple{_, Tuple{Tuple{t2, _}, Tuple{sp, Tuple{n, Inr{Tuple{_, Inl{b}}}}}}}}}}}}:
      Inr{(id, (i, ((Sd.far.small(g, cs, id, sp, sl), t2), (Lr.root(bs, N.Prog.two(g), 104n, Os.At(id, i), a), (n, opened(N.Tasks.open(ts), t, o, List.append(&2, Nat, S.Tasks.owns(ts), said), bs, id, op, Cp.has.right(S.Tasks.owns(ts), said, id, b)))))))}
    case Inr{Tuple{+id, Tuple{+i, Tuple{_, Tuple{a, Tuple{_, Tuple{Tuple{t2, _}, Tuple{sp, Tuple{n, Inr{Tuple{_, Inr{b}}}}}}}}}}}}:
      Inr{(id, (i, ((Sd.far.small(g, cs, id, sp, sl), t2), (Lr.root(bs, N.Prog.two(g), 104n, Os.At(id, i), a), (n, Inl{Ta.open.none(ts, id, not.no(S.Nats.has(S.Tasks.wants(ts), id), b))})))))}

def late.if(q: Bool, +a: Bool, +b: Bool, +ys: Nats(), +id: Nat, n: No(Bool.or(q, a)), h: S.Yes(Bool.or(q, b)), next: No(a) -> S.Yes(b) -> S.Yes(S.Nats.has(ys, id))) -> S.Yes(S.Nats.has(ys, id)):
  match q:
    case True{}:
      K.ft(S.Yes(S.Nats.has(ys, id)), n)
    case False{}:
      next(n, h)

# a number of both lists that is not in the first one
def late(xs: Nats(), +ys: Nats(), +id: Nat, n: No(S.Nats.has(xs, id)), h: S.Yes(S.Nats.has(List.append(&2, Nat, xs, ys), id))) -> S.Yes(S.Nats.has(ys, id)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      late.if(Nat.is_eq(id, x), S.Nats.has(rest, id), S.Nats.has(List.append(&2, Nat, rest, ys), id), ys, id, n, h, a => b => late(rest, ys, id, a, b))

def was(+xs: Nats(), +ys: Nats(), +id: Nat, +t: N.Turn, +o: Nat, +bs: Mm.Buffers, +n: No(S.Nats.has(xs, id)), +k: S.Yes(S.Nats.has(List.append(&2, Nat, xs, ys), id)), h: Gc.Alt(No(S.Nats.has(ys, id)), N.Taken(t, o, bs, id))) -> N.Taken(t, o, bs, id):
  match h:
    case Inl{a}:
      K.ft(N.Taken(t, o, bs, id), (%late(xs, ys, id, n, k) : {_ == False{} : Bool}; a))
    case Inr{a}:
      a

# LEMMA: an offer that only the lane l still had to speak of is given away
def gone(+l: Nat, +t: N.Turn, +o: Nat, +two: Nat, +ts: Tasks(), +bs: Mm.Buffers, +id: Nat, +i: U32, +f: E.Far(id), +t2: Two(i), +a: Bt.Slot.is(bs, two, l, 104n, Os.At(id, i)), +k: S.Yes(S.Nats.has(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), id)), h: Went(l, t, o, two, ts, bs)) -> Gc.And(S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(ts), id))), N.Taken(t, o, bs, id)):
  match h:
    case Inl{z}:
      Empty.absurd(Gc.And(S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(ts), id))), N.Taken(t, o, bs, id)), nil(id, i, f, t2, one(bs, two, l, 104n, Os.At(id, i), 0, a, z)))
    case Inr{Tuple{+c, Tuple{+j, Tuple{Tuple{+g, +u}, Tuple{+d, Tuple{+n, w}}}}}}:
      +e = {same.id(id, i, c, j, f, t2, g, u, one(bs, two, l, 104n, Os.At(id, i), Os.At(c, j), a, d)) : {id == c : Nat}}
      %Equal.sym(Nat, id, c, e) : Gc.And(S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(ts), _))), N.Taken(t, o, bs, _))
      (n, was(S.Tasks.owns(ts), N.Tasks.open(ts), c, t, o, bs, not.no(S.Nats.has(S.Tasks.owns(ts), c), n), (%e : S.Yes(S.Nats.has(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), _)); k), w))

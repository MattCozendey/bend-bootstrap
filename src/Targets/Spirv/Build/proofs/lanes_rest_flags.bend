import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_records.bend as Rr
import ./lanes_rest_half.bend as H

# The records without a value, and who gave a task up
# ===================================================
#
# Quiet.law and Flags.law of ./lanes_rest_records.bend, from the one half of ./lanes_rest_half.bend.

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# a and b: the two halves that the clause reads
def Either.half(+a: U32, +b: U32, +i: U32) -> Data:
  Gc.Alt({i == a : U32}, {i == b : U32})

def Right(+ids: Re.Nats(), +a: U32, +b: U32, +k: Nat, +j: U32, -G: U32 -> Data, +x: U32) -> Data:
  Gc.Alt(No(S.Nats.has(ids, k)), Gc.Alt(Gc.And(No(U32.is_eq(j, a)), No(U32.is_eq(j, b))), G(x)))

def ne(q: Bool, +ids: Re.Nats(), +id: Nat, +k: Nat, +e: {Nat.is_eq(id, k) == q : Bool}, +h: S.Yes(S.Nats.has(ids, id)), n: No(S.Nats.has(ids, k))) -> No(q):
  match q:
    case False{}:
      {==}
    case True{}:
      %h : {_ == False{} : Bool}
      (%Equal.sym(Nat, id, k, K.eq.nat(id, k, e)) : No(S.Nats.has(ids, _)); n)

# the half i of a record of ids
def one(+ids: Re.Nats(), +a: U32, +b: U32, +id: Nat, +i: U32, +k: Nat, +j: U32, -G: U32 -> Data, +x: U32, +h: S.Yes(S.Nats.has(ids, id)), p: Either.half(a, b, i), r: Right(ids, a, b, k, j, G, x)) -> Gc.Alt(Gc.Alt(No(Nat.is_eq(id, k)), No(U32.is_eq(i, j))), G(x)):
  match p r:
    case _ Inl{n}:
      Inl{Inl{ne(Nat.is_eq(id, k), ids, id, k, {==}, h, n)}}
    case _ Inr{Inr{g}}:
      Inr{g}
    case Inl{+e} Inr{Inl{Tuple{n, _}}}:
      Inl{Inr{(%Equal.sym(U32, i, a, e) : No(U32.is_eq(_, j)); Q.eq.sym(j, a, False{}, n))}}
    case Inr{+e} Inr{Inl{Tuple{_, n}}}:
      Inl{Inr{(%Equal.sym(U32, i, b, e) : No(U32.is_eq(_, j)); Q.eq.sym(j, b, False{}, n))}}

def Calm(+x: U32) -> Data:
  Gc.Alt({x == 0 : U32}, {x == 3 : U32})

def Zero(+x: U32) -> Data:
  {x == 0 : U32}

# a write of Quiets, for the halves 2 and 3, and for the halves 9 and 10
def low(+ids: Re.Nats(), +k: Nat, +j: U32, +x: U32, a: Gc.Alt(No(S.Nats.has(ids, k)), Gc.Alt(Rr.Plain(j), Gc.Alt({x == 0 : U32}, Gc.And({x == 3 : U32}, Gc.And(No(U32.is_eq(j, 9)), No(U32.is_eq(j, 10)))))))) -> Right(ids, 2, 3, k, j, z => Calm(z), x):
  match a:
    case Inl{n}:
      Inl{n}
    case Inr{Inl{Tuple{n, _}}}:
      Inr{Inl{n}}
    case Inr{Inr{Inl{e}}}:
      Inr{Inr{Inl{e}}}
    case Inr{Inr{Inr{Tuple{e, _}}}}:
      Inr{Inr{Inr{e}}}

def high(+ids: Re.Nats(), +k: Nat, +j: U32, +x: U32, a: Gc.Alt(No(S.Nats.has(ids, k)), Gc.Alt(Rr.Plain(j), Gc.Alt({x == 0 : U32}, Gc.And({x == 3 : U32}, Gc.And(No(U32.is_eq(j, 9)), No(U32.is_eq(j, 10)))))))) -> Right(ids, 9, 10, k, j, z => Zero(z), x):
  match a:
    case Inl{n}:
      Inl{n}
    case Inr{Inl{Tuple{_, n}}}:
      Inr{Inl{n}}
    case Inr{Inr{Inl{e}}}:
      Inr{Inr{e}}
    case Inr{Inr{Inr{Tuple{_, n}}}}:
      Inr{Inl{n}}

def needed(rs: Re.Recs(), +ids: Re.Nats(), +id: Nat, +i: U32, +h: S.Yes(S.Nats.has(ids, id)), +p: Either.half(9, 10, i), r: Rr.Quiets(rs, ids)) -> H.Goods(rs, id, i, x => Zero(x)):
  match rs r:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+k, +j, +x}, +rest} Tuple{a, r}:
      (one(ids, 9, 10, id, i, k, j, z => Zero(z), x, h, p, high(ids, k, j, x, a)), needed(rest, ids, id, i, h, p, r))

def calm(rs: Re.Recs(), +ids: Re.Nats(), +id: Nat, +i: U32, +h: S.Yes(S.Nats.has(ids, id)), +p: Either.half(2, 3, i), r: Rr.Quiets(rs, ids)) -> H.Goods(rs, id, i, x => Calm(x)):
  match rs r:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+k, +j, +x}, +rest} Tuple{a, r}:
      (one(ids, 2, 3, id, i, k, j, z => Calm(z), x, h, p, low(ids, k, j, x, a)), calm(rest, ids, id, i, h, p, r))

def zero(rs: Re.Recs(), +ids: Re.Nats(), +id: Nat, +i: U32, +h: S.Yes(S.Nats.has(ids, id)), +p: Either.half(6, 7, i), r: Rr.Zeros(rs, ids)) -> H.Goods(rs, id, i, x => Zero(x)):
  match rs r:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+k, +j, +x}, +rest} Tuple{a, r}:
      (one(ids, 6, 7, id, i, k, j, z => Zero(z), x, h, p, a), zero(rest, ids, id, i, h, p, r))

# The words after the turn
# ------------------------

def word.quiet(+u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, h: H.Half(u, w, id, i, x => Calm(x)), q: N.Word.quiet(u, id, i)) -> N.Word.quiet(w, id, i):
  match h q:
    case Inl{+e} Tuple{+x, Tuple{+a, b}}:
      (x, (Equal.trans(Maybe<&2, U32>, Me.Read(w, 1, U32.add(Ls.At(id), i)), Me.Read(u, 1, U32.add(Ls.At(id), i)), Some{x}, e, a), b))
    case Inr{Tuple{+x, Tuple{a, b}}} _:
      (x, (a, b))

def word.zero(+u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, h: H.Half(u, w, id, i, x => Zero(x)), q: S.Note.is(u, id, i, 0)) -> S.Note.is(w, id, i, 0):
  match h:
    case Inl{+e}:
      Equal.trans(Maybe<&2, U32>, Me.Read(w, 1, U32.add(Ls.At(id), i)), Me.Read(u, 1, U32.add(Ls.At(id), i)), Some{0}, e, q)
    case Inr{Tuple{+x, Tuple{a, b}}}:
      %b : S.Note.is(w, id, i, _)
      a

def or.r(a: Bool, +b: Bool, h: S.Yes(b)) -> S.Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

# all of js are in ids
def Subs(js: Re.Nats(), +ids: Re.Nats()) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      Gc.And(S.Yes(S.Nats.has(ids, j)), Subs(rest, ids))

def subs.more(js: Re.Nats(), +k: Nat, +ids: Re.Nats(), h: Subs(js, ids)) -> Subs(js, Con{k, ids}):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Tuple{a, h}:
      (or.r(Nat.is_eq(j, k), S.Nats.has(ids, j), a), subs.more(rest, k, ids, h))

def subs.all(ids: Re.Nats()) -> Subs(ids, ids):
  match ids:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      ((%Equal.sym(Bool, Nat.is_eq(j, j), True{}, K.eq.refl(j)) : S.Yes(Bool.or(_, S.Nats.has(rest, j))); {==}), subs.more(rest, j, rest, subs.all(rest)))

def quiets(js: Re.Nats(), +ids: Re.Nats(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +vs: Re.Nats(), +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +r: Rr.Quiets(rs, ids), s: Subs(js, ids), m: Rr.Noted(js, cs), n: Rr.Noted(js, cs2), h: N.Records.quiet(js, vs, u)) -> N.Records.quiet(js, vs, w):
  match js s m n h:
    case Nil{} _ _ _ _:
      Unit{}
    case Con{+j, +rest} Tuple{+i, s} Tuple{+hm, m} Tuple{+hn, n} Tuple{Tuple{Inl{a}, Tuple{n9, n10}}, h}:
      ((Inl{a}, (word.zero(u, w, j, 9, H.half(g, l, rs, ls, gone, cs, cs2, u, w, j, 9, x => Zero(x), {==}, rl, hm, hn, needed(rs, ids, j, 9, i, Inl{{==}}, r), st), n9), word.zero(u, w, j, 10, H.half(g, l, rs, ls, gone, cs, cs2, u, w, j, 10, x => Zero(x), {==}, rl, hm, hn, needed(rs, ids, j, 10, i, Inr{{==}}, r), st), n10))), quiets(rest, ids, g, l, rs, ls, gone, cs, cs2, u, w, vs, st, rl, r, s, m, n, h))
    case Con{+j, +rest} Tuple{+i, s} Tuple{+hm, m} Tuple{+hn, n} Tuple{Tuple{Inr{Tuple{a, b}}, Tuple{n9, n10}}, h}:
      ((Inr{(word.quiet(u, w, j, 2, H.half(g, l, rs, ls, gone, cs, cs2, u, w, j, 2, x => Calm(x), {==}, rl, hm, hn, calm(rs, ids, j, 2, i, Inl{{==}}, r), st), a),
        word.quiet(u, w, j, 3, H.half(g, l, rs, ls, gone, cs, cs2, u, w, j, 3, x => Calm(x), {==}, rl, hm, hn, calm(rs, ids, j, 3, i, Inr{{==}}, r), st), b))}, (word.zero(u, w, j, 9, H.half(g, l, rs, ls, gone, cs, cs2, u, w, j, 9, x => Zero(x), {==}, rl, hm, hn, needed(rs, ids, j, 9, i, Inl{{==}}, r), st), n9), word.zero(u, w, j, 10, H.half(g, l, rs, ls, gone, cs, cs2, u, w, j, 10, x => Zero(x), {==}, rl, hm, hn, needed(rs, ids, j, 10, i, Inr{{==}}, r), st), n10))), quiets(rest, ids, g, l, rs, ls, gone, cs, cs2, u, w, vs, st, rl, r, s, m, n, h))

def flags(js: Re.Nats(), +ids: Re.Nats(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +lefts: Re.Nats(), +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +r: Rr.Zeros(rs, ids), s: Subs(js, ids), m: Rr.Noted(js, cs), n: Rr.Noted(js, cs2), h: N.Flags.now(js, lefts, u)) -> N.Flags.now(js, lefts, w):
  match js s m n h:
    case Nil{} _ _ _ _:
      Unit{}
    case Con{+j, +rest} Tuple{_, s} Tuple{_, m} Tuple{_, n} Tuple{Inl{a}, h}:
      (Inl{a}, flags(rest, ids, g, l, rs, ls, gone, cs, cs2, u, w, lefts, st, rl, r, s, m, n, h))
    case Con{+j, +rest} Tuple{+i, s} Tuple{+hm, m} Tuple{+hn, n} Tuple{Inr{Tuple{a, b}}, h}:
      (Inr{(word.zero(u, w, j, 6, H.half(g, l, rs, ls, gone, cs, cs2, u, w, j, 6, x => Zero(x), {==}, rl, hm, hn, zero(rs, ids, j, 6, i, Inl{{==}}, r), st), a),
        word.zero(u, w, j, 7, H.half(g, l, rs, ls, gone, cs, cs2, u, w, j, 7, x => Zero(x), {==}, rl, hm, hn, zero(rs, ids, j, 7, i, Inr{{==}}, r), st), b))}, flags(rest, ids, g, l, rs, ls, gone, cs, cs2, u, w, lefts, st, rl, r, s, m, n, h))

# LAW: the records without a value
def quiet.law() -> Rr.Quiet.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +ids => +vs => +rl => +m => +n => +r => h => quiets(ids, ids, g, l, rs, ls, gone, cs, cs2, u, w, vs, st, rl, r, subs.all(ids), m, n, h)

# LAW: who gave a task up
def flags.law() -> Rr.Flags.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +ids => +lefts => +rl => +m => +n => +r => h => flags(ids, ids, g, l, rs, ls, gone, cs, cs2, u, w, lefts, st, rl, r, subs.all(ids), m, n, h)

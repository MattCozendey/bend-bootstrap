import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/drops.bend as D
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Link/proofs/state.bend as Ls
import ./lanes_links.bend as Ln
import ./lanes_leave.bend as Lv
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_say.bend as Sy
import ./lanes_steps.bend as Ts
import ./lanes_fails.bend as F
import ./lanes_gives_back.bend as B
import ./lanes_places.bend as P

# A lane whose task has failed, out of the state
# ================================================
#
# Gives.back.law of ./lanes_gives_back.bend for a lane with the own work id and the offers es, as the state has them. fc: how many entries may be on a board (the word 44). b: the bank of this dispatch.

# the first address behind the record id, in bytes
def End(+id: Nat) -> Nat:
  Nat.mul(8n, Nat.add(6n, id))

# the memory has the word of each record that says that nobody needs it, and an address in bytes has 32 bits
def Records.in(es: List<&2, S.Entry>, +b: U32, +v: Mm.Buffers) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{S.Entry.closed{_, _}, rest}:
      Records.in(rest, b, v)
    case Con{S.Entry{+id, _, _, _}, rest}:
      Gc.And(Gc.And({N.fits(Nu.n32(), End(id)) == True{} : Bool}, W.In(v, 1, D.Place(S.Bytes(id), b))), Records.in(rest, b, v))

# when q: the word i of the record id is 1
def When.says(q: Bool, +u: Mm.Buffers, +id: Nat, +i: U32) -> Data:
  match q:
    case True{}:
      S.Note.is(u, id, i, 1)
    case False{}:
      Unit

def When.among(q: Bool, +cs: St.Stores(), +a: U32) -> Data:
  match q:
    case True{}:
      {F.Among(cs, a) == True{} : Bool}
    case False{}:
      Unit

# each record that it drops says so in the bank of the next dispatch
def Dropped.say(es: List<&2, S.Entry>, +i: U32, +b: U32, +fc: U32, +ready: U32, +u: Mm.Buffers) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{S.Entry.closed{_, _}, rest}:
      Dropped.say(rest, U32.inc(i), b, fc, ready, u)
    case Con{S.Entry{+id, _, +p, _}, rest}:
      Gc.And(When.says(D.Is.dropped(D.Slot{S.Bytes(id), S.Phase.number(p)}, i, 0, fc, ready), u, id, U32.add(9, J.Other(b))), Dropped.say(rest, U32.inc(i), b, fc, ready, u))

# where it writes that
def Places(es: List<&2, S.Entry>, +b: U32) -> List<&2, U32>:
  match es:
    case Nil{}:
      Nil{}
    case Con{S.Entry.closed{_, _}, rest}:
      Places(rest, b)
    case Con{S.Entry{id, _, _, _}, rest}:
      Con{D.Place(S.Bytes(id), b), Places(rest, b)}

def no.lt(a: Nat, b: Nat, h: Li.Le(b, a)) -> {Nat.is_lt(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      K.ff(({Nat.is_lt(0n, 1n+q) == False{} : Bool}), h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      no.lt(p, q, h)

def next(+a: Nat, +n: Nat) -> {Nat.add(1n+a, n) == Nat.add(a, 1n+n) : Nat}:
  Li.lineq([a, n], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==})

# A number that is not dropped
# ----------------------------

def no.right(a: Bool) -> {(a && False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def no.mid(a: Bool, +c: Bool) -> {((a && False{}) && c) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def own.stays(+id: Nat, +i: U32, +fc: U32, +ready: U32) -> {D.Is.dropped(D.Slot{S.Bytes(id), 3}, i, 0, fc, ready) == False{} : Bool}:
  no.right(U32.is_ge(i, 0) && U32.is_lt(i, fc))

def closed.stays(+i: U32, +fc: U32, +ready: U32) -> {D.Is.dropped(D.Slot{0, 4}, i, 0, fc, ready) == False{} : Bool}:
  no.right(U32.is_ge(i, 0) && U32.is_lt(i, fc))

def late.if(+r: U32, +p: U32, +i: U32, +fc: U32, +ready: U32, h: {U32.is_lt(i, fc) == False{} : Bool}) -> {D.Is.dropped(D.Slot{r, p}, i, 0, fc, ready) == False{} : Bool}:
  +c = {U32.is_ne(p, 3) && (U32.is_ne(r, 0) && U32.is_eq(D.Done(ready, i), 0)) : Bool}
  %Equal.sym(Bool, U32.is_lt(i, fc), False{}, h) : {((U32.is_ge(i, 0) && _) && c) == False{} : Bool}
  no.mid(U32.is_ge(i, 0), c)

def small(+n: Nat, h: Li.Le(n, 8n)) -> {N.fits(Nu.n32(), n) == True{} : Bool}:
  N.fits.le(Nu.n32(), n, 8n, h, {==})

def not.lt(+n: Nat, +k: Nat, +hn: Li.Le(n, 8n), +hk: Li.Le(k, 8n), +le: Li.Le(k, n)) -> {U32.is_lt(Gr.U(n), Gr.U(k)) == False{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(Gr.U(n), Gr.U(k)), Nat.cmp(n, k), Q.cmp(Nu.n32(), n, k, small(n, hn), small(k, hk))) : {Cmp.is_lt(_) == False{} : Bool}
  no.lt(n, k, le)

# What the code needs of the memory
# ---------------------------------

def give(q: Bool, +v: Mm.Buffers, +a: U32, +h: W.In(v, 1, a)) -> D.When.in(q, v, a):
  match q:
    case True{}:
      h
    case False{}:
      Unit{}

def give.no(+q: Bool, +v: Mm.Buffers, +a: U32, e: {q == False{} : Bool}) -> D.When.in(q, v, a):
  %Equal.sym(Bool, q, False{}, e) : D.When.in(_, v, a)
  Unit{}

# the places behind the last entry. k: the word 44
def rooms.rest(ds: Lv.Ones(), +n: Nat, +k: Nat, +b: U32, +ready: U32, +v: Mm.Buffers, +hk: Li.Le(k, 8n), +le: Li.Le(k, n), +hn: Li.Le(Nat.add(P.Count(ds), n), 8n)) -> D.Rooms(P.Slots.of(ds), Gr.U(n), b, 0, Gr.U(k), ready, v):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Lv.One{+l, +h, +r, +p}, +rest}:
      +h8 = {K.le.trans(n, 1n+Nat.add(P.Count(rest), n), 8n, Li.lin([P.Count(rest), n], [], Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}, {==}), hn) : Li.Le(n, 8n)}
      +hm = {Li.lin([P.Count(rest), n], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.k{8n}, {==}, (hn, {==})) : Li.Le(Nat.add(P.Count(rest), 1n+n), 8n)}
      (give.no(D.Is.dropped(D.Slot{r, p}, Gr.U(n), 0, Gr.U(k), ready), v, D.Place(r, b), late.if(r, p, Gr.U(n), Gr.U(k), ready, not.lt(n, k, h8, hk, le))),
        (%Equal.sym(U32, U32.inc(Gr.U(n)), Gr.U(1n+n), P.inc(n)) : D.Rooms(P.Slots.of(rest), _, b, 0, Gr.U(k), ready, v); rooms.rest(rest, 1n+n, k, b, ready, v, hk, K.le.trans(k, n, 1n+n, le, Li.lin([n], [], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==})), hm)))

def Cat(+es: List<&2, S.Entry>, +ds: Lv.Ones()) -> Lv.Ones():
  List.append(&2, Lv.One, P.Entries.ones(es), ds)

def rooms.es(es: List<&2, S.Entry>, +ds: Lv.Ones(), +n: Nat, +b: U32, +fc: U32, +ready: U32, +v: Mm.Buffers, h: Records.in(es, b, v), g: D.Rooms(P.Slots.of(ds), Gr.U(Nat.add(List.length(&2, S.Entry, es), n)), b, 0, fc, ready, v)) -> D.Rooms(P.Slots.of(Cat(es, ds)), Gr.U(n), b, 0, fc, ready, v):
  match es h g:
    case Nil{} _ g:
      g
    case Con{S.Entry.closed{_, _}, +rest} h g:
      (give.no(D.Is.dropped(D.Slot{0, 4}, Gr.U(n), 0, fc, ready), v, D.Place(0, b), closed.stays(Gr.U(n), fc, ready)),
        (%Equal.sym(U32, U32.inc(Gr.U(n)), Gr.U(1n+n), P.inc(n)) : D.Rooms(P.Slots.of(Cat(rest, ds)), _, b, 0, fc, ready, v); rooms.es(rest, ds, 1n+n, b, fc, ready, v, h, (%next(List.length(&2, S.Entry, rest), n) : D.Rooms(P.Slots.of(ds), Gr.U(_), b, 0, fc, ready, v); g))))
    case Con{S.Entry{+id, _, +p, _}, +rest} Tuple{(_, i), h} g:
      (give(D.Is.dropped(D.Slot{S.Bytes(id), S.Phase.number(p)}, Gr.U(n), 0, fc, ready), v, D.Place(S.Bytes(id), b), i),
        (%Equal.sym(U32, U32.inc(Gr.U(n)), Gr.U(1n+n), P.inc(n)) : D.Rooms(P.Slots.of(Cat(rest, ds)), _, b, 0, fc, ready, v); rooms.es(rest, ds, 1n+n, b, fc, ready, v, h, (%next(List.length(&2, S.Entry, rest), n) : D.Rooms(P.Slots.of(ds), Gr.U(_), b, 0, fc, ready, v); g))))

# What it writes
# --------------

def grow.in(q: Bool, +r: U32, +b: U32, +cs: St.Stores(), +ks: List<&2, U32>, i: J.Word.in(ks, D.Place(r, b)), h: J.Stores.in(cs, Nil{}, ks)) -> J.Stores.in(D.Grow(q, r, b, cs), Nil{}, ks):
  match q:
    case True{}:
      (Inr{({==}, i)}, h)
    case False{}:
      h

def grow.no(+q: Bool, +r: U32, +b: U32, +cs: St.Stores(), +ks: List<&2, U32>, e: {q == False{} : Bool}, h: J.Stores.in(cs, Nil{}, ks)) -> J.Stores.in(D.Grow(q, r, b, cs), Nil{}, ks):
  %Equal.sym(Bool, q, False{}, e) : J.Stores.in(D.Grow(_, r, b, cs), Nil{}, ks)
  h

def stores.rest(ds: Lv.Ones(), +n: Nat, +k: Nat, +b: U32, +ready: U32, +cs: St.Stores(), +ks: List<&2, U32>, +hk: Li.Le(k, 8n), +le: Li.Le(k, n), +hn: Li.Le(Nat.add(P.Count(ds), n), 8n), h: J.Stores.in(cs, Nil{}, ks)) -> J.Stores.in(D.Stores(P.Slots.of(ds), Gr.U(n), b, 0, Gr.U(k), ready, cs), Nil{}, ks):
  match ds:
    case Nil{}:
      h
    case Con{Lv.One{+l, +hh, +r, +p}, +rest}:
      +q = D.Is.dropped(D.Slot{r, p}, Gr.U(n), 0, Gr.U(k), ready)
      +h8 = {K.le.trans(n, 1n+Nat.add(P.Count(rest), n), 8n, Li.lin([P.Count(rest), n], [], Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}, {==}), hn) : Li.Le(n, 8n)}
      +hm = {Li.lin([P.Count(rest), n], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.k{8n}, {==}, (hn, {==})) : Li.Le(Nat.add(P.Count(rest), 1n+n), 8n)}
      %Equal.sym(U32, U32.inc(Gr.U(n)), Gr.U(1n+n), P.inc(n)) : J.Stores.in(D.Stores(P.Slots.of(rest), _, b, 0, Gr.U(k), ready, D.Grow(q, r, b, cs)), Nil{}, ks)
      stores.rest(rest, 1n+n, k, b, ready, D.Grow(q, r, b, cs), ks, hk, K.le.trans(k, n, 1n+n, le, Li.lin([n], [], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==})), hm, grow.no(q, r, b, cs, ks, late.if(r, p, Gr.U(n), Gr.U(k), ready, not.lt(n, k, h8, hk, le)), h))

# each place of es is one of ks
def Sub(es: List<&2, S.Entry>, +b: U32, +ks: List<&2, U32>) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{S.Entry.closed{_, _}, rest}:
      Sub(rest, b, ks)
    case Con{S.Entry{+id, _, _, _}, rest}:
      Gc.And(J.Word.in(ks, D.Place(S.Bytes(id), b)), Sub(rest, b, ks))

def sub.more(es: List<&2, S.Entry>, +b: U32, +a: U32, +ks: List<&2, U32>, h: Sub(es, b, ks)) -> Sub(es, b, Con{a, ks}):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} h:
      sub.more(rest, b, a, ks, h)
    case Con{S.Entry{+id, _, _, _}, +rest} Tuple{i, h}:
      (Inr{i}, sub.more(rest, b, a, ks, h))

def sub(es: List<&2, S.Entry>, +b: U32) -> Sub(es, b, Places(es, b)):
  match es:
    case Nil{}:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest}:
      sub(rest, b)
    case Con{S.Entry{+id, _, _, _}, +rest}:
      (Inl{{==}}, sub.more(rest, b, D.Place(S.Bytes(id), b), Places(rest, b), sub(rest, b)))

def stores.es(es: List<&2, S.Entry>, +ds: Lv.Ones(), +n: Nat, +k: Nat, +b: U32, +ready: U32, +cs: St.Stores(), +ks: List<&2, U32>, +hk: Li.Le(k, 8n), +le: Li.Le(k, Nat.add(List.length(&2, S.Entry, es), n)), +hn: Li.Le(Nat.add(P.Count(ds), Nat.add(List.length(&2, S.Entry, es), n)), 8n), s: Sub(es, b, ks), h: J.Stores.in(cs, Nil{}, ks)) ->
    J.Stores.in(D.Stores(P.Slots.of(Cat(es, ds)), Gr.U(n), b, 0, Gr.U(k), ready, cs), Nil{}, ks):
  match es s:
    case Nil{} _:
      stores.rest(ds, n, k, b, ready, cs, ks, hk, le, hn, h)
    case Con{S.Entry.closed{_, _}, +rest} s:
      +q = D.Is.dropped(D.Slot{0, 4}, Gr.U(n), 0, Gr.U(k), ready)
      +e = next(List.length(&2, S.Entry, rest), n)
      %Equal.sym(U32, U32.inc(Gr.U(n)), Gr.U(1n+n), P.inc(n)) : J.Stores.in(D.Stores(P.Slots.of(Cat(rest, ds)), _, b, 0, Gr.U(k), ready, D.Grow(q, 0, b, cs)), Nil{}, ks)
      stores.es(rest, ds, 1n+n, k, b, ready, D.Grow(q, 0, b, cs), ks, hk, (%e : Li.Le(k, _); le), (%e : Li.Le(Nat.add(P.Count(ds), _), 8n); hn), s, grow.no(q, 0, b, cs, ks, closed.stays(Gr.U(n), Gr.U(k), ready), h))
    case Con{S.Entry{+id, _, +p, _}, +rest} Tuple{i, s}:
      +q = D.Is.dropped(D.Slot{S.Bytes(id), S.Phase.number(p)}, Gr.U(n), 0, Gr.U(k), ready)
      +e = next(List.length(&2, S.Entry, rest), n)
      %Equal.sym(U32, U32.inc(Gr.U(n)), Gr.U(1n+n), P.inc(n)) : J.Stores.in(D.Stores(P.Slots.of(Cat(rest, ds)), _, b, 0, Gr.U(k), ready, D.Grow(q, S.Bytes(id), b, cs)), Nil{}, ks)
      stores.es(rest, ds, 1n+n, k, b, ready, D.Grow(q, S.Bytes(id), b, cs), ks, hk, (%e : Li.Le(k, _); le), (%e : Li.Le(Nat.add(P.Count(ds), _), 8n); hn), s, grow.in(q, S.Bytes(id), b, cs, ks, i, h))

# What the records say
# --------------------

def Told(es: List<&2, S.Entry>, +i: U32, +b: U32, +fc: U32, +ready: U32, +fin: St.Stores()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{S.Entry.closed{_, _}, rest}:
      Told(rest, U32.inc(i), b, fc, ready, fin)
    case Con{S.Entry{+id, _, +p, _}, rest}:
      Gc.And(When.among(D.Is.dropped(D.Slot{S.Bytes(id), S.Phase.number(p)}, i, 0, fc, ready), fin, D.Place(S.Bytes(id), b)), Told(rest, U32.inc(i), b, fc, ready, fin))

def told.one(q: Bool, +ss: D.Slots(), +i: U32, +r: U32, +b: U32, +fc: U32, +ready: U32, +cs: St.Stores()) -> When.among(q, D.Stores(ss, i, b, 0, fc, ready, D.Grow(q, r, b, cs)), D.Place(r, b)):
  match q:
    case True{}:
      F.keeps.among(ss, i, D.Grow(True{}, r, b, cs), b, 0, fc, ready, D.Place(r, b), (%Equal.sym(Bool, U32.is_eq(D.Place(r, b), D.Place(r, b)), True{}, Q.eq.same(D.Place(r, b))) : {_ || F.Among(cs, D.Place(r, b)) == True{} : Bool}; {==}))
    case False{}:
      Unit{}

def told(es: List<&2, S.Entry>, +ds: Lv.Ones(), +i: U32, +b: U32, +fc: U32, +ready: U32, +cs: St.Stores()) -> Told(es, i, b, fc, ready, D.Stores(P.Slots.of(Cat(es, ds)), i, b, 0, fc, ready, cs)):
  match es:
    case Nil{}:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest}:
      told(rest, ds, U32.inc(i), b, fc, ready, D.Grow(D.Is.dropped(D.Slot{0, 4}, i, 0, fc, ready), 0, b, cs))
    case Con{S.Entry{+id, _, +p, _}, +rest}:
      +q = D.Is.dropped(D.Slot{S.Bytes(id), S.Phase.number(p)}, i, 0, fc, ready)
      (told.one(q, P.Slots.of(Cat(rest, ds)), U32.inc(i), S.Bytes(id), b, fc, ready, cs), told(rest, ds, U32.inc(i), b, fc, ready, D.Grow(q, S.Bytes(id), b, cs)))

# no word 2 or 3 of a record is the word 9 or 10 of another one: one number is even and the other one odd
def odd(a: Nat, c: Nat) -> {Nat.is_eq(Nat.double(a), 1n+Nat.double(c)) == False{} : Bool}:
  match a c:
    case 0n _:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      odd(p, q)

def two(+n: Nat) -> {Nat.mul(2n, n) == Nat.double(n) : Nat}:
  Equal.trans(Nat, Nat.mul(2n, n), Nat.add(n, n), Nat.double(n), Li.lineq([n], Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, {==}), Li.eq([n], [], Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.d{Li.E.v{0n}}, Unit{}, {==}, {==}))

def below(+id: Nat) -> Li.Le(Nat.add(9n, Nat.double(id)), End(id)):
  %two(id) : Li.Le(Nat.add(9n, _), End(id))
  Li.lin([id], [], Li.Ex.add{Li.Ex.k{9n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{0n}}}, {==}, {==})

def fits8(+id: Nat, +h: {N.fits(Nu.n32(), End(id)) == True{} : Bool}, +x: Nat, +le: Li.Le(x, Nat.add(9n, Nat.double(id)))) -> {N.fits(Nu.n32(), x) == True{} : Bool}:
  N.fits.le(Nu.n32(), x, End(id), K.le.trans(x, Nat.add(9n, Nat.double(id)), End(id), le, below(id)), h)

def far.nat(+i: Nat, +j: Nat, +hi: {N.fits(Nu.n32(), End(i)) == True{} : Bool}, +hj: {N.fits(Nu.n32(), End(j)) == True{} : Bool}) -> {U32.is_eq(U32.add(Ls.At(i), 2), U32.add(Ls.At(j), 9)) == False{} : Bool}:
  %Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {U32.is_eq(U32.add(_, 2), U32.add(Ls.At(j), 9)) == False{} : Bool}
  %Equal.sym(U32, Ls.At(j), Gr.U(Nat.double(j)), Ls.at.u(j)) : {U32.is_eq(U32.add(Gr.U(Nat.double(i)), 2), U32.add(_, 9)) == False{} : Bool}
  %Gr.nat(Nat.double(i), 2n) : {U32.is_eq(_, U32.add(Gr.U(Nat.double(j)), 9)) == False{} : Bool}
  %Gr.nat(Nat.double(j), 9n) : {U32.is_eq(Gr.U(Nat.add(Nat.double(i), 2n)), _) == False{} : Bool}
  %K.add.comm(2n, Nat.double(i)) : {U32.is_eq(Gr.U(_), Gr.U(Nat.add(Nat.double(j), 9n))) == False{} : Bool}
  %K.add.comm(9n, Nat.double(j)) : {U32.is_eq(Gr.U(Nat.add(2n, Nat.double(i))), Gr.U(_)) == False{} : Bool}
  %Equal.sym(Cmp, U32.cmp(Gr.U(Nat.add(2n, Nat.double(i))), Gr.U(Nat.add(9n, Nat.double(j)))), Nat.cmp(Nat.add(2n, Nat.double(i)), Nat.add(9n, Nat.double(j))),
    Q.cmp(Nu.n32(), Nat.add(2n, Nat.double(i)), Nat.add(9n, Nat.double(j)), fits8(i, hi, Nat.add(2n, Nat.double(i)), Li.lin([Nat.double(i)], [], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{9n}, Li.Ex.v{0n}}, {==}, {==})), fits8(j, hj, Nat.add(9n, Nat.double(j)), K.le.refl(Nat.add(9n, Nat.double(j)))))) : {Cmp.is_eq(_) == False{} : Bool}
  odd(i, Nat.add(3n, j))

def turn(+a: U32, +c: U32, +o: U32) -> {U32.add(a, U32.add(c, o)) == U32.add(o, U32.add(a, c)) : U32}:
  Equal.trans(U32, U32.add(a, U32.add(c, o)), U32.add(U32.add(a, c), o), U32.add(o, U32.add(a, c)), Equal.sym(U32, U32.add(U32.add(a, c), o), U32.add(a, U32.add(c, o)), Gr.assoc(a, c, o)), Gr.comm(U32.add(a, c), o))

def apart(+i: Nat, +j: Nat, +b: U32, +hi: {N.fits(Nu.n32(), End(i)) == True{} : Bool}, +hj: {N.fits(Nu.n32(), End(j)) == True{} : Bool}) -> {U32.is_eq(Sy.Note.at(i, b), U32.add(Ls.At(j), U32.add(9, J.Other(b)))) == False{} : Bool}:
  +o = J.Other(b)
  %Equal.sym(U32, U32.add(Ls.At(i), U32.add(2, o)), U32.add(o, U32.add(Ls.At(i), 2)), turn(Ls.At(i), 2, o)) : {U32.is_eq(_, U32.add(Ls.At(j), U32.add(9, o))) == False{} : Bool}
  %Equal.sym(U32, U32.add(Ls.At(j), U32.add(9, o)), U32.add(o, U32.add(Ls.At(j), 9)), turn(Ls.At(j), 9, o)) : {U32.is_eq(U32.add(o, U32.add(Ls.At(i), 2)), _) == False{} : Bool}
  Ts.far(o, U32.add(Ls.At(i), 2), U32.add(Ls.At(j), 9), far.nat(i, j, hi, hj))

def bytes(+id: Nat, +h: {N.fits(Nu.n32(), End(id)) == True{} : Bool}) -> {N.fits(Nu.n32(), Nat.mul(8n, id)) == True{} : Bool}:
  N.fits.le(Nu.n32(), Nat.mul(8n, id), End(id), Li.lin([id], [], Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{0n}}}, {==}, {==}), h)

# where the record id says it
def place(+id: Nat, +b: U32, +h: {N.fits(Nu.n32(), End(id)) == True{} : Bool}) -> {D.Place(S.Bytes(id), b) == U32.add(Ls.At(id), U32.add(9, J.Other(b))) : U32}:
  %K.some.inj(U32, O.Right(S.Bytes(id), 2n), Ls.At(id), Ts.place(id, bytes(id, h))) : {D.Place(S.Bytes(id), b) == U32.add(_, U32.add(9, J.Other(b))) : U32}
  {==}

def say.one(q: Bool, +own: Nat, +id: Nat, +b: U32, +rl: U32, +fin: St.Stores(), +m: Mm.Buffers, +hi: {N.fits(Nu.n32(), End(own)) == True{} : Bool}, +hj: {N.fits(Nu.n32(), End(id)) == True{} : Bool}, +t: St.There(fin, m), +ta: St.There(Sy.All(rl, own, b, 3), St.After(fin, m)), +o: F.Ones(fin), h: When.among(q, fin, D.Place(S.Bytes(id), b))) ->
    When.says(q, St.After(Sy.All(rl, own, b, 3), St.After(fin, m)), id, U32.add(9, J.Other(b))):
  match q h:
    case True{} h:
      +a = U32.add(Ls.At(id), U32.add(9, J.Other(b)))
      +u = St.After(fin, m)
      Equal.trans(Maybe<&2, U32>, Me.Read(St.After(Sy.All(rl, own, b, 3), u), 1, a), Me.Read(u, 1, a), Some{1},
        St.kept(Sy.All(rl, own, b, 3), u, 1, a, ta, (%Equal.sym(Bool, U32.is_eq(Sy.Note.at(own, b), a), False{}, apart(own, id, b, hi, hj)) : {Bool.and(Bool.not(_), True{}) == True{} : Bool}; {==})),
        Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, a), St.Get(fin, m, 1, a), Some{1}, St.get(fin, m, 1, a, t), F.among(fin, m, a, o, (%place(id, b, hj) : {F.Among(fin, _) == True{} : Bool}; h))))
    case False{} _:
      Unit{}

def say(es: List<&2, S.Entry>, +i: U32, +own: Nat, +b: U32, +fc: U32, +ready: U32, +rl: U32, +fin: St.Stores(), +m: Mm.Buffers, +v: Mm.Buffers, +hi: {N.fits(Nu.n32(), End(own)) == True{} : Bool}, +t: St.There(fin, m), +ta: St.There(Sy.All(rl, own, b, 3), St.After(fin, m)), +o: F.Ones(fin), r: Records.in(es, b, v), h: Told(es, i, b, fc, ready, fin)) ->
    Dropped.say(es, i, b, fc, ready, St.After(Sy.All(rl, own, b, 3), St.After(fin, m))):
  match es r h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} r h:
      say(rest, U32.inc(i), own, b, fc, ready, rl, fin, m, v, hi, t, ta, o, r, h)
    case Con{S.Entry{+id, _, +p, _}, +rest} Tuple{(+hj, _), r} Tuple{x, h}:
      (say.one(D.Is.dropped(D.Slot{S.Bytes(id), S.Phase.number(p)}, i, 0, fc, ready), own, id, b, rl, fin, m, hi, hj, t, ta, o, x), say(rest, U32.inc(i), own, b, fc, ready, rl, fin, m, v, hi, t, ta, o, r, h))

# No word of the memory gets 2, which would say that there is a value
# ---------------------------------------------------------------------

def No.two(cs: St.Stores()) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{St.Store{b, _, x}, rest}:
      Gc.And(Gc.Alt({U32.is_eq(b, 1) == False{} : Bool}, {U32.is_eq(x, 2) == False{} : Bool}), No.two(rest))

def Never.two(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(St.Stores(), cs => Gc.And({u == St.After(cs, v) : Mm.Buffers}, Gc.And(St.There(cs, v), No.two(cs))))

def no.two.app(ds: St.Stores(), +cs: St.Stores(), h: No.two(ds), g: No.two(cs)) -> No.two(List.append(&2, St.Store, ds, cs)):
  match ds h:
    case Nil{} _:
      g
    case Con{St.Store{_, _, _}, +rest} Tuple{x, h}:
      (x, no.two.app(rest, cs, h, g))

def never.then(+v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, h: Never.two(v, u), g: Never.two(u, w)) -> Never.two(v, w):
  (+cs, (+e, (+t, a))) = h
  (+ds, (+f, (x, b))) = g
  (List.append(&2, St.Store, ds, cs), (Equal.trans(Mm.Buffers, w, St.After(ds, u), St.After(List.append(&2, St.Store, ds, cs), v), f,
      (%Equal.sym(Mm.Buffers, u, St.After(cs, v), e) : {St.After(ds, _) == St.After(List.append(&2, St.Store, ds, cs), v) : Mm.Buffers}; Equal.sym(Mm.Buffers, St.After(List.append(&2, St.Store, ds, cs), v), St.After(ds, St.After(cs, v)), Ts.after.app(ds, cs, v)))),
    (Ts.there.app(ds, cs, v, (%e : St.There(ds, _); x), t), no.two.app(ds, cs, b, a))))

def ones.no.two(cs: St.Stores(), h: F.Ones(cs)) -> No.two(cs):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, _, +x}, +rest} Tuple{_, (+e, h)}:
      (Inr{(%Equal.sym(U32, x, 1, e) : {U32.is_eq(_, 2) == False{} : Bool}; {==})}, ones.no.two(rest, h))

# what a word of the memory says that is not 2
def Quiet.at(+u: Mm.Buffers, +j: U32) -> Data:
  Hp.Ex(U32, x => Gc.And({Me.Read(u, 1, j) == Some{x} : Maybe<&2, U32>}, {U32.is_eq(x, 2) == False{} : Bool}))

def Quiet.got(+m: Maybe<&2, U32>) -> Data:
  Hp.Ex(U32, x => Gc.And({m == Some{x} : Maybe<&2, U32>}, {U32.is_eq(x, 2) == False{} : Bool}))

def quiet.if(p: Bool, q: Bool, +x: U32, +m: Maybe<&2, U32>, o: Gc.Alt({p == False{} : Bool}, {U32.is_eq(x, 2) == False{} : Bool}), h: Quiet.got(m)) -> Quiet.got(Bool.pick(Maybe<&2, U32>, Bool.and(p, q), Some{x}, m)):
  match p q o:
    case True{} True{} Inl{e}:
      K.ft(Quiet.got(Some{x}), e)
    case True{} True{} Inr{e}:
      (x, ({==}, e))
    case True{} False{} _:
      h
    case False{} _ _:
      h

def quiet.get(cs: St.Stores(), +v: Mm.Buffers, +j: U32, n: No.two(cs), h: Quiet.at(v, j)) -> Quiet.got(St.Get(cs, v, 1, j)):
  match cs n:
    case Nil{} _:
      h
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{o, n}:
      quiet.if(U32.is_eq(b, 1), U32.is_eq(i, j), x, St.Get(rest, v, 1, j), o, quiet.get(rest, v, j, n, h))

# LEMMA
def quiet(+v: Mm.Buffers, +u: Mm.Buffers, +j: U32, n: Never.two(v, u), h: Quiet.at(v, j)) -> Quiet.at(u, j):
  (+cs, (+e, (t, n))) = n
  %Equal.sym(Mm.Buffers, u, St.After(cs, v), e) : Quiet.got(Me.Read(_, 1, j))
  %Equal.sym(Maybe<&2, U32>, Me.Read(St.After(cs, v), 1, j), St.Get(cs, v, 1, j), St.get(cs, v, 1, j, t)) : Quiet.got(_)
  quiet.get(cs, v, j, n, h)

# The law
# -------

def Rl(+two: Nat) -> U32:
  Gr.U(Sl.Slice.links(two))

# what the lane u has then. q: a jump had a wrong number of words; then the first word is 0, so the host does not hear of it
def Failed(+v: Mm.Buffers, +u: Mm.Buffers, +q: Bool, +end: U32, +two: Nat, +id: Nat, +es: List<&2, S.Entry>, +b: U32, +fc: U32, +ready: U32) -> Data:
  Gc.And(S.Control.is(u, 0, Bool.pick(U32, q, 0, end)), Gc.And(Gc.And(S.Note.is(u, id, U32.add(2, J.Other(b)), 3), Gc.And(S.Link.is(u, two, G.At.echo(), Sy.Back(id, b)), Gc.And(S.Link.is(u, two, U32.inc(G.At.echo()), 3), S.Link.is(u, two, 17, 0)))),
    Gc.And(Gc.And(Dropped.say(es, 1, b, fc, ready, u), Never.two(v, u)), J.Writes(v, u, [0, J.Link.word(two, G.At.echo()), J.Link.word(two, U32.inc(G.At.echo())), J.Link.word(two, 17)], List.append(&2, U32, Places(es, b), [Sy.Note.at(id, b)])))))

# STATEMENT. The task has the own work id and the offers es, and has failed. The run goes on with Rest: the lane has no entry, its own record says 3 in the bank of the next dispatch, each record that it drops says that
# nobody needs it, no word of the memory became 2 (a value), and each other word is as it was
def Failed.of(+d: Sh.Code) -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+v: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+es: List<&2, S.Entry> -> @+k: Nat -> @+b: U32 -> @+ready: U32 -> @+fail: U32 -> @+me: U32 -> @+aside: U32 -> @+end: U32 ->
    {U32.is_ne(F.Fails(B.Fail(B.Is.wrong(me, aside, end), fail), me, aside), 0) == True{} : Bool} -> Sw.Small(two) -> Le.Room(vs) -> F.Known(vs, Rl(two), b, Gr.U(k), ready, fail, me, aside) -> S.View.of(bs, l, two, v) -> S.Control.is(v, 0, end) ->
      S.Own.at(Some{S.Own{id, o, fs}}, v, two) -> S.Offers.at(es, v, two, Gr.U(66n)) -> Gc.Le(1n+List.length(&2, S.Entry, es), 8n) -> Gc.Le(k, 1n+List.length(&2, S.Entry, es)) -> Records.in(es, b, v) -> {N.fits(Nu.n32(), End(id)) == True{} : Bool} -> W.In(v, 1, Sy.Note.at(id, b)) ->
        Hp.Ex(Mm.Buffers, u => Gc.And({R.Run(B.Ends(d), 0, 0, vs, v) == R.Run(d, 0, 0, Le.Puts(F.Vars(), B.Vars(B.Is.wrong(me, aside, end), vs)), u) : R.End()}, Failed(v, u, B.Is.wrong(me, aside, end), end, two, id, es, b, Gr.U(k), ready)))

def Failed.law() -> Type:
  Failed.of(B.Rest())

def link.in(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +i: Nat, h: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(i), x)>) -> W.In(v, 0, U32.add(Rl(two), Gr.U(i))):
  match h:
    case (+x, +e):
      Ts.in.read(v, 0, U32.add(Rl(two), Gr.U(i)), x, e)

def own.link(+id: Nat, +o: S.Offer, +fs: S.Frames(), +v: Mm.Buffers, +two: Nat, h: S.Own.at(Some{S.Own{id, o, fs}}, v, two)) -> S.Link.is(v, two, G.At.own(), S.Bytes(id)):
  match h:
    case (_, (_, e)):
      e

def wrong.writes(q: Bool, +v: Mm.Buffers, +i: W.In(v, 0, 0)) -> J.Writes(v, B.Mem(q, v), [0], Nil{}):
  match q:
    case True{}:
      ([St.Store{0, 0, 0}], ({==}, ((i, Unit{}), (Inl{({==}, Inl{{==}})}, Unit{}))))
    case False{}:
      Ts.writes.none(v, [0], Nil{})

def wrong.never(q: Bool, +v: Mm.Buffers, +i: W.In(v, 0, 0)) -> Never.two(v, B.Mem(q, v)):
  match q:
    case True{}:
      ([St.Store{0, 0, 0}], ({==}, ((i, Unit{}), (Inl{{==}}, Unit{}))))
    case False{}:
      (Nil{}, ({==}, (Unit{}, Unit{})))

def own.writes(+m: Mm.Buffers, +two: Nat, +id: Nat, +b: U32, +t: St.There(Sy.All(Rl(two), id, b, 3), m)) -> J.Writes(m, St.After(Sy.All(Rl(two), id, b, 3), m), [J.Link.word(two, G.At.echo()), J.Link.word(two, U32.inc(G.At.echo())), J.Link.word(two, 17)], [Sy.Note.at(id, b)]):
  (Sy.All(Rl(two), id, b, 3), ({==}, (t, (Inl{({==}, Inr{Inr{Inl{{==}}}})}, (Inl{({==}, Inr{Inl{{==}}})}, (Inl{({==}, Inl{{==}})}, (Inr{({==}, Inl{{==}})}, Unit{})))))))

def Slots(+id: Nat, +es: List<&2, S.Entry>, +ds: Lv.Ones()) -> D.Slots():
  Con{D.Slot{S.Bytes(id), 3}, P.Slots.of(Cat(es, ds))}

def mem.first(q: Bool, +v: Mm.Buffers, +end: U32, +i: W.In(v, 0, 0), hc: S.Control.is(v, 0, end)) -> S.Control.is(B.Mem(q, v), 0, Bool.pick(U32, q, 0, end)):
  match q:
    case True{}:
      St.get([St.Store{0, 0, 0}], v, 0, 0, (i, Unit{}))
    case False{}:
      hc

# no link is the first word
def off(+two: Nat, +j: U32, +sm: Sw.Small(two), +h: {U32.is_lt(j, 128) == True{} : Bool}) -> {Bool.not(U32.is_eq(J.Link.word(two, j), 0)) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(J.Link.word(two, j), 0), False{}, Q.eq.sym(0, J.Link.word(two, j), False{}, B.far(two, j, sm, h))) : {Bool.not(_) == True{} : Bool}
  {==}

def first(+q: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +end: U32, +two: Nat, +sm: Sw.Small(two), +ks: List<&2, U32>, +i: W.In(v, 0, 0), hc: S.Control.is(v, 0, end), w: J.Writes(B.Mem(q, v), u, [J.Link.word(two, G.At.echo()), J.Link.word(two, U32.inc(G.At.echo())), J.Link.word(two, 17)], ks)) -> S.Control.is(u, 0, Bool.pick(U32, q, 0, end)):
  +a = J.Link.word(two, G.At.echo())
  +b = J.Link.word(two, U32.inc(G.At.echo()))
  +c = J.Link.word(two, 17)
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(B.Mem(q, v), 0, 0), Some{Bool.pick(U32, q, 0, end)}, Ts.stay(B.Mem(q, v), u, [a, b, c], ks, 0, 0,
    (K.and.i(Bool.not(U32.is_eq(a, 0)), Bool.and(Bool.not(U32.is_eq(b, 0)), Bool.and(Bool.not(U32.is_eq(c, 0)), True{})), off(two, G.At.echo(), sm, {==}), K.and.i(Bool.not(U32.is_eq(b, 0)), Bool.and(Bool.not(U32.is_eq(c, 0)), True{}), off(two, U32.inc(G.At.echo()), sm, {==}), K.and.i(Bool.not(U32.is_eq(c, 0)), True{}, off(two, 17, sm, {==}), {==}))), {==}), w), mem.first(q, v, end, i, hc))

def finish(+v: Mm.Buffers, +q: Bool, +end: U32, +two: Nat, +sm: Sw.Small(two), +hc: S.Control.is(v, 0, end), +id: Nat, +es: List<&2, S.Entry>, +ds: Lv.Ones(), +k: Nat, +b: U32, +ready: U32, +hk: Li.Le(k, 8n), +le: Li.Le(k, Nat.add(List.length(&2, S.Entry, es), 1n)), +hn: Li.Le(Nat.add(P.Count(ds), Nat.add(List.length(&2, S.Entry, es), 1n)), 8n), +i: W.In(v, 0, 0), +hi: {N.fits(Nu.n32(), End(id)) == True{} : Bool},
    +rm: Records.in(es, b, v), +ro: D.Rooms(Slots(id, es, ds), 0, b, 0, Gr.U(k), ready, B.Mem(q, v)), +w: F.Own.room(Rl(two), id, b, B.Mem(q, v))) -> Failed(v, F.After(Slots(id, es, ds), Rl(two), id, b, Gr.U(k), ready, B.Mem(q, v)), q, end, two, id, es, b, Gr.U(k), ready):
  +m = B.Mem(q, v)
  +fc = Gr.U(k)
  +c0 = D.Grow(D.Is.dropped(D.Slot{S.Bytes(id), 3}, 0, 0, fc, ready), S.Bytes(id), b, Nil{})
  +cs = F.Dropped(Slots(id, es, ds), b, fc, ready)
  +t = F.there(Slots(id, es, ds), 0, Nil{}, m, b, 0, fc, ready, Unit{}, ro)
  +ta = F.own.there(Rl(two), id, b, cs, m, t, w)
  +o = F.ones(Slots(id, es, ds), 0, Nil{}, b, 0, fc, ready, Unit{})
  +in = {stores.es(es, ds, 1n, k, b, ready, c0, Places(es, b), hk, le, hn, sub(es, b), grow.no(D.Is.dropped(D.Slot{S.Bytes(id), 3}, 0, 0, fc, ready), S.Bytes(id), b, Nil{}, Places(es, b), own.stays(id, 0, fc, ready), Unit{})) : J.Stores.in(cs, Nil{}, Places(es, b))}
  +w1 = Ts.writes.then(v, m, St.After(cs, m), [0], Nil{}, Nil{}, Places(es, b), wrong.writes(q, v, i), (cs, ({==}, (t, in))))
  +w2 = own.writes(St.After(cs, m), two, id, b, ta)
  +ms = {[J.Link.word(two, G.At.echo()), J.Link.word(two, U32.inc(G.At.echo())), J.Link.word(two, 17)] : List<&2, U32>}
  +cw = {(cs, ({==}, (t, in))) : J.Writes(m, St.After(cs, m), Nil{}, Places(es, b))}
  (first(q, v, St.After(Sy.All(Rl(two), id, b, 3), St.After(cs, m)), end, two, sm, List.append(&2, U32, Places(es, b), [Sy.Note.at(id, b)]), i, hc, Ts.writes.then(m, St.After(cs, m), St.After(Sy.All(Rl(two), id, b, 3), St.After(cs, m)), Nil{}, Places(es, b), ms, [Sy.Note.at(id, b)], cw, w2)),
  (F.said()(m)(two)(id)(b)(fc)(ready)(Slots(id, es, ds))(ro)(w),
    ((say(es, 1, id, b, fc, ready, Rl(two), cs, m, v, hi, t, ta, o, rm, told(es, ds, 1, b, fc, ready, c0)),
      never.then(v, m, St.After(Sy.All(Rl(two), id, b, 3), St.After(cs, m)), wrong.never(q, v, i), never.then(m, St.After(cs, m), St.After(Sy.All(Rl(two), id, b, 3), St.After(cs, m)), (cs, ({==}, (t, ones.no.two(cs, o)))), (Sy.All(Rl(two), id, b, 3), ({==}, (ta, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inr{{==}}, Unit{})))))))))),
      Ts.writes.then(v, St.After(cs, m), St.After(Sy.All(Rl(two), id, b, 3), St.After(cs, m)), [0], Places(es, b), [J.Link.word(two, G.At.echo()), J.Link.word(two, U32.inc(G.At.echo())), J.Link.word(two, 17)], [Sy.Note.at(id, b)], w1, w2))))

def one.more(+c: Nat, +d: Nat) -> {Nat.add(1n+c, d) == Nat.add(d, Nat.add(c, 1n)) : Nat}:
  Li.lineq([c, d], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{1n}}}, {==})

def cat.len(+es: List<&2, S.Entry>, +ds: Lv.Ones(), +e: {1n+P.Count(Cat(es, ds)) == 8n : Nat}) -> {Nat.add(P.Count(ds), Nat.add(List.length(&2, S.Entry, es), 1n)) == 8n : Nat}:
  %one.more(List.length(&2, S.Entry, es), P.Count(ds)) : {_ == 8n : Nat}
  %P.ones.count(es) : {1n+Nat.add(_, P.Count(ds)) == 8n : Nat}
  %P.cat.count(P.Entries.ones(es), ds) : {1n+_ == 8n : Nat}
  e

def is.eight(+n: Nat, e: {n == 8n : Nat}) -> {Nat.is_eq(n, 8n) == True{} : Bool}:
  %Equal.sym(Nat, n, 8n, e) : {Nat.is_eq(_, 8n) == True{} : Bool}
  {==}

# the links that it writes for its own work are there
def own.room(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +id: Nat, +b: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), wn: W.In(v, 1, Sy.Note.at(id, b))) -> F.Own.room(Rl(two), id, b, v):
  (wn, (link.in(bs, two, l, v, U32.to_nat(G.At.echo()), Ln.there(bs, two, l, v, U32.to_nat(G.At.echo()), {==}, sm, vw)), (link.in(bs, two, l, v, U32.to_nat(U32.inc(G.At.echo())), Ln.there(bs, two, l, v, U32.to_nat(U32.inc(G.At.echo())), {==}, sm, vw)), link.in(bs, two, l, v, 17n, Ln.there(bs, two, l, v, 17n, {==}, sm, vw)))))

def with.places(+d: Sh.Code, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: List<&2, S.Entry>, +k: Nat, +b: U32, +ready: U32, +fail: U32, +me: U32, +aside: U32, +end: U32, +f: {U32.is_ne(F.Fails(B.Fail(B.Is.wrong(me, aside, end), fail), me, aside), 0) == True{} : Bool}, +sm: Sw.Small(two), +r: Le.Room(vs), +kn: F.Known(vs, Rl(two), b, Gr.U(k), ready, fail, me, aside), +hc: S.Control.is(v, 0, end),
    +ho: S.Own.at(Some{S.Own{id, o, fs}}, v, two), +n8: Gc.Le(1n+List.length(&2, S.Entry, es), 8n), +le: Gc.Le(k, 1n+List.length(&2, S.Entry, es)), +rm: Records.in(es, b, v), +hi: {N.fits(Nu.n32(), End(id)) == True{} : Bool}, +w: F.Own.room(Rl(two), id, b, v),
    h: Hp.Ex(Lv.Ones(), ds => Gc.And({P.Count(List.append(&2, Lv.One, P.Ones(Some{S.Own{id, o, fs}}, es), ds)) == 8n : Nat}, Lv.Entries.at(List.append(&2, Lv.One, P.Ones(Some{S.Own{id, o, fs}}, es), ds), v, two, 0n)))) ->
      Hp.Ex(Mm.Buffers, u => Gc.And({R.Run(B.Ends(d), 0, 0, vs, v) == R.Run(d, 0, 0, Le.Puts(F.Vars(), B.Vars(B.Is.wrong(me, aside, end), vs)), u) : R.End()}, Failed(v, u, B.Is.wrong(me, aside, end), end, two, id, es, b, Gr.U(k), ready))):
  match h:
    case (+ds, (+c, +at)):
      +q = B.Is.wrong(me, aside, end)
      +ws = {Con{Lv.One{0, 0, S.Bytes(id), 3}, Cat(es, ds)} : Lv.Ones()}
      +ss = Slots(id, es, ds)
      +i = B.in.first(v, end, hc)
      +hk = K.le.trans(k, 1n+List.length(&2, S.Entry, es), 8n, le, n8)
      +le1 = {(%Equal.sym(Nat, Nat.add(List.length(&2, S.Entry, es), 1n), 1n+List.length(&2, S.Entry, es), K.add.comm(List.length(&2, S.Entry, es), 1n)) : Li.Le(k, _); le) : Li.Le(k, Nat.add(List.length(&2, S.Entry, es), 1n))}
      +hn = {(%Equal.sym(Nat, Nat.add(P.Count(ds), Nat.add(List.length(&2, S.Entry, es), 1n)), 8n, cat.len(es, ds, c)) : Li.Le(_, 8n); {==}) : Li.Le(Nat.add(P.Count(ds), Nat.add(List.length(&2, S.Entry, es), 1n)), 8n)}
      +ro = {(give.no(D.Is.dropped(D.Slot{S.Bytes(id), 3}, 0, 0, Gr.U(k), ready), v, D.Place(S.Bytes(id), b), own.stays(id, 0, Gr.U(k), ready)), rooms.es(es, ds, 1n, b, Gr.U(k), ready, v, rm, rooms.rest(ds, Nat.add(List.length(&2, S.Entry, es), 1n), k, b, ready, v, hk, le1, hn))) : D.Rooms(ss, 0, b, 0, Gr.U(k), ready, v)}
      (F.After(ss, Rl(two), id, b, Gr.U(k), ready, B.Mem(q, v)),
        (B.gives.back.of(d)(vs)(v)(two)(id)(b)(Gr.U(k))(ready)(fail)(me)(aside)(end)(ss)(f)(sm)(r)(kn)(hc)(Equal.trans(Nat, List.length(&2, D.Slot, ss), P.Count(ws), 8n, P.slots.count(ws), c))(P.slots(ws, v, two, is.eight(P.Count(ws), c), at))(ro)(own.link(id, o, fs, v, two, ho))(bytes(id, hi))(w),
          finish(v, q, end, two, sm, hc, id, es, ds, k, b, ready, hk, le1, hn, i, hi, rm, B.rooms(ss, 0, q, v, b, Gr.U(k), ready, i, ro), B.own(q, v, Rl(two), id, b, i, w))))

def failed.of(+d: Sh.Code) -> Failed.of(d):
  +vs => +bs => +v => +two => +l => +id => +o => +fs => +es => +k => +b => +ready => +fail => +me => +aside => +end => +f => +sm => +r => +kn => +vw => +hc => +ho => +hs => +n8 => +le => +rm => +hi => +wn =>
    with.places(d, vs, v, two, id, o, fs, es, k, b, ready, fail, me, aside, end, f, sm, r, kn, hc, ho, n8, le, rm, hi, own.room(bs, two, l, v, id, b, sm, vw, wn), P.places()(bs)(two)(l)(v)(Some{S.Own{id, o, fs}})(es)(sm)(vw)(ho)(hs)(n8))

def failed() -> Failed.law():
  failed.of(B.Rest())

# A lane that takes an offer has its memory and is in the frame of the offer
# =========================================================================
#
# Enter.law of ./lanes_enter.bend with ./lanes_enter_begins.bend in it. Before Begin the lane says whose work it does: one link, that nothing here reads. So all that the state says of the lane is as before, and Begin leaves that link.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/u32.bend as Ut
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/operand.bend as O
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ./lanes_apart.bend as Ap
import ./lanes_holds.bend as H
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ./lanes_enter.bend as E
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/writes.bend as Wr
import ../../Link/proofs/turn.bend as Tu
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_jumps.bend as J
import ./lanes_show.bend as Shw
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_begin.bend as Be
import ./lanes_again.bend as Ag
import ./lanes_topped.bend as Td2
import ./lanes_make_numbers.bend as Mn
import ./lanes_enter_control.bend as Ec1
import ./lanes_enter_places.bend as Pl
import ./lanes_enter_begin.bend as Eb
import ./lanes_enter_again.bend as Ea
import ./lanes_enter_first.bend as Ef
import ./lanes_enter_counted.bend as Ec
import ./lanes_enter_memory.bend as Em
import ./lanes_enter_pass.bend as Ep
import ./lanes_enter_begins.bend as Eb0
import ./lanes_enter_numbers.bend as En

import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Machine/impl.bend as Ma
import ./lanes_steps.bend as T
import ./lanes_clean.bend as Cl
import ./lanes_pieces.bend as P
import ./lanes_atop.bend as At
import ./lanes_note_law.bend as Nl
import ./lanes_enter_top.bend as Et
import ./lanes_enter_law.bend as Lx

# The first link
# --------------

def Own(+two: Nat, +id: Nat) -> St.Stores():
  [St.Store{0, J.Link.word(two, G.At.own()), S.Bytes(id)}]

def own.there(+v: Mm.Buffers, +two: Nat, +id: Nat, +sz: Eb0.Sized(v, two)) -> St.There(Own(two, id), v):
  (Eb0.link(v, two, 102n, sz, {==}), Unit{})

def own.writes(+v: Mm.Buffers, +two: Nat, +id: Nat, +sz: Eb0.Sized(v, two)) -> J.Writes(v, E.Named(v, two, id), [J.Link.word(two, G.At.own())], Nil{}):
  (Own(two, id), ({==}, (own.there(v, two, id, sz), (Inl{({==}, Inl{{==}})}, Unit{}))))

def ne.if(q: Bool, +a: U32, +j: U32, +i: U32, +e: {U32.is_eq(U32.add(a, j), U32.add(a, i)) == q : Bool}, +no: {U32.is_eq(j, i) == False{} : Bool}) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      +c = {Equal.trans(U32, U32.add(j, a), U32.add(a, j), U32.add(i, a), Gr.comm(j, a), Equal.trans(U32, U32.add(a, j), U32.add(a, i), U32.add(i, a), Q.eq.of(U32.add(a, j), U32.add(a, i), e), Gr.comm(a, i))) : {U32.add(j, a) == U32.add(i, a) : U32}}
      Equal.trans(Bool, True{}, U32.is_eq(j, i), False{}, Equal.sym(Bool, U32.is_eq(j, i), True{}, (%Gr.cancel(j, i, a, c) : {U32.is_eq(j, _) == True{} : Bool}; Q.eq.same(j))), no)

def free.of(+j: U32, +i: U32, e: {U32.is_eq(j, i) == False{} : Bool}) -> T.Free(0, i, [j], Nil{}):
  %Equal.sym(Bool, U32.is_eq(j, i), False{}, e) : K.P2({Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.and(Bool.not(_), True{})) == True{} : Bool}, {Bool.or(Bool.not(U32.is_eq(1, 0)), True{}) == True{} : Bool})
  ({==}, {==})

def stays(+v: Mm.Buffers, +two: Nat, +id: Nat, +a: U32, +i: U32, +x: U32, +sz: Eb0.Sized(v, two), f: T.Free(a, i, [J.Link.word(two, G.At.own())], Nil{}), h: {Me.Read(v, a, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(E.Named(v, two, id), a, i) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(E.Named(v, two, id), a, i), Me.Read(v, a, i), Some{x}, T.stay(v, E.Named(v, two, id), [J.Link.word(two, G.At.own())], Nil{}, a, i, f, own.writes(v, two, id, sz)), h)

# LEMMAS: another link, a register, the memory
def link(+v: Mm.Buffers, +two: Nat, +id: Nat, +i: U32, +x: U32, +sz: Eb0.Sized(v, two), +no: {U32.is_eq(G.At.own(), i) == False{} : Bool}, h: S.Link.is(v, two, i, x)) -> S.Link.is(E.Named(v, two, id), two, i, x):
  stays(v, two, id, 0, J.Link.word(two, i), x, sz, free.of(J.Link.word(two, G.At.own()), J.Link.word(two, i), ne.if(U32.is_eq(J.Link.word(two, G.At.own()), J.Link.word(two, i)), Gr.U(Sl.Slice.links(two)), G.At.own(), i, {==}, no)), h)

def reg(+v: Mm.Buffers, +two: Nat, +id: Nat, +k: Nat, +x: U32, +sz: Eb0.Sized(v, two), +le: Gc.Le(1n+k, 64n), h: {Me.Read(v, 0, Gr.U(k)) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(E.Named(v, two, id), 0, Gr.U(k)) == Some{x} : Maybe<&2, U32>}:
  stays(v, two, id, 0, Gr.U(k), x, sz, free.of(J.Link.word(two, G.At.own()), Gr.U(k), Ec1.place.ne(J.Link.word(two, G.At.own()), 0n, 64n, k, Ec1.fits64(k, Wa.before(k, 64n, le)), K.le.of_zero(k), le,
    Pl.link.place(Sl.Slice.links(two), 102n, {==}, {==}, K.p2.fst({Nu.fits(Nm.n30(), Nat.add(128n, Sl.Slice.links(two))) == True{} : Bool}, {W.Size(v, 0) == Some{Gr.U(Nat.add(128n, Sl.Slice.links(two)))} : Maybe<&2, U32>}, sz)))), h)

def named.sized(+v: Mm.Buffers, +two: Nat, +id: Nat, +sz: Eb0.Sized(v, two)) -> Eb0.Sized(E.Named(v, two, id), two):
  Eb0.sized(Own(two, id), v, two, own.there(v, two, id, sz), sz)

def named.own(+v: Mm.Buffers, +two: Nat, +id: Nat, +sz: Eb0.Sized(v, two)) -> S.Link.is(E.Named(v, two, id), two, G.At.own(), S.Bytes(id)):
  +j = J.Link.word(two, G.At.own())
  Equal.trans(Maybe<&2, U32>, Me.Read(E.Named(v, two, id), 0, j), St.Get(Own(two, id), v, 0, j), Some{S.Bytes(id)}, St.get(Own(two, id), v, 0, j, own.there(v, two, id, sz)), (%Equal.sym(Bool, U32.is_eq(j, j), True{}, Q.eq.same(j)) : {Bool.pick(Maybe<&2, U32>, Bool.and(True{}, _), Some{S.Bytes(id)}, Me.Read(v, 0, j)) == Some{S.Bytes(id)} : Maybe<&2, U32>}; {==}))

def named.words(+ws: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +two: Nat, +id: Nat, +sz: Eb0.Sized(v, two), h: Lw.Words(ws, n, ms, v, 1, 0n)) -> Lw.Words(ws, n, ms, E.Named(v, two, id), 1, 0n):
  Ea.words(ws, Lw.Marked(n, ms), Own(two, id), v, 1, 0n, own.there(v, two, id, sz), {==}, h)

def named.size(+v: Mm.Buffers, +two: Nat, +id: Nat, +b: U32, +sz: Eb0.Sized(v, two)) -> {W.Size(E.Named(v, two, id), b) == W.Size(v, b) : Maybe<&2, U32>}:
  St.after.size(Own(two, id), v, b, own.there(v, two, id, sz))

def named.stands(+l: Nat, +c: S.Cells, +s: S.Space, +v: Mm.Buffers, +two: Nat, +id: Nat, +sz: Eb0.Sized(v, two), h: J.Stands(l, c, s, v)) -> J.Stands(l, c, s, E.Named(v, two, id)):
  (f, (e, r)) = h
  (f, (e, Ep.reaches(v, E.Named(v, two, id), S.Space.watch(s, 958n), named.size(v, two, id, 1, sz), r)))

# a word of the registers, both halves
def both(+n: Lr.Nums, +w: Nt.Wd, +v: Mm.Buffers, +two: Nat, +id: Nat, +k: Nat, +sz: Eb0.Sized(v, two), +el: {Gr.U(Nat.double(k)) == Ls.At(k) : U32}, +eh: {Gr.U(1n+Nat.double(k)) == U32.add(Ls.At(k), 1) : U32}, +le: Gc.Le(2n+Nat.double(k), 64n), h: Ls.Has(n, w, v, 0, k)) -> Ls.Has(n, w, E.Named(v, two, id), 0, k):
  (+lo, (+hi, (r, (a, b)))) = h
  (lo, (hi, (r, ((%el : {Me.Read(E.Named(v, two, id), 0, _) == Some{lo} : Maybe<&2, U32>}; reg(v, two, id, Nat.double(k), lo, sz, K.le.trans(1n+Nat.double(k), 2n+Nat.double(k), 64n, K.le.right(1n, 1n+Nat.double(k)), le), (%Equal.sym(U32, Gr.U(Nat.double(k)), Ls.At(k), el) : {Me.Read(v, 0, _) == Some{lo} : Maybe<&2, U32>}; a))),
    (%eh : {Me.Read(E.Named(v, two, id), 0, _) == Some{hi} : Maybe<&2, U32>}; reg(v, two, id, 1n+Nat.double(k), hi, sz, le, (%Equal.sym(U32, Gr.U(1n+Nat.double(k)), U32.add(Ls.At(k), 1), eh) : {Me.Read(v, 0, _) == Some{hi} : Maybe<&2, U32>}; b)))))))

def named.idle(+n: Lr.Nums, +v: Mm.Buffers, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +two: Nat, +id: Nat, +sz: Eb0.Sized(v, two), h: Cc.Idle(n, v, start, lim, base, old, end, next)) -> Cc.Idle(n, E.Named(v, two, id), start, lim, base, old, end, next):
  (((a1, a2), ((b1, b2), ((c1, c2), ((d1, d2), (e1, e2))))), (x, (z, (h17, (h19, (h21, (h23, (h25, h27)))))))) = h
  (((reg(v, two, id, 40n, Cd.Low8(start), sz, {==}, a1), reg(v, two, id, 41n, 0, sz, {==}, a2)), ((reg(v, two, id, 50n, Cd.Low8(lim), sz, {==}, b1), reg(v, two, id, 51n, 0, sz, {==}, b2)), ((reg(v, two, id, 54n, Cd.Low8(base), sz, {==}, c1), reg(v, two, id, 55n, 0, sz, {==}, c2)),
    ((reg(v, two, id, 42n, Cd.Low8(old), sz, {==}, d1), reg(v, two, id, 43n, 0, sz, {==}, d2)), (reg(v, two, id, 28n, Cd.Low8(end), sz, {==}, e1), reg(v, two, id, 29n, 0, sz, {==}, e2)))))),
    (both(n, next, v, two, id, 15n, sz, {==}, {==}, {==}, x), (both(n, Nt.Wd.num{0n}, v, two, id, 22n, sz, {==}, {==}, {==}, z), (reg(v, two, id, 17n, 0, sz, {==}, h17), (reg(v, two, id, 19n, 0, sz, {==}, h19), (reg(v, two, id, 21n, 0, sz, {==}, h21), (reg(v, two, id, 23n, 0, sz, {==}, h23), (reg(v, two, id, 25n, 0, sz, {==}, h25), reg(v, two, id, 27n, 0, sz, {==}, h27)))))))))

def named.blank(+n: Lr.Nums, +v: Mm.Buffers, +next: Nt.Wd, +two: Nat, +id: Nat, +sz: Eb0.Sized(v, two), h: Fc.Blank(n, v, next)) -> Fc.Blank(n, E.Named(v, two, id), next):
  (x, (z, ((h17, (h19, (h21, (h23, (h25, h27))))), (h29, (h41, (h43, (h51, h55))))))) = h
  (both(n, next, v, two, id, 15n, sz, {==}, {==}, {==}, x), (both(n, Nt.Wd.num{0n}, v, two, id, 22n, sz, {==}, {==}, {==}, z), ((reg(v, two, id, 17n, 0, sz, {==}, h17), (reg(v, two, id, 19n, 0, sz, {==}, h19), (reg(v, two, id, 21n, 0, sz, {==}, h21), (reg(v, two, id, 23n, 0, sz, {==}, h23), (reg(v, two, id, 25n, 0, sz, {==}, h25), reg(v, two, id, 27n, 0, sz, {==}, h27)))))),
    (reg(v, two, id, 29n, 0, sz, {==}, h29), (reg(v, two, id, 41n, 0, sz, {==}, h41), (reg(v, two, id, 43n, 0, sz, {==}, h43), (reg(v, two, id, 51n, 0, sz, {==}, h51), reg(v, two, id, 55n, 0, sz, {==}, h55))))))))

# Begin leaves it
# ---------------

# no write is to the link
def Past(cs: St.Stores(), +j: U32) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{St.Store{b, i, _}, rest}:
      Gc.And(Gc.Alt({U32.is_eq(b, 0) == False{} : Bool}, {U32.is_eq(i, j) == False{} : Bool}), Past(rest, j))

def past.not(cs: St.Stores(), +j: U32, h: Past(cs, j)) -> {St.Not(cs, 0, j) == True{} : Bool}:
  match cs h:
    case Nil{} _:
      {==}
    case Con{St.Store{+b, +i, _}, +rest} Tuple{Inl{e}, t}:
      %Equal.sym(Bool, U32.is_eq(b, 0), False{}, e) : {Bool.and(Bool.not(Bool.and(_, U32.is_eq(i, j))), St.Not(rest, 0, j)) == True{} : Bool}
      past.not(rest, j, t)
    case Con{St.Store{+b, +i, _}, +rest} Tuple{Inr{e}, t}:
      Ec1.not.one(U32.is_eq(i, j), U32.is_eq(b, 0), St.Not(rest, 0, j), e, past.not(rest, j, t))

# a register and another link
def reg.past(+two: Nat, +k: Nat, +f: {Nu.fits(Nm.n30(), Nat.add(128n, Sl.Slice.links(two))) == True{} : Bool}, +le: Gc.Le(1n+k, 64n)) -> {U32.is_eq(Gr.U(k), J.Link.word(two, G.At.own())) == False{} : Bool}:
  Q.eq.sym(J.Link.word(two, G.At.own()), Gr.U(k), False{}, Ec1.place.ne(J.Link.word(two, G.At.own()), 0n, 64n, k, Ec1.fits64(k, Wa.before(k, 64n, le)), K.le.of_zero(k), le, Pl.link.place(Sl.Slice.links(two), 102n, {==}, {==}, f)))

def link.past(+two: Nat, +i: U32, +no: {U32.is_eq(i, G.At.own()) == False{} : Bool}) -> {U32.is_eq(J.Link.word(two, i), J.Link.word(two, G.At.own())) == False{} : Bool}:
  ne.if(U32.is_eq(J.Link.word(two, i), J.Link.word(two, G.At.own())), Gr.U(Sl.Slice.links(two)), i, G.At.own(), {==}, no)

def cleaned.past(+two: Nat, +a: Nat, +b: Nat, +c: Nat, +f: {Nu.fits(Nm.n30(), Nat.add(128n, Sl.Slice.links(two))) == True{} : Bool}) -> Past(Be.Cleaned(a, b, c, Eb0.Rel(two)), J.Link.word(two, G.At.own())):
  (Inr{reg.past(two, 26n, f, {==})}, (Inr{reg.past(two, 22n, f, {==})}, (Inr{reg.past(two, 24n, f, {==})}, (Inr{reg.past(two, 20n, f, {==})}, (Inr{reg.past(two, 56n, f, {==})}, (Inr{reg.past(two, 42n, f, {==})}, (Inr{link.past(two, 97, {==})}, (Inr{link.past(two, 96, {==})}, (Inr{reg.past(two, 18n, f, {==})}, (Inr{reg.past(two, 16n, f, {==})}, Unit{}))))))))))

def ended.past(+two: Nat, +lo: U32, +pc: U32, +f: {Nu.fits(Nm.n30(), Nat.add(128n, Sl.Slice.links(two))) == True{} : Bool}) -> Past(Ag.Ended(lo, pc), J.Link.word(two, G.At.own())):
  (Inr{reg.past(two, 28n, f, {==})}, Unit{})

def freshed.past(+two: Nat, +lo: U32, +pc: U32, +e: U32, +f: {Nu.fits(Nm.n30(), Nat.add(128n, Sl.Slice.links(two))) == True{} : Bool}) -> Past(Fc.Freshed(lo, pc, Eb0.Rel(two), e), J.Link.word(two, G.At.own())):
  (Inr{reg.past(two, 28n, f, {==})}, (Inr{reg.past(two, 50n, f, {==})}, (Inr{reg.past(two, 42n, f, {==})}, (Inl{{==}}, (Inl{{==}}, (Inr{reg.past(two, 54n, f, {==})}, (Inr{reg.past(two, 40n, f, {==})}, (Inr{link.past(two, 86, {==})}, Unit{}))))))))

def keeps.own(+cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +x: U32, +t: St.There(cs, v), +p: Past(cs, J.Link.word(two, G.At.own())), h: S.Link.is(v, two, G.At.own(), x)) -> S.Link.is(St.After(cs, v), two, G.At.own(), x):
  +j = J.Link.word(two, G.At.own())
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 0, j), Me.Read(v, 0, j), Some{x}, St.kept(cs, v, 0, j, t, past.not(cs, j, p)), h)

# Enter
# -----

def Xs() -> Data:
  List<&2, U32>

# what the lane knows of its piece
def Mine(+i: Nat, +p: U32, +c: U32, +two: Nat, +me: U32) -> Le.Sets():
  Con{Le.Known{G.Me(), me}, Fc.Known(Cd.Low8(En.Place(i, p, c)), Gr.U(N.Piece.pages(c)), Eb0.Rel(two))}

def named.room(+vs: Xs(), +l: U32, +h: U32, +r: Le.Room(vs)) -> Le.Room(E.Named.vars(vs, l, h)):
  Le.room.puts([Le.Known{G.GH(), h}, Le.Known{G.GL(), l}], vs, r)

def named.vars(+vs: Xs(), +l: U32, +h: U32, +i: Nat, +p: U32, +c: U32, +two: Nat, +me: U32, +r: Le.Room(vs), k: Le.Has.all(Mine(i, p, c, two, me), vs)) -> Le.Has.all(Mine(i, p, c, two, me), E.Named.vars(vs, l, h)):
  Le.keep(Mine(i, p, c, two, me), [Le.Known{G.GH(), h}, Le.Known{G.GL(), l}], [G.GH(), G.GL()], vs, r, {==}, {==}, k, ({==}, ({==}, ({==}, ({==}, Unit{})))))

def me.of(+vs: Xs(), +i: Nat, +p: U32, +c: U32, +two: Nat, +me: U32, k: Le.Has.all(Mine(i, p, c, two, me), vs)) -> S.Vars.has(vs, G.Me(), me):
  (a, _) = k
  a

def piece.of(+vs: Xs(), +i: Nat, +p: U32, +c: U32, +two: Nat, +me: U32, k: Le.Has.all(Mine(i, p, c, two, me), vs)) -> Le.Has.all(Fc.Known(Cd.Low8(En.Place(i, p, c)), Gr.U(N.Piece.pages(c)), Eb0.Rel(two)), vs):
  (_, a) = k
  a

def rel.of(+vs: Xs(), +i: Nat, +p: U32, +c: U32, +two: Nat, +me: U32, k: Le.Has.all(Mine(i, p, c, two, me), vs)) -> S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))):
  (_, (_, (_, (a, _)))) = k
  a

# the slice, as control has its size
def Top(+two: Nat, +top: Nat) -> Data:
  K.P2({two == Nat.double(top) : Nat}, Gc.Le(2n, top))

def slice(+v: Mm.Buffers, +two: Nat, +top: Nat, t: Top(two, top), sz: Eb0.Sized(v, two)) -> E.Slice(v, two, top):
  (a, b) = t
  (c, d) = sz
  (a, (b, (c, d)))

def fits.of(+v: Mm.Buffers, +two: Nat, sz: Eb0.Sized(v, two)) -> {Nu.fits(Nm.n30(), Nat.add(128n, Sl.Slice.links(two))) == True{} : Bool}:
  (a, _) = sz
  a

# the record of the offer. l, h: the pointer to its frame, the word w. at: where the function of the frame is
def Offered(+n: Lr.Nums, +vs: Xs(), +v: Mm.Buffers, +two: Nat, +id: Nat, +o: S.Offer, +l: U32, +h: U32, +w: Nt.Wd, +at: U32) -> Data:
  Gc.And({List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(S.Vars.has(vs, Ma.Two(), Gr.U(two)), Gc.And(S.Vars.has(vs, G.T(), S.Bytes(id)), Gc.And({Nu.fits(Nm.n32(), Nat.mul(8n, id)) == True{} : Bool},
    Gc.And(S.Note.is(v, id, 0, l), Gc.And(S.Note.is(v, id, 1, h), Gc.And(Lr.Is(n, w, l, h), Lr.Place.at(n, E.Offer.fn(o), at))))))))

def goal(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +lane: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: Xs(), +v: Mm.Buffers, +c: S.Cells, +s: S.Space, +q: U32, +u1: Mm.Buffers, +l: U32, +h: U32, +w: Nt.Wd, +at: U32, +t: Top(two, top), +sz: Eb0.Sized(v, two), +su: Eb0.Sized(u1, two), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))),
  f: Offered(n, vs, v, two, id, o, l, h, w, at), b: Em.Ran(E.Named.vars(vs, l, h), E.Named(v, two, id), q, u1), +ow: S.Link.is(u1, two, G.At.own(), S.Bytes(id)), +hs: E.Has(n, ms, lane, c, s, u1), +sh: E.Shown(c, S.Offer.frame(o), fs, w)) -> Lx.Goal(n, ms, two, top, id, o, fs, vs, v, c, s, u1, w, at):
  (+f1, (+f2, (+f3, (+f4, (+f5, (+f6, (+f7, +f8))))))) = f
  (+b1, +b2) = b
  Lx.enter.law()(n, ms, two, top, lane, id, o, fs, vs, v, c, s, Eb.Out(q, E.Named.vars(vs, l, h)), u1, l, h, w, at, f1, slice(v, two, top, t, sz), slice(u1, two, top, t, su), hr, f2, f3, f4, f5, f6, f7, f8, b1, b2, ow, hs, sh)

def shown.with(c: S.Cells, +l: Nat, +t: S.Space, +f: Fl.Frame, +fs: S.Frames(), +w: Nt.Wd, h: E.Shown(c, f, fs, w)) -> E.Shown(Ea.With(c, l, t), f, fs, w):
  match c:
    case S.Cells{_, _, _, _}:
      h

# The lane has its piece
# ----------------------

def Emptied(+start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd) -> S.Space:
  Shw.Space.empty(Eb0.Slack(), start, lim, base, old, end, next)

# what the lane sees when it has its memory
def Again(+i: Nat, +p: U32, +c: U32, +two: Nat, +start: Nat, +lim: Nat, +old: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  Ag.Begun(Cd.Low8(En.Place(i, p, c)), Gr.U(N.Piece.pages(c)), Eb0.Rel(two), start, lim, old, v)

def again.own(+i: Nat, +p: U32, +c: U32, +two: Nat, +start: Nat, +lim: Nat, +old: Nat, +v: Mm.Buffers, +x: U32, +sz: Eb0.Sized(v, two), h: S.Link.is(v, two, G.At.own(), x)) -> Gc.And(Eb0.Sized(Again(i, p, c, two, start, lim, old, v), two), S.Link.is(Again(i, p, c, two, start, lim, old, v), two, G.At.own(), x)):
  +lo = Cd.Low8(En.Place(i, p, c))
  +pc = Gr.U(N.Piece.pages(c))
  +f = fits.of(v, two, sz)
  +t = Eb0.ended(v, two, lo, pc, sz)
  +v1 = St.After(Ag.Ended(lo, pc), v)
  +s1 = {Eb0.sized(Ag.Ended(lo, pc), v, two, t, sz) : Eb0.Sized(v1, two)}
  +u = Eb0.cleaned(v1, two, start, lim, old, s1)
  (Eb0.sized(Be.Cleaned(start, lim, old, Eb0.Rel(two)), v1, two, u, s1), keeps.own(Be.Cleaned(start, lim, old, Eb0.Rel(two)), v1, two, x, u, cleaned.past(two, start, lim, old, f), keeps.own(Ag.Ended(lo, pc), v, two, x, t, ended.past(two, lo, pc, f), h)))

def made.of(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +i: Nat, +p: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: Xs(), +v: Mm.Buffers, +cs: S.Cells, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +l: U32, +h: U32, +w: Nt.Wd, +at: U32, +t: Top(two, top), +sz: Eb0.Sized(v, two), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +of: Offered(n, vs, v, two, id, o, l, h, w, at), +sh: E.Shown(cs, S.Offer.frame(o), fs, w),
  x: K.P2(Em.Ran(E.Named.vars(vs, l, h), E.Named(v, two, id), Cd.Low8(old), Again(i, p, c, two, start, lim, old, E.Named(v, two, id))), K.P2(E.Has(n, ms, 1n+i, Ea.With(cs, 1n+i, Emptied(start, lim, base, old, end, next)), Emptied(start, lim, base, old, end, next), Again(i, p, c, two, start, lim, old, E.Named(v, two, id))), Ec.Numbers(S.Cells.mem(Ea.With(cs, 1n+i, Emptied(start, lim, base, old, end, next))), Emptied(start, lim, base, old, end, next))))) ->
  Gc.And(Ec.Numbers(S.Cells.mem(Ea.With(cs, 1n+i, Emptied(start, lim, base, old, end, next))), Emptied(start, lim, base, old, end, next)), E.Has(n, ms, 1n+i, Ea.With(cs, 1n+i, Emptied(start, lim, base, old, end, next)), Emptied(start, lim, base, old, end, next), Again(i, p, c, two, start, lim, old, E.Named(v, two, id)))) &
    Lx.Goal(n, ms, two, top, id, o, fs, vs, v, Ea.With(cs, 1n+i, Emptied(start, lim, base, old, end, next)), Emptied(start, lim, base, old, end, next), Again(i, p, c, two, start, lim, old, E.Named(v, two, id)), w, at):
  (+ran, (+has, +nu)) = x
  +v0 = E.Named(v, two, id)
  +s = Emptied(start, lim, base, old, end, next)
  +u1 = Again(i, p, c, two, start, lim, old, v0)
  +z = {again.own(i, p, c, two, start, lim, old, v0, S.Bytes(id), named.sized(v, two, id, sz), named.own(v, two, id, sz)) : Gc.And(Eb0.Sized(u1, two), S.Link.is(u1, two, G.At.own(), S.Bytes(id)))}
  ((nu, has), goal(n, ms, two, top, 1n+i, id, o, fs, vs, v, Ea.With(cs, 1n+i, s), s, Cd.Low8(old), u1, l, h, w, at, t, sz, K.p2.fst(Eb0.Sized(u1, two), S.Link.is(u1, two, G.At.own(), S.Bytes(id)), z), hr, of, ran, K.p2.snd(Eb0.Sized(u1, two), S.Link.is(u1, two, G.At.own(), S.Bytes(id)), z), has, shown.with(cs, 1n+i, s, S.Offer.frame(o), fs, w, sh)))

# LEMMA: Enter for a lane 1 + i that worked before in this epoch
def made(+n: Lr.Nums, +ms: Lw.Marks(), +i: Nat, +p: U32, +c: U32, +cs: S.Cells, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +li: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +lm: Nat, +end: Nat, +next: Nt.Wd, +la: S.Lay, +vs: Xs(), +v: Mm.Buffers, +two: Nat, +top: Nat, +me: U32, +e: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: U32, +h: U32, +w: Nt.Wd, +at: U32,
  +t: Top(two, top), +sz: Eb0.Sized(v, two), +st: J.Stands(1n+i, cs, Eb0.Space.of(start, lim, base, old, hp, li, from, to, tp, lm, end, next, la), v), +wo: Lw.Words(S.Cells.mem(cs), n, ms, v, 1, 0n), +nu: Ec.Numbers(S.Cells.mem(cs), Eb0.Space.of(start, lim, base, old, hp, li, from, to, tp, lm, end, next, la)),
  +nz: {U32.is_ne(me, 0) == True{} : Bool}, +r: Le.Room(vs), +kn: Le.Has.all(Mine(i, p, c, two, me), vs), +hd: S.Link.is(v, two, G.At.made(), U32.inc(e)), +hep: S.Link.is(v, two, G.At.epoch(), e), +ix: Cc.Idle(n, v, start, lim, base, old, end, next), +a: Gc.Le(base, start), +b: Gc.Le(start, Nat.add(Rt.Layout.spare(Tune.layout()), lim)),
  +d: Gc.Le(Nat.add(Rt.Layout.spare(Tune.layout()), lim), old), +f: Gc.Le(1n+old, end), +ee: {end == Nat.add(En.Words(c), En.Place(i, p, c)) : Nat}, +g: Gc.Le(Nat.add(8n, Nat.add(N.Piece.pages(c), En.Page(i, p, c))), N.Pages.most()), +of: Offered(n, vs, v, two, id, o, l, h, w, at), +sh: E.Shown(cs, S.Offer.frame(o), fs, w)) ->
  Gc.And(Ec.Numbers(S.Cells.mem(Ea.With(cs, 1n+i, Emptied(start, lim, base, old, end, next))), Emptied(start, lim, base, old, end, next)), E.Has(n, ms, 1n+i, Ea.With(cs, 1n+i, Emptied(start, lim, base, old, end, next)), Emptied(start, lim, base, old, end, next), Again(i, p, c, two, start, lim, old, E.Named(v, two, id)))) &
    Lx.Goal(n, ms, two, top, id, o, fs, vs, v, Ea.With(cs, 1n+i, Emptied(start, lim, base, old, end, next)), Emptied(start, lim, base, old, end, next), Again(i, p, c, two, start, lim, old, E.Named(v, two, id)), w, at):
  +v0 = E.Named(v, two, id)
  +us = E.Named.vars(vs, l, h)
  +s0 = Eb0.Space.of(start, lim, base, old, hp, li, from, to, tp, lm, end, next, la)
  +kz = {named.vars(vs, l, h, i, p, c, two, me, r, kn) : Le.Has.all(Mine(i, p, c, two, me), us)}
  +s1 = named.sized(v, two, id, sz)
  made.of(n, ms, two, top, i, p, c, id, o, fs, vs, v, cs, start, lim, base, old, end, next, l, h, w, at, t, sz, rel.of(vs, i, p, c, two, me, kn), of, sh,
    Eb0.made(n, ms, i, p, c, cs, start, lim, base, old, hp, li, from, to, tp, lm, end, next, la, us, v0, two, me, e, s1, named.stands(1n+i, cs, s0, v, two, id, sz, st), named.words(S.Cells.mem(cs), n, ms, v, two, id, sz, wo), nu, me.of(us, i, p, c, two, me, kz), nz, named.room(vs, l, h, r), piece.of(us, i, p, c, two, me, kz),
      link(v, two, id, G.At.made(), U32.inc(e), sz, {==}, hd), link(v, two, id, G.At.epoch(), e, sz, {==}, hep), named.idle(n, v, start, lim, base, old, end, next, two, id, sz, ix), a, b, d, f, ee, g))

# The piece of the lane is a note
# -------------------------------

def Fresh(+i: Nat, +p: U32, +c: U32, +two: Nat, +e: U32, +v: Mm.Buffers) -> Mm.Buffers:
  Be.Begun(Tune.layout(), Eb0.Nurs(), Eb0.Upto(), En.Place(i, p, c), Gr.U(N.Piece.pages(c)), Eb0.Rel(two), e, v)

def Room(+i: Nat, +p: U32, +c: U32, +next: Nt.Wd) -> S.Space:
  Ef.Mine(Eb0.Slack(), Eb0.Nurs(), En.Place(i, p, c), En.Words(c), next)

def fresh.own(+i: Nat, +p: U32, +c: U32, +two: Nat, +e: U32, +v: Mm.Buffers, +x: U32, +q: Nat, +sz: Eb0.Sized(v, two), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Td2.Long(Ef.Head(En.Place(i, p, c)), q), h: S.Link.is(v, two, G.At.own(), x)) -> Gc.And(Eb0.Sized(Fresh(i, p, c, two, e, v), two), S.Link.is(Fresh(i, p, c, two, e, v), two, G.At.own(), x)):
  +y = Tune.layout()
  +b = En.Place(i, p, c)
  +pc = Gr.U(N.Piece.pages(c))
  +f = fits.of(v, two, sz)
  +cs = Fc.Freshed(Cd.Low8(b), pc, Eb0.Rel(two), e)
  +t = {Eb0.freshed(v, two, b, pc, e, q, sz, fq, pg, le) : St.There(cs, v)}
  +v1 = Be.Placed(b, pc, Eb0.Rel(two), e, v)
  +s1 = {Eb0.sized(cs, v, two, t, sz) : Eb0.Sized(v1, two)}
  +a1 = Nat.add(Rt.Layout.start(y), b)
  +a2 = Nat.add(Eb0.Upto(), b)
  +a3 = Nat.add(Nat.add(Eb0.Nurs(), Rt.Layout.start(y)), b)
  +u = Eb0.cleaned(v1, two, a1, a2, a3, s1)
  (Eb0.sized(Be.Cleaned(a1, a2, a3, Eb0.Rel(two)), v1, two, u, s1), keeps.own(Be.Cleaned(a1, a2, a3, Eb0.Rel(two)), v1, two, x, u, cleaned.past(two, a1, a2, a3, f), keeps.own(cs, v, two, x, t, freshed.past(two, Cd.Low8(b), pc, e, f), h)))

# what is shown is in no piece
def shown.new(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +rs: Gc.Regs, +x: Nat, +z: Nat, +z0: Gc.Tree, +w: Nt.Wd, +hb: Gc.Le(64n, b), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: Ap.Of(ss, l, S.Space{start, lim, Nat.add(960n, b), old, rs, S.Lay{Nil{}, Nil{}}}), h: S.Holds(m, S.Lay{Nil{}, Nil{}}, shown, z0, w)) -> S.Holds(Td2.Mem(m, b, x, z), S.Lay{Nil{}, Nil{}}, shown, z0, w):
  +s = {S.Space{start, lim, Nat.add(960n, b), old, rs, S.Lay{Nil{}, Nil{}}} : S.Space}
  +w1 = {Nt.Wd.num{x} : Nt.Wd}
  +w2 = {Nt.Wd.num{z} : Nt.Wd}
  H.keep(m, S.Lay{Nil{}, Nil{}}, shown, Et.Mem(m, b, w1, w2), S.Lay{Nil{}, Nil{}}, shown, z0, w, Wa.keeps(Tune.layout(), m, shown, notes, ss, l, s, of, fine, Et.Puts(b, w1, w2), Et.area(start, lim, b, old, rs, S.Lay{Nil{}, Nil{}}, w1, w2)), Et.grows(m, b, w1, w2, hb), h)

def got.shown(+n: Lr.Nums, +ms: Lw.Marks(), +i: Nat, +p: U32, +c: U32, +mm: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: List<&2, S.Lane>, +next: Nt.Wd, +u: Mm.Buffers, +x: Nat, +z: Nat, +f: Fl.Frame, +fs: S.Frames(), +w: Nt.Wd, k: E.Has(n, ms, 1n+i, Ef.Got(mm, shown, xs, ys, ss, i, En.Place(i, p, c), Room(i, p, c, next), x, z), Room(i, p, c, next), u),
  h: S.Holds(mm, S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(Con{f, fs}), w)) -> E.Shown(Ef.Got(mm, shown, xs, ys, ss, i, En.Place(i, p, c), Room(i, p, c, next), x, z), f, fs, w):
  ((fi, (of, _)), _) = k
  +y = Tune.layout()
  +b = En.Place(i, p, c)
  +old = Cl.Piece.old(y, Eb0.Nurs(), b)
  +lim = Nat.sub(old, Rt.Layout.spare(y))
  shown.new(mm, shown, Ap.app(xs, ys), P.Lanes.put(ss, 1n+i, Room(i, p, c, next)), 1n+i, Cl.Piece.base(y, b), lim, Ef.Head(b), old, Shw.Regs.empty(Eb0.Slack(), Cl.Piece.base(y, b), lim, old, Nat.add(En.Words(c), b), next), x, z, Re.Frames.tree(Con{f, fs}), w, K.le.add(64n, b), fi, of, h)

def Newly(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +i: Nat, +p: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: Xs(), +v: Mm.Buffers, +mm: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: List<&2, S.Lane>, +next: Nt.Wd, +e: U32, +w: Nt.Wd, +at: U32) -> Type:
  Sigma<&2, &1, Nat, x => Sigma<&2, &1, Nat, z =>
    Gc.And(Ec.Numbers(Td2.Mem(mm, Ef.Head(En.Place(i, p, c)), x, z), Room(i, p, c, next)), E.Has(n, ms, 1n+i, Ef.Got(mm, shown, xs, ys, ss, i, En.Place(i, p, c), Room(i, p, c, next), x, z), Room(i, p, c, next), Fresh(i, p, c, two, e, E.Named(v, two, id)))) &
      Lx.Goal(n, ms, two, top, id, o, fs, vs, v, Ef.Got(mm, shown, xs, ys, ss, i, En.Place(i, p, c), Room(i, p, c, next), x, z), Room(i, p, c, next), Fresh(i, p, c, two, e, E.Named(v, two, id)), w, at)>>

def new.of(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +i: Nat, +p: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: Xs(), +v: Mm.Buffers, +mm: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: List<&2, S.Lane>, +next: Nt.Wd, +e: U32, +l: U32, +h: U32, +w: Nt.Wd, +at: U32, +t: Top(two, top), +sz: Eb0.Sized(v, two), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +of: Offered(n, vs, v, two, id, o, l, h, w, at),
  +sh: S.Holds(mm, S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(Con{S.Offer.frame(o), fs}), w), +ow: Gc.And(Eb0.Sized(Fresh(i, p, c, two, e, E.Named(v, two, id)), two), S.Link.is(Fresh(i, p, c, two, e, E.Named(v, two, id)), two, G.At.own(), S.Bytes(id))), k: Eb0.Newly(n, ms, i, p, c, mm, shown, xs, ys, ss, next, E.Named.vars(vs, l, h), E.Named(v, two, id), two, e)) -> Newly(n, ms, two, top, i, p, c, id, o, fs, vs, v, mm, shown, xs, ys, ss, next, e, w, at):
  (+ran, (+x, (+z, (+nu, +has)))) = k
  +u1 = Fresh(i, p, c, two, e, E.Named(v, two, id))
  +c1 = Ef.Got(mm, shown, xs, ys, ss, i, En.Place(i, p, c), Room(i, p, c, next), x, z)
  (x, (z, ((nu, has), goal(n, ms, two, top, 1n+i, id, o, fs, vs, v, c1, Room(i, p, c, next), Cd.Low8(Nat.add(Nat.add(Eb0.Nurs(), Rt.Layout.start(Tune.layout())), En.Place(i, p, c))), u1, l, h, w, at, t, sz, K.p2.fst(Eb0.Sized(u1, two), S.Link.is(u1, two, G.At.own(), S.Bytes(id)), ow), hr, of, ran, K.p2.snd(Eb0.Sized(u1, two), S.Link.is(u1, two, G.At.own(), S.Bytes(id)), ow), has,
    got.shown(n, ms, i, p, c, mm, shown, xs, ys, ss, next, u1, x, z, S.Offer.frame(o), fs, w, has, sh)))))

# LEMMA: Enter for a lane 1 + i in its first work of the epoch e
def new(+n: Lr.Nums, +ms: Lw.Marks(), +i: Nat, +p: U32, +c: U32, +mm: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: List<&2, S.Lane>, +next: Nt.Wd, +vs: Xs(), +v: Mm.Buffers, +two: Nat, +top: Nat, +me: U32, +e: U32, +m: U32, +q: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: U32, +h: U32, +w: Nt.Wd, +at: U32,
  +t: Top(two, top), +sz: Eb0.Sized(v, two), +hc: Mn.Class(c), +nz: {U32.is_ne(me, 0) == True{} : Bool}, +r: Le.Room(vs), +kn: Le.Has.all(Mine(i, p, c, two, me), vs), +hd: S.Link.is(v, two, G.At.made(), m), +lt: {U32.is_lt(m, U32.inc(e)) == True{} : Bool}, +hep: S.Link.is(v, two, G.At.epoch(), e), +bk: Fc.Blank(n, v, next), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q),
  +le: Td2.Long(Ef.Head(En.Place(i, p, c)), q), +fine: S.Cells.fine(Tune.layout(), S.Cells{mm, shown, Ap.app(xs, Con{N.Piece.spot(i, p, c), ys}), ss}), +wo: Lw.Words(mm, n, ms, v, 1, 0n), +g: Gc.Le(Nat.add(8n, Nat.add(N.Piece.pages(c), En.Page(i, p, c))), N.Pages.most()), +of: Offered(n, vs, v, two, id, o, l, h, w, at), +sh: S.Holds(mm, S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(Con{S.Offer.frame(o), fs}), w)) ->
  Newly(n, ms, two, top, i, p, c, id, o, fs, vs, v, mm, shown, xs, ys, ss, next, e, w, at):
  +v0 = E.Named(v, two, id)
  +us = E.Named.vars(vs, l, h)
  +kz = {named.vars(vs, l, h, i, p, c, two, me, r, kn) : Le.Has.all(Mine(i, p, c, two, me), us)}
  +s1 = named.sized(v, two, id, sz)
  +pg1 = {Equal.trans(Maybe<&2, U32>, W.Size(v0, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, named.size(v, two, id, 1, sz), pg) : Wa.Pages(v0, q)}
  new.of(n, ms, two, top, i, p, c, id, o, fs, vs, v, mm, shown, xs, ys, ss, next, e, l, h, w, at, t, sz, rel.of(vs, i, p, c, two, me, kn), of, sh, fresh.own(i, p, c, two, e, v0, S.Bytes(id), q, s1, fq, pg1, le, named.own(v, two, id, sz)),
    Eb0.new(n, ms, i, p, c, mm, shown, xs, ys, ss, next, us, v0, two, me, e, m, q, s1, hc, me.of(us, i, p, c, two, me, kz), nz, named.room(vs, l, h, r), piece.of(us, i, p, c, two, me, kz), link(v, two, id, G.At.made(), m, sz, {==}, hd), lt, link(v, two, id, G.At.epoch(), e, sz, {==}, hep), named.blank(n, v, next, two, id, sz, bk), fq, pg1, le, fine, named.words(mm, n, ms, v, two, id, sz, wo), g))

# The saved links after Show, as Show wants them
# ==============================================
#
# LEMMA turn of ./lanes_shows_turn.bend takes the links that stood before (w) in the form of stores, and the join and the first open entry with the values that are saved. The lemmas here give them from the words of the state (Task.words of ./lanes_now.bend) and from what the save holds (./lanes_more_saves.bend). xs2, m2: the variables and the memory at the end.

import Base
import ../../Machine/group.bend as G
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_shows_lists.bend as Ls
import ./lanes_shows_turn.bend as Lst
import ./lanes_more_count.bend as Mco
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_more_late.bend as Mla
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_marks.bend as Mma
import ./lanes_now.bend as N
import ./lanes_note_run.bend as Nrx
import ./lanes_shows_own.bend as Ow
import ../../Machine/proofs/park_words.bend as Pw
import ./lanes_records_links.bend as Rl
import ./lanes_state.bend as S
import ../../Machine/proofs/group.bend as Sl
import ./lanes_saves_on.bend as So
import ./lanes_save_plain.bend as Spl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ./lanes_steps.bend as T
import ./lanes_shows_task.bend as Ta

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Lk(+two: Nat) -> Nat:
  Sl.Slice.links(two)

# LEMMA
def owns(own: Maybe<&2, S.Own>, +w: Bs(), +two: Nat, h: S.Own.at(own, w, two)) -> Ow.Owns(own, Nil{}, w, Lk(two)):
  match own h:
    case None{} _:
      Unit{}
    case Some{S.Own{+id, _, _}} h:
      h

# LEMMA
def offers(es: List<&2, S.Entry>, +w: Bs(), +two: Nat, +i: U32, h: S.Offers.at(es, w, two, i)) -> Rl.Offers(es, Nil{}, w, Lk(two), i):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, rest} Tuple{a, b}:
      (a, offers(rest, w, two, U32.add(i, 2), b))
    case Con{S.Entry{+id, _, p, _}, rest} Tuple{a, b}:
      (a, offers(rest, w, two, U32.add(i, 2), b))

# the count that is saved, when nothing is open behind it
def full(+two: Nat, +xs2: Vs(), +m2: Bs(), +c: Nat, +k: Nat, +f: {T.D(xs2, G.Fc()) == Gr.U(k) : U32}, +r: {T.D(xs2, G.Ripe()) == Gr.U(c) : U32}, +e: {Gr.U(c) == Gr.U(k) : U32}) -> {Gr.U(c) == So.Fc.on(two, xs2, m2) : U32}:
  +q = {Equal.trans(U32, T.D(xs2, G.Fc()), Gr.U(k), T.D(xs2, G.Ripe()), f, Equal.trans(U32, Gr.U(k), Gr.U(c), T.D(xs2, G.Ripe()), Equal.sym(U32, Gr.U(c), Gr.U(k), e), Equal.sym(U32, T.D(xs2, G.Ripe()), Gr.U(c), r))) : {T.D(xs2, G.Fc()) == T.D(xs2, G.Ripe()) : U32}}
  Equal.trans(U32, Gr.U(c), T.D(xs2, G.Fc()), So.Fc.on(two, xs2, m2), Equal.trans(U32, Gr.U(c), Gr.U(k), T.D(xs2, G.Fc()), e, Equal.sym(U32, T.D(xs2, G.Fc()), Gr.U(k), f)), Equal.sym(U32, So.Fc.on(two, xs2, m2), T.D(xs2, G.Fc()), Mco.on(two, xs2, m2, q)))

# LEMMA
def joins(+two: Nat, +xs2: Vs(), +m2: Bs(), +w: Bs(), +c: Nat, +k: Nat, +join: U32, +e: Ssp.Call, +own: Bool, +fs: Ls.Frs(), +f: {T.D(xs2, G.Fc()) == Gr.U(k) : U32}, +r: {T.D(xs2, G.Ripe()) == Gr.U(c) : U32}, +l20: S.Link.is(w, two, 20, Gr.U(c)), +l21: S.Link.is(w, two, 21, join), +l44: S.Link.is(w, two, 44, Gr.U(k)),
  h: N.Join.now(w, two, e, own, fs)) -> Lst.Joins(join, Gr.U(c), So.Fc.on(two, xs2, m2), e, own, fs):
  match h:
    case Inl{Tuple{+j, Tuple{Tuple{+x, Tuple{+a, Tuple{+b, +p}}}, +n}}}:
      +cx = {Mco.some(S.Link(w, two, 20), Gr.U(c), x, l20, a) : {Gr.U(c) == x : U32}}
      +xk = {Mco.some(S.Link(w, two, 44), x, Gr.U(k), b, l44) : {x == Gr.U(k) : U32}}
      Inl{(Mco.some(S.Link(w, two, 21), join, 1, l21, j), ((full(two, xs2, m2, c, k, f, r, Equal.trans(U32, Gr.U(c), x, Gr.U(k), cx, xk)), (%Equal.sym(U32, Gr.U(c), x, cx) : S.Yes(U32.is_lt(0, _)); p)), n))}
    case Inr{Tuple{+j, Tuple{+o, +n}}}:
      Inr{(Mco.some(S.Link(w, two, 21), join, 0, l21, j), (o, n))}

def over(+two: Nat, +xs2: Vs(), +m2: Bs(), +c: U32, +k: U32, +f: {T.D(xs2, G.Fc()) == k : U32}, +r: {T.D(xs2, G.Ripe()) == c : U32}) -> {Bool.and(Bool.and(U32.is_lt(k, c), U32.is_lt(k, 8)), U32.is_eq(So.Rec(two, xs2, m2), 0)) == So.Over(two, xs2, m2) : Bool}:
  %f : {Bool.and(Bool.and(U32.is_lt(_, c), U32.is_lt(_, 8)), U32.is_eq(So.Rec(two, xs2, m2), 0)) == So.Over(two, xs2, m2) : Bool}
  %r : {Bool.and(Bool.and(U32.is_lt(T.D(xs2, G.Fc()), _), U32.is_lt(T.D(xs2, G.Fc()), 8)), U32.is_eq(So.Rec(two, xs2, m2), 0)) == So.Over(two, xs2, m2) : Bool}
  {==}

def rec(+two: Nat, +xs2: Vs(), +m2: Bs(), +k: U32, +f: {T.D(xs2, G.Fc()) == k : U32}) -> {So.Rec(two, xs2, m2) == Pw.Val(Me.Read(m2, 0, So.At.rec(two, k))) : U32}:
  Equal.cong(U32, U32, z => Pw.Val(Me.Read(m2, 0, So.At.rec(two, z))), T.D(xs2, G.Fc()), k, f)

# LEMMA
def marks(+two: Nat, +xs2: Vs(), +m2: Bs(), +w: Bs(), +o: Nat, +es: Mma.Es(), +xs: Rl.News(), +zs: Ta.Noteds(), +a: Nat, +nz: {U32.is_eq(S.Bytes(a), 0) == False{} : Bool}, +f: {T.D(xs2, G.Fc()) == Gr.U(Nat.add(o, Ta.Len(es))) : U32}, +r: {T.D(xs2, G.Ripe()) == Gr.U(Nat.add(Nat.add(o, Ta.Len(es)), Ta.Lens(Ta.All(xs, zs)))) : U32},
  +l44: S.Link.is(w, two, 44, Gr.U(Nat.add(o, Ta.Len(es)))), +h: N.Entries.count(w, two, o, es), +fu: Ta.Full(Nat.add(Nat.add(o, Ta.Len(es)), Rl.Count(Rl.Ones(xs))), zs), +fi: Mma.First(xs, a, Pw.Val(Me.Read(m2, 0, So.At.rec(two, Gr.U(Nat.add(o, Ta.Len(es)))))))) -> Ta.Marks(o, Ta.Es(es, xs, a), So.Fc.on(two, xs2, m2)):
  +k = {Gr.U(Nat.add(o, Ta.Len(es))) : U32}
  +b = {So.Over(two, xs2, m2) : Bool}
  +fj = {(%Equal.sym(U32, So.Rec(two, xs2, m2), Pw.Val(Me.Read(m2, 0, So.At.rec(two, k))), rec(two, xs2, m2, k, f)) : Mma.First(xs, a, _); fi) : Mma.First(xs, a, So.Rec(two, xs2, m2))}
  %Equal.sym(U32, T.D(xs2, G.Fc()), k, f) : Ta.Marks(o, Ta.Es(es, xs, a), Spl.Fc.now(b, _))
  Mma.marks(b, w, two, o, es, xs, zs, a, So.Rec(two, xs2, m2), nz, l44, h, fu, fj, over(two, xs2, m2, Gr.U(Nat.add(Nat.add(o, Ta.Len(es)), Ta.Lens(Ta.All(xs, zs)))), k, f, r))

# LEMMA. x: the word of the lane that says for how many of its entries somebody waits
def ready(+x: U32, +y: U32, +ws: Vs(), +c: Nat, +fc: U32, +ri: U32, +rd: U32, +o: Nat, +es: Mma.Es(), +said: List<&2, Nat>, +e: {x == U32.and(rd, Nrx.Mask(Gr.U(c))) : U32}, +ey: {y == T.D(ws, G.Ready()) : U32}, h: N.Ready.now(y, o, es, said), +a: Mla.Late(ws, c, fc, ri, rd)) -> N.Ready.now(x, o, es, said):
  %Equal.sym(U32, x, U32.and(rd, Nrx.Mask(Gr.U(c))), e) : N.Ready.now(_, o, es, said)
  Mco.ready.late(ws, c, fc, ri, rd, o, es, said, (%ey : N.Ready.now(_, o, es, said); h), a)

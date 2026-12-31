# The last entry of a lane that comes to the call beside
# ======================================================
#
# gets.law (./lanes_beside_gets.bend) and alone.law (./lanes_beside_alone.bend) read of the lane only what Reads says: how many entries there are, the number of the last record in the slice, its phase (any that is not 0 and not
# 3), and that something is watched for it. Two states say Reads: the lane that comes there the first time (J.Tracks: phase 1, of.tracks), and the lane that comes back to its place (Waiting of ./lanes_waiting.bend: phase 5,
# of.waiting).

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
import ./lanes_note_run.bend as Nr
import ../../Machine/impl.bend as Ma
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_jumps_proof.bend as Jp
import ./lanes_note_law.bend as Nl
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_popped.bend as Pd
import ../../Machine/proofs/words_board.bend as Wb
import ./lanes_beside.bend as Be
import ./lanes_pop_last.bend as Pl
import ./lanes_pop.bend as Po
import ./lanes_told.bend as Td
import ./lanes_topped.bend as Td2
import ./lanes_atop.bend as At
import ./lanes_now.bend as Nw
import ./lanes_waiting.bend as Wt

# The last entry is one that another lane has
# -------------------------------------------

def Given(+id: Nat, +o: S.Offer, +fs: S.Frames()) -> S.Entry:
  S.Entry{id, o, S.Phase.given{}, fs}

# such an entry is before the first open one
def wait.given(xs: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), h: Nw.Entries.wait(List.append(&2, S.Entry, xs, [Given(id, o, fs)]))) -> Empty:
  match xs h:
    case Nil{} h0:
      h0
    case Con{S.Entry{_, _, S.Phase.open{}, _}, +rest} h0:
      wait.given(rest, id, o, fs, h0)
    case Con{S.Entry{_, _, S.Phase.given{}, _}, _} h0:
      h0
    case Con{S.Entry{_, _, S.Phase.self{_}, _}, _} h0:
      h0
    case Con{S.Entry.closed{_, _}, +rest} h0:
      wait.given(rest, id, o, fs, h0)

def Final(es: List<&2, S.Entry>) -> Maybe<&2, S.Entry>:
  match es:
    case Nil{}:
      None{}
    case Con{+a, Nil{}}:
      Some{a}
    case Con{_, Con{+b, +rest}}:
      Final(Con{b, rest})

def final.more(+a: S.Entry, xs: List<&2, S.Entry>, +e: S.Entry) -> {Final(Con{a, List.append(&2, S.Entry, xs, [e])}) == Final(List.append(&2, S.Entry, xs, [e])) : Maybe<&2, S.Entry>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def final(xs: List<&2, S.Entry>, +e: S.Entry) -> {Final(List.append(&2, S.Entry, xs, [e])) == Some{e} : Maybe<&2, S.Entry>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.trans(Maybe<&2, S.Entry>, Final(Con{a, List.append(&2, S.Entry, rest, [e])}), Final(List.append(&2, S.Entry, rest, [e])), Some{e}, final.more(a, rest, e), final(rest, e))

def split.snoc(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +k: Nat, +ds: List<&2, S.Entry>, +os: List<&2, S.Entry>, h: Pd.Snoc.offers(os), +q: {List.append(&2, S.Entry, as, [Given(id, o, fs)]) == List.append(&2, S.Entry, ds, os) : List<&2, S.Entry>}, wa: Nw.Entries.wait(os)) -> {k == 1n+J.Offered(own, as) : Nat}:
  (+ot, (+e1, +g)) = h
  +e = Given(id, o, fs)
  +same = {K.some.inj(S.Entry, e1, e, Equal.trans(Maybe<&2, S.Entry>, Some{e1}, Final(List.append(&2, S.Entry, List.append(&2, S.Entry, ds, ot), [e1])), Some{e}, Equal.sym(Maybe<&2, S.Entry>, Final(List.append(&2, S.Entry, List.append(&2, S.Entry, ds, ot), [e1])), Some{e1}, final(List.append(&2, S.Entry, ds, ot), e1)),
    (%Pd.app.assoc(ds, ot, [e1]) : {Final(_) == Some{e} : Maybe<&2, S.Entry>}; %g : {Final(List.append(&2, S.Entry, ds, _)) == Some{e} : Maybe<&2, S.Entry>}; %q : {Final(_) == Some{e} : Maybe<&2, S.Entry>}; final(as, e)))) : {e1 == e : S.Entry}}
  Empty.absurd({k == 1n+J.Offered(own, as) : Nat}, wait.given(ot, id, o, fs, (%same : Nw.Entries.wait(List.append(&2, S.Entry, ot, [_])); %g : Nw.Entries.wait(_); wa)))

def split.of(os: List<&2, S.Entry>, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +k: Nat, +ds: List<&2, S.Entry>, +q: {List.append(&2, S.Entry, as, [Given(id, o, fs)]) == List.append(&2, S.Entry, ds, os) : List<&2, S.Entry>}, wa: Nw.Entries.wait(os), +f: {k == Nat.add(S.Own.count(own), List.length(&2, S.Entry, ds)) : Nat}) -> {k == 1n+J.Offered(own, as) : Nat}:
  match os q wa:
    case Nil{} +q _:
      Equal.trans(Nat, k, Nat.add(S.Own.count(own), List.length(&2, S.Entry, ds)), 1n+J.Offered(own, as), f,
        (%Pd.app.nil(ds) : {Nat.add(S.Own.count(own), List.length(&2, S.Entry, _)) == 1n+J.Offered(own, as) : Nat}; %q : {Nat.add(S.Own.count(own), List.length(&2, S.Entry, _)) == 1n+J.Offered(own, as) : Nat}; Pd.offered.snoc(own, as, Given(id, o, fs))))
    case Con{+x, +rest} +q wa:
      split.snoc(own, as, id, o, fs, k, ds, Con{x, rest}, Pd.snoc.offers(rest, x), q, wa)

# LEMMA: so all entries count as offers
def split.given(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +k: Nat, h: J.Split(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), k)) -> {k == 1n+J.Offered(own, as) : Nat}:
  (+ds, (+os, (+q, (_, (wa, +f))))) = h
  split.of(os, own, as, id, o, fs, k, ds, q, wa, f)

# its phase in the slice is 1
def phase.more(+rest: List<&2, S.Entry>, +v: Mm.Buffers, +two: Nat, +i: Nat, h: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(Nat.add(1n+i, List.length(&2, S.Entry, rest))))), 1)) -> S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(Nat.add(i, 1n+List.length(&2, S.Entry, rest))))), 1):
  %Equal.sym(Nat, Nat.add(i, 1n+List.length(&2, S.Entry, rest)), 1n+Nat.add(i, List.length(&2, S.Entry, rest)), K.add.succ(i, List.length(&2, S.Entry, rest))) : S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(_))), 1)
  h

def phase.at(as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +v: Mm.Buffers, +two: Nat, +i: Nat, h: S.Offers.at(List.append(&2, S.Entry, as, [Given(id, o, fs)]), v, two, Pd.At64(i))) -> S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(Nat.add(i, List.length(&2, S.Entry, as))))), 1):
  match as h:
    case Nil{} Tuple{Tuple{_, x}, _}:
      %At.word.first(i) : S.Link.is(v, two, _, 1)
      x
    case Con{S.Entry.closed{_, _}, +rest} Tuple{_, more}:
      phase.more(rest, v, two, i, phase.at(rest, id, o, fs, v, two, 1n+i, (%At.word.next(i) : S.Offers.at(List.append(&2, S.Entry, rest, [Given(id, o, fs)]), v, two, _); more)))
    case Con{S.Entry{_, _, _, _}, +rest} Tuple{_, more}:
      phase.more(rest, v, two, i, phase.at(rest, id, o, fs, v, two, 1n+i, (%At.word.next(i) : S.Offers.at(List.append(&2, S.Entry, rest, [Given(id, o, fs)]), v, two, _); more)))

# and in the variable
def phase.last(+a: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +s: S.Space, +e1: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(a))), 1), h: J.Last(1n+a, 1n+a, vs, v, two, s)) -> S.Vars.has(vs, G.Phase(), 1):
  match h:
    case Tuple{+w, Tuple{_, Tuple{_, Inl{Tuple{_, Tuple{+f, Tuple{+x, +g}}}}}}}:
      %K.some.inj(U32, f, 1, Equal.trans(Maybe<&2, U32>, Some{f}, S.Link(v, two, Gr.U(Nat.add(65n, Nat.double(a)))), Some{1}, Equal.sym(Maybe<&2, U32>, S.Link(v, two, Gr.U(Nat.add(65n, Nat.double(a)))), Some{f}, x), e1)) : S.Vars.has(vs, G.Phase(), _)
      g
    case Tuple{+w, Tuple{_, Tuple{_, Inr{Tuple{+e, _}}}}}:
      K.ft(S.Vars.has(vs, G.Phase(), 1), Equal.trans(Bool, True{}, Nat.is_eq(a, a), False{}, Equal.sym(Bool, Nat.is_eq(a, a), True{}, Pd.is.same(a)), e))

def phase.of(+c: Nat, +a: Nat, +k: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +s: S.Space, +ec: {c == 1n+a : Nat}, +ek: {k == 1n+a : Nat}, +e1: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(a))), 1), h: J.Last(c, k, vs, v, two, s)) -> S.Vars.has(vs, G.Phase(), 1):
  phase.last(a, vs, v, two, s, e1, (%ec : J.Last(_, 1n+a, vs, v, two, s); %ek : J.Last(c, _, vs, v, two, s); h))

# What the jump reads
# -------------------

# own, as: the task without its last entry; id: the record of the last one
def Reads(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, c: S.Cells, +s: S.Space) -> Data:
  match c:
    case S.Cells{+m, +shown, _, _}:
      +a = J.Offered(own, as)
      Hp.Ex(U32, ph => Hp.Ex(S.Frames(), gs => Hp.Ex(Nat, x => Gc.And(
        Gc.And(S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Gc.And(S.Vars.has(vs, G.On(), 1), Gc.And(S.Vars.has(vs, G.Ent(), Gr.U(1n+a)), Gc.And(S.Vars.has(vs, G.Fc(), Gr.U(1n+a)), Gc.And(S.Vars.has(vs, G.Ripe(), Gr.U(x)), J.Ripe.is(1n+a, 1n+a, x)))))),
        Gc.And(Gc.And(S.Vars.has(vs, G.Phase(), ph), Gc.And(S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(a))), ph), Gc.And({U32.is_eq(ph, 3) == False{} : Bool}, {U32.is_ne(ph, 0) == True{} : Bool}))),
          Gc.And(Gc.And(J.Split(own, as, J.Count(own, as, Nil{})), Gc.And(S.Own.at(own, v, two), Gc.And(S.Offers.at(as, v, two, Pd.At64(S.Own.count(own))), S.Link.is(v, two, Pd.At64(a), S.Bytes(id))))),
            Gc.And(S.Watched.at(List.append(&2, S.Frames(), Nl.Watched(own, as, Nil{}), [gs]), m, S.Space.lay(s), shown, S.Space.watch(s, 0n)), Gc.And(S.Space.at(n, v, s), Lw.Words(m, n, ms, v, 1, 0n)))))))))

def too.many(-A: Data, +d: Nat, h: Gc.Le(1n+d, d)) -> A:
  K.ft(A, Equal.trans(Bool, True{}, Nat.is_eq(d, d), False{}, Equal.sym(Bool, Nat.is_eq(d, d), True{}, Pd.is.same(d)), Wa.ne.above(d, d, h)))

# the split of what is left
def split.left(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +k: Nat, +ek: {k == 1n+J.Offered(own, as) : Nat}, h: Pd.Splits(own, as, k)) -> J.Split(own, as, J.Count(own, as, Nil{})):
  match h:
    case Inl{+sp}:
      too.many(J.Split(own, as, J.Count(own, as, Nil{})), J.Offered(own, as), (%ek : Gc.Le(_, J.Offered(own, as)); At.split.le(own, as, k, sp)))
    case Inr{Tuple{_, sp}}:
      %Equal.sym(Nat, J.Count(own, as, Nil{}), J.Offered(own, as), K.add.zero(J.Offered(own, as))) : J.Split(own, as, _)
      sp

# LEMMA
def of.tracks(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space, tr: J.Tracks(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{}, False{}, True{}, vs, v, n, ms, two, cs, s)) -> Reads(own, as, id, vs, v, n, ms, two, cs, s):
  match cs tr:
    case S.Cells{+m, +shown, _, _} Tuple{+k, Tuple{Tuple{hr, Tuple{ho, Tuple{he, Tuple{Tuple{+sp, Tuple{hf, Tuple{+x, Tuple{hx, ris}}}}, _}}}}, Tuple{la, Tuple{hown, Tuple{+hoff, Tuple{hwa, Tuple{hsp, hwo}}}}}}}:
      +a = J.Offered(own, as)
      +e = Given(id, o, fs)
      +es = {List.append(&2, S.Entry, as, [e]) : List<&2, S.Entry>}
      +ea = {Pd.offered.snoc(own, as, e) : {J.Offered(own, es) == 1n+a : Nat}}
      +ec = {Equal.trans(Nat, J.Count(own, es, Nil{}), J.Offered(own, es), 1n+a, K.add.zero(J.Offered(own, es)), ea) : {J.Count(own, es, Nil{}) == 1n+a : Nat}}
      +ek = split.given(own, as, id, o, fs, k, sp)
      +l65 = phase.at(as, id, o, fs, v, two, S.Own.count(own), hoff)
      +lo = Pd.last.offer(as, e, v, two, S.Own.count(own), hoff)
      (1, (S.Entry.watch(e), (x, (
        (hr, (ho, ((%ec : S.Vars.has(vs, G.Ent(), Gr.U(_)); he), ((%ek : S.Vars.has(vs, G.Fc(), Gr.U(_)); hf), (hx, (%ec : J.Ripe.is(1n+a, _, x); %ea : J.Ripe.is(_, J.Count(own, es, Nil{}), x); ris)))))),
        ((phase.of(J.Count(own, es, Nil{}), a, k, vs, v, two, s, ec, ek, l65, la), (l65, ({==}, {==}))),
          ((split.left(own, as, k, ek, Pd.splits(own, as, e, k, sp)), (hown, (Wa.fst(S.Offers.at(as, v, two, Pd.At64(S.Own.count(own))), S.Link.is(v, two, Pd.At64(a), S.Bytes(id)), lo), Wa.snd(S.Offers.at(as, v, two, Pd.At64(S.Own.count(own))), S.Link.is(v, two, Pd.At64(a), S.Bytes(id)), lo)))),
            ((%Pd.watched.snoc(own, as, e) : S.Watched.at(_, m, S.Space.lay(s), shown, S.Space.watch(s, 0n)); hwa), (hsp, hwo))))))))

# LEMMA
def of.waiting(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space, h: Wt.Waiting(own, as, id, gs, vs, v, n, ms, two, cs, s)) -> Reads(own, as, id, vs, v, n, ms, two, cs, s):
  match cs h:
    case S.Cells{+m, +shown, _, _} Tuple{Tuple{Tuple{hr, ho}, Tuple{he, Tuple{hf, Tuple{hx, _}}}}, Tuple{Tuple{_, Tuple{_, Tuple{_, hp}}}, Tuple{Tuple{Tuple{_, op}, Tuple{hown, Tuple{hoff, Tuple{l64, l65}}}}, Tuple{_, Tuple{hwt, Tuple{hsp, hwo}}}}}}:
      +a = J.Offered(own, as)
      (5, (gs, (1n+a, (
        (hr, (ho, (he, (hf, (hx, Inl{{==}}))))),
        ((hp, (l65, ({==}, {==}))),
          (((as, (Nil{}, (Equal.sym(List<&2, S.Entry>, List.append(&2, S.Entry, as, Nil{}), as, Pd.app.nil(as)), (op, (Unit{}, K.add.zero(a)))))), (hown, (hoff, l64))),
            ((%Nl.own.app(own, S.Watched.entries(as, Nil{}), gs) : S.Watched.at(_, m, S.Space.lay(s), shown, S.Space.watch(s, 0n)); hwt), (hsp, hwo))))))))

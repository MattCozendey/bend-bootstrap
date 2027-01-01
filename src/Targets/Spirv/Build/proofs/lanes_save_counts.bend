# What a lane saves of its entries
# ================================
#
# LEMMA counts: from the variables of the lane (J.Counted of ./lanes_jumps.bend) to the words that it saves (Entries.count of ./lanes_now.bend), for each save. The save passes over the entry at Fc when it has no record (Skip of ../../Machine/group.bend):
# then this entry is closed, so it does not wait to be offered. counts of ./lanes_start_saved.bend is the case where it passes over none.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/spots_far.bend as Sf
import ../../Link/proofs/rel.bend as Lr
import ./lanes_holds.bend as H
import ./lanes_words.bend as Lw
import ./lanes_state.bend as S
import ./lanes_now.bend as Nw
import ./lanes_pieces.bend as P
import ./lanes_sees.bend as Se
import ./lanes_next_call.bend as Nx
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_control.bend as Co
import ./lanes_shows_words.bend as Sw
import ./lanes_save_plain.bend as Sp
import ./lanes_steps_known.bend as Kn
import ./lanes_save_sees.bend as Sv
import ../../Machine/proofs/writes.bend as W
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_on_view.bend as V
import ./lanes_saves_on.bend as So
import ./lanes_tracks_on.bend as Tk
import ./lanes_start_saved.bend as Ns
import ../../Machine/proofs/park_words.bend as Pw
import ./lanes_end_offers.bend as Eo
import ../../Machine/proofs/operand.bend as O

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# an entry with a record has a place that is not 0
def Ids(es: Es()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{S.Entry.closed{_, _}, rest}:
      Ids(rest)
    case Con{S.Entry{id, _, _, _}, rest}:
      Gc.And({U32.is_eq(S.Bytes(id), 0) == False{} : Bool}, Ids(rest))

def ids.back(ds: Es(), +os: Es(), h: Ids(List.append(&2, S.Entry, ds, os))) -> Ids(os):
  match ds h:
    case Nil{} h:
      h
    case Con{S.Entry.closed{_, _}, +rest} h:
      ids.back(rest, os, h)
    case Con{S.Entry{_, _, _, _}, +rest} Tuple{_, r}:
      ids.back(rest, os, r)

# the words of the entries behind ds
def At(+j: Nat) -> U32:
  Gr.U(Nat.add(64n, Nat.double(j)))

def off.zero(+j: Nat, +es: Es(), +v: Mm.Buffers, +two: Nat, h: S.Offers.at(es, v, two, At(j))) -> S.Offers.at(es, v, two, At(Nat.add(j, 0n))):
  %Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : S.Offers.at(es, v, two, At(_))
  h

def back(ds: Es(), +j: Nat, +os: Es(), +v: Mm.Buffers, +two: Nat, h: S.Offers.at(List.append(&2, S.Entry, ds, os), v, two, At(j))) -> S.Offers.at(os, v, two, At(Nat.add(j, List.length(&2, S.Entry, ds)))):
  match ds h:
    case Nil{} h:
      off.zero(j, os, v, two, h)
    case Con{S.Entry.closed{_, _}, +rest} Tuple{_, r}:
      %Equal.sym(Nat, Nat.add(j, 1n+List.length(&2, S.Entry, rest)), 1n+Nat.add(j, List.length(&2, S.Entry, rest)), K.add.succ(j, List.length(&2, S.Entry, rest))) : S.Offers.at(os, v, two, At(_))
      back(rest, 1n+j, os, v, two, Co.offers.back(List.append(&2, S.Entry, rest, os), j, v, two, r))
    case Con{S.Entry{_, _, _, _}, +rest} Tuple{_, r}:
      %Equal.sym(Nat, Nat.add(j, 1n+List.length(&2, S.Entry, rest)), 1n+Nat.add(j, List.length(&2, S.Entry, rest)), K.add.succ(j, List.length(&2, S.Entry, rest))) : S.Offers.at(os, v, two, At(_))
      back(rest, 1n+j, os, v, two, Co.offers.back(List.append(&2, S.Entry, rest, os), j, v, two, r))

# the word that the save looks at
def left(k: Nat, h: Gc.Le(k, 8n)) -> {U32.add(64, O.Left(Gr.U(k), 1n)) == At(k) : U32}:
  match k h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n _:
      {==}
    case 9n+(+p) h:
      K.ff({U32.add(64, O.Left(Gr.U(9n+p), 1n)) == At(9n+p) : U32}, h)

def rec(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +k: Nat, +x: U32, +k8: Gc.Le(k, 8n), +fc: S.Vars.has(vs, G.Fc(), Gr.U(k)), +l: S.Link.is(v, two, At(k), x)) -> {So.Rec(two, vs, v) == x : U32}:
  %Equal.sym(U32, T.D(vs, G.Fc()), Gr.U(k), Ns.known(vs, G.Fc(), Gr.U(k), fc)) : {Pw.Val(Me.Read(v, 0, So.At.rec(two, _))) == x : U32}
  %Equal.sym(U32, U32.add(64, O.Left(Gr.U(k), 1n)), At(k), left(k, k8)) : {Pw.Val(Me.Read(v, 0, U32.add(Ko.Rel(two), _))) == x : U32}
  Equal.cong(Mu(), U32, m => Pw.Val(m), S.Link(v, two, At(k)), Some{x}, l)

def and.fst(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a h:
    case True{} _:
      {==}
    case False{} h:
      K.ff({False{} == True{} : Bool}, h)

def and.snd(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a h:
    case True{} h:
      h
    case False{} h:
      K.ff({b == True{} : Bool}, h)

# an entry at Fc there is, since Fc is below Ripe and below 8
def none.of(-A: Data, +o: Nat, +c: Nat, +x: Nat, +o8: Gc.Le(o, 8n), h: J.Ripe.is(o, c, x), +z: {Bool.and(U32.is_lt(Gr.U(o), Gr.U(x)), U32.is_lt(Gr.U(o), 8)) == True{} : Bool}) -> A:
  match h:
    case Inl{+e}:
      +fo = {N.fits.le(Nu.n32(), o, 8n, o8, {==}) : Fn.Fits(o)}
      K.ff(A, Equal.trans(Bool, False{}, U32.is_lt(Gr.U(o), Gr.U(x)), True{}, Equal.sym(Bool, U32.is_lt(Gr.U(o), Gr.U(x)), False{}, (%Equal.sym(Nat, x, o, e) : {U32.is_lt(Gr.U(o), Gr.U(_)) == False{} : Bool}; Fn.lt.no(o, o, fo, fo, K.le.refl(o)))), and.fst(U32.is_lt(Gr.U(o), Gr.U(x)), U32.is_lt(Gr.U(o), 8), z)))
    case Inr{Tuple{+e, _}}:
      K.ff(A, Equal.trans(Bool, False{}, U32.is_lt(Gr.U(o), 8), True{}, Equal.sym(Bool, U32.is_lt(Gr.U(o), 8), False{}, (%Equal.sym(Nat, o, 8n, e) : {U32.is_lt(Gr.U(_), 8) == False{} : Bool}; {==})), and.snd(U32.is_lt(Gr.U(o), Gr.U(x)), U32.is_lt(Gr.U(o), 8), z)))

def none.here(-A: Data, +o: Nat, +c: Nat, +x: Nat, +vs: Vs(), +o8: Gc.Le(o, 8n), +fc: S.Vars.has(vs, G.Fc(), Gr.U(o)), +rx: S.Vars.has(vs, G.Ripe(), Gr.U(x)), h: J.Ripe.is(o, c, x), +y: {So.Asks(vs) == True{} : Bool}) -> A:
  +e1 = {Ns.known(vs, G.Fc(), Gr.U(o), fc) : {T.D(vs, G.Fc()) == Gr.U(o) : U32}}
  +e2 = {Ns.known(vs, G.Ripe(), Gr.U(x), rx) : {T.D(vs, G.Ripe()) == Gr.U(x) : U32}}
  +z = {(%e1 : {Bool.and(U32.is_lt(_, Gr.U(x)), U32.is_lt(_, 8)) == True{} : Bool}; (%e2 : {Bool.and(U32.is_lt(T.D(vs, G.Fc()), _), U32.is_lt(T.D(vs, G.Fc()), 8)) == True{} : Bool}; y)) : {Bool.and(U32.is_lt(Gr.U(o), Gr.U(x)), U32.is_lt(Gr.U(o), 8)) == True{} : Bool}}
  none.of(A, o, c, x, o8, h, z)


def inc(k: Nat, h: Gc.Le(k, 8n)) -> {U32.add(Gr.U(k), 1) == Gr.U(1n+k) : U32}:
  match k h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n _:
      {==}
    case 9n+(+p) h:
      K.ff({U32.add(Gr.U(9n+p), 1) == Gr.U(10n+p) : U32}, h)

def snoc(ds: Es(), +e: S.Entry, +rest: Es()) -> {List.append(&2, S.Entry, ds, Con{e, rest}) == List.append(&2, S.Entry, List.append(&2, S.Entry, ds, [e]), rest) : Es()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +ds}:
      Equal.cong(Es(), Es(), xs => Con{d, xs}, List.append(&2, S.Entry, ds, Con{e, rest}), List.append(&2, S.Entry, List.append(&2, S.Entry, ds, [e]), rest), snoc(ds, e, rest))

def snoc.len(ds: Es(), +e: S.Entry) -> {List.length(&2, S.Entry, List.append(&2, S.Entry, ds, [e])) == 1n+List.length(&2, S.Entry, ds) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +ds}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, S.Entry, List.append(&2, S.Entry, ds, [e])), 1n+List.length(&2, S.Entry, ds), snoc.len(ds, e))

def over.fc(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +k: Nat, +k8: Gc.Le(k, 8n), +yes: {So.Over(two, vs, v) == True{} : Bool}, +fc: S.Vars.has(vs, G.Fc(), Gr.U(k))) -> {So.Fc.on(two, vs, v) == Gr.U(1n+k) : U32}:
  Equal.trans(U32, So.Fc.on(two, vs, v), U32.add(T.D(vs, G.Fc()), 1), Gr.U(1n+k), Equal.cong(Bool, U32, b => Sp.Fc.now(b, T.D(vs, G.Fc())), So.Over(two, vs, v), True{}, yes),
    Equal.trans(U32, U32.add(T.D(vs, G.Fc()), 1), U32.add(Gr.U(k), 1), Gr.U(1n+k), Equal.cong(U32, U32, x => U32.add(x, 1), T.D(vs, G.Fc()), Gr.U(k), Ns.known(vs, G.Fc(), Gr.U(k), fc)), inc(k, k8)))

# The save passes over an entry: the first one that waits
def over.at(+own: Maybe<&2, S.Own>, +ds: Es(), os: Es(), +c: Nat, +x: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), +h8: Gc.Le(Nat.add(S.Own.count(own), List.length(&2, S.Entry, List.append(&2, S.Entry, ds, os))), 8n), +cm: Gc.Le(c, 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(c)), +yes: {So.Over(two, vs, v) == True{} : Bool},
  +op: {S.Entries.open(ds) == Nil{} : List<&2, Nat>}, +wt: Nw.Entries.wait(os), +fc: S.Vars.has(vs, G.Fc(), Gr.U(Nat.add(S.Own.count(own), List.length(&2, S.Entry, ds)))), +hx: S.Vars.has(vs, G.Ripe(), Gr.U(x)), +r: J.Ripe.is(Nat.add(S.Own.count(own), List.length(&2, S.Entry, List.append(&2, S.Entry, ds, os))), c, x),
  +k8: Gc.Le(Nat.add(S.Own.count(own), List.length(&2, S.Entry, ds)), 8n), +ids: Ids(os), +at: S.Offers.at(os, v, two, At(Nat.add(S.Own.count(own), List.length(&2, S.Entry, ds))))) -> Nw.Entries.count(Ns.Out(two, vs, v), two, S.Own.count(own), List.append(&2, S.Entry, ds, os)):
  match os h8 wt r ids at:
    case Nil{} +h8 _ +r _ _:
      +o = S.Own.count(own)
      +eq = {(%Equal.sym(Nat, List.length(&2, S.Entry, List.append(&2, S.Entry, ds, Nil{})), Nat.add(List.length(&2, S.Entry, ds), 0n), Tk.len(ds, Nil{})) : {Nat.add(o, _) == Nat.add(o, List.length(&2, S.Entry, ds)) : Nat}; (%Equal.sym(Nat, Nat.add(List.length(&2, S.Entry, ds), 0n), List.length(&2, S.Entry, ds), K.add.zero(List.length(&2, S.Entry, ds))) : {Nat.add(o, _) == Nat.add(o, List.length(&2, S.Entry, ds)) : Nat}; {==})) : {Nat.add(o, List.length(&2, S.Entry, List.append(&2, S.Entry, ds, Nil{}))) == Nat.add(o, List.length(&2, S.Entry, ds)) : Nat}}
      none.here(Nw.Entries.count(Ns.Out(two, vs, v), two, o, List.append(&2, S.Entry, ds, Nil{})), Nat.add(o, List.length(&2, S.Entry, ds)), c, x, vs, k8, fc, hx, (%eq : J.Ripe.is(_, c, x); r), and.fst(So.Asks(vs), U32.is_eq(So.Rec(two, vs, v), 0), yes))
    case Con{S.Entry.closed{+f, +fs}, +rest} +h8 +wt +r _ _:
      +o = S.Own.count(own)
      +e = {S.Entry.closed{f, fs} : S.Entry}
      +all = List.append(&2, S.Entry, ds, Con{e, rest})
      +d2 = List.append(&2, S.Entry, ds, [e])
      +k = Nat.add(o, List.length(&2, S.Entry, ds))
      +w = {Ns.written(two, vs, v, s) : Ns.Six(two, vs, v)}
      +n1 = {Equal.trans(Nat, 1n+k, Nat.add(o, 1n+List.length(&2, S.Entry, ds)), Nat.add(o, List.length(&2, S.Entry, d2)), Equal.sym(Nat, Nat.add(o, 1n+List.length(&2, S.Entry, ds)), 1n+k, K.add.succ(o, List.length(&2, S.Entry, ds))), Equal.cong(Nat, Nat, n => Nat.add(o, n), 1n+List.length(&2, S.Entry, ds), List.length(&2, S.Entry, d2), Equal.sym(Nat, List.length(&2, S.Entry, d2), 1n+List.length(&2, S.Entry, ds), snoc.len(ds, e)))) : {1n+k == Nat.add(o, List.length(&2, S.Entry, d2)) : Nat}}
      +f1 = {over.fc(two, vs, v, k, k8, yes, fc) : {So.Fc.on(two, vs, v) == Gr.U(1n+k) : U32}}
      +l44 = {(%n1 : S.Link.is(Ns.Out(two, vs, v), two, 44, Gr.U(_)); (%f1 : S.Link.is(Ns.Out(two, vs, v), two, 44, _); Ns.six.fc(two, vs, v, w))) : S.Link.is(Ns.Out(two, vs, v), two, 44, Gr.U(Nat.add(o, List.length(&2, S.Entry, d2))))}
      +l45 = {(%Ns.known(vs, G.Ripe(), Gr.U(x), hx) : S.Link.is(Ns.Out(two, vs, v), two, 45, _); Ns.six.ripe(two, vs, v, w)) : S.Link.is(Ns.Out(two, vs, v), two, 45, Gr.U(x))}
      +l20 = {(%Ns.known(vs, G.Ent(), Gr.U(c), he) : S.Link.is(Ns.Out(two, vs, v), two, 20, _); Ns.six.ent(two, vs, v, w)) : S.Link.is(Ns.Out(two, vs, v), two, 20, Gr.U(c))}
      (d2, (rest, (snoc(ds, e, rest), (Eo.open.app(ds, [e], op), (wt, (h8, (l44, (Gr.U(x), (l45, Ns.ripe(Nat.add(o, List.length(&2, S.Entry, all)), c, x, two, Ns.Out(two, vs, v), cm, l20, r))))))))))
    case Con{S.Entry{+id, +of, S.Phase.open{}, +fs}, +rest} _ _ _ Tuple{+nz, _} Tuple{Tuple{+a, _}, _}:
      +k = Nat.add(S.Own.count(own), List.length(&2, S.Entry, ds))
      +rb = {rec(two, vs, v, k, S.Bytes(id), k8, fc, a) : {So.Rec(two, vs, v) == S.Bytes(id) : U32}}
      K.ff(Nw.Entries.count(Ns.Out(two, vs, v), two, S.Own.count(own), List.append(&2, S.Entry, ds, Con{S.Entry{id, of, S.Phase.open{}, fs}, rest})), Equal.trans(Bool, False{}, U32.is_eq(So.Rec(two, vs, v), 0), True{}, (%Equal.sym(U32, So.Rec(two, vs, v), S.Bytes(id), rb) : {False{} == U32.is_eq(_, 0) : Bool}; Equal.sym(Bool, U32.is_eq(S.Bytes(id), 0), False{}, nz)),
        and.snd(So.Asks(vs), U32.is_eq(So.Rec(two, vs, v), 0), yes)))
    case Con{S.Entry{+id, +of, S.Phase.given{}, +fs}, +rest} _ +wt _ _ _:
      Empty.absurd(Nw.Entries.count(Ns.Out(two, vs, v), two, S.Own.count(own), List.append(&2, S.Entry, ds, Con{S.Entry{id, of, S.Phase.given{}, fs}, rest})), wt)
    case Con{S.Entry{+id, +of, S.Phase.self{+r9}, +fs}, +rest} _ +wt _ _ _:
      Empty.absurd(Nw.Entries.count(Ns.Out(two, vs, v), two, S.Own.count(own), List.append(&2, S.Entry, ds, Con{S.Entry{id, of, S.Phase.self{r9}, fs}, rest})), wt)

def over.split(+own: Maybe<&2, S.Own>, +es: Es(), +c: Nat, +k: Nat, +x: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), +h8: Gc.Le(J.Offered(own, es), 8n), +cm: Gc.Le(c, 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(c)), +yes: {So.Over(two, vs, v) == True{} : Bool}, +ids: Ids(es), +at: S.Offers.at(es, v, two, At(S.Own.count(own))), +k8: Gc.Le(k, 8n), +fc: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hx: S.Vars.has(vs, G.Ripe(), Gr.U(x)), +r: J.Ripe.is(J.Offered(own, es), c, x), h: J.Split(own, es, k)) ->
  Nw.Entries.count(Ns.Out(two, vs, v), two, S.Own.count(own), es):
  match h:
    case Tuple{+ds, Tuple{+os, Tuple{+e, Tuple{+op, Tuple{+wt, +kd}}}}}:
      +o = S.Own.count(own)
      +a = List.append(&2, S.Entry, ds, os)
      %Equal.sym(Es(), es, a, e) : Nw.Entries.count(Ns.Out(two, vs, v), two, o, _)
      over.at(own, ds, os, c, x, two, vs, v, s, (%e : Gc.Le(J.Offered(own, _), 8n); h8), cm, he, yes, op, wt, (%kd : S.Vars.has(vs, G.Fc(), Gr.U(_)); fc), hx, (%e : J.Ripe.is(J.Offered(own, _), c, x); r), (%kd : Gc.Le(_, 8n); k8), ids.back(ds, os, (%e : Ids(_); ids)), back(ds, o, os, v, two, (%e : S.Offers.at(_, v, two, At(o)); at)))

def over.yes(+own: Maybe<&2, S.Own>, +es: Es(), +c: Nat, +k: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), +h8: Gc.Le(J.Offered(own, es), 8n), +cm: Gc.Le(c, 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(c)), +yes: {So.Over(two, vs, v) == True{} : Bool}, +ids: Ids(es), +at: S.Offers.at(es, v, two, At(S.Own.count(own))), h: J.Counted(own, es, c, k, vs)) ->
  Nw.Entries.count(Ns.Out(two, vs, v), two, S.Own.count(own), es):
  match h:
    case Tuple{+sp, Tuple{+fc, Tuple{+x, Tuple{+hx, +r}}}}:
      over.split(own, es, c, k, x, two, vs, v, s, h8, cm, he, yes, ids, at, K.le.trans(k, J.Offered(own, es), 8n, Tk.most(own, es, k, sp), h8), fc, hx, r, sp)

def either(b: Bool, +own: Maybe<&2, S.Own>, +es: Es(), +c: Nat, +k: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +eb: {So.Over(two, vs, v) == b : Bool}, +s: So.Sized(two, v), +h8: Gc.Le(J.Offered(own, es), 8n), +cm: Gc.Le(c, 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(c)), +ids: Ids(es), +at: S.Offers.at(es, v, two, At(S.Own.count(own))), +h: J.Counted(own, es, c, k, vs)) ->
  Nw.Entries.count(Ns.Out(two, vs, v), two, S.Own.count(own), es):
  match b eb:
    case True{} +eb:
      over.yes(own, es, c, k, two, vs, v, s, h8, cm, he, eb, ids, at, h)
    case False{} +eb:
      Ns.counts(own, es, c, k, two, vs, v, s, h8, cm, he, eb, h)

# LEMMA. c: how many entries, k: how many of them are offered
def counts(+own: Maybe<&2, S.Own>, +es: Es(), +c: Nat, +k: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), +h8: Gc.Le(J.Offered(own, es), 8n), +cm: Gc.Le(c, 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(c)), +ids: Ids(es), +at: S.Offers.at(es, v, two, At(S.Own.count(own))), +h: J.Counted(own, es, c, k, vs)) ->
  Nw.Entries.count(Ns.Out(two, vs, v), two, S.Own.count(own), es):
  either(So.Over(two, vs, v), own, es, c, k, two, vs, v, {==}, s, h8, cm, he, ids, at, h)

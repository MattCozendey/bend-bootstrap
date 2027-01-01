# The lane saves, and its task is at the start of a call
# ======================================================
#
# For any kind of turn that ends a call: w is what the lane sees after the turn, with the variables ws, and the plain machine is there at the call e (N.Prog.calls). LEMMA start: when the lane saves then, the clause of its task holds
# as Task.start of ./lanes_next_call.bend says it, in the cells Now. What the turn itself shows is J.Tracks, and a few words of the slice (Links) and of the memory (Stands).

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

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# The cells after the turn
# ------------------------

# the memory m, and the space s of the lane l
def Now(+l: Nat, cs: S.Cells, +m: H.Mem(), +s: S.Space) -> S.Cells:
  match cs:
    case S.Cells{_, shown, notes, ss}:
      S.Cells{m, shown, notes, P.Lanes.put(ss, l, s)}

def put.if(b: Bool, +l: Nat, +k: Nat, +s: S.Space, +s0: S.Space, +rest: List<&2, S.Lane>, +e: {Nat.is_eq(k, l) == b : Bool}, h: {S.Spaces.of(P.Lanes.put(rest, l, s), l) == Some{s} : Maybe<&2, S.Space>}, +r: {Nat.is_eq(l, l) == True{} : Bool}) ->
  {S.Spaces.of(Bool.pick(List<&2, S.Lane>, b, Con{S.Lane{l, s}, rest}, Con{S.Lane{k, s0}, P.Lanes.put(rest, l, s)}), l) == Some{s} : Maybe<&2, S.Space>}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, r) : {Bool.pick(Maybe<&2, S.Space>, _, Some{s}, S.Spaces.of(rest, l)) == Some{s} : Maybe<&2, S.Space>}
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(k, l), False{}, e) : {Bool.pick(Maybe<&2, S.Space>, _, Some{s0}, S.Spaces.of(P.Lanes.put(rest, l, s), l)) == Some{s} : Maybe<&2, S.Space>}
      h

def put.of(ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +r: {Nat.is_eq(l, l) == True{} : Bool}) -> {S.Spaces.of(P.Lanes.put(ss, l, s), l) == Some{s} : Maybe<&2, S.Space>}:
  match ss:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, r) : {Bool.pick(Maybe<&2, S.Space>, _, Some{s}, None{}) == Some{s} : Maybe<&2, S.Space>}
      {==}
    case Con{S.Lane{+k, +s0}, +rest}:
      put.if(Nat.is_eq(k, l), l, k, s, s0, rest, {==}, put.of(rest, l, s, r), r)

def eq.refl(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      eq.refl(p)

def now.space(+l: Nat, cs: S.Cells, +m: H.Mem(), +s: S.Space) -> {S.Spaces.of(Nw.Cells.lanes(Now(l, cs, m, s)), l) == Some{s} : Maybe<&2, S.Space>}:
  match cs:
    case S.Cells{_, _, _, +ss}:
      put.of(ss, l, s, eq.refl(l))

# The links that the save leaves
# ------------------------------

# what the lane saved. vs, v: before it
def Out(+two: Nat, +vs: Vs(), +v: Mm.Buffers) -> Mm.Buffers:
  So.Out(two, vs, v)

# the link i has the same value after the save
def Stays(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +i: U32) -> Data:
  {S.Link(Out(two, vs, v), two, i) == S.Link(v, two, i) : Mu()}

# LEMMA
def stays(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +q: Nat, +s: So.Sized(two, v), +l: Gc.Le(1n+q, 128n), o: Sv.Other(Gr.U(q))) -> Stays(two, vs, v, Gr.U(q)):
  Sv.link(So.Lk(two), T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc()), T.D(vs, G.Ripe()), T.D(vs, G.Ent()), T.D(vs, G.Join()), T.D(vs, G.Spec()), So.Fc.on(two, vs, v), T.D(vs, G.Ready()), Nil{}, v, q, So.links.of(two, v, s), l, o, Unit{}, So.there(two, vs, v, s))

def on(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +i: U32, +x: U32, e: Stays(two, vs, v, i), h: S.Link.is(v, two, i, x)) -> S.Link.is(Out(two, vs, v), two, i, x):
  Equal.trans(Mu(), S.Link(Out(two, vs, v), two, i), S.Link(v, two, i), Some{x}, e, h)

# and back
def off(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +i: U32, +x: U32, e: Stays(two, vs, v, i), h: S.Link.is(Out(two, vs, v), two, i, x)) -> S.Link.is(v, two, i, x):
  Equal.trans(Mu(), S.Link(v, two, i), S.Link(Out(two, vs, v), two, i), Some{x}, Equal.sym(Mu(), S.Link(Out(two, vs, v), two, i), S.Link(v, two, i), e), h)

# the two words of an offer
def Entry.stays(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +j: Nat) -> Data:
  Gc.And(Stays(two, vs, v, Gr.U(Nat.add(64n, Nat.double(j)))), Stays(two, vs, v, U32.inc(Gr.U(Nat.add(64n, Nat.double(j))))))

def six(+q: U32, a: {U32.is_eq(G.At.ready(), q) == False{} : Bool}, b: {U32.is_eq(44, q) == False{} : Bool}, c: {U32.is_eq(22, q) == False{} : Bool}, d: {U32.is_eq(21, q) == False{} : Bool}, e: {U32.is_eq(20, q) == False{} : Bool}, f: {U32.is_eq(45, q) == False{} : Bool}) -> Sv.Other(q):
  (a, (b, (c, (d, (e, f)))))

def entry(j: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), +h: Gc.Le(1n+j, 8n)) -> Entry.stays(two, vs, v, j):
  match j:
    case 0n:
      (stays(two, vs, v, 64n, s, {==}, six(64, {==}, {==}, {==}, {==}, {==}, {==})), stays(two, vs, v, 65n, s, {==}, six(65, {==}, {==}, {==}, {==}, {==}, {==})))
    case 1n:
      (stays(two, vs, v, 66n, s, {==}, six(66, {==}, {==}, {==}, {==}, {==}, {==})), stays(two, vs, v, 67n, s, {==}, six(67, {==}, {==}, {==}, {==}, {==}, {==})))
    case 2n:
      (stays(two, vs, v, 68n, s, {==}, six(68, {==}, {==}, {==}, {==}, {==}, {==})), stays(two, vs, v, 69n, s, {==}, six(69, {==}, {==}, {==}, {==}, {==}, {==})))
    case 3n:
      (stays(two, vs, v, 70n, s, {==}, six(70, {==}, {==}, {==}, {==}, {==}, {==})), stays(two, vs, v, 71n, s, {==}, six(71, {==}, {==}, {==}, {==}, {==}, {==})))
    case 4n:
      (stays(two, vs, v, 72n, s, {==}, six(72, {==}, {==}, {==}, {==}, {==}, {==})), stays(two, vs, v, 73n, s, {==}, six(73, {==}, {==}, {==}, {==}, {==}, {==})))
    case 5n:
      (stays(two, vs, v, 74n, s, {==}, six(74, {==}, {==}, {==}, {==}, {==}, {==})), stays(two, vs, v, 75n, s, {==}, six(75, {==}, {==}, {==}, {==}, {==}, {==})))
    case 6n:
      (stays(two, vs, v, 76n, s, {==}, six(76, {==}, {==}, {==}, {==}, {==}, {==})), stays(two, vs, v, 77n, s, {==}, six(77, {==}, {==}, {==}, {==}, {==}, {==})))
    case 7n:
      (stays(two, vs, v, 78n, s, {==}, six(78, {==}, {==}, {==}, {==}, {==}, {==})), stays(two, vs, v, 79n, s, {==}, six(79, {==}, {==}, {==}, {==}, {==}, {==})))
    case 8n+(+p):
      K.ff(Entry.stays(two, vs, v, 8n+p), h)

def offers(es: List<&2, S.Entry>, +j: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), +h: Gc.Le(Nat.add(j, List.length(&2, S.Entry, es)), 8n), a: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(j))))) -> S.Offers.at(es, Out(two, vs, v), two, Gr.U(Nat.add(64n, Nat.double(j)))):
  match es a:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} Tuple{Tuple{a1, a2}, b}:
      +g = {Equal.trans(Bool, Nat.is_le(1n+Nat.add(j, List.length(&2, S.Entry, rest)), 8n), Nat.is_le(Nat.add(j, 1n+List.length(&2, S.Entry, rest)), 8n), True{}, Equal.cong(Nat, Bool, n => Nat.is_le(n, 8n), 1n+Nat.add(j, List.length(&2, S.Entry, rest)), Nat.add(j, 1n+List.length(&2, S.Entry, rest)), Equal.sym(Nat, Nat.add(j, 1n+List.length(&2, S.Entry, rest)), 1n+Nat.add(j, List.length(&2, S.Entry, rest)), K.add.succ(j, List.length(&2, S.Entry, rest)))), h) : Gc.Le(Nat.add(1n+j, List.length(&2, S.Entry, rest)), 8n)}
      +e = {entry(j, two, vs, v, s, K.le.trans(1n+j, Nat.add(1n+j, List.length(&2, S.Entry, rest)), 8n, K.le.add(1n+j, List.length(&2, S.Entry, rest)), g)) : Entry.stays(two, vs, v, j)}
      ((on(two, vs, v, Gr.U(Nat.add(64n, Nat.double(j))), 0, K.p2.fst(Stays(two, vs, v, Gr.U(Nat.add(64n, Nat.double(j)))), Stays(two, vs, v, U32.inc(Gr.U(Nat.add(64n, Nat.double(j))))), e), a1), on(two, vs, v, U32.inc(Gr.U(Nat.add(64n, Nat.double(j)))), 4, K.p2.snd(Stays(two, vs, v, Gr.U(Nat.add(64n, Nat.double(j)))), Stays(two, vs, v, U32.inc(Gr.U(Nat.add(64n, Nat.double(j))))), e), a2)),
        Co.offers.next(rest, j, Out(two, vs, v), two, offers(rest, 1n+j, two, vs, v, s, g, Co.offers.back(rest, j, v, two, b))))
    case Con{S.Entry{+id, _, +p, _}, +rest} Tuple{Tuple{a1, a2}, b}:
      +g = {Equal.trans(Bool, Nat.is_le(1n+Nat.add(j, List.length(&2, S.Entry, rest)), 8n), Nat.is_le(Nat.add(j, 1n+List.length(&2, S.Entry, rest)), 8n), True{}, Equal.cong(Nat, Bool, n => Nat.is_le(n, 8n), 1n+Nat.add(j, List.length(&2, S.Entry, rest)), Nat.add(j, 1n+List.length(&2, S.Entry, rest)), Equal.sym(Nat, Nat.add(j, 1n+List.length(&2, S.Entry, rest)), 1n+Nat.add(j, List.length(&2, S.Entry, rest)), K.add.succ(j, List.length(&2, S.Entry, rest)))), h) : Gc.Le(Nat.add(1n+j, List.length(&2, S.Entry, rest)), 8n)}
      +e = {entry(j, two, vs, v, s, K.le.trans(1n+j, Nat.add(1n+j, List.length(&2, S.Entry, rest)), 8n, K.le.add(1n+j, List.length(&2, S.Entry, rest)), g)) : Entry.stays(two, vs, v, j)}
      ((on(two, vs, v, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id), K.p2.fst(Stays(two, vs, v, Gr.U(Nat.add(64n, Nat.double(j)))), Stays(two, vs, v, U32.inc(Gr.U(Nat.add(64n, Nat.double(j))))), e), a1), on(two, vs, v, U32.inc(Gr.U(Nat.add(64n, Nat.double(j)))), S.Phase.number(p), K.p2.snd(Stays(two, vs, v, Gr.U(Nat.add(64n, Nat.double(j)))), Stays(two, vs, v, U32.inc(Gr.U(Nat.add(64n, Nat.double(j))))), e), a2)),
        Co.offers.next(rest, j, Out(two, vs, v), two, offers(rest, 1n+j, two, vs, v, s, g, Co.offers.back(rest, j, v, two, b))))

def own.at(o: Maybe<&2, S.Own>, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), h: S.Own.at(o, v, two)) -> S.Own.at(o, Out(two, vs, v), two):
  match o h:
    case None{} _:
      Unit{}
    case Some{S.Own{+id, _, _}} Tuple{a, Tuple{b, c}}:
      (on(two, vs, v, 64, S.Bytes(id), stays(two, vs, v, 64n, s, {==}, six(64, {==}, {==}, {==}, {==}, {==}, {==})), a), (on(two, vs, v, 65, 3, stays(two, vs, v, 65n, s, {==}, six(65, {==}, {==}, {==}, {==}, {==}, {==})), b), on(two, vs, v, G.At.own(), S.Bytes(id), stays(two, vs, v, 102n, s, {==}, six(102, {==}, {==}, {==}, {==}, {==}, {==})), c)))

def place(o: Maybe<&2, S.Own>, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), h: Nw.Own.place(o, v, two)) -> Nw.Own.place(o, Out(two, vs, v), two):
  match o h:
    case None{} a:
      on(two, vs, v, G.At.park(), 0, stays(two, vs, v, 119n, s, {==}, six(119, {==}, {==}, {==}, {==}, {==}, {==})), a)
    case Some{_} a:
      on(two, vs, v, G.At.echo(), 0, stays(two, vs, v, 104n, s, {==}, six(104, {==}, {==}, {==}, {==}, {==}, {==})), a)

# The links that it writes
# ------------------------

def Six(+two: Nat, +vs: Vs(), +v: Mm.Buffers) -> Data:
  Sv.Six.are(Out(two, vs, v), Ko.Rel(two), T.D(vs, G.Ripe()), T.D(vs, G.Ent()), T.D(vs, G.Join()), T.D(vs, G.Spec()), So.Fc.on(two, vs, v), T.D(vs, G.Ready()))

def written(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: So.Sized(two, v)) -> Six(two, vs, v):
  Sv.six(Ko.Rel(two), T.D(vs, G.Ripe()), T.D(vs, G.Ent()), T.D(vs, G.Join()), T.D(vs, G.Spec()), So.Fc.on(two, vs, v), T.D(vs, G.Ready()), Kn.Over(Sp.Low(T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc())), Nil{}), v, So.there(two, vs, v, s))

# the value of a variable is the one that it is known to have
def known(+vs: Vs(), +i: U32, +x: U32, +h: S.Vars.has(vs, i, x)) -> {T.D(vs, i) == x : U32}:
  Equal.cong(Mu(), U32, m => Maybe.default(&2, U32, m, 0), Me.At(U32, vs, i, 0), Some{x}, h)

def six.ready(+two: Nat, +vs: Vs(), +v: Mm.Buffers, h: Six(two, vs, v)) -> S.Link.is(Out(two, vs, v), two, G.At.ready(), T.D(vs, G.Ready())):
  (a, _) = h
  a

def six.fc(+two: Nat, +vs: Vs(), +v: Mm.Buffers, h: Six(two, vs, v)) -> S.Link.is(Out(two, vs, v), two, 44, So.Fc.on(two, vs, v)):
  (_, (a, _)) = h
  a

def six.join(+two: Nat, +vs: Vs(), +v: Mm.Buffers, h: Six(two, vs, v)) -> S.Link.is(Out(two, vs, v), two, 21, T.D(vs, G.Join())):
  (_, (_, (_, (a, _)))) = h
  a

def six.ent(+two: Nat, +vs: Vs(), +v: Mm.Buffers, h: Six(two, vs, v)) -> S.Link.is(Out(two, vs, v), two, 20, T.D(vs, G.Ent())):
  (_, (_, (_, (_, (a, _))))) = h
  a

def six.ripe(+two: Nat, +vs: Vs(), +v: Mm.Buffers, h: Six(two, vs, v)) -> S.Link.is(Out(two, vs, v), two, 45, T.D(vs, G.Ripe())):
  (_, (_, (_, (_, (_, a))))) = h
  a

# How many offers it has
# ----------------------

def over.no(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +o: {So.Over(two, vs, v) == False{} : Bool}) -> {So.Fc.on(two, vs, v) == T.D(vs, G.Fc()) : U32}:
  Equal.cong(Bool, U32, b => Sp.Fc.now(b, T.D(vs, G.Fc())), So.Over(two, vs, v), False{}, o)

def ripe(+o: Nat, +c: Nat, +x: Nat, +two: Nat, +u: Mm.Buffers, +cm: Gc.Le(c, 24n), +l20: S.Link.is(u, two, 20, Gr.U(c)), h: J.Ripe.is(o, c, x)) ->
  Gc.Alt({Gr.U(x) == Gr.U(o) : U32}, Gc.And({o == 8n : Nat}, Hp.Ex(U32, y => Gc.And(S.Link.is(u, two, 20, y), Gc.And(S.Yes(U32.is_le(8, Gr.U(x))), S.Yes(U32.is_le(Gr.U(x), y))))))):
  match h:
    case Inl{e}:
      Inl{Equal.cong(Nat, U32, n => Gr.U(n), x, o, e)}
    case Inr{Tuple{e, Tuple{+a, +b}}}:
      +fc = {N.fits.le(Nu.n32(), c, 24n, cm, {==}) : Fn.Fits(c)}
      +fx = {N.fits.le(Nu.n32(), x, c, b, fc) : Fn.Fits(x)}
      Inr{(e, (Gr.U(c), (l20, (Sf.le(8n, x, {==}, fx, a), Sf.le(x, c, fx, fc, b)))))}

# LEMMA. c: how many entries, k: how many of them are offered
def counts(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +c: Nat, +k: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), +h8: Gc.Le(J.Offered(own, es), 8n), +cm: Gc.Le(c, 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(c)), +no: {So.Over(two, vs, v) == False{} : Bool}, h: J.Counted(own, es, c, k, vs)) ->
  Nw.Entries.count(Out(two, vs, v), two, S.Own.count(own), es):
  match h:
    case Tuple{Tuple{+ds, Tuple{+os, Tuple{e, Tuple{op, Tuple{wt, +kd}}}}}, Tuple{+fc, Tuple{+x, Tuple{+hx, r}}}}:
      +w = {written(two, vs, v, s) : Six(two, vs, v)}
      +f1 = {Equal.trans(U32, So.Fc.on(two, vs, v), T.D(vs, G.Fc()), Gr.U(k), over.no(two, vs, v, no), known(vs, G.Fc(), Gr.U(k), fc)) : {So.Fc.on(two, vs, v) == Gr.U(k) : U32}}
      +l44 = {(%kd : S.Link.is(Out(two, vs, v), two, 44, Gr.U(_)); (%f1 : S.Link.is(Out(two, vs, v), two, 44, _); six.fc(two, vs, v, w))) : S.Link.is(Out(two, vs, v), two, 44, Gr.U(Nat.add(S.Own.count(own), List.length(&2, S.Entry, ds))))}
      +l45 = {(%known(vs, G.Ripe(), Gr.U(x), hx) : S.Link.is(Out(two, vs, v), two, 45, _); six.ripe(two, vs, v, w)) : S.Link.is(Out(two, vs, v), two, 45, Gr.U(x))}
      +l20 = {(%known(vs, G.Ent(), Gr.U(c), he) : S.Link.is(Out(two, vs, v), two, 20, _); six.ent(two, vs, v, w)) : S.Link.is(Out(two, vs, v), two, 20, Gr.U(c))}
      (ds, (os, (e, (op, (wt, (h8, (l44, (Gr.U(x), (l45, ripe(J.Offered(own, es), c, x, two, Out(two, vs, v), cm, l20, r))))))))))

# The start
# ---------

# the words of the slice that the turn leaves, or that the owner of the turn shows. ready: the variable
def Links(+two: Nat, +w: Mm.Buffers, +ep: U32, +l: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +said: List<&2, Nat>, +ready: U32) -> Data:
  Gc.And(S.Link.is(w, two, G.At.epoch(), ep), Gc.And(S.Link.is(w, two, 17, S.Doing(l, own)), Gc.And(Nw.Own.place(own, w, two), Nw.Ready.now(ready, S.Own.count(own), es, said))))

# the frames that the task watches at e
def Frames(+own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>) -> List<&2, S.Frames()>:
  S.Watched.own(own, S.Call.is_own(own, e), S.Watched.entries(es, S.Watched.noted(xs)))

# what the memory of now has at the call e. k: the word of its frames
def Stands(+own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +cs: S.Cells, +m: H.Mem(), +s: S.Space, +k: Nt.Wd) -> Data:
  Gc.And(Nw.Watched.at(Frames(own, e, es, xs), m, S.Space.lay(s), Se.Cells.shown(cs), S.Space.watch(s, 0n), k, List.length(&2, Fl.Frame, S.Call.frames(e))), Gc.And(Nw.Room.now(m, s, Nw.Task.count(own, es, xs)), Nw.Noted.fine(xs, e, Nw.Entries.deep(es, S.Own.depth(own)))))

# what is known of the entries
def Counts(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +two: Nat, +vs: Vs(), +v: Mm.Buffers) -> Data:
  Gc.And(Gc.Le(J.Offered(own, es), 8n), Gc.And(Gc.Le(J.Count(own, es, xs), 24n), {So.Over(two, vs, v) == False{} : Bool}))

def Tracked(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: Vs(), +v: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(Nat, k => Gc.And(Gc.And(S.Vars.has(vs, G.Ent(), Gr.U(J.Count(own, es, xs))), J.Counted(own, es, J.Count(own, es, xs), k, vs)), Gc.And(S.Own.at(own, v, two), S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))))))

def tracked(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +enters: Bool, +vs: Vs(), +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space, h: J.Tracks(own, es, xs, False{}, enters, vs, v, n, ms, two, cs, s)) -> Tracked(own, es, xs, vs, v, two):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{+k, Tuple{Tuple{_, Tuple{_, Tuple{a, Tuple{b, _}}}}, Tuple{_, Tuple{c, Tuple{d, _}}}}}:
      (k, ((a, b), (c, d)))

def words(+own: Maybe<&2, S.Own>, +e: Ss.Call, +k: Nt.Wd, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +l: Nat, cs: S.Cells, +m: H.Mem(), +s: S.Space, +sz: So.Sized(two, v), c: Counts(own, es, xs, two, vs, v), h: Tracked(own, es, xs, vs, v, two), j: Gc.And(Nw.Join.now(Out(two, vs, v), two, e, S.Call.is_own(own, e), Frames(own, e, es, xs)), Nw.Join.given(Out(two, vs, v), two, es)), t: Stands(own, e, es, xs, cs, m, s, k)) ->
  Nw.Task.words(own, e, k, es, xs, Nil{}, Out(two, vs, v), two, Now(l, cs, m, s), s):
  match cs c h t:
    case S.Cells{_, _, _, _} Tuple{+h8, Tuple{+cm, +no}} Tuple{+i, Tuple{Tuple{+he, cd}, Tuple{ow, of}}} Tuple{wa, Tuple{ro, _}}:
      +c1 = J.Count(own, es, xs)
      (counts(own, es, c1, i, two, vs, v, sz, h8, cm, he, no, cd), ((%Equal.sym(Nat, Nat.add(c1, 0n), c1, K.add.zero(c1)) : S.Link.is(Out(two, vs, v), two, 20, Gr.U(_)); (%known(vs, G.Ent(), Gr.U(c1), he) : S.Link.is(Out(two, vs, v), two, 20, _); six.ent(two, vs, v, written(two, vs, v, sz)))),
        (own.at(own, two, vs, v, sz, ow), (offers(es, S.Own.count(own), two, vs, v, sz, h8, of), (j, (ro, wa))))))

def calls(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +e: Ss.Call, +k: Nt.Wd, x: S.Cpu, +u: Mm.Buffers, cs: S.Cells, +m: H.Mem(), +s: S.Space, h: Nw.Call.at(n, ms, top, l, e, k, x, u, S.Cells.with(cs, m), s)) -> Nw.Call.at(n, ms, top, l, e, k, x, u, Now(l, cs, m, s), s):
  match x cs:
    case S.Cpu{_, _, _, _, _} S.Cells{_, _, _, _}:
      h

def seen(+l: Nat, cs: S.Cells, +m: H.Mem(), +s: S.Space) -> {Se.Cells.seen(Now(l, cs, m, s), m, Se.Cells.shown(cs)) == Now(l, cs, m, s) : S.Cells}:
  match cs:
    case S.Cells{_, _, _, _}:
      {==}

def memory(+l: Nat, cs: S.Cells, +m: H.Mem(), +s: S.Space) -> Se.Lane.memory(Se.Cells.shown(cs), Now(l, cs, m, s), m):
  match cs:
    case S.Cells{_, +ks, _, _}:
      ((Nil{}, {==}), Se.same.refl(Con{Se.Bottom(), ks}, m))

def fine(+own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +cs: S.Cells, +m: H.Mem(), +s: S.Space, +k: Nt.Wd, t: Stands(own, e, es, xs, cs, m, s, k)) -> Nw.Noted.fine(xs, e, Nw.Entries.deep(es, S.Own.depth(own))):
  (_, (_, a)) = t
  a

# the plain machine z is the one that the variables have
def machine(z: S.Cpu, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), h: S.Vars.cpu(vs, z)) -> S.Cpu.saved(z, Out(two, vs, v)):
  match z h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+a, Tuple{+b, Tuple{+c, Tuple{+d, +e}}}}:
      %known(vs, Ma.Pc(), pc, a) : S.Cpu.saved(S.Cpu{_, fp, alt, sp, acc}, Out(two, vs, v))
      %known(vs, Ma.Fp(), fp, b) : S.Cpu.saved(S.Cpu{T.D(vs, Ma.Pc()), _, alt, sp, acc}, Out(two, vs, v))
      %known(vs, Ma.Alt(), alt, c) : S.Cpu.saved(S.Cpu{T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), _, sp, acc}, Out(two, vs, v))
      %known(vs, Ma.Sp(), sp, d) : S.Cpu.saved(S.Cpu{T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), _, acc}, Out(two, vs, v))
      %known(vs, Ma.Acc(), acc, e) : S.Cpu.saved(S.Cpu{T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), _}, Out(two, vs, v))
      Sv.cpu(So.Lk(two), T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc()), T.D(vs, G.Ripe()), T.D(vs, G.Ent()), T.D(vs, G.Join()), T.D(vs, G.Spec()), So.Fc.on(two, vs, v), T.D(vs, G.Ready()), Nil{}, v, So.links.of(two, v, s), So.there(two, vs, v, s))

def machine.on(+z: S.Cpu, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: So.Sized(two, v), h: Gc.And(S.Vars.cpu(vs, z), S.Placed(z))) -> S.Cpu.stands(z, Out(two, vs, v)):
  match h:
    case Tuple{a, b}:
      (machine(z, two, vs, v, s, a), b)

def sees(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: So.Sized(two, v)) -> Nx.Sees(two, v, Out(two, vs, v)):
  Sv.sees(two, T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc()), T.D(vs, G.Ripe()), T.D(vs, G.Ent()), T.D(vs, G.Join()), T.D(vs, G.Spec()), So.Fc.on(two, vs, v), T.D(vs, G.Ready()), Nil{}, v, So.links.of(two, v, s), Unit{}, So.there(two, vs, v, s))

# the save writes no mode, and no word of the memory
def mode(l: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +s: So.Sized(two, v)) -> Se.Mode.goes(l, v, Out(two, vs, v), two):
  match l:
    case 0n:
      +m => h => on(two, vs, v, G.At.mode(), m, stays(two, vs, v, 49n, s, {==}, six(49, {==}, {==}, {==}, {==}, {==}, {==})), h)
    case 1n+_:
      Unit{}

def sees.one(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, h: Nx.Sees(two, u, v)) -> Sc.Buffer.same(u, v, 1):
  match h:
    case Tuple{Tuple{e, _}, _}:
      e

def cap(+l: Nat, +s: S.Space, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +z: So.Sized(two, v), h: Se.Cap.now(l, s, v, two)) -> Se.Cap.now(l, s, Out(two, vs, v), two):
  Se.cap.same(l, s, v, Out(two, vs, v), two, sees.one(two, v, Out(two, vs, v), sees(two, vs, v, z)), mode(l, two, vs, v, z), h)

# WHAT THE OWNER OF THE TURN SHOWS, on the view w with the variables ws after it. k: the word of the frames of e, z: the machine there
def Turned(+g: Nw.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +m: H.Mem(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +ws: Vs(), +w: Mm.Buffers) -> Data:
  +two = Nw.Prog.two(g)
  Gc.And(Gc.And(Nw.Prog.calls(g, l, e, k, z, w, S.Cells.with(cs, m), s), Gc.And(Gc.And(S.Vars.cpu(ws, z), S.Placed(z)), Gc.And(Nw.Scan.none(w, two), Se.Cap.now(l, s, w, two)))), Gc.And(Gc.And(Links(two, w, ep, l, own, es, said, T.D(ws, G.Ready())), Stands(own, e, es, xs, cs, m, s, k)),
    Gc.And(Gc.And(Counts(own, es, xs, two, ws, w), Tracked(own, es, xs, ws, w, two)), Gc.And(S.Records.at(es, Now(l, cs, m, s)), Gc.And(Nw.Join.now(Out(two, ws, w), two, e, S.Call.is_own(own, e), Frames(own, e, es, xs)), Nw.Join.given(Out(two, ws, w), two, es))))))

def size.in(+two: Nat, +v: Mm.Buffers, s: So.Sized(two, v)) -> {W.Size(v, 0) == Some{Gr.U(Ko.Size(two))} : Maybe<&2, U32>}:
  (_, a) = s
  a

def at.start(g: Nw.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +cs: S.Cells, +m: H.Mem(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +ws: Vs(), +w: Mm.Buffers, +sz: So.Sized(Nw.Prog.two(g), w), a: Nw.Prog.calls(g, l, e, k, z, w, S.Cells.with(cs, m), s), b: Gc.And(S.Vars.cpu(ws, z), S.Placed(z)), d: Gc.And(Nw.Scan.none(w, Nw.Prog.two(g)), Se.Cap.now(l, s, w, Nw.Prog.two(g))), +t: Stands(own, e, es, xs, cs, m, s, k),
  c: Counts(own, es, xs, Nw.Prog.two(g), ws, w), r: Tracked(own, es, xs, ws, w, Nw.Prog.two(g)), j: Gc.And(Nw.Join.now(Out(Nw.Prog.two(g), ws, w), Nw.Prog.two(g), e, S.Call.is_own(own, e), Frames(own, e, es, xs)), Nw.Join.given(Out(Nw.Prog.two(g), ws, w), Nw.Prog.two(g), es))) -> Nx.At.start(g, l, own, e, es, xs, Now(l, cs, m, s), s, m, Se.Cells.shown(cs), k, z, w, Out(Nw.Prog.two(g), ws, w)):
  match g a d c r j:
    case Nw.Prog{_, +n, _, +top, +two, +ms} a Tuple{sn, cp} c r j:
      %Equal.sym(S.Cells, Se.Cells.seen(Now(l, cs, m, s), m, Se.Cells.shown(cs)), Now(l, cs, m, s), seen(l, cs, m, s)) :
        Gc.And(Gc.And(Nw.Calls.in(w, two), Gc.And(S.Cpu.stands(z, Out(two, ws, w)), Nx.Seen(l, two, w, Out(two, ws, w)))), Gc.And(Nw.Call.at(n, ms, top, l, e, k, z, w, _, s), Gc.And(Gc.And(Se.Lane.memory(Se.Cells.shown(cs), Now(l, cs, m, s), m), Se.Cap.now(l, s, Out(two, ws, w), two)), Gc.And(Nw.Noted.fine(xs, e, Nw.Entries.deep(es, S.Own.depth(own))), Nw.Task.words(own, e, k, es, xs, Nil{}, Out(two, ws, w), two, _, s)))))
      (((sn, K.p2.snd({N.fits(Nu.n30(), Ko.Size(two)) == True{} : Bool}, {W.Size(w, 0) == Some{Gr.U(Ko.Size(two))} : Maybe<&2, U32>}, sz)), (machine.on(z, two, ws, w, sz, b), Nx.seen(l, two, w, Out(two, ws, w), sees(two, ws, w, sz)))), (calls(n, ms, top, l, e, k, z, w, cs, m, s, a), ((memory(l, cs, m, s), cap(l, s, two, ws, w, sz, cp)), (fine(own, e, es, xs, cs, m, s, k, t), words(own, e, k, es, xs, two, ws, w, l, cs, m, s, sz, c, r, j, t)))))

def at.now(+g: Nw.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, cs: S.Cells, +m: H.Mem(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +w: Mm.Buffers, +v: Mm.Buffers, h: Nx.At.start(g, l, own, e, es, xs, Now(l, cs, m, s), s, m, Se.Cells.shown(cs), k, z, w, v)) ->
  Nx.At.start(g, l, own, e, es, xs, Now(l, cs, m, s), s, S.Cells.mem(Now(l, cs, m, s)), Se.Cells.shown(Now(l, cs, m, s)), k, z, w, v):
  match cs h:
    case S.Cells{_, _, _, _} h:
      h

# LEMMA. bs: the buffers after the save, of which the lane sees Out
def start(+g: Nw.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +m: H.Mem(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +ws: Vs(), +w: Mm.Buffers, +bs: Mm.Buffers, +sz: So.Sized(Nw.Prog.two(g), w), vi: S.View.of(bs, l, Nw.Prog.two(g), Out(Nw.Prog.two(g), ws, w)), h: Turned(g, ep, said, cs, l, own, e, es, xs, m, s, k, z, ws, w)) ->
  Nx.Task.now(g, ep, said, Now(l, cs, m, s), bs, l, own, e, es):
  ((a, (b, d)), (((lo, (l17, (pl, rn))), +t), ((c, r), (re, j)))) = h
  +two = Nw.Prog.two(g)
  +six6 = {written(two, ws, w, sz) : Six(two, ws, w)}
  (re, (Out(two, ws, w), (vi, (on(two, ws, w, G.At.epoch(), ep, stays(two, ws, w, 47n, sz, {==}, six(47, {==}, {==}, {==}, {==}, {==}, {==})), lo), ((on(two, ws, w, 17, S.Doing(l, own), stays(two, ws, w, 17n, sz, {==}, six(17, {==}, {==}, {==}, {==}, {==}, {==})), l17), (place(own, two, ws, w, sz, pl), (T.D(ws, G.Ready()), (six.ready(two, ws, w, six6), rn)))),
    (s, (now.space(l, cs, m, s), (xs, (k, (z, (w, at.now(g, l, own, e, es, xs, cs, m, s, k, z, w, Out(two, ws, w), at.start(g, l, own, e, es, xs, cs, m, s, k, z, ws, w, sz, a, b, d, t, c, r, j)))))))))))))

# No question is open
# -------------------

def calm.at(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ss.Call, +k: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, cs: S.Cells, +s: S.Space, h: Nw.Call.at(n, ms, top, l, c, k, x, v, cs, s)) -> S.Control.is(v, 0, 0):
  match x cs h:
    case S.Cpu{_, _, _, _, _} S.Cells{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{a, _}, _}}}}}}}}}}}}}}}:
      a

def calm(g: Nw.Prog, +l: Nat, +c: Ss.Call, +k: Nt.Wd, +x: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, h: Nw.Prog.calls(g, l, c, k, x, v, cs, s)) -> S.Control.is(v, 0, 0):
  match g:
    case Nw.Prog{_, +n, _, +top, _, +ms}:
      calm.at(n, ms, top, l, c, k, x, v, cs, s, h)

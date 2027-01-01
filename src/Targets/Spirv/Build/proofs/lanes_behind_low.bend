# A kind that takes no entry stands above all offers
# ==================================================
#
# The word 21 of a lane (Join) says that the call may be the enter of the last offer. LEMMA low: when it is 0, no frame below the call is of an offer (Low of ./lanes_next_means.bend). LEMMA no.join: it is 0 in the kinds pops and joins.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/names.bend as Nm
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_block.bend as Bl
import ./lanes_holds.bend as H
import ./lanes_kinds.bend as Kd
import ./lanes_lane.bend as L
import ./lanes_next_means.bend as Me2
import ./lanes_next_on.bend as No
import ./lanes_next_way.bend as Nwy
import ./lanes_notes_kind.bend as Nk
import ./lanes_now.bend as N
import ./lanes_past.bend as Pa
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd

def Es() -> Data:
  List<&2, S.Entry>

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def spares.of(+b: Bool, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +xs: List<&2, S.Noted>, +k: Nt.Wd, +m: H.Mem(), +s: S.Space, +shown: H.Spots(), +e: {b == False{} : Bool}, +up: Pa.Up(xs, N.Entries.deep(es, S.Own.depth(own))), sp: N.Call.spares(c, N.Frames.last(S.Watched.own(own, b, S.Watched.entries(es, S.Watched.noted(xs))), None{})),
  wt: N.Watched.at(S.Watched.own(own, b, S.Watched.entries(es, S.Watched.noted(xs))), m, S.Space.lay(s), shown, S.Space.watch(s, 0n), k, List.length(&2, Fl.Frame, S.Call.frames(c)))) -> Me2.Low(own, es, Bl.Call.below(c)):
  +ws = Pa.Watched(own, es, xs)
  K.le.trans(N.Entries.deep(es, S.Own.depth(own)), Pa.Last(ws, 0n), No.Len(Bl.Call.below(c)), Pa.deep.last(own, es, xs, up),
    Nwy.spared(c, ws, (%e : N.Call.spares(c, N.Frames.last(S.Watched.own(own, _, S.Watched.entries(es, S.Watched.noted(xs))), None{})); sp),
      Pa.some.le(ws, m, S.Space.lay(s), shown, S.Space.watch(s, 0n), k, List.length(&2, Fl.Frame, S.Call.frames(c)), (%e : N.Watched.at(S.Watched.own(own, _, S.Watched.entries(es, S.Watched.noted(xs))), m, S.Space.lay(s), shown, S.Space.watch(s, 0n), k, List.length(&2, Fl.Frame, S.Call.frames(c))); wt))))

def join.of(+v: Mm.Buffers, +two: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +xs: List<&2, S.Noted>, +k: Nt.Wd, +m: H.Mem(), +s: S.Space, +shown: H.Spots(), +z: S.Link.is(v, two, 21, 0), +up: Pa.Up(xs, N.Entries.deep(es, S.Own.depth(own))),
  +wt: N.Watched.at(S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(xs))), m, S.Space.lay(s), shown, S.Space.watch(s, 0n), k, List.length(&2, Fl.Frame, S.Call.frames(c))),
  h: N.Join.now(v, two, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(xs))))) -> Me2.Low(own, es, Bl.Call.below(c)):
  match h:
    case Inl{Tuple{+a, _}}:
      K.ff(Me2.Low(own, es, Bl.Call.below(c)), Equal.cong(U32, Bool, y => U32.is_eq(y, 1), 0, 1, K.some.inj(U32, 0, 1, Equal.trans(Mu(), Some{0}, S.Link(v, two, 21), Some{1}, Equal.sym(Mu(), S.Link(v, two, 21), Some{0}, z), a))))
    case Inr{Tuple{_, Tuple{+e, +sp}}}:
      spares.of(S.Call.is_own(own, c), own, c, es, xs, k, m, s, shown, e, up, sp, wt)

# LEMMA
def low(+own: Maybe<&2, S.Own>, +c: Ss.Call, +k: Nt.Wd, +es: Es(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +v: Mm.Buffers, +two: Nat, cs: S.Cells, +s: S.Space, +z: S.Link.is(v, two, 21, 0), +f: N.Noted.fine(xs, c, N.Entries.deep(es, S.Own.depth(own))), h: N.Task.words(own, c, k, es, xs, ys, v, two, cs, s)) -> Me2.Low(own, es, Bl.Call.below(c)):
  match cs h:
    case S.Cells{+m, +shown, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+jn, _}, Tuple{_, +wt}}}}}}:
      join.of(v, two, own, c, es, xs, k, m, s, shown, z, Pa.up.of(xs, c, N.Entries.deep(es, S.Own.depth(own)), f), wt, jn)

# The variable Join
# -----------------

# o: the jump
def joined(+o: Ma.Op, +n: U32, +x: Me.St, +l: Tl.Long(x), +w: {Nm.Never(G.Group.op(o), G.Join()) == True{} : Bool}, +h: {L.Is(G.V(G.Join()), n, Kd.Keys(n, Kd.Op(o, n, x))) == False{} : Bool}) -> {T.D(C.St.vs(x), G.Join()) == 0 : U32}:
  +y = Kd.Op(o, n, x)
  Equal.trans(U32, Vd.D(x, G.Join()), Vd.D(Kd.Keys(n, y), G.Join()), 0, Equal.sym(U32, Vd.D(Kd.Keys(n, y), G.Join()), Vd.D(x, G.Join()), Equal.trans(U32, Vd.D(Kd.Keys(n, y), G.Join()), Vd.D(y, G.Join()), Vd.D(x, G.Join()), Vd.stay(L.Keys.code(), n, y, G.Join(), {==}), Vd.stay(G.Group.op(o), n, x, G.Join(), w))),
    Nk.none(G.Join(), n, Kd.Keys(n, y), Vd.len.keys(n, y, Vd.len.op(o, n, x, l)), {==}, h))

def pops.marked(+o: Ma.Op, +n: U32, +x: Me.St, +l: Tl.Long(x), +w: {Nm.Never(G.Group.op(o), G.Join()) == True{} : Bool}, h: Kd.Marked(3n, n, Kd.Op(o, n, x))) -> {T.D(C.St.vs(x), G.Join()) == 0 : U32}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+j, _}}}}}}}}:
      joined(o, n, x, l, w, j)

def joins.marked(+o: Ma.Op, +n: U32, +x: Me.St, +l: Tl.Long(x), +w: {Nm.Never(G.Group.op(o), G.Join()) == True{} : Bool}, h: Kd.Marked(5n, n, Kd.Op(o, n, x))) -> {T.D(C.St.vs(x), G.Join()) == 0 : U32}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+j, _}}}}}}}}:
      joined(o, n, x, l, w, j)

def notes.marked(+o: Ma.Op, +n: U32, +x: Me.St, +l: Tl.Long(x), +w: {Nm.Never(G.Group.op(o), G.Join()) == True{} : Bool}, h: Kd.Marked(2n, n, Kd.Op(o, n, x))) -> {T.D(C.St.vs(x), G.Join()) == 0 : U32}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +j}}}}}}}:
      joined(o, n, x, l, w, j)

def pops.at(+n: U32, +x: Me.St, +l: Tl.Long(x), h: Kd.Jumps(3n, n, x)) -> {T.D(C.St.vs(x), G.Join()) == 0 : U32}:
  match h:
    case Inl{Tuple{_, m}}:
      pops.marked(Ma.Op.jump_one{}, n, x, l, {==}, m)
    case Inr{Inl{Tuple{_, m}}}:
      pops.marked(Ma.Op.jump_two{}, n, x, l, {==}, m)
    case Inr{Inr{Tuple{_, m}}}:
      pops.marked(Ma.Op.goto_one{}, n, x, l, {==}, m)

def joins.at(+n: U32, +x: Me.St, +l: Tl.Long(x), h: Kd.Jumps(5n, n, x)) -> {T.D(C.St.vs(x), G.Join()) == 0 : U32}:
  match h:
    case Inl{Tuple{_, m}}:
      joins.marked(Ma.Op.jump_one{}, n, x, l, {==}, m)
    case Inr{Inl{Tuple{_, m}}}:
      joins.marked(Ma.Op.jump_two{}, n, x, l, {==}, m)
    case Inr{Inr{Tuple{_, m}}}:
      joins.marked(Ma.Op.goto_one{}, n, x, l, {==}, m)

def notes.at(+n: U32, +x: Me.St, +l: Tl.Long(x), h: Kd.Jumps(2n, n, x)) -> {T.D(C.St.vs(x), G.Join()) == 0 : U32}:
  match h:
    case Inl{Tuple{_, m}}:
      notes.marked(Ma.Op.jump_one{}, n, x, l, {==}, m)
    case Inr{Inl{Tuple{_, m}}}:
      notes.marked(Ma.Op.jump_two{}, n, x, l, {==}, m)
    case Inr{Inr{Tuple{_, m}}}:
      notes.marked(Ma.Op.goto_one{}, n, x, l, {==}, m)

def fetched(+n: U32, +x: Me.St, h: {T.D(C.St.vs(Kd.Fetched(n, x)), G.Join()) == 0 : U32}) -> {T.D(C.St.vs(x), G.Join()) == 0 : U32}:
  %Vd.stay(L.Fetch.code(), n, x, G.Join(), {==}) : {_ == 0 : U32}
  h

def long.of(+n: U32, +x: Me.St, +l: Tl.Long(x)) -> Tl.Long(Kd.Fetched(n, x)):
  Tl.len(L.Fetch.code(), n, x, l)

# LEMMAs
def pops(+n: U32, +x: Me.St, +l: Tl.Long(x), +e: {L.Deed.of(n, x) == L.Deed.pops{} : L.Deed}) -> {T.D(C.St.vs(x), G.Join()) == 0 : U32}:
  fetched(n, x, pops.at(n, Kd.Fetched(n, x), long.of(n, x, l), K.p2.snd({Kd.Fails(n, x) == False{} : Bool}, Kd.Jumps(3n, n, Kd.Fetched(n, x)), Kd.is.pops(n, x, e))))

def joins(+n: U32, +x: Me.St, +l: Tl.Long(x), +e: {L.Deed.of(n, x) == L.Deed.joins{} : L.Deed}) -> {T.D(C.St.vs(x), G.Join()) == 0 : U32}:
  fetched(n, x, joins.at(n, Kd.Fetched(n, x), long.of(n, x, l), K.p2.snd({Kd.Fails(n, x) == False{} : Bool}, Kd.Jumps(5n, n, Kd.Fetched(n, x)), Kd.is.joins(n, x, e))))

def notes(+n: U32, +x: Me.St, +l: Tl.Long(x), +e: {L.Deed.of(n, x) == L.Deed.notes{} : L.Deed}) -> {T.D(C.St.vs(x), G.Join()) == 0 : U32}:
  fetched(n, x, notes.at(n, Kd.Fetched(n, x), long.of(n, x, l), K.p2.snd({Kd.Fails(n, x) == False{} : Bool}, Kd.Jumps(2n, n, Kd.Fetched(n, x)), Kd.is.notes(n, x, e))))

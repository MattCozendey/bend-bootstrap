# The runs of the turns with forks, with the memory of the state
# ==============================================================
#
# The laws of lanes_jumps.bend give a run of the code on what the lane sees, and what the task is then. Here the same runs say too that N.Memory.now holds after the turn, for the memory that the law gives.
#
#   notes        a fork is noted (Notes: Note.law, Pushed.law)
#   pops         the lane forgets its last entry (Pops: Back.pops.law). The notes may lose the record of this entry
#   joins        the run writes nothing (Back.enters.law, Back.past.law)
#   first.links  a turn of the first lane that writes none of the words js of its slice leaves them, for the buffers of all lanes: this gives the premise on Marks. For another lane it comes from lanes_goes_touches.bend

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Link/proofs/rel.bend as Lr
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_words.bend as Lw
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as Js
import ./lanes_boots_act.bend as Boa
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Tu
import ./lanes_goes.bend as Go
import ./lanes_goes_forks.bend as Gf

# The words of the first slice
# ----------------------------

def Below(js: List<&2, U32>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And({Nat.is_lt(U32.to_nat(i), 128n) == True{} : Bool}, Below(rest))

def Links.free(js: List<&2, U32>, +two: Nat, +ws: List<&2, U32>, +ks: List<&2, U32>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And(Js.Free(0, U32.add(Gr.U(Sl.Slice.links(two)), i), ws, ks), Links.free(rest, two, ws, ks))

def link.lt(+two: Nat, +q: Nat, +h: {Nat.is_lt(q, 128n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Sl.Slice.links(two), q), Sl.Slice.size(two)) == True{} : Bool}:
  +k = Sl.Slice.links(two)
  %K.add.comm(k, 128n) : {Nat.is_lt(Nat.add(k, q), _) == True{} : Bool}
  K.le.lt(Nat.add(k, q), Nat.add(k, 128n), (%K.add.succ(k, q) : {Nat.is_le(_, Nat.add(k, 128n)) == True{} : Bool}; K.le.mono(k, 1n+q, 128n, K.lt.le(q, 128n, h))))

def index(+k: Nat, +i: U32) -> {U32.add(Gr.U(k), i) == Gr.U(Nat.add(k, U32.to_nat(i))) : U32}:
  Equal.trans(U32, U32.add(Gr.U(k), i), U32.add(Gr.U(k), Gr.U(U32.to_nat(i))), Gr.U(Nat.add(k, U32.to_nat(i))), Equal.cong(U32, U32, x => U32.add(Gr.U(k), x), i, Gr.U(U32.to_nat(i)), Dv.U32.nat(i)), Gr.add.nat(k, U32.to_nat(i)))

# the word i of the links is the same for the lane and for all
def seen(+v: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, +i: U32, +h: {Nat.is_lt(U32.to_nat(i), 128n) == True{} : Bool}, vw: S.View.of(bs, 0n, two, v)) -> {S.Link(v, two, i) == S.Link(bs, two, i) : Maybe<&2, U32>}:
  (w, _) = vw
  +k = Sl.Slice.links(two)
  +q = U32.to_nat(i)
  %Boa.zero.add(U32.add(Gr.U(k), i)) : {Me.Read(v, 0, U32.add(Gr.U(k), i)) == Me.Read(bs, 0, _) : Maybe<&2, U32>}
  %Equal.sym(U32, U32.add(Gr.U(k), i), Gr.U(Nat.add(k, q)), index(k, i)) : {Me.Read(v, 0, _) == Me.Read(bs, 0, U32.add(Gr.U(0n), _)) : Maybe<&2, U32>}
  Sc.words.at(Sl.Slice.size(two), v, bs, Gr.U(0n), Nat.add(k, q), link.lt(two, q, h), w)

def link.same(+v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +bs2: Mm.Buffers, +two: Nat, +i: U32, +h: {Nat.is_lt(U32.to_nat(i), 128n) == True{} : Bool}, +ws: List<&2, U32>, +ks: List<&2, U32>, f: Js.Free(0, U32.add(Gr.U(Sl.Slice.links(two)), i), ws, ks), w: J.Writes(v, u, ws, ks), a: S.View.of(bs, 0n, two, v), b: S.View.of(bs2, 0n, two, u)) ->
  {S.Link(bs2, two, i) == S.Link(bs, two, i) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, S.Link(bs2, two, i), S.Link(u, two, i), S.Link(bs, two, i), Equal.sym(Maybe<&2, U32>, S.Link(u, two, i), S.Link(bs2, two, i), seen(u, bs2, two, i, h, b)),
    Equal.trans(Maybe<&2, U32>, S.Link(u, two, i), S.Link(v, two, i), S.Link(bs, two, i), Js.stay(v, u, ws, ks, 0, U32.add(Gr.U(Sl.Slice.links(two)), i), f, w), seen(v, bs, two, i, h, a)))

# LEMMA
def first.links(js: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +bs2: Mm.Buffers, +two: Nat, +ws: List<&2, U32>, +ks: List<&2, U32>, h: Below(js), f: Links.free(js, two, ws, ks), +w: J.Writes(v, u, ws, ks), +a: S.View.of(bs, 0n, two, v), +b: S.View.of(bs2, 0n, two, u)) -> E.Links.same(js, bs, bs2, two):
  match js h f:
    case Nil{} _ _:
      Unit{}
    case Con{+i, rest} Tuple{l, t} Tuple{x, y}:
      (link.same(v, u, bs, bs2, two, i, l, ws, ks, x, w, a, b), first.links(rest, v, u, bs, bs2, two, ws, ks, t, y, w, a, b))

# LEMMA: the first lane writes nothing in its slice, so the words of the checkpoint stay
def first.marks(+v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +bs2: Mm.Buffers, +two: Nat, +ks: List<&2, U32>, +w: J.Writes(v, u, Nil{}, ks), +a: S.View.of(bs, 0n, two, v), +b: S.View.of(bs2, 0n, two, u)) -> E.Links.same(Tu.Marks(), bs, bs2, two):
  first.links(Tu.Marks(), v, u, bs, bs2, two, Nil{}, ks, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))),
    (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))), w, a, b)

# The state after a run
# ---------------------

# for all buffers bs2 of all lanes after the turn, and notes that were there: the memory of the state holds with m2
def Saves(+g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +m2: H.Mem()) -> Type:
  @+bs2: Mm.Buffers -> @+notes2: H.Spots() -> Tu.Had(notes2, notes) -> Tu.Spares(ck, N.Prog.layout(g), m, m2) -> E.Links.same(Tu.Marks(), bs, bs2, N.Prog.two(g)) -> Tu.Quiet(N.Prog.layout(g), notes, ss, bs, bs2) -> N.Memory.now(g, q, S.Cells{m, shown, notes, ss}, bs, mo, ck) -> N.Memory.now(g, q, S.Cells{m2, shown, notes2, ss}, bs2, mo, ck)

# what the lane stands on, in the words of the state
def stood(+y: Rt.Layout, +ey: {y == Tune.layout() : Rt.Layout}, +l: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +v: Mm.Buffers, h: J.Stands(l, S.Cells{m, shown, notes, ss}, s, v)) -> Gc.And(S.Cells.fine(y, S.Cells{m, shown, notes, ss}), Ap.Of(ss, l, s)):
  match h:
    case (c, (e, _)):
      ((%Equal.sym(Rt.Layout, y, Tune.layout(), ey) : S.Cells.fine(_, S.Cells{m, shown, notes, ss}); c), e)

def saves(+g: N.Prog, +q: Ss.Fix, +l: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +bs: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +m2: H.Mem(), +fine: Gc.Layout.fine(N.Prog.layout(g)), +st: Gc.And(S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), Ap.Of(ss, l, s)),
  +w: S.Wrote(m, m2, Tu.Own(N.Prog.layout(g), l, s, notes, 0n))) -> Saves(g, q, m, shown, notes, ss, bs, mo, ck, m2):
  match st:
    case (+c, +e):
      +bs2 => +notes2 => +hn => sp => li => qu => h => Go.within(g, q, l, m, shown, notes, ss, m2, notes2, s, 0n, bs, bs2, mo, ck, fine, c, e, w, hn, sp, li, qu, h)

def popped.own(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +m2: H.Mem(), +es: List<&2, S.Entry>, +v: Mm.Buffers, st: Gc.And(S.Cells.fine(y, S.Cells{m, shown, notes, ss}), Ap.Of(ss, l, s)), +kp: J.Kept(es, notes, v), w: S.Wrote(m, m2, Con{J.Watch.spot(s), J.Told.spots(es)})) -> S.Wrote(m, m2, Tu.Own(y, l, s, notes, 0n)):
  (+c, +e) = st
  Gf.popped(y, m, shown, notes, ss, l, s, 0n, m2, es, v, e, c, kp, w)

def noted.own(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +m2: H.Mem(), st: Gc.And(S.Cells.fine(y, S.Cells{m, shown, notes, ss}), Ap.Of(ss, l, s)), w: S.Wrote(m, m2, [J.Watch.spot(s)])) -> S.Wrote(m, m2, Tu.Own(y, l, s, notes, 0n)):
  (+c, +e) = st
  Gf.noted(y, m, shown, notes, ss, l, s, 0n, m2, e, c, w)

# LEMMA: the run that forgets the last entry
def pops(+c: Sh.Code, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +g: N.Prog, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +b: U32, +l: Nat, +q: Ss.Fix, +bs: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>,
  +fine: Gc.Layout.fine(N.Prog.layout(g)), +ey: {N.Prog.layout(g) == Tune.layout() : Rt.Layout}, +sd: J.Stands(l, S.Cells{m, shown, notes, ss}, s, v), +kp: J.Kept(es, notes, v), h: J.Pops(c, own, es, xs, vs, v, n, ms, N.Prog.two(g), S.Cells{m, shown, notes, ss}, s, b)) ->
    Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, S.Entry>, as => Sigma<List<&2, S.Noted>, ys => Sigma<List<&2, Nt.Wd>, m2 =>
      J.Runs(c, vs, v, ws, u) & J.Popped(es, xs, as, ys) & J.Tracks(own, as, ys, False{}, False{}, ws, u, n, ms, N.Prog.two(g), S.Cells{m2, shown, notes, ss}, s) & N.Room.now(m2, s, J.Count(own, as, ys)) & J.Writes(v, u, Nil{}, List.append(&2, U32, J.Dropped(es, b), J.Top.words(s))) &
        Saves(g, q, m, shown, notes, ss, bs, mo, ck, m2)>>>>>:
  match h:
    case (+ws, (+u, (+as, (+ys, (+m2, (r, (p, (t, (o, (w, (_, k))))))))))):
      +st = {stood(N.Prog.layout(g), ey, l, m, shown, notes, ss, s, v, sd) : Gc.And(S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), Ap.Of(ss, l, s))}
      (ws, (u, (as, (ys, (m2, (r, (p, (t, (o, (k, saves(g, q, l, m, shown, notes, ss, s, bs, mo, ck, m2, fine, st, popped.own(N.Prog.layout(g), m, shown, notes, ss, l, s, m2, es, v, st, kp, w))))))))))))

# LEMMA: the run that notes a fork
def notes(+c: Sh.Code, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +g: N.Prog, +m: H.Mem(), +shown: H.Spots(), +notes0: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +js: List<&2, U32>, +l: Nat, +q: Ss.Fix, +bs: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>,
  +fine: Gc.Layout.fine(N.Prog.layout(g)), +ey: {N.Prog.layout(g) == Tune.layout() : Rt.Layout}, +sd: J.Stands(l, S.Cells{m, shown, notes0, ss}, s, v), h: J.Notes(c, own, es, xs, vs, v, n, ms, N.Prog.two(g), S.Cells{m, shown, notes0, ss}, s, f, fs, js)) ->
    Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, S.Noted>, ys => Sigma<List<&2, Nt.Wd>, m2 =>
      J.Runs(c, vs, v, ws, u) & J.Noted.next(xs, f, fs, ys) & J.Room(own, es, ys) & J.Tracks(own, es, ys, False{}, False{}, ws, u, n, ms, N.Prog.two(g), S.Cells{m2, shown, notes0, ss}, s) & N.Room.now(m2, s, J.Count(own, es, ys)) & J.Writes(v, u, Nil{}, J.Note.words(s, J.Count(own, es, xs))) &
        Saves(g, q, m, shown, notes0, ss, bs, mo, ck, m2)>>>>:
  match h:
    case (+ws, (+u, (+ys, (+m2, (r, (p, (a, (t, (o, (w, (_, k))))))))))):
      +st = {stood(N.Prog.layout(g), ey, l, m, shown, notes0, ss, s, v, sd) : Gc.And(S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes0, ss}), Ap.Of(ss, l, s))}
      (ws, (u, (ys, (m2, (r, (p, (a, (t, (o, (k, saves(g, q, l, m, shown, notes0, ss, s, bs, mo, ck, m2, fine, st, noted.own(N.Prog.layout(g), m, shown, notes0, ss, l, s, m2, st, w))))))))))))

# LEMMA: a turn that writes nothing in the memory
def joins(+g: N.Prog, +q: Ss.Fix, +l: Nat, +m: H.Mem(), +shown: H.Spots(), +notes0: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +v: Mm.Buffers, +bs: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +fine: Gc.Layout.fine(N.Prog.layout(g)), +ey: {N.Prog.layout(g) == Tune.layout() : Rt.Layout}, +sd: J.Stands(l, S.Cells{m, shown, notes0, ss}, s, v)) ->
  Saves(g, q, m, shown, notes0, ss, bs, mo, ck, m):
  saves(g, q, l, m, shown, notes0, ss, s, bs, mo, ck, m, fine, stood(N.Prog.layout(g), ey, l, m, shown, notes0, ss, s, v, sd), Ap.wrote.refl(m, Tu.Own(N.Prog.layout(g), l, s, notes0, 0n)))

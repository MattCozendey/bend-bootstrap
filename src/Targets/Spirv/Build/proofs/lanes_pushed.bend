# A new frame that is a fork is noted at once
# ===========================================
#
# The proof of Pushed of ./lanes_jumps.bend: the code asks whether the lane is in the program and the frame is a fork, and then it is Note.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/lets.bend as Le
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T
import ./lanes_frame.bend as Fr
import ./lanes_note.bend as No
import ./lanes_note_run.bend as Nr
import ./lanes_note_law.bend as Nl

# The question
# ------------

def Asks(+sp: U32, +g: U32) -> Bool:
  Bool.and(Bool.and(U32.is_eq(sp, 1), True{}), Uw.Bit(g))

def Ask() -> Sh.Exp:
  Ma.And(No.Calm(), Ma.And(G.Flags(G.V(Ma.RL())), G.K(1)))

def asked(+vs: List<&2, U32>, +v: Mm.Buffers, +l: U32, +g: U32, +sp: U32, hj: S.Vars.has(vs, G.Join(), 0), hl: S.Vars.has(vs, Ma.RL(), l), hs: S.Vars.has(vs, Ma.Sp(), sp), e: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}) -> R.Is(Ask(), vs, v, Me.Bit(Asks(sp, g))):
  +s = U32.is_eq(sp, 1)
  R.bin(Sh.Bin.and{}, No.Calm(), Ma.And(G.Flags(G.V(Ma.RL())), G.K(1)), vs, v, Me.Bit(Bool.and(s, True{})), Me.Bit(Uw.Bit(g)), Me.Bit(Asks(sp, g)),
    R.bin(Sh.Bin.and{}, G.Safe(), Ma.Eq(G.V(G.Join()), G.K(0)), vs, v, Me.Bit(s), 1, Me.Bit(Bool.and(s, True{})), Jp.eq(Ma.Sp(), G.K(1), vs, v, sp, 1, s, hs, {==}, {==}), Jp.eq(G.Join(), G.K(0), vs, v, 0, 0, True{}, hj, {==}, {==}), Nr.both(s, True{})),
    R.bin(Sh.Bin.and{}, G.Flags(G.V(Ma.RL())), G.K(1), vs, v, g, 1, Me.Bit(Uw.Bit(g)), No.flags(Ma.RL(), vs, v, l, g, hl, e), {==}, Nr.one(g)), Nr.both(Bool.and(s, True{}), Uw.Bit(g)))

# The variables of the frame
# --------------------------

def Ptr(+l: U32, +h: U32) -> Le.Sets():
  [Le.Known{G.KH(), h}, Le.Known{G.KL(), l}]

def yes(+vs: List<&2, U32>, +v: Mm.Buffers, +l: U32, +h: U32, +g: U32, +sp: U32, +room: Le.Room(vs), hj: S.Vars.has(vs, G.Join(), 0), +hl: S.Vars.has(vs, Ma.RL(), l), hh: S.Vars.has(vs, Ma.RH(), h), hs: S.Vars.has(vs, Ma.Sp(), sp), e: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, q: {Asks(sp, g) == True{} : Bool}) ->
  {Me.Code.run(G.Seq(G.Pushed(), G.Top.late()), 0, 0, 0, vs, v) == Me.Code.run(G.Seq(G.Note(), G.Top.late()), 0, 0, 0, Le.Puts(Ptr(l, h), vs), v) : R.End()}:
  +o1 = {[Le.Known{G.KL(), l}] : Le.Sets()}
  +fin = {Me.Code.run(G.Note(), 0, 0, 0, Le.Puts(Ptr(l, h), vs), v) : R.End()}
  Equal.cong(R.End(), R.End(), x => R.Then(x, G.Top.late(), 0, 0), Me.Code.run(G.Pushed(), 0, 0, 0, vs, v), fin,
    R.if.yes(x => {x == fin : R.End()}, Ask(), No.Noting(), Ma.End(), Ma.End(), 0, 0, vs, v, Me.Bit(Asks(sp, g)), asked(vs, v, l, g, sp, hj, hl, hs, e), Wo.bit.yes(Asks(sp, g), q),
      Equal.trans(R.End(), R.Then(Me.Code.run(No.Noting(), 0, 0, 0, vs, v), Ma.End(), 0, 0), Me.Code.run(No.Noting(), 0, 0, 0, vs, v), fin, Jp.nothing(Me.Code.run(No.Noting(), 0, 0, 0, vs, v), 0, 0),
        R.set(x => {x == fin : R.End()}, G.KL(), G.V(Ma.RL()), Ma.Let(G.KH(), G.V(Ma.RH()), G.Note()), 0, 0, vs, v, l, hl,
          R.set(x => {x == fin : R.End()}, G.KH(), G.V(Ma.RH()), G.Note(), 0, 0, Le.Puts(o1, vs), v, h, Le.knows(o1, vs, Ma.RH(), h, room, {==}, hh), {==})))))

def no(+vs: List<&2, U32>, +v: Mm.Buffers, +l: U32, +g: U32, +sp: U32, hj: S.Vars.has(vs, G.Join(), 0), hl: S.Vars.has(vs, Ma.RL(), l), hs: S.Vars.has(vs, Ma.Sp(), sp), ha: S.Vars.has(vs, G.Again(), 0), e: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, q: {Asks(sp, g) == False{} : Bool}) ->
  J.Runs(G.Seq(G.Pushed(), G.Top.late()), vs, v, vs, v):
  Equal.trans(R.End(), Me.Code.run(G.Seq(G.Pushed(), G.Top.late()), 0, 0, 0, vs, v), Me.Code.run(G.Top.late(), 0, 0, 0, vs, v), Some{Me.St{vs, v}},
    Le.seq(G.Pushed(), G.Top.late(), 0, vs, v, vs, v, R.if.no(x => {x == Some{Me.St{vs, v}} : R.End()}, Ask(), No.Noting(), Ma.End(), Ma.End(), 0, 0, vs, v, Me.Bit(Asks(sp, g)), asked(vs, v, l, g, sp, hj, hl, hs, e), Wo.bit.no(Asks(sp, g), q), {==})),
    Nr.late.no(vs, v, ha))

# What the lane tracks does not speak of these two
# ------------------------------------------------

def last(n: Nat, +k: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +s: S.Space, +l: U32, +h: U32, +r: Le.Room(vs), x: J.Last(n, k, vs, v, two, s)) -> J.Last(n, k, Le.Puts(Ptr(l, h), vs), v, two, s):
  match n x:
    case 0n Tuple{a, b}:
      (Le.knows(Ptr(l, h), vs, G.Watch(), 4294967295, r, {==}, a), Le.knows(Ptr(l, h), vs, G.Phase(), 0, r, {==}, b))
    case 1n++p Tuple{+w, Tuple{a, Tuple{b, Inl{Tuple{c, Tuple{+f, Tuple{d, e}}}}}}}:
      (w, (a, (Le.knows(Ptr(l, h), vs, G.Watch(), w, r, {==}, b), Inl{(c, (f, (d, Le.knows(Ptr(l, h), vs, G.Phase(), f, r, {==}, e))))})))
    case 1n++p Tuple{+w, Tuple{a, Tuple{b, Inr{Tuple{c, d}}}}}:
      (w, (a, (Le.knows(Ptr(l, h), vs, G.Watch(), w, r, {==}, b), Inr{(c, Le.knows(Ptr(l, h), vs, G.Phase(), 0, r, {==}, d))})))

def tracks(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space, +l: U32, +h: U32, +r: Le.Room(vs), t: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s)) ->
  J.Tracks(own, es, xs, False{}, False{}, Le.Puts(Ptr(l, h), vs), v, n, ms, two, cs, s):
  match cs t:
    case S.Cells{_, _, _, _} Tuple{Tuple{a, Tuple{b, Tuple{c, Tuple{d, e}}}}, Tuple{f, rest}}:
      ((Le.knows(Ptr(l, h), vs, G.Rel(), Gr.U(Sl.Slice.links(two)), r, {==}, a), (Le.knows(Ptr(l, h), vs, G.On(), 1, r, {==}, b), (Le.knows(Ptr(l, h), vs, G.Ent(), Gr.U(J.Count(own, es, xs)), r, {==}, c), (Le.knows(Ptr(l, h), vs, G.Fc(), Gr.U(J.Offered(own, es)), r, {==}, d), Le.knows(Ptr(l, h), vs, G.Join(), 0, r, {==}, e))))),
        (last(J.Count(own, es, xs), J.Offered(own, es), vs, v, two, s, l, h, r, f), rest))

# The law
# -------

def or.left(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.right(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

def others(+vs: List<&2, U32>, +ws: List<&2, U32>, +l: U32, +h: U32, +r: Le.Room(vs), g: J.Vars.only(Le.Puts(Ptr(l, h), vs), ws, J.Note.vars())) -> J.Vars.only(vs, ws, Con{G.KL(), Con{G.KH(), J.Note.vars()}}):
  +i => +e =>
    +a = U32.is_eq(G.KL(), i)
    +b = U32.is_eq(G.KH(), i)
    +c = J.Words.has(J.Note.vars(), i)
    +e2 = or.right(a, Bool.or(b, c), e)
    +us = {Le.Puts(Ptr(l, h), vs) : List<&2, U32>}
    Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, i, 0), Me.At(U32, us, i, 0), Me.At(U32, vs, i, 0), g(i)(or.right(b, c, e2)),
      Le.but(Ptr(l, h), [G.KL(), G.KH()], vs, r, {==}, {==})(i)((%Equal.sym(Bool, a, False{}, or.left(a, Bool.or(b, c), e)) : {Bool.or(_, Bool.or(b, False{})) == False{} : Bool}; %Equal.sym(Bool, b, False{}, or.left(b, c, e2)) : {Bool.or(_, False{}) == False{} : Bool}; {==})))

def after(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +r: Le.Room(vs), e: {Me.Code.run(G.Seq(G.Pushed(), G.Top.late()), 0, 0, 0, vs, v) == Me.Code.run(G.Seq(G.Note(), G.Top.late()), 0, 0, 0, Le.Puts(Ptr(l, h), vs), v) : R.End()},
  x: J.Notes(G.Seq(G.Note(), G.Top.late()), own, es, xs, Le.Puts(Ptr(l, h), vs), v, n, ms, two, cs, s, f, fs, J.Note.vars())) -> J.Notes(G.Seq(G.Pushed(), G.Top.late()), own, es, xs, vs, v, n, ms, two, cs, s, f, fs, Con{G.KL(), Con{G.KH(), J.Note.vars()}}):
  (+ws, (+u, (+ys, (+m, (run, (a, (b, (c, (d, (g, rest)))))))))) = x
  (ws, (u, (ys, (m, (Equal.trans(R.End(), Me.Code.run(G.Seq(G.Pushed(), G.Top.late()), 0, 0, 0, vs, v), Me.Code.run(G.Seq(G.Note(), G.Top.late()), 0, 0, 0, Le.Puts(Ptr(l, h), vs), v), Some{Me.St{ws, u}}, e, run),
    (a, (b, (c, (d, (others(vs, ws, l, h, r, g), rest))))))))))

# nothing changes
def none(+c: Sh.Code, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +js: List<&2, U32>, run: J.Runs(c, vs, v, vs, v), rm: J.Room(own, es, xs), t: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s)) ->
  J.Notes(c, own, es, xs, vs, v, n, ms, two, cs, s, f, fs, js):
  match cs t:
    case S.Cells{+m, _, _, _} t0:
      (vs, (v, (xs, (m, (run, (Inl{{==}}, (rm, (t0, (A.wrote.refl(m, [Gc.Spot{Nat.sub(S.Space.watch(s, 0n), 1n), 25n}]), (+i => _ => {==}, (+i => _ => {==}, (+i => _ => {==}, (+i => _ => {==}, +i => _ => {==})))))))))))))

def either(q: Bool, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +lane: Nat, +g: U32, +r: Le.Room(vs), +rm: J.Room(own, es, xs), st: J.Stands(lane, cs, s, v), +t: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s), +hj: S.Vars.has(vs, G.Join(), 0), +hl: S.Vars.has(vs, Ma.RL(), l), hh: S.Vars.has(vs, Ma.RH(), h), +h84: S.Vars.has(vs, G.Again(), 0),
  fw: J.Frame.word(n, cs, s, f, fs, l, h), +e: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, +hq: {Asks(T.D(vs, Ma.Sp()), g) == q : Bool}) -> J.Notes(G.Seq(G.Pushed(), G.Top.late()), own, es, xs, vs, v, n, ms, two, cs, s, f, fs, Con{G.KL(), Con{G.KH(), J.Note.vars()}}):
  match q:
    case True{}:
      +us = {Le.Puts(Ptr(l, h), vs) : List<&2, U32>}
      after(own, es, xs, vs, v, n, ms, two, cs, s, f, fs, l, h, r, yes(vs, v, l, h, g, T.D(vs, Ma.Sp()), r, hj, hl, hh, T.held(vs, Ma.Sp(), r, {==}), e, hq),
        Nl.all(own, es, xs, us, v, n, ms, two, cs, s, f, fs, l, h, lane, Le.room.puts(Ptr(l, h), vs, r), rm, Le.knows(Ptr(l, h), vs, G.KL(), l, r, {==}, {==}), Le.knows(Ptr(l, h), vs, G.KH(), h, r, {==}, {==}), Le.knows(Ptr(l, h), vs, G.Again(), 0, r, {==}, h84), st, tracks(own, es, xs, vs, v, n, ms, two, cs, s, l, h, r, t), fw))
    case False{}:
      none(G.Seq(G.Pushed(), G.Top.late()), own, es, xs, vs, v, n, ms, two, cs, s, f, fs, Con{G.KL(), Con{G.KH(), J.Note.vars()}}, no(vs, v, l, g, T.D(vs, Ma.Sp()), hj, hl, T.held(vs, Ma.Sp(), r, {==}), h84, e, hq), rm, t)

def words(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space, t: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s)) -> Lw.Words(S.Cells.mem(cs), n, ms, v, 1, 0n):
  match cs t:
    case S.Cells{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, x}}}}}}:
      x

def flag(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +lane: Nat, +r: Le.Room(vs), +rm: J.Room(own, es, xs), st: J.Stands(lane, cs, s, v), +t: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s), +hj: S.Vars.has(vs, G.Join(), 0), +hl: S.Vars.has(vs, Ma.RL(), l), hh: S.Vars.has(vs, Ma.RH(), h), +h84: S.Vars.has(vs, G.Again(), 0),
  fw: J.Frame.word(n, cs, s, f, fs, l, h), x: Fr.Flags.read(v, l)) -> J.Notes(G.Seq(G.Pushed(), G.Top.late()), own, es, xs, vs, v, n, ms, two, cs, s, f, fs, Con{G.KL(), Con{G.KH(), J.Note.vars()}}):
  (+g, +e) = x
  either(Asks(T.D(vs, Ma.Sp()), g), own, es, xs, vs, v, n, ms, two, cs, s, f, fs, l, h, lane, g, r, rm, st, t, hj, hl, hh, h84, fw, e, {==})

# the lane can read the flags
def reads(+n: Lr.Nums, +ms: Lw.Marks(), +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +v: Mm.Buffers, +lane: Nat, st: J.Stands(lane, cs, s, v), fw: J.Frame.word(n, cs, s, f, fs, l, h), ws: Lw.Words(S.Cells.mem(cs), n, ms, v, 1, 0n)) -> Fr.Flags.read(v, l):
  (_, (_, (+q, (+fq, (+pg, _))))) = st
  Fr.flags(n, ms, cs, s, f, fs, l, h, v, q, fq, pg, fw, ws)

# LEMMA
def pushed.law() -> J.Pushed.law():
  +lane => +own => +es => +xs => +vs => +v => +n => +ms => +two => +cs => +s => +f => +fs => +l => +h => +long => +rm => +st => +t => +hl => hh => +h84 => +fw =>
    flag(own, es, xs, vs, v, n, ms, two, cs, s, f, fs, l, h, lane, T.room(vs, long), rm, st, t, Jp.joined(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s, t), hl, hh, h84, fw, reads(n, ms, cs, s, f, fs, l, h, v, lane, st, fw, words(own, es, xs, vs, v, n, ms, two, cs, s, t)))

# The call beside, when the first lane runs it itself
# ===================================================
#
# Beside of ../../Machine/group.bend: the lane comes to the call beside, another lane has it still, and this lane may not leave its place or does not want to: not all conditions of Park hold (Parks). Then its last entry goes
# into the phase 2 (self), and it watches the frame of this call from now on. alone.law() says it. It holds for each reason not to park: it waited long enough (solo), its turns are over, a stop is wished, there are
# arrays, the nursery is another one, or there is no space for the place.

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
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_beside_none.bend as No
import ./lanes_control.bend as Co

# The statement
# -------------

# whether the lane parks its place. The words: solo, the turns left, Wish, Flat, the registers 16, 18 and Reg.lim(), and how large a frame is
def Parks(+solo: U32, +turns: U32, +wish: U32, +flat: U32, +hp: U32, +to: U32, +li: U32, +tw: U32) -> Bool:
  Bool.and(Bool.and(Bool.and(U32.is_eq(solo, 0), U32.is_ne(turns, 0)), U32.is_eq(wish, 0)), Bool.and(U32.is_eq(flat, 0), Bool.and(U32.is_eq(to, li), U32.is_lt(U32.add(hp, U32.add(O.Left(tw, 3n), 192)), to))))

def Stays(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(U32, solo => Hp.Ex(U32, turns => Hp.Ex(U32, wish => Hp.Ex(U32, flat => Hp.Ex(U32, hp => Hp.Ex(U32, to => Hp.Ex(U32, li => Gc.And(S.Link.is(v, two, G.At.solo(), solo), Gc.And(S.Vars.has(vs, Ma.Left(), turns), Gc.And(S.Vars.has(vs, G.Wish(), wish), Gc.And(S.Vars.has(vs, G.Flat(), flat),
    Gc.And(S.Control.is(v, 16, hp), Gc.And(S.Control.is(v, 18, to), Gc.And(S.Control.is(v, G.Reg.lim(), li), {Parks(solo, turns, wish, flat, hp, to, li, Gr.U(two)) == False{} : Bool}))))))))))))))

def Self(+id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames()) -> S.Entry:
  S.Entry{id, o, S.Phase.self{r9}, fs}

# the word of the phase of the last of c entries
def Phase.word(+two: Nat, +c: Nat) -> U32:
  J.Link.word(two, Gr.U(Nat.add(65n, Nat.double(c))))

def Taken(+es: List<&2, S.Entry>, +c: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m => J.Runs(G.Seq(G.Beside(), G.Top.late()), vs, v, ws, u) & J.Tracks(None{}, es, Nil{}, False{}, False{}, ws, u, n, ms, two, S.Cells.with(cs, m), s) &
    Nw.Room.now(m, s, J.Count(None{}, es, Nil{})) & S.Wrote(S.Cells.mem(cs), m, [J.Watch.spot(s)]) & J.Sets(vs, ws, J.Beside.vars()) & J.Writes(v, u, [J.Link.word(two, G.At.solo()), Phase.word(two, c)], Con{J.Root(s, c), Con{U32.inc(J.Root(s, c)), J.Top.words(s)}})>>>

# STATEMENT. b: the bank; j: what the record says there, which is no value (2) and no "nobody gives it" (3); r9: the call beside with the value that came to the frame
def Alone.law() -> Type:
  @+lane: Nat -> @+es: List<&2, S.Entry> -> @+as: List<&2, S.Entry> -> @+id: Nat -> @+o: S.Offer -> @+r9: Nc.Beside -> @+fs: S.Frames() -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+cs: S.Cells -> @+s: S.Space ->
  @+l: U32 -> @+h: U32 -> @+gl: U32 -> @+gh: U32 -> @+b: U32 -> @+j: U32 -> @+ready: U32 -> J.Last.given(es, as, id, o, fs) -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> Sw.Small(two) -> J.Room(None{}, es, Nil{}) -> J.Stands(lane, cs, s, v) ->
  J.Tracks(None{}, es, Nil{}, False{}, True{}, vs, v, n, ms, two, cs, s) -> Nw.Room.now(S.Cells.mem(cs), s, J.Count(None{}, es, Nil{})) -> S.Vars.has(vs, G.KL(), l) -> S.Vars.has(vs, G.KH(), h) -> S.Vars.has(vs, G.Again(), 0) -> S.Vars.has(vs, G.Bank(), b) -> S.Vars.has(vs, G.Me(), 0) -> S.Vars.has(vs, G.Aside(), 0) -> S.Vars.has(vs, Ma.Two(), Gr.U(two)) ->
  J.Kept.in(es, cs, v) -> J.Walks(vs, v, s, List.length(&2, S.Entry, as), l, h, gl, gh) -> J.Beside.frame(n, cs, s, r9, fs, gl, gh) -> S.Note.is(v, id, U32.add(2, b), j) -> {U32.is_eq(j, 2) == False{} : Bool} -> {U32.is_eq(j, 3) == False{} : Bool} -> S.Vars.has(vs, G.Ready(), ready) -> No.Waits(ready, List.length(&2, S.Entry, as)) ->
  Stays(vs, v, two) -> Taken(List.append(&2, S.Entry, as, [Self(id, o, r9, fs)]), List.length(&2, S.Entry, as), vs, v, n, ms, two, cs, s)

# The run
# -------

def eq.no(+j: U32, +k: U32, h: {U32.is_eq(j, k) == False{} : Bool}) -> {Me.Bin.eval(Sh.Bin.eq{}, j, k) == Some{0} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(j, k), False{}, h) : {Some{Me.Bit(_)} == Some{0} : Maybe<&2, U32>}
  {==}

def last.phase(+a: Nat) -> {U32.add(63, O.Left(Gr.U(1n+a), 1n)) == Gr.U(Nat.add(65n, Nat.double(a))) : U32}:
  %Equal.sym(U32, O.Left(Gr.U(1n+a), 1n), Gr.U(Nat.double(1n+a)), Fn.left(1n, 1n+a)) : {U32.add(63, _) == Gr.U(Nat.add(65n, Nat.double(a))) : U32}
  Gr.eq([a], [], Gr.G.a{Gr.G.k{63}, Gr.G.n{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}}, Gr.G.n{Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}}, {==})

# the question whether to park
def asks(+us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +rl: U32, +solo: U32, +turns: U32, +wish: U32, +flat: U32, +hp: U32, +to: U32, +li: U32, +tw: U32, hr: T.Ev(G.V(G.Rel()), us, vs, cs, v, rl), h1: {St.Get(cs, v, 0, U32.add(rl, G.At.solo())) == Some{solo} : Maybe<&2, U32>}, h2: T.Ev(G.V(Ma.Left()), us, vs, cs, v, turns), h3: T.Ev(G.V(G.Wish()), us, vs, cs, v, wish), h4: T.Ev(G.V(G.Flat()), us, vs, cs, v, flat),
  h5: {St.Get(cs, v, 0, 16) == Some{hp} : Maybe<&2, U32>}, +h6: {St.Get(cs, v, 0, 18) == Some{to} : Maybe<&2, U32>}, h7: {St.Get(cs, v, 0, G.Reg.lim()) == Some{li} : Maybe<&2, U32>}, h8: T.Ev(G.V(Ma.Two()), us, vs, cs, v, tw)) -> T.Ev(Be.Asks(), us, vs, cs, v, Me.Bit(Parks(solo, turns, wish, flat, hp, to, li, tw))):
  +q1 = U32.is_eq(solo, 0)
  +q2 = U32.is_ne(turns, 0)
  +q3 = U32.is_eq(wish, 0)
  +q4 = U32.is_eq(flat, 0)
  +q5 = U32.is_eq(to, li)
  +sz = U32.add(O.Left(tw, 3n), 192)
  +q6 = U32.is_lt(U32.add(hp, sz), to)
  +e1 = {Ma.Eq(G.M(G.K(G.At.solo())), G.K(0)) : Sh.Exp}
  +e2 = {Ma.Ne(G.V(Ma.Left()), G.K(0)) : Sh.Exp}
  +e3 = {Ma.Eq(G.V(G.Wish()), G.K(0)) : Sh.Exp}
  +e4 = {Ma.Eq(G.V(G.Flat()), G.K(0)) : Sh.Exp}
  +e5 = {Ma.Eq(G.Reg(18), G.Reg(G.Reg.lim())) : Sh.Exp}
  +e6 = {Ma.Lt(Ma.Add(G.Reg(16), G.Park.bytes()), G.Reg(18)) : Sh.Exp}
  +o1 = Bool.and(q1, q2)
  +o2 = Bool.and(o1, q3)
  +o3 = Bool.and(q5, q6)
  +o4 = Bool.and(q4, o3)
  T.ev.op(Sh.Bin.and{}, Ma.And(Ma.And(e1, e2), e3), Ma.And(e4, Ma.And(e5, e6)), us, vs, cs, v, Me.Bit(o2), Me.Bit(o4), Me.Bit(Bool.and(o2, o4)),
    T.ev.op(Sh.Bin.and{}, Ma.And(e1, e2), e3, us, vs, cs, v, Me.Bit(o1), Me.Bit(q3), Me.Bit(o2),
      T.ev.op(Sh.Bin.and{}, e1, e2, us, vs, cs, v, Me.Bit(q1), Me.Bit(q2), Me.Bit(o1),
        T.ev.op(Sh.Bin.eq{}, G.M(G.K(G.At.solo())), G.K(0), us, vs, cs, v, solo, 0, Me.Bit(q1), T.ev.at(0, Ma.Add(G.V(G.Rel()), G.K(G.At.solo())), us, vs, cs, v, U32.add(rl, G.At.solo()), solo, T.ev.op(Sh.Bin.add{}, G.V(G.Rel()), G.K(G.At.solo()), us, vs, cs, v, rl, G.At.solo(), U32.add(rl, G.At.solo()), hr, {==}, {==}), h1), {==}, {==}),
        T.ev.op(Sh.Bin.ne{}, G.V(Ma.Left()), G.K(0), us, vs, cs, v, turns, 0, Me.Bit(q2), h2, {==}, {==}), Nr.both(q1, q2)),
      T.ev.op(Sh.Bin.eq{}, G.V(G.Wish()), G.K(0), us, vs, cs, v, wish, 0, Me.Bit(q3), h3, {==}, {==}), Nr.both(o1, q3)),
    T.ev.op(Sh.Bin.and{}, e4, Ma.And(e5, e6), us, vs, cs, v, Me.Bit(q4), Me.Bit(o3), Me.Bit(o4),
      T.ev.op(Sh.Bin.eq{}, G.V(G.Flat()), G.K(0), us, vs, cs, v, flat, 0, Me.Bit(q4), h4, {==}, {==}),
      T.ev.op(Sh.Bin.and{}, e5, e6, us, vs, cs, v, Me.Bit(q5), Me.Bit(q6), Me.Bit(o3),
        T.ev.op(Sh.Bin.eq{}, G.Reg(18), G.Reg(G.Reg.lim()), us, vs, cs, v, to, li, Me.Bit(q5), T.ev.at(0, G.K(18), us, vs, cs, v, 18, to, {==}, h6), T.ev.at(0, G.K(G.Reg.lim()), us, vs, cs, v, G.Reg.lim(), li, {==}, h7), {==}),
        T.ev.op(Sh.Bin.lt{}, Ma.Add(G.Reg(16), G.Park.bytes()), G.Reg(18), us, vs, cs, v, U32.add(hp, sz), to, Me.Bit(q6),
          T.ev.op(Sh.Bin.add{}, G.Reg(16), G.Park.bytes(), us, vs, cs, v, hp, sz, U32.add(hp, sz), T.ev.at(0, G.K(16), us, vs, cs, v, 16, hp, {==}, h5),
            T.ev.op(Sh.Bin.add{}, Ma.Shl(G.V(Ma.Two()), 3), G.K(192), us, vs, cs, v, O.Left(tw, 3n), 192, sz, T.ev.op(Sh.Bin.shl{}, G.V(Ma.Two()), G.K(3), us, vs, cs, v, tw, 3, O.Left(tw, 3n), h8, {==}, Wo.shl(tw, 3)), {==}, {==}), {==}),
          T.ev.at(0, G.K(18), us, vs, cs, v, 18, to, {==}, h6), {==}), Nr.both(q5, q6)), Nr.both(q4, o3)), Nr.both(o2, o4))

# the writes in control: the phase 2, and solo 0
def Cc(+two: Nat, +a: Nat) -> St.Stores():
  [St.Store{0, Phase.word(two, a), 2}, St.Store{0, J.Link.word(two, G.At.solo()), 0}]

def Cs(+two: Nat, +a: Nat, +g: U32, +gh: U32, +p: U32) -> St.Stores():
  Con{St.Store{0, Phase.word(two, a), 2}, Con{St.Store{0, J.Link.word(two, G.At.solo()), 0}, Nr.Cs2(g, gh, p)}}

def Us(+a: Nat, +p: U32, +j: U32) -> Le.Sets():
  [Le.Known{G.Spec(), Gr.U(1n+a)}, Le.Known{G.U0(), p}, Le.Known{G.J(), j}]

def alone.run(+ws: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +b: Nat, +a: Nat, +q: Nat, +id: Nat, +g: U32, +gh: U32, +bk: U32, +j: U32, +rd: U32, +solo: U32, +turns: U32, +wish: U32, +flat: U32, +hp: U32, +to: U32, +li: U32, +room: Le.Room(ws), +fq: Wa.Fits16(q), +le: Nl.Long(b, q), +ha8: Gc.Le(1n+a, 8n),
  +bs: {Me.Read(v, 0, G.Reg.base()) == Some{Cd.Low8(Nat.add(960n, b))} : Maybe<&2, U32>}, +hr: S.Vars.has(ws, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: S.Vars.has(ws, G.Ent(), Gr.U(1n+a)), +hc: S.Vars.has(ws, G.Came(), 1), +hg: S.Vars.has(ws, G.GL(), g), +hgh: S.Vars.has(ws, G.GH(), gh), +hph: S.Vars.has(ws, G.Phase(), 1), +hbk: S.Vars.has(ws, G.Bank(), bk),
  +hrd: S.Vars.has(ws, G.Ready(), rd), +hme: S.Vars.has(ws, G.Me(), 0), +has: S.Vars.has(ws, G.Aside(), 0), +htw: S.Vars.has(ws, Ma.Two(), Gr.U(two)), +hle: S.Vars.has(ws, Ma.Left(), turns), +hwi: S.Vars.has(ws, G.Wish(), wish), +hfl: S.Vars.has(ws, G.Flat(), flat), +nz: {U32.is_eq(g, 0) == False{} : Bool}, +l64: S.Link.is(v, two, Pd.At64(a), S.Bytes(id)),
  +f: {N.fits(Nu.n32(), Nat.mul(8n, id)) == True{} : Bool}, +jn: S.Note.is(v, id, U32.add(2, bk), j), +n2: {U32.is_eq(j, 2) == False{} : Bool}, +n3: {U32.is_eq(j, 3) == False{} : Bool}, +w: No.Waits(rd, a), +c1: S.Link.is(v, two, G.At.solo(), solo), +c2: S.Control.is(v, 16, hp), +c3: S.Control.is(v, 18, to), +c4: S.Control.is(v, G.Reg.lim(), li),
  +pk: {Parks(solo, turns, wish, flat, hp, to, li, Gr.U(two)) == False{} : Bool}, +i65: W.In(v, 0, Phase.word(two, a)), t2: St.There(Nr.Cs2(g, gh, Ls.At(Nl.Spot(b, a))), v)) ->
  {Me.Code.run(Be.Rest(), 0, 0, 0, ws, v) == Some{Me.St{Me.With(U32, Le.Puts(Us(a, Ls.At(Nl.Spot(b, a)), j), ws), G.Again(), 0, 1), St.After(Cs(two, a, g, gh, Ls.At(Nl.Spot(b, a))), v)}} : R.End()}:
  (+i2, (+i1, _)) = t2
  +p = Ls.At(Nl.Spot(b, a))
  +rl = Gr.U(Sl.Slice.links(two))
  +s1 = {[St.Store{1, p, g}] : St.Stores()}
  +s2 = {Nr.Cs2(g, gh, p) : St.Stores()}
  +s3 = {Con{St.Store{0, J.Link.word(two, G.At.solo()), 0}, s2} : St.Stores()}
  +s4 = {Cs(two, a, g, gh, p) : St.Stores()}
  +u1 = {[Le.Known{G.J(), j}] : Le.Sets()}
  +u2 = {Con{Le.Known{G.U0(), p}, u1} : Le.Sets()}
  +u3 = {Us(a, p, j) : Le.Sets()}
  +e = {Some{Me.St{Me.With(U32, Le.Puts(u3, ws), G.Again(), 0, 1), St.After(s4, v)}} : R.End()}
  +t0 = {(i2, (i1, Unit{})) : St.There(s2, v)}
  +i122 = T.in.read(v, 0, J.Link.word(two, G.At.solo()), solo, c1)
  +t3 = {(i122, t0) : St.There(s3, v)}
  +t4 = {(i65, t3) : St.There(s4, v)}
  +ask = {Ma.Join(G.Entry.done(Be.Last()), Ma.Eq(G.V(G.J()), G.K(2))) : Sh.Exp}
  +d6 = {G.Tops() : Sh.Code}
  +d5 = {Ma.Let(G.Spec(), G.V(G.Ent()), d6) : Sh.Code}
  +d4 = {G.Hold(G.Last(1), G.K(2), d5) : Sh.Code}
  +d2 = {Ma.Put(1, Ma.Add(G.V(G.U0()), G.K(1)), G.V(G.GH()), Be.Stays()) : Sh.Code}
  Be.if.yes(Be.Found(), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), Be.Own(), Be.Offers(), Ma.End()}, Be.Lost(), Nil{}, ws, Nil{}, v, Me.Bit(Bool.and(True{}, U32.is_ne(g, 0))), e, room, {==}, Unit{}, Be.found(ws, v, g, hc, hg), Wo.bit.yes(Bool.and(True{}, U32.is_ne(g, 0)), Be.not.zero(g, nz)),
    Be.if.no(Ma.Eq(G.V(G.Phase()), G.K(3)), Be.Own(), Be.Offers(), Nil{}, ws, Nil{}, v, 0, e, room, {==}, Unit{}, T.ev.op(Sh.Bin.eq{}, G.V(G.Phase()), G.K(3), Nil{}, ws, Nil{}, v, 1, 3, 0, hph, {==}, {==}), {==},
      T.go.set(G.J(), G.Rec(G.M(G.Last(0)), Ma.Add(G.K(2), G.V(G.Bank()))), Sh.Code.if{ask, G.Deliver.last(), Be.Waits(), Ma.End()}, Nil{}, ws, Nil{}, v, j, e, room, {==}, Unit{},
        No.noted(Nil{}, ws, v, id, G.M(G.Last(0)), Ma.Add(G.K(2), G.V(G.Bank())), U32.add(2, bk), j, No.record(Nil{}, ws, v, two, a, S.Bytes(id), hr, he, l64), T.ev.op(Sh.Bin.add{}, G.K(2), G.V(G.Bank()), Nil{}, ws, Nil{}, v, 2, bk, U32.add(2, bk), {==}, hbk, {==}), f, jn),
        Be.if.no(ask, G.Deliver.last(), Be.Waits(), u1, ws, Nil{}, v, 0, e, room, {==}, Unit{},
          T.ev.op(Sh.Bin.or{}, G.Entry.done(Be.Last()), Ma.Eq(G.V(G.J()), G.K(2)), u1, ws, Nil{}, v, 0, 0, 0, (%w : T.Ev(G.Entry.done(Be.Last()), u1, ws, Nil{}, v, _); No.ready(u1, ws, Nil{}, v, a, rd, ha8, hrd, he)), T.ev.op(Sh.Bin.eq{}, G.V(G.J()), G.K(2), u1, ws, Nil{}, v, j, 2, 0, {==}, {==}, eq.no(j, 2, n2)), {==}), {==},
          Be.if.no(Ma.Eq(G.V(G.J()), G.K(3)), G.Pop(), Sh.Code.if{G.Lent(), G.Leave(), G.Root.put(Be.Last(), G.V(G.GL()), G.V(G.GH()), Be.Stays()), Ma.End()}, u1, ws, Nil{}, v, 0, e, room, {==}, Unit{}, T.ev.op(Sh.Bin.eq{}, G.V(G.J()), G.K(3), u1, ws, Nil{}, v, j, 3, 0, {==}, {==}, eq.no(j, 3, n3)), {==},
            Be.if.no(G.Lent(), G.Leave(), G.Root.put(Be.Last(), G.V(G.GL()), G.V(G.GH()), Be.Stays()), u1, ws, Nil{}, v, 0, e, room, {==}, Unit{}, T.ev.op(Sh.Bin.or{}, G.V(G.Me()), G.V(G.Aside()), u1, ws, Nil{}, v, 0, 0, 0, hme, has, {==}), {==},
              T.go.set(G.U0(), G.Root(Be.Last()), Ma.Put(1, G.V(G.U0()), G.V(G.GL()), d2), u1, ws, Nil{}, v, p, e, room, {==}, Unit{}, Be.place(u1, ws, Nil{}, v, b, a, q, fq, le, bs, he),
                T.go.put(1, G.V(G.U0()), G.V(G.GL()), d2, u2, ws, Nil{}, v, p, g, e, room, {==}, Unit{}, {==}, hg, i1,
                  T.go.put(1, Ma.Add(G.V(G.U0()), G.K(1)), G.V(G.GH()), Be.Stays(), u2, ws, s1, v, U32.add(p, 1), gh, e, room, {==}, (i1, Unit{}), {==}, hgh, i2,
                    Be.if.no(Be.Asks(), G.Park(), Be.Alone(), u2, ws, s2, v, Me.Bit(Parks(solo, turns, wish, flat, hp, to, li, Gr.U(two))), e, room, {==}, t0, asks(u2, ws, s2, v, rl, solo, turns, wish, flat, hp, to, li, Gr.U(two), hr, c1, hle, hwi, hfl, c2, c3, c4, htw), Wo.bit.no(Parks(solo, turns, wish, flat, hp, to, li, Gr.U(two)), pk),
                      T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(G.At.solo())), G.K(0), d4, u2, ws, s2, v, J.Link.word(two, G.At.solo()), 0, e, room, {==}, t0, T.ev.op(Sh.Bin.add{}, G.V(G.Rel()), G.K(G.At.solo()), u2, ws, s2, v, rl, G.At.solo(), U32.add(rl, G.At.solo()), hr, {==}, {==}), {==}, i122,
                        T.go.put(0, Ma.Add(G.V(G.Rel()), G.Last(1)), G.K(2), d5, u2, ws, s3, v, Phase.word(two, a), 2, e, room, {==}, t3,
                          (%last.phase(a) : T.Ev(Ma.Add(G.V(G.Rel()), G.Last(1)), u2, ws, s3, v, U32.add(rl, _));
                            T.ev.op(Sh.Bin.add{}, G.V(G.Rel()), G.Last(1), u2, ws, s3, v, rl, U32.add(63, O.Left(Gr.U(1n+a), 1n)), U32.add(rl, U32.add(63, O.Left(Gr.U(1n+a), 1n))), hr,
                              T.ev.op(Sh.Bin.add{}, G.K(63), Ma.Shl(G.V(G.Ent()), 1), u2, ws, s3, v, 63, O.Left(Gr.U(1n+a), 1n), U32.add(63, O.Left(Gr.U(1n+a), 1n)), {==}, T.ev.op(Sh.Bin.shl{}, G.V(G.Ent()), G.K(1), u2, ws, s3, v, Gr.U(1n+a), 1, O.Left(Gr.U(1n+a), 1n), he, {==}, Wo.shl(Gr.U(1n+a), 1)), {==}), {==})), {==}, i65,
                          T.go.set(G.Spec(), G.V(G.Ent()), d6, u2, ws, s4, v, Gr.U(1n+a), e, room, {==}, t4, he, {==})))))))))))))

# Where the two words are
# -----------------------

def L(+two: Nat) -> Nat:
  Sl.Slice.links(two)

def small(+two: Nat, sm: Sw.Small(two)) -> Co.Fits(Nat.add(128n, L(two))):
  (a, _) = sm
  a

def fit(+two: Nat, +i: Nat, +sm: Sw.Small(two), +h: Gc.Le(i, 128n)) -> Co.Fits(Nat.add(L(two), i)):
  N.fits.le(Nu.n32(), Nat.add(L(two), i), Nat.add(128n, L(two)), Li.le([L(two), i], [Li.Two{Li.E.v{1n}, Li.E.k{128n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, (h, Unit{}), {==}), small(two, sm))

def last.few(+a: Nat, +ha8: Gc.Le(1n+a, 8n)) -> Gc.Le(Nat.add(65n, Nat.double(a)), 79n):
  K.le.trans(Nat.add(65n, Nat.double(a)), Nat.add(63n, 2n+Nat.double(a)), 79n, Li.le([a], [], Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}, Li.E.a{Li.E.k{63n}, Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}}, Unit{}, {==}), Co.twice(a, 8n, ha8))

# they are not before the word hi
def outs(+two: Nat, +a: Nat, +lo: Nat, +hi: Nat, +sm: Sw.Small(two), +ha8: Gc.Le(1n+a, 8n), h1: Gc.Le(hi, Nat.add(L(two), Nat.add(65n, Nat.double(a)))), h2: Gc.Le(hi, Nat.add(L(two), 122n))) -> Co.Out(Cc(two, a), lo, hi):
  ((Nat.add(L(two), Nat.add(65n, Nat.double(a))), (Co.link.at(two, Nat.add(65n, Nat.double(a))), (fit(two, Nat.add(65n, Nat.double(a)), sm, K.le.trans(Nat.add(65n, Nat.double(a)), 79n, 128n, last.few(a, ha8), {==})), Inr{h1}))),
    ((Nat.add(L(two), 122n), (Co.link.at(two, 122n), (fit(two, 122n, sm, {==}), Inr{h2}))), Unit{}))

def out.regs(+two: Nat, +a: Nat, +sm: Sw.Small(two), +ha8: Gc.Le(1n+a, 8n)) -> Co.Out(Cc(two, a), 0n, 64n):
  outs(two, a, 0n, 64n, sm, ha8, Li.le([L(two), a], [], Li.E.k{64n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{1n}}}}, Unit{}, {==}), Li.le([L(two)], [], Li.E.k{64n}, Li.E.a{Li.E.v{0n}, Li.E.k{122n}}, Unit{}, {==}))

def below(+two: Nat, +x: Nat, +h: Gc.Le(x, 122n)) -> Gc.Le(Nat.add(L(two), x), Nat.add(L(two), 122n)):
  Li.le([L(two), x], [Li.Two{Li.E.v{1n}, Li.E.k{122n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.k{122n}}, (h, Unit{}), {==})

def out.offers(+two: Nat, +a: Nat, +sm: Sw.Small(two), +ha8: Gc.Le(1n+a, 8n)) -> Co.Out(Cc(two, a), Nat.add(L(two), 64n), Nat.add(L(two), Nat.add(64n, Nat.double(a)))):
  outs(two, a, Nat.add(L(two), 64n), Nat.add(L(two), Nat.add(64n, Nat.double(a))), sm, ha8, Li.le([L(two), a], [], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{1n}}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{1n}}}}, Unit{}, {==}),
    below(two, Nat.add(64n, Nat.double(a)), Wa.before(Nat.add(64n, Nat.double(a)), 122n, K.le.trans(Nat.add(65n, Nat.double(a)), 79n, 122n, last.few(a, ha8), {==}))))

def out.last(+two: Nat, +a: Nat, +sm: Sw.Small(two), +ha8: Gc.Le(1n+a, 8n)) -> Co.Out(Cc(two, a), Nat.add(L(two), 64n), Nat.add(L(two), Nat.add(65n, Nat.double(a)))):
  outs(two, a, Nat.add(L(two), 64n), Nat.add(L(two), Nat.add(65n, Nat.double(a))), sm, ha8, K.le.refl(Nat.add(L(two), Nat.add(65n, Nat.double(a)))), below(two, Nat.add(65n, Nat.double(a)), K.le.trans(Nat.add(65n, Nat.double(a)), 79n, 122n, last.few(a, ha8), {==})))

# The entries after it
# --------------------

def offers.snoc(as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +v: Mm.Buffers, +two: Nat, +i: Nat, h: S.Offers.at(as, v, two, Pd.At64(i)), x: S.Link.is(v, two, Pd.At64(Nat.add(i, List.length(&2, S.Entry, as))), S.Bytes(id)), z: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(Nat.add(i, List.length(&2, S.Entry, as))))), 2)) ->
  S.Offers.at(List.append(&2, S.Entry, as, [Self(id, o, r9, fs)]), v, two, Pd.At64(i)):
  match as h x z:
    case Nil{} _ x0 z0:
      (((%K.add.zero(i) : S.Link.is(v, two, Pd.At64(_), S.Bytes(id)); x0), (%Equal.sym(U32, U32.inc(Pd.At64(i)), Gr.U(Nat.add(65n, Nat.double(Nat.add(i, 0n)))), At.word.first(i)) : S.Link.is(v, two, _, 2); z0)), Unit{})
    case Con{S.Entry.closed{_, _}, +rest} Tuple{ab, more} x0 z0:
      (ab, Co.offers.next(List.append(&2, S.Entry, rest, [Self(id, o, r9, fs)]), i, v, two, offers.snoc(rest, id, o, r9, fs, v, two, 1n+i, Co.offers.back(rest, i, v, two, more), (%K.add.succ(i, List.length(&2, S.Entry, rest)) : S.Link.is(v, two, Pd.At64(_), S.Bytes(id)); x0), (%K.add.succ(i, List.length(&2, S.Entry, rest)) : S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(_))), 2); z0))))
    case Con{S.Entry{_, _, _, _}, +rest} Tuple{ab, more} x0 z0:
      (ab, Co.offers.next(List.append(&2, S.Entry, rest, [Self(id, o, r9, fs)]), i, v, two, offers.snoc(rest, id, o, r9, fs, v, two, 1n+i, Co.offers.back(rest, i, v, two, more), (%K.add.succ(i, List.length(&2, S.Entry, rest)) : S.Link.is(v, two, Pd.At64(_), S.Bytes(id)); x0), (%K.add.succ(i, List.length(&2, S.Entry, rest)) : S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(_))), 2); z0))))

def open.self(as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +h: {S.Entries.open(as) == Nil{} : List<&2, Nat>}) -> {S.Entries.open(List.append(&2, S.Entry, as, [Self(id, o, r9, fs)])) == Nil{} : List<&2, Nat>}:
  match as:
    case Nil{}:
      {==}
    case Con{S.Entry{+id9, _, S.Phase.open{}, _}, +rest}:
      K.ff({Con{id9, S.Entries.open(List.append(&2, S.Entry, rest, [Self(id, o, r9, fs)]))} == Nil{} : List<&2, Nat>}, Equal.cong(List<&2, Nat>, Bool, z => Pd.Open.none(z), Con{id9, S.Entries.open(rest)}, Nil{}, h))
    case Con{S.Entry{_, _, S.Phase.given{}, _}, +rest}:
      open.self(rest, id, o, r9, fs, h)
    case Con{S.Entry{_, _, S.Phase.self{_}, _}, +rest}:
      open.self(rest, id, o, r9, fs, h)
    case Con{S.Entry.closed{_, _}, +rest}:
      open.self(rest, id, o, r9, fs, h)

def app.length(xs: List<&2, S.Entry>, +ys: List<&2, S.Entry>) -> {List.length(&2, S.Entry, List.append(&2, S.Entry, xs, ys)) == Nat.add(List.length(&2, S.Entry, xs), List.length(&2, S.Entry, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, S.Entry, List.append(&2, S.Entry, rest, ys)), Nat.add(List.length(&2, S.Entry, rest), List.length(&2, S.Entry, ys)), app.length(rest, ys))

def too.many(-A: Data, +d: Nat, h: Gc.Le(1n+d, d)) -> A:
  K.ft(A, Equal.trans(Bool, True{}, Nat.is_eq(d, d), False{}, Equal.sym(Bool, Nat.is_eq(d, d), True{}, Pd.is.same(d)), Wa.ne.above(d, d, h)))

# no entry of as is open
def none.open(os: List<&2, S.Entry>, +as: List<&2, S.Entry>, +ds: List<&2, S.Entry>, +e: {as == List.append(&2, S.Entry, ds, os) : List<&2, S.Entry>}, +op: {S.Entries.open(ds) == Nil{} : List<&2, Nat>}, +f: {List.length(&2, S.Entry, as) == List.length(&2, S.Entry, ds) : Nat}) -> {S.Entries.open(as) == Nil{} : List<&2, Nat>}:
  match os e:
    case Nil{} +e0:
      %Equal.sym(List<&2, S.Entry>, as, ds, Equal.trans(List<&2, S.Entry>, as, List.append(&2, S.Entry, ds, Nil{}), ds, e0, Pd.app.nil(ds))) : {S.Entries.open(_) == Nil{} : List<&2, Nat>}
      op
    case Con{+x, +rest} +e0:
      +d = List.length(&2, S.Entry, ds)
      +c = List.length(&2, S.Entry, rest)
      +g = {Equal.trans(Nat, Nat.add(d, 1n+c), List.length(&2, S.Entry, List.append(&2, S.Entry, ds, Con{x, rest})), d, Equal.sym(Nat, List.length(&2, S.Entry, List.append(&2, S.Entry, ds, Con{x, rest})), Nat.add(d, 1n+c), app.length(ds, Con{x, rest})), (%e0 : {List.length(&2, S.Entry, _) == d : Nat}; f)) : {Nat.add(d, 1n+c) == d : Nat}}
      too.many({S.Entries.open(as) == Nil{} : List<&2, Nat>}, d, (%g : Gc.Le(1n+d, _); %Equal.sym(Nat, Nat.add(d, 1n+c), 1n+Nat.add(d, c), K.add.succ(d, c)) : Gc.Le(1n+d, _); K.le.add(d, c)))

def split.of(+as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +k: Nat, +ek: {k == 1n+List.length(&2, S.Entry, as) : Nat}, h: Pd.Splits(None{}, as, k)) -> J.Split(None{}, List.append(&2, S.Entry, as, [Self(id, o, r9, fs)]), k):
  match h:
    case Inl{+sp}:
      too.many(J.Split(None{}, List.append(&2, S.Entry, as, [Self(id, o, r9, fs)]), k), List.length(&2, S.Entry, as), (%ek : Gc.Le(_, List.length(&2, S.Entry, as)); At.split.le(None{}, as, k, sp)))
    case Inr{Tuple{_, Tuple{+ds, Tuple{+os, Tuple{+e, Tuple{+op, Tuple{_, +f}}}}}}}:
      +es = {List.append(&2, S.Entry, as, [Self(id, o, r9, fs)]) : List<&2, S.Entry>}
      (es, (Nil{}, (Equal.sym(List<&2, S.Entry>, List.append(&2, S.Entry, es, Nil{}), es, Pd.app.nil(es)), (open.self(as, id, o, r9, fs, none.open(os, as, ds, e, op, f)), (Unit{}, Equal.trans(Nat, k, 1n+List.length(&2, S.Entry, as), List.length(&2, S.Entry, es), ek, Equal.sym(Nat, List.length(&2, S.Entry, es), 1n+List.length(&2, S.Entry, as), Pd.entries.snoc.len(as, Self(id, o, r9, fs)))))))))

# The memory after it
# -------------------

def wrote(+m: H.Mem(), +b: Nat, +p: Nat, +w: Nt.Wd, +hp: Gc.Le(1n+p, 24n)) -> S.Wrote(m, Be.Mem(m, b, p, w), [Gc.Spot{Nat.sub(Nl.Spot(b, 0n), 1n), 960n}]):
  %Equal.sym(Nat, Nat.sub(Nat.add(b, 0n), 0n), Nat.add(b, 0n), Nl.sub.none(Nat.add(b, 0n))) : S.Wrote(m, Be.Mem(m, b, p, w), [Gc.Spot{_, 960n}])
  %Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : S.Wrote(m, Be.Mem(m, b, p, w), [Gc.Spot{_, 960n}])
  (Be.Puts(b, p, w), ({==}, (Inl{(Li.le([b, p], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}),
      Li.le([b, p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, (hp, Unit{}), {==}))}, Unit{})))

def top.word(+two: Nat, +a: Nat, +v: Mm.Buffers) -> {St.Get(Cc(two, a), v, 0, Phase.word(two, a)) == Some{2} : Maybe<&2, U32>}:
  +w = Phase.word(two, a)
  %Equal.sym(Bool, U32.is_eq(w, w), True{}, Q.eq.same(w)) : {Bool.pick(Maybe<&2, U32>, _, Some{2}, St.Get([St.Store{0, J.Link.word(two, G.At.solo()), 0}], v, 0, w)) == Some{2} : Maybe<&2, U32>}
  {==}

def writes(+v: Mm.Buffers, +two: Nat, +b: Nat, +a: Nat, +g: U32, +gh: U32, +t: St.There(Cs(two, a, g, gh, Ls.At(Nl.Spot(b, a))), v)) -> J.Writes(v, St.After(Cs(two, a, g, gh, Ls.At(Nl.Spot(b, a))), v), [J.Link.word(two, G.At.solo()), Phase.word(two, a)], [Ls.At(Nl.Spot(b, a)), U32.inc(Ls.At(Nl.Spot(b, a)))]):
  (Cs(two, a, g, gh, Ls.At(Nl.Spot(b, a))), ({==}, (t, (Inl{({==}, Inr{Inl{{==}}})}, (Inl{({==}, Inl{{==}})}, (Inr{({==}, Inr{Inl{Oi.u32.inc_eq(Ls.At(Nl.Spot(b, a)))}})}, (Inr{({==}, Inl{{==}})}, Unit{})))))))

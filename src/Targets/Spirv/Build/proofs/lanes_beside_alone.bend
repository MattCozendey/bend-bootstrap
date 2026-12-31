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
import ./lanes_top.bend as Tp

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

# Top, and the end
# ----------------

def close(+es: List<&2, S.Entry>, +a: Nat, +vs: List<&2, U32>, +ws: List<&2, U32>, +j: U32, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +g: U32, +gh: U32, +wd: Nt.Wd, +rw: Le.Room(ws), +h24: Gc.Le(1n+a, 24n), +hag: S.Vars.has(ws, G.Again(), 0), +t4: St.There(Cs(two, a, g, gh, Ls.At(Nl.Spot(b, a))), v),
  +t5: St.There(At.Cs(Le.Puts(Us(a, Ls.At(Nl.Spot(b, a)), j), ws), b, J.Count(None{}, es, Nil{})), St.After(Cs(two, a, g, gh, Ls.At(Nl.Spot(b, a))), v)),
  +run0: {Me.Code.run(G.Beside(), 0, 0, 0, vs, v) == Some{Me.St{Me.With(U32, Le.Puts(Us(a, Ls.At(Nl.Spot(b, a)), j), ws), G.Again(), 0, 1), St.After(Cs(two, a, g, gh, Ls.At(Nl.Spot(b, a))), v)}} : R.End()}, +sz: J.Sets(vs, ws, List.append(&2, U32, Be.Start.vars(), Be.Walk.sets())),
  h: At.Tops(None{}, es, Nil{}, Le.Puts(Us(a, Ls.At(Nl.Spot(b, a)), j), ws), St.After(Cs(two, a, g, gh, Ls.At(Nl.Spot(b, a))), v), n, ms, two, Be.Mem(m, b, a, wd), shown, notes, ss, start, lim, b, old, r, y)) -> Taken(es, a, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  (+us, (+top, (+ok, (+so, (+tr, +now))))) = h
  +c = J.Count(None{}, es, Nil{})
  +p = Ls.At(Nl.Spot(b, a))
  +X = {Us(a, p, j) : Le.Sets()}
  +zs = {Le.Puts(X, ws) : List<&2, U32>}
  +v1 = St.After(Cs(two, a, g, gh, p), v)
  +m1 = {Be.Mem(m, b, a, wd) : H.Mem()}
  +xs = {Le.Puts(us, zs) : List<&2, U32>}
  +u = St.After(At.Cs(zs, b, c), v1)
  +js = {List.append(&2, U32, Be.Start.vars(), Be.Walk.sets()) : List<&2, U32>}
  (xs, (u, (At.Mem(zs, m1, b, c), (
    Equal.trans(R.End(), Me.Code.run(G.Seq(G.Beside(), G.Top.late()), 0, 0, 0, vs, v), Me.Code.run(G.Top.late(), 0, 0, 0, Me.With(U32, zs, G.Again(), 0, 1), v1), Some{Me.St{xs, u}}, Le.seq(G.Beside(), G.Top.late(), 0, vs, v, Me.With(U32, zs, G.Again(), 0, 1), v1, run0),
      Equal.trans(R.End(), Me.Code.run(G.Top.late(), 0, 0, 0, Me.With(U32, zs, G.Again(), 0, 1), v1), Me.Code.run(G.Top(), 0, 0, 0, zs, v1), Some{Me.St{xs, u}}, Nr.late(zs, v1, Le.knows(X, ws, G.Again(), 0, rw, {==}, hag)), top)),
    (tr, (now, (A.wrote.trans(m, m1, At.Mem(zs, m1, b, c), [Gc.Spot{Nat.sub(Nl.Spot(b, 0n), 1n), 960n}], wrote(m, b, a, wd, h24), At.wrote(m1, zs, b, c, Nil{})),
      (Be.sets.wide(vs, xs, List.append(&2, U32, js, List.append(&2, U32, [G.Spec(), G.U0(), G.J()], J.Top.vars())), J.Beside.vars(), {==}, T.sets.then(vs, ws, xs, js, List.append(&2, U32, [G.Spec(), G.U0(), G.J()], J.Top.vars()), sz, T.sets.then(ws, zs, xs, [G.Spec(), G.U0(), G.J()], J.Top.vars(), (X, ({==}, ({==}, {==}))), (us, ({==}, (ok, so)))))),
        T.writes.then(v, v1, u, [J.Link.word(two, G.At.solo()), Phase.word(two, a)], [p, U32.inc(p)], Nil{}, [U32.sub(Ls.At(Nl.Spot(b, 0n)), 2), Ls.At(Nl.Spot(b, 958n))], writes(v, two, b, a, g, gh, t4), At.writes(v1, zs, b, c, t5))))))))))

def count.of(+as: List<&2, S.Entry>, +e: S.Entry) -> {J.Count(None{}, List.append(&2, S.Entry, as, [e]), Nil{}) == 1n+List.length(&2, S.Entry, as) : Nat}:
  +es = {List.append(&2, S.Entry, as, [e]) : List<&2, S.Entry>}
  Equal.trans(Nat, J.Count(None{}, es, Nil{}), List.length(&2, S.Entry, es), 1n+List.length(&2, S.Entry, as), K.add.zero(List.length(&2, S.Entry, es)), Pd.entries.snoc.len(as, e))

def ripe.same(+as: List<&2, S.Entry>, +d: S.Entry, +e: S.Entry, +x: Nat, h: J.Ripe.is(J.Offered(None{}, List.append(&2, S.Entry, as, [d])), J.Count(None{}, List.append(&2, S.Entry, as, [d]), Nil{}), x)) -> J.Ripe.is(J.Offered(None{}, List.append(&2, S.Entry, as, [e])), J.Count(None{}, List.append(&2, S.Entry, as, [e]), Nil{}), x):
  +a = {1n+List.length(&2, S.Entry, as) : Nat}
  %Equal.sym(Nat, J.Offered(None{}, List.append(&2, S.Entry, as, [e])), a, Pd.entries.snoc.len(as, e)) : J.Ripe.is(_, J.Count(None{}, List.append(&2, S.Entry, as, [e]), Nil{}), x)
  %Equal.sym(Nat, J.Count(None{}, List.append(&2, S.Entry, as, [e]), Nil{}), a, count.of(as, e)) : J.Ripe.is(a, _, x)
  %Pd.entries.snoc.len(as, d) : J.Ripe.is(_, a, x)
  %count.of(as, d) : J.Ripe.is(J.Offered(None{}, List.append(&2, S.Entry, as, [d])), _, x)
  h

def taken(+as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +ws: List<&2, U32>, +j: U32, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +g: U32, +gh: U32, +wd: Nt.Wd, +lane: Nat, +q: Nat, +k: Nat, +x0: Nat, +x1: Nat,
  +rw: Le.Room(ws), +sm: Sw.Small(two), +ha8: Gc.Le(1n+List.length(&2, S.Entry, as), 8n), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b),
  +hr: S.Vars.has(ws, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(ws, G.On(), 1), +he: S.Vars.has(ws, G.Ent(), Gr.U(1n+List.length(&2, S.Entry, as))), +hf: S.Vars.has(ws, G.Fc(), Gr.U(k)), +hx: S.Vars.has(ws, G.Ripe(), Gr.U(x1)), +hj: S.Vars.has(ws, G.Join(), 0), +hag: S.Vars.has(ws, G.Again(), 0),
  +ek: {k == 1n+List.length(&2, S.Entry, as) : Nat}, +sp: J.Split(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), k), +ris: J.Ripe.is(J.Offered(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)])), J.Count(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), x1),
  +hoff: S.Offers.at(List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), v, two, Pd.At64(0n)), +hwa: S.Watched.at(Nl.Watched(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), m, y, shown, Nl.Spot(b, 0n)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n),
  +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{J.Count(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{})} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hi: Lr.Is(n, wd, g, gh), +hho: S.Holds(m, y, shown, Re.Frames.tree(Nc.Beside.frames(r9, fs)), wd),
  +ia: W.In(v, 0, Phase.word(two, List.length(&2, S.Entry, as))), +ib: W.In(v, 0, J.Link.word(two, G.At.solo())),
  +run0: {Me.Code.run(G.Beside(), 0, 0, 0, vs, v) == Some{Me.St{Me.With(U32, Le.Puts(Us(List.length(&2, S.Entry, as), Ls.At(Nl.Spot(b, List.length(&2, S.Entry, as))), j), ws), G.Again(), 0, 1), St.After(Cs(two, List.length(&2, S.Entry, as), g, gh, Ls.At(Nl.Spot(b, List.length(&2, S.Entry, as)))), v)}} : R.End()}, +sz: J.Sets(vs, ws, List.append(&2, U32, Be.Start.vars(), Be.Walk.sets()))) ->
  Taken(List.append(&2, S.Entry, as, [Self(id, o, r9, fs)]), List.length(&2, S.Entry, as), vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  +a = List.length(&2, S.Entry, as)
  +e = Self(id, o, r9, fs)
  +es = {List.append(&2, S.Entry, as, [e]) : List<&2, S.Entry>}
  +c = J.Count(None{}, es, Nil{})
  +p = Ls.At(Nl.Spot(b, a))
  +h24 = K.le.trans(1n+a, 8n, 24n, ha8, {==})
  +X = {Us(a, p, j) : Le.Sets()}
  +zs = {Le.Puts(X, ws) : List<&2, U32>}
  +rz = Le.room.puts(X, ws, rw)
  +c2 = {Nr.Cs2(g, gh, p) : St.Stores()}
  +t2 = Be.slots(v, b, a, q, h24, le, fq, pg, g, gh)
  +v2 = St.After(c2, v)
  +cc = {Cc(two, a) : St.Stores()}
  +tc = {(St.after.in(c2, v, 0, Phase.word(two, a), t2, ia), (St.after.in(c2, v, 0, J.Link.word(two, G.At.solo()), t2, ib), Unit{})) : St.There(cc, v2)}
  +t4 = {(ia, (ib, t2)) : St.There(Cs(two, a, g, gh, p), v)}
  +v1 = {St.After(cc, v2) : Mm.Buffers}
  +e2 = Wa.same0(c2, v, t2, {==})
  +e1 = Co.same1(cc, v2, tc, {==})
  +hsp1 = Co.space(cc, v2, n, S.Space{start, lim, Nat.add(960n, b), old, r, y}, tc, out.regs(two, a, sm, ha8), Wa.space0(n, v, v2, e2, S.Space{start, lim, Nat.add(960n, b), old, r, y}, hsp))
  +spl = Pd.last.offer(as, No.Given(id, o, fs), v, two, 0n, hoff)
  +ofa = Wa.fst(S.Offers.at(as, v, two, Pd.At64(0n)), S.Link.is(v, two, Pd.At64(a), S.Bytes(id)), spl)
  +l64 = Wa.snd(S.Offers.at(as, v, two, Pd.At64(0n)), S.Link.is(v, two, Pd.At64(a), S.Bytes(id)), spl)
  +lf = last.few(a, ha8)
  +l0 = L(two)
  +of1 = Co.offers(as, cc, v2, two, 0n, Nat.add(l0, 64n), Nat.add(l0, Nat.add(64n, Nat.double(a))), tc, out.offers(two, a, sm, ha8), fit(two, Nat.add(64n, Nat.double(a)), sm, Wa.before(Nat.add(64n, Nat.double(a)), 128n, K.le.trans(Nat.add(65n, Nat.double(a)), 79n, 128n, lf, {==}))), K.le.refl(Nat.add(l0, 64n)), K.le.refl(Nat.add(l0, Nat.add(64n, Nat.double(a)))),
    Wa.offers0(as, v, v2, e2, two, Pd.At64(0n), ofa))
  +l641 = Co.link(cc, v2, two, Nat.add(64n, Nat.double(a)), Nat.add(l0, 64n), Nat.add(l0, Nat.add(65n, Nat.double(a))), S.Bytes(id), tc, out.last(two, a, sm, ha8), fit(two, Nat.add(65n, Nat.double(a)), sm, K.le.trans(Nat.add(65n, Nat.double(a)), 79n, 128n, lf, {==})),
    Li.le([l0, a], [], Li.E.a{Li.E.v{0n}, Li.E.k{64n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{1n}}}}, Unit{}, {==}), Li.le([l0, a], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{1n}}}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{1n}}}}, Unit{}, {==}), Wa.link0(v, v2, e2, two, Pd.At64(a), S.Bytes(id), l64))
  +l651 = {Equal.trans(Maybe<&2, U32>, Me.Read(v1, 0, Phase.word(two, a)), St.Get(cc, v2, 0, Phase.word(two, a)), Some{2}, St.get(cc, v2, 0, Phase.word(two, a), tc), top.word(two, a, v2)) : S.Link.is(v1, two, Gr.U(Nat.add(65n, Nat.double(a))), 2)}
  +hoff1 = {offers.snoc(as, id, o, r9, fs, v1, two, 0n, of1, l641, l651) : S.Offers.at(es, v1, two, Pd.At64(0n))}
  +m1 = {Be.Mem(m, b, a, wd) : H.Mem()}
  +L0 = {Nl.Watched(None{}, as, Nil{}) : List<&2, S.Frames()>}
  +el = {Equal.trans(Nat, List.length(&2, S.Frames(), L0), J.Count(None{}, as, Nil{}), a, Nl.watched.len(None{}, as, Nil{}), K.add.zero(a)) : {List.length(&2, S.Frames(), L0) == a : Nat}}
  +wa1 = {(%Equal.sym(List<&2, S.Frames()>, Nl.Watched(None{}, es, Nil{}), List.append(&2, S.Frames(), L0, [Nc.Beside.frames(r9, fs)]), Pd.watched.snoc(None{}, as, e)) : S.Watched.at(_, m1, y, shown, Nl.Spot(b, 0n));
    Be.swap(L0, m, shown, b, a, y, Nc.Beside.frames(r9, fs), wd, el, Wa.keeps(Tune.layout(), m, shown, notes, ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}, of, fine, Be.Puts(b, a, wd), Be.in.area(start, lim, b, old, r, y, a, wd, h24)), Be.grows(m, b, a, wd, hb), hho,
      Pd.fewer(L0, S.Entry.watch(No.Given(id, o, fs)), m, y, shown, Nl.Spot(b, 0n), (%Pd.watched.snoc(None{}, as, No.Given(id, o, fs)) : S.Watched.at(_, m, y, shown, Nl.Spot(b, 0n)); hwa)))) : S.Watched.at(Nl.Watched(None{}, es, Nil{}), m1, y, shown, Nl.Spot(b, 0n))}
  +wo1 = Co.cells(m1, v2, v1, e1, n, ms, Be.words(m, n, ms, v, b, a, q, g, gh, wd, h24, le, fq, pg, Be.pointer(n, ms, m, shown, notes, ss, S.Space{start, lim, Nat.add(960n, b), old, r, y}, r9, fs, wd, g, gh, hi, hho), hwo, t2))
  +e01 = Equal.trans(Nt.Wd, Nt.Mem.get(m1, b), Nt.Mem.get(m, b), Nt.Wd.num{J.Count(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{})}, Wa.get.other(Be.Puts(b, a, wd), m, b, (Wa.ne.above(b, Nl.Spot(b, a), Li.le([b, a], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==})), Unit{})), e0)
  +f01 = Equal.trans(Nt.Wd, Nt.Mem.get(m1, Td2.Late(b)), Nt.Mem.get(m, Td2.Late(b)), Nt.Wd.num{x0}, Wa.get.other(Be.Puts(b, a, wd), m, Td2.Late(b), (K.lt.ne(Nl.Spot(b, a), Td2.Late(b), K.le.lt(Nl.Spot(b, a), Td2.Late(b), Li.le([b, a], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, (h24, Unit{}), {==}))), Unit{})), f0)
  +ec = count.of(as, e)
  +hc1 = {(%Equal.sym(Nat, c, 1n+a, ec) : Gc.Le(1n+_, 25n); K.le.trans(1n+a, 8n, 24n, ha8, {==})) : Gc.Le(1n+c, 25n)}
  +lk = {(%Equal.sym(Nat, k, 1n+a, ek) : Gc.Le(_, c); %Equal.sym(Nat, c, 1n+a, ec) : Gc.Le(1n+a, _); K.le.refl(1n+a)) : Gc.Le(k, c)}
  +he1 = {(%Equal.sym(Nat, c, 1n+a, ec) : S.Vars.has(zs, G.Ent(), Gr.U(_)); Le.knows(X, ws, G.Ent(), Gr.U(1n+a), rw, {==}, he)) : S.Vars.has(zs, G.Ent(), Gr.U(c))}
  +hr1 = {Le.knows(X, ws, G.Rel(), Gr.U(Sl.Slice.links(two)), rw, {==}, hr) : S.Vars.has(zs, G.Rel(), Gr.U(Sl.Slice.links(two)))}
  +sp1 = split.of(as, id, o, r9, fs, k, ek, Pd.splits(None{}, as, No.Given(id, o, fs), k, sp))
  +lo = {K.le.add(J.Offered(None{}, es), 0n) : Gc.Le(J.Offered(None{}, es), c)}
  +rp = At.ripe.more(c, J.Offered(None{}, es), c, x1, T.D(zs, G.Ripe()), hc1, K.le.refl(c), lo, At.held.is(zs, G.Ripe(), Gr.U(x1), Le.knows(X, ws, G.Ripe(), Gr.U(x1), rw, {==}, hx)), ripe.same(as, No.Given(id, o, fs), e, x1, ris))
  +pg1 = {Td.pages(Cs(two, a, g, gh, p), v, q, t4, pg) : Wa.Pages(v1, q)}
  close(es, a, vs, ws, j, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, g, gh, wd, rw, h24, hag, t4, At.slots(v1, zs, b, c, q, fq, pg1, le), run0, sz,
    At.tops.of(None{}, es, Nil{}, zs, v1, n, ms, two, m1, shown, notes, ss, start, lim, b, old, r, y, lane, q, J.Count(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), x0, k, x1, rz, hc1, fine, of, fq, pg1, le, hb, hr1, Le.knows(X, ws, G.On(), 1, rw, {==}, ho), he1, Le.knows(X, ws, G.Join(), 0, rw, {==}, hj), sp1,
      Wa.fst({Tp.Min(Gr.U(c), T.D(zs, G.Ripe())) == Gr.U(x1) : U32}, J.Ripe.is(J.Offered(None{}, es), c, x1), rp), Wa.snd({Tp.Min(Gr.U(c), T.D(zs, G.Ripe())) == Gr.U(x1) : U32}, J.Ripe.is(J.Offered(None{}, es), c, x1), rp), Unit{}, hoff1, wa1, hsp1, wo1, e01, f01,
      At.top(c, k, k, zs, v1, n, two, start, lim, b, old, r, y, q, rz, hc1, Inl{({==}, lk)}, fq, pg1, le, he1, Le.knows(X, ws, G.Fc(), Gr.U(k), rw, {==}, hf), hr1, hsp1, At.ends(c, None{}, es, k, v1, two, At.split.le(None{}, es, k, sp1), lo, Unit{}, hoff1))))

# From the state
# --------------

def opened(+as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +bk: U32, +j: U32, +rd: U32, +lane: Nat, +p: Nat, +x0: Nat, +x1: Nat, +k: Nat, +ws: List<&2, U32>, +w: U32, +z: U32, +wd: Nt.Wd,
  +room: Le.Room(vs), +sm: Sw.Small(two), +rm: J.Room(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +ha: S.Vars.has(vs, G.Again(), 0), +hbk: S.Vars.has(vs, G.Bank(), bk), +hme: S.Vars.has(vs, G.Me(), 0), +has: S.Vars.has(vs, G.Aside(), 0), +htw: S.Vars.has(vs, Ma.Two(), Gr.U(two)), +kp: J.Kept(List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), notes, v), +jn: S.Note.is(v, id, U32.add(2, bk), j), +n2: {U32.is_eq(j, 2) == False{} : Bool}, +n3: {U32.is_eq(j, 3) == False{} : Bool}, +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: No.Waits(rd, List.length(&2, S.Entry, as)), sy: Stays(vs, v, two),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b),
  +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{J.Count(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{})} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd},
  +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +he: S.Vars.has(vs, G.Ent(), Gr.U(J.Count(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}))), +sp: J.Split(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), k), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hx: S.Vars.has(vs, G.Ripe(), Gr.U(x1)), +ris: J.Ripe.is(J.Offered(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)])), J.Count(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), x1),
  +la: J.Last(J.Count(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hoff: S.Offers.at(List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), v, two, Pd.At64(0n)), +hwa: S.Watched.at(Nl.Watched(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), m, y, shown, Nl.Spot(b, 0n)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n),
  +hi: Lr.Is(n, wd, g, gh), +hho: S.Holds(m, y, shown, Re.Frames.tree(Nc.Beside.frames(r9, fs)), wd),
  +hw: {Me.Read(v, 1, Ls.At(Nl.Spot(b, List.length(&2, S.Entry, as)))) == Some{w} : Maybe<&2, U32>}, +hz: {Me.Read(v, 1, U32.add(U32.shrn(w, 2n), 2)) == Some{z} : Maybe<&2, U32>}, +walk: J.Runs(Be.Falls(4n), J.Walk.vars(vs, l, h, z), v, ws, v), +hc: S.Vars.has(ws, G.Came(), 1), +hg: S.Vars.has(ws, G.GL(), g), +hgh: S.Vars.has(ws, G.GH(), gh), +nz: {U32.is_eq(g, 0) == False{} : Bool}, +st: J.Sets(J.Walk.vars(vs, l, h, z), ws, Be.Walk.sets())) ->
  Taken(List.append(&2, S.Entry, as, [Self(id, o, r9, fs)]), List.length(&2, S.Entry, as), vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  match sy:
    case Tuple{+solo, Tuple{+turns, Tuple{+wish, Tuple{+flat, Tuple{+hp, Tuple{+to, Tuple{+li, Tuple{+c1, Tuple{+v1, Tuple{+v2, Tuple{+v3, Tuple{+c2, Tuple{+c3, Tuple{+c4, +pk}}}}}}}}}}}}}}:
      +a = List.length(&2, S.Entry, as)
      +e = No.Given(id, o, fs)
      +ec = count.of(as, e)
      +ek = No.split.given(None{}, as, id, o, fs, k, sp)
      +l65 = No.phase.at(as, id, o, fs, v, two, 0n, hoff)
      +hph = No.phase.of(J.Count(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), a, k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, ec, ek, l65, la)
      +he1 = {(%ec : S.Vars.has(vs, G.Ent(), Gr.U(_)); he) : S.Vars.has(vs, G.Ent(), Gr.U(1n+a))}
      +xs = {J.Walk.vars(vs, l, h, z) : List<&2, U32>}
      +rw = Be.room.sets(xs, ws, Be.Walk.sets(), Le.room.puts(Be.Us7(l, h, z), vs, room), st)
      +ko = Pd.kept.last(as, e, notes, v, kp)
      +f = Pd.fits(id, p, fq, Pd.reach(v, id, p, fq, pg, Wa.snd(Gc.Spots.has(notes, id, S.Record.words()), J.Reaches(v, 5n+id), ko)))
      +l64 = {Wa.snd(S.Offers.at(as, v, two, Pd.At64(0n)), S.Link.is(v, two, Pd.At64(a), S.Bytes(id)), Pd.last.offer(as, e, v, two, 0n, hoff)) : S.Link.is(v, two, Pd.At64(a), S.Bytes(id))}
      +ha8 = {(%Pd.entries.snoc.len(as, e) : Gc.Le(_, 8n); Wa.snd(Gc.Le(J.Count(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), 24n), Gc.Le(J.Offered(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)])), 8n), rm)) : Gc.Le(1n+a, 8n)}
      +ia = T.in.read(v, 0, Phase.word(two, a), 1, l65)
      +bs = Nl.base(n, v, start, lim, b, old, r, y, hsp)
      +pa = Ls.At(Nl.Spot(b, a))
      +hr2 = Be.kept(vs, ws, l, h, z, G.Rel(), Gr.U(Sl.Slice.links(two)), room, ({==}, {==}), st, hr)
      +he2 = Be.kept(vs, ws, l, h, z, G.Ent(), Gr.U(1n+a), room, ({==}, {==}), st, he1)
      +run0 = {Be.head(vs, v, ws, b, a, p, l, h, w, z, Some{Me.St{Me.With(U32, Le.Puts(Us(a, pa, j), ws), G.Again(), 0, 1), St.After(Cs(two, a, g, gh, pa), v)}}, room, fq, le, bs, he1, hl, hh, hw, hz, walk,
        alone.run(ws, v, two, b, a, p, id, g, gh, bk, j, rd, solo, turns, wish, flat, hp, to, li, rw, fq, le, ha8, bs, hr2, he2, hc, hg, hgh, Be.kept(vs, ws, l, h, z, G.Phase(), 1, room, ({==}, {==}), st, hph), Be.kept(vs, ws, l, h, z, G.Bank(), bk, room, ({==}, {==}), st, hbk), Be.kept(vs, ws, l, h, z, G.Ready(), rd, room, ({==}, {==}), st, hrd),
          Be.kept(vs, ws, l, h, z, G.Me(), 0, room, ({==}, {==}), st, hme), Be.kept(vs, ws, l, h, z, G.Aside(), 0, room, ({==}, {==}), st, has), Be.kept(vs, ws, l, h, z, Ma.Two(), Gr.U(two), room, ({==}, {==}), st, htw), Be.kept(vs, ws, l, h, z, Ma.Left(), turns, room, ({==}, {==}), st, v1), Be.kept(vs, ws, l, h, z, G.Wish(), wish, room, ({==}, {==}), st, v2), Be.kept(vs, ws, l, h, z, G.Flat(), flat, room, ({==}, {==}), st, v3),
          nz, l64, f, jn, n2, n3, wt, c1, c2, c3, c4, pk, ia, Be.slots(v, b, a, p, K.le.trans(1n+a, 8n, 24n, ha8, {==}), le, fq, pg, g, gh))) : {Me.Code.run(G.Beside(), 0, 0, 0, vs, v) == Some{Me.St{Me.With(U32, Le.Puts(Us(a, pa, j), ws), G.Again(), 0, 1), St.After(Cs(two, a, g, gh, pa), v)}} : R.End()}}
      taken(as, id, o, r9, fs, vs, ws, j, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, g, gh, wd, lane, p, k, x0, x1, rw, sm, ha8, fine, of, fq, pg, le, hb, hr2, Be.kept(vs, ws, l, h, z, G.On(), 1, room, ({==}, {==}), st, ho), he2, Be.kept(vs, ws, l, h, z, G.Fc(), Gr.U(k), room, ({==}, {==}), st, hf), Be.kept(vs, ws, l, h, z, G.Ripe(), Gr.U(x1), room, ({==}, {==}), st, hx),
        Be.left(vs, ws, l, h, z, room, st), Be.kept(vs, ws, l, h, z, G.Again(), 0, room, ({==}, {==}), st, ha), ek, sp, ris, hoff, hwa, hsp, hwo, e0, f0, hi, hho, ia, T.in.read(v, 0, J.Link.word(two, G.At.solo()), solo, c1), run0, T.sets.then(vs, xs, ws, Be.Start.vars(), Be.Walk.sets(), Be.begun(vs, l, h, z), st))

# for any place of the lane
def Goal(+as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +bk: U32, +j: U32, +rd: U32, +lane: Nat, +base: Nat) -> Type:
  J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v) -> J.Tracks(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}, False{}, True{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}) -> Nw.Room.now(m, S.Space{start, lim, base, old, r, y}, J.Count(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{})) -> J.Walks(vs, v, S.Space{start, lim, base, old, r, y}, List.length(&2, S.Entry, as), l, h, g, gh) -> J.Beside.frame(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, r9, fs, g, gh) -> Stays(vs, v, two) -> Taken(List.append(&2, S.Entry, as, [Self(id, o, r9, fs)]), List.length(&2, S.Entry, as), vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y})

def stood(+as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +bk: U32, +j: U32, +rd: U32, +lane: Nat,
  +room: Le.Room(vs), +sm: Sw.Small(two), +rm: J.Room(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +ha: S.Vars.has(vs, G.Again(), 0), +hbk: S.Vars.has(vs, G.Bank(), bk), +hme: S.Vars.has(vs, G.Me(), 0), +has: S.Vars.has(vs, G.Aside(), 0), +htw: S.Vars.has(vs, Ma.Two(), Gr.U(two)), +kp: J.Kept(List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), notes, v), +jn: S.Note.is(v, id, U32.add(2, bk), j), +n2: {U32.is_eq(j, 2) == False{} : Bool}, +n3: {U32.is_eq(j, 3) == False{} : Bool}, +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: No.Waits(rd, List.length(&2, S.Entry, as)), +hb: Gc.Le(64n, b), st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, v), tr: J.Tracks(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}, False{}, True{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), nu: At.Counts(m, b, J.Count(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{})), wk: J.Walks(vs, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}, List.length(&2, S.Entry, as), l, h, g, gh), bf: J.Beside.frame(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, r9, fs, g, gh), sy: Stays(vs, v, two)) -> Taken(List.append(&2, S.Entry, as, [Self(id, o, r9, fs)]), List.length(&2, S.Entry, as), vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  (+fine, (+of, (+p, (+fq, (+pg, +le))))) = st
  (+k, ((+hr, (+ho, (+he, ((+sp, (+hf, (+x1, (+hx, +ris)))), _)))), (+la, (_, (+hoff, (+hwa, (+hsp, +hwo))))))) = tr
  (+e0, (+x0, (+f0, _))) = nu
  (+w, (+z, (+hw, (+hz, (+ws, (+walk, (+hc, (+hg, (+hgh, (+nz, +se)))))))))) = wk
  (+wd, (+hi, +hho)) = bf
  opened(as, id, o, r9, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, l, h, g, gh, bk, j, rd, lane, p, x0, x1, k, ws, w, z, wd, room, sm, rm, hl, hh, ha, hbk, hme, has, htw, kp, jn, n2, n3, hrd, wt, sy, fine, of, fq, pg, le, hb, e0, f0, hr, ho, he, sp, hf, hx, ris, la, hoff, hwa, hsp, hwo, hi, hho, hw, hz, walk, hc, hg, hgh, nz, se)

def from(+as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +bk: U32, +j: U32, +rd: U32, +lane: Nat,
  +room: Le.Room(vs), +sm: Sw.Small(two), +rm: J.Room(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +ha: S.Vars.has(vs, G.Again(), 0), +hbk: S.Vars.has(vs, G.Bank(), bk), +hme: S.Vars.has(vs, G.Me(), 0), +has: S.Vars.has(vs, G.Aside(), 0), +htw: S.Vars.has(vs, Ma.Two(), Gr.U(two)), +kp: J.Kept(List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), notes, v), +jn: S.Note.is(v, id, U32.add(2, bk), j), +n2: {U32.is_eq(j, 2) == False{} : Bool}, +n3: {U32.is_eq(j, 3) == False{} : Bool}, +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: No.Waits(rd, List.length(&2, S.Entry, as))) -> Goal(as, id, o, r9, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, bk, j, rd, lane, Nat.add(960n, b)):
  +st => tr => nu => wk => bf => sy => stood(as, id, o, r9, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, l, h, g, gh, bk, j, rd, lane, room, sm, rm, hl, hh, ha, hbk, hme, has, htw, kp, jn, n2, n3, hrd, wt, Nl.start.of(lane, m, shown, notes, ss, start, lim, Nat.add(960n, b), old, r, y, v, st), st, tr, At.counts(m, start, lim, b, old, r, y, J.Count(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), nu), wk, bf, sy)

def moved(+as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +bk: U32, +j: U32, +rd: U32, +lane: Nat,
  +room: Le.Room(vs), +sm: Sw.Small(two), +rm: J.Room(None{}, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +ha: S.Vars.has(vs, G.Again(), 0), +hbk: S.Vars.has(vs, G.Bank(), bk), +hme: S.Vars.has(vs, G.Me(), 0), +has: S.Vars.has(vs, G.Aside(), 0), +htw: S.Vars.has(vs, Ma.Two(), Gr.U(two)), +kp: J.Kept(List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), notes, v), +jn: S.Note.is(v, id, U32.add(2, bk), j), +n2: {U32.is_eq(j, 2) == False{} : Bool}, +n3: {U32.is_eq(j, 3) == False{} : Bool}, +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: No.Waits(rd, List.length(&2, S.Entry, as)), +base: Nat, le: Gc.Le(960n, base)) -> Goal(as, id, o, r9, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, bk, j, rd, lane, base):
  %K.le.sub(960n, base, le) : Goal(as, id, o, r9, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, bk, j, rd, lane, _)
  from(as, id, o, r9, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, Nat.sub(base, 960n), old, r, y, l, h, g, gh, bk, j, rd, lane, room, sm, rm, hl, hh, ha, hbk, hme, has, htw, kp, jn, n2, n3, hrd, wt)

def Any(+as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +l: U32, +h: U32, +g: U32, +gh: U32, +bk: U32, +j: U32, +rd: U32, +lane: Nat, +es: List<&2, S.Entry>) -> Type:
  J.Room(None{}, es, Nil{}) -> J.Stands(lane, cs, s, v) -> J.Tracks(None{}, es, Nil{}, False{}, True{}, vs, v, n, ms, two, cs, s) -> Nw.Room.now(S.Cells.mem(cs), s, J.Count(None{}, es, Nil{})) -> J.Walks(vs, v, s, List.length(&2, S.Entry, as), l, h, g, gh) -> J.Beside.frame(n, cs, s, r9, fs, g, gh) -> Stays(vs, v, two) -> J.Kept.in(es, cs, v) -> Taken(List.append(&2, S.Entry, as, [Self(id, o, r9, fs)]), List.length(&2, S.Entry, as), vs, v, n, ms, two, cs, s)

def all(+as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, s: S.Space, +l: U32, +h: U32, +g: U32, +gh: U32, +bk: U32, +j: U32, +rd: U32, +lane: Nat,
  +room: Le.Room(vs), +sm: Sw.Small(two), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +ha: S.Vars.has(vs, G.Again(), 0), +hbk: S.Vars.has(vs, G.Bank(), bk), +hme: S.Vars.has(vs, G.Me(), 0), +has: S.Vars.has(vs, G.Aside(), 0), +htw: S.Vars.has(vs, Ma.Two(), Gr.U(two)), +jn: S.Note.is(v, id, U32.add(2, bk), j), +n2: {U32.is_eq(j, 2) == False{} : Bool}, +n3: {U32.is_eq(j, 3) == False{} : Bool}, +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: No.Waits(rd, List.length(&2, S.Entry, as))) -> Any(as, id, o, r9, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, bk, j, rd, lane, List.append(&2, S.Entry, as, [No.Given(id, o, fs)])):
  match cs s:
    case S.Cells{+m, +shown, +notes, +ss} S.Space{+start, +lim, +base, +old, +r, +y}:
      +rm => +st => tr => nu => wk => bf => sy => +kp =>
        moved(as, id, o, r9, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, bk, j, rd, lane, room, sm, rm, hl, hh, ha, hbk, hme, has, htw, kp, jn, n2, n3, hrd, wt, base, K.le.trans(960n, U32.to_nat(1024), base, {==}, Nl.start.of(lane, m, shown, notes, ss, start, lim, base, old, r, y, v, st)))(st)(tr)(nu)(wk)(bf)(sy)

def by.list(+es: List<&2, S.Entry>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +l: U32, +h: U32, +g: U32, +gh: U32, +bk: U32, +j: U32, +rd: U32, +lane: Nat,
  +room: Le.Room(vs), +sm: Sw.Small(two), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +ha: S.Vars.has(vs, G.Again(), 0), +hbk: S.Vars.has(vs, G.Bank(), bk), +hme: S.Vars.has(vs, G.Me(), 0), +has: S.Vars.has(vs, G.Aside(), 0), +htw: S.Vars.has(vs, Ma.Two(), Gr.U(two)), +jn: S.Note.is(v, id, U32.add(2, bk), j), +n2: {U32.is_eq(j, 2) == False{} : Bool}, +n3: {U32.is_eq(j, 3) == False{} : Bool}, +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: No.Waits(rd, List.length(&2, S.Entry, as)), +q: J.Last.given(es, as, id, o, fs)) -> Any(as, id, o, r9, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, bk, j, rd, lane, es):
  %Equal.sym(List<&2, S.Entry>, es, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), q) : Any(as, id, o, r9, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, bk, j, rd, lane, _)
  all(as, id, o, r9, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, bk, j, rd, lane, room, sm, hl, hh, ha, hbk, hme, has, htw, jn, n2, n3, hrd, wt)

# LEMMA
def alone.law() -> Alone.law():
  +lane => +es => +as => +id => +o => +r9 => +fs => +vs => +v => +n => +ms => +two => +cs => +s => +l => +h => +g => +gh => +bk => +j => +rd => +q => +long => +sm => rm => st => tr => nu => +hl => +hh => +ha => +hbk => +hme => +has => +htw => kp => wk => bf => +jn => +n2 => +n3 => +hrd => +wt => sy =>
    by.list(es, as, id, o, r9, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, bk, j, rd, lane, T.room(vs, long), sm, hl, hh, ha, hbk, hme, has, htw, jn, n2, n3, hrd, wt, q)(rm)(st)(tr)(nu)(wk)(bf)(sy)(kp)

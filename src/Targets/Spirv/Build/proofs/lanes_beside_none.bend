# The call beside, when nobody gives its value
# ============================================
#
# Beside of ../../Machine/group.bend: the lane comes to the call beside, and the record of its last entry says 3, so the lane that had the work gave it back (lanes_gives_up.bend). Then the entry goes away, and the jump goes
# on under its frame KL, KH: the lane runs the call itself, as a program without forks does. none.law() says it. Its premises are those of J.Back.pops.law, and the walk of Beside (J.Walks).
#
# Here is also what the other cases of Beside need: what the lane knows after the walk (after), and the words of the last entry (record, ready).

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

# The statement
# -------------

# the ready bit of the entry c is not set
def Waits(+ready: U32, +c: Nat) -> Data:
  {U32.and(U32.shrn(ready, c), 1) == 0 : U32}

# what the lane has after it: the last entry is gone. As J.Pops, with the variables of Beside
def Gone(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +as: List<&2, S.Entry>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m => J.Runs(G.Seq(G.Beside(), G.Top.late()), vs, v, ws, u) & J.Tracks(own, as, Nil{}, False{}, False{}, ws, u, n, ms, two, S.Cells.with(cs, m), s) &
    Nw.Room.now(m, s, J.Count(own, as, Nil{})) & S.Wrote(S.Cells.mem(cs), m, Con{J.Watch.spot(s), J.Told.spots(es)}) & J.Sets(vs, ws, J.Beside.vars()) & J.Writes(v, u, Nil{}, List.append(&2, U32, J.Dropped(es, b), J.Top.words(s)))>>>

# STATEMENT. b: the bank that this dispatch reads. KL and KH are not in the variables that change, so the jump goes on with the call
def None.law() -> Type:
  @+lane: Nat -> @+own: Maybe<&2, S.Own> -> @+es: List<&2, S.Entry> -> @+as: List<&2, S.Entry> -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+cs: S.Cells -> @+s: S.Space ->
  @+l: U32 -> @+h: U32 -> @+gl: U32 -> @+gh: U32 -> @+b: U32 -> @+ready: U32 -> J.Last.given(es, as, id, o, fs) -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> J.Room(own, es, Nil{}) -> J.Stands(lane, cs, s, v) ->
  J.Tracks(own, es, Nil{}, False{}, True{}, vs, v, n, ms, two, cs, s) -> Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, Nil{})) -> S.Vars.has(vs, G.KL(), l) -> S.Vars.has(vs, G.KH(), h) -> S.Vars.has(vs, G.Again(), 0) -> S.Vars.has(vs, G.Bank(), b) -> Gc.Alt({b == 0 : U32}, {b == 1 : U32}) -> J.Kept.in(es, cs, v) ->
  J.Walks(vs, v, s, Nat.sub(J.Offered(own, es), 1n), l, h, gl, gh) -> S.Note.is(v, id, U32.add(2, b), 3) -> S.Vars.has(vs, G.Ready(), ready) -> Waits(ready, Nat.sub(J.Offered(own, es), 1n)) -> Gone(own, es, as, vs, v, n, ms, two, cs, s, b)

# The words of the last entry
# ---------------------------

def no.more(-A: Data, n: Nat, h: Gc.Le(9n+n, 8n)) -> A:
  K.ff(A, h)

def bits(c: Nat, h: Gc.Le(1n+c, 8n)) -> {Wo.Bits(Gr.U(c)) == c : Nat}:
  match c h:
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
    case 8n+(+p) h0:
      no.more({Wo.Bits(Gr.U(8n+p)) == 8n+p : Nat}, p, h0)

# whether the entry c has its value
def ready(+us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +c: Nat, +rd: U32, +hc: Gc.Le(1n+c, 8n), hr: T.Ev(G.V(G.Ready()), us, vs, cs, v, rd), he: T.Ev(G.V(G.Ent()), us, vs, cs, v, Gr.U(1n+c))) -> T.Ev(G.Entry.done(Be.Last()), us, vs, cs, v, U32.and(U32.shrn(rd, c), 1)):
  T.ev.op(Sh.Bin.and{}, Ma.Shift(Sh.Bin.shr{}, G.V(G.Ready()), Be.Last()), G.K(1), us, vs, cs, v, U32.shrn(rd, c), 1, U32.and(U32.shrn(rd, c), 1),
    T.ev.op(Sh.Bin.shr{}, G.V(G.Ready()), Ma.And(Be.Last(), G.K(31)), us, vs, cs, v, rd, U32.and(Gr.U(c), 31), U32.shrn(rd, c), hr,
      T.ev.op(Sh.Bin.and{}, Be.Last(), G.K(31), us, vs, cs, v, Gr.U(c), 31, U32.and(Gr.U(c), 31), Be.last(us, vs, cs, v, c, he), {==}, {==}),
      (%Wb.right(c, rd) : {Me.Bin.eval(Sh.Bin.shr{}, rd, U32.and(Gr.U(c), 31)) == Some{_} : Maybe<&2, U32>}; %bits(c, hc) : {Me.Bin.eval(Sh.Bin.shr{}, rd, U32.and(Gr.U(c), 31)) == Some{O.Right(rd, _)} : Maybe<&2, U32>}; Wo.shr(rd, Gr.U(c)))), {==}, {==})

# where the slice has the record of the last entry
def last.at(+c: Nat) -> {U32.add(62, O.Left(Gr.U(1n+c), 1n)) == Pd.At64(c) : U32}:
  %Equal.sym(U32, O.Left(Gr.U(1n+c), 1n), Gr.U(Nat.double(1n+c)), Fn.left(1n, 1n+c)) : {U32.add(62, _) == Pd.At64(c) : U32}
  Gr.eq([c], [], Gr.G.a{Gr.G.k{62}, Gr.G.n{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}}, Gr.G.n{Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{0n}}}}, {==})

def record(+us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +c: Nat, +x: U32, hr: T.Ev(G.V(G.Rel()), us, vs, Nil{}, v, Gr.U(Sl.Slice.links(two))), he: T.Ev(G.V(G.Ent()), us, vs, Nil{}, v, Gr.U(1n+c)), h: S.Link.is(v, two, Pd.At64(c), x)) -> T.Ev(G.M(G.Last(0)), us, vs, Nil{}, v, x):
  +rl = Gr.U(Sl.Slice.links(two))
  +i = U32.add(62, O.Left(Gr.U(1n+c), 1n))
  T.ev.at(0, Ma.Add(G.V(G.Rel()), G.Last(0)), us, vs, Nil{}, v, U32.add(rl, i), x,
    T.ev.op(Sh.Bin.add{}, G.V(G.Rel()), G.Last(0), us, vs, Nil{}, v, rl, i, U32.add(rl, i), hr,
      T.ev.op(Sh.Bin.add{}, G.K(62), Ma.Shl(G.V(G.Ent()), 1), us, vs, Nil{}, v, 62, O.Left(Gr.U(1n+c), 1n), i, {==}, T.ev.op(Sh.Bin.shl{}, G.V(G.Ent()), G.K(1), us, vs, Nil{}, v, Gr.U(1n+c), 1, O.Left(Gr.U(1n+c), 1n), he, {==}, Wo.shl(Gr.U(1n+c), 1)), {==}), {==}),
    (%Equal.sym(U32, i, Pd.At64(c), last.at(c)) : {Me.Read(v, 0, U32.add(rl, _)) == Some{x} : Maybe<&2, U32>}; h))

# the word i of the record id of the last entry
def noted(+us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +id: Nat, +a: Sh.Exp, +e: Sh.Exp, +i: U32, +x: U32, ha: T.Ev(a, us, vs, Nil{}, v, S.Bytes(id)), hi: T.Ev(e, us, vs, Nil{}, v, i), +f: {N.fits(Nu.n32(), Nat.mul(8n, id)) == True{} : Bool}, h: S.Note.is(v, id, i, x)) -> T.Ev(G.Rec(a, e), us, vs, Nil{}, v, x):
  T.ev.at(1, Ma.Add(Ma.Shr(a, 2), e), us, vs, Nil{}, v, U32.add(Ls.At(id), i), x,
    T.ev.op(Sh.Bin.add{}, Ma.Shr(a, 2), e, us, vs, Nil{}, v, Ls.At(id), i, U32.add(Ls.At(id), i), T.ev.op(Sh.Bin.shr{}, a, G.K(2), us, vs, Nil{}, v, S.Bytes(id), 2, Ls.At(id), ha, {==}, T.place(id, f)), hi, {==}), h)

# The run up to Pop
# -----------------

def Js() -> Le.Sets():
  [Le.Known{G.J(), 3}]

def none.run(+ws: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +c: Nat, +id: Nat, +g: U32, +bk: U32, +rd: U32, +room: Le.Room(ws), +hc8: Gc.Le(1n+c, 8n), +hr: S.Vars.has(ws, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: S.Vars.has(ws, G.Ent(), Gr.U(1n+c)), +hc: S.Vars.has(ws, G.Came(), 1), +hg: S.Vars.has(ws, G.GL(), g), +hp: S.Vars.has(ws, G.Phase(), 1), +hb: S.Vars.has(ws, G.Bank(), bk),
  +hrd: S.Vars.has(ws, G.Ready(), rd), +nz: {U32.is_eq(g, 0) == False{} : Bool}, +l64: S.Link.is(v, two, Pd.At64(c), S.Bytes(id)), +f: {N.fits(Nu.n32(), Nat.mul(8n, id)) == True{} : Bool}, +j: S.Note.is(v, id, U32.add(2, bk), 3), +w: Waits(rd, c)) -> {Me.Code.run(Be.Rest(), 0, 0, 0, ws, v) == Me.Code.run(G.Pop(), 0, 0, 0, Le.Puts(Js(), ws), v) : R.End()}:
  +e = Me.Code.run(G.Pop(), 0, 0, 0, Le.Puts(Js(), ws), v)
  +u1 = {Js() : Le.Sets()}
  +ask = {Ma.Join(G.Entry.done(Be.Last()), Ma.Eq(G.V(G.J()), G.K(2))) : Sh.Exp}
  Be.if.yes(Be.Found(), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), Be.Own(), Be.Offers(), Ma.End()}, Be.Lost(), Nil{}, ws, Nil{}, v, Me.Bit(Bool.and(True{}, U32.is_ne(g, 0))), e, room, {==}, Unit{}, Be.found(ws, v, g, hc, hg), Wo.bit.yes(Bool.and(True{}, U32.is_ne(g, 0)), Be.not.zero(g, nz)),
    Be.if.no(Ma.Eq(G.V(G.Phase()), G.K(3)), Be.Own(), Be.Offers(), Nil{}, ws, Nil{}, v, 0, e, room, {==}, Unit{}, T.ev.op(Sh.Bin.eq{}, G.V(G.Phase()), G.K(3), Nil{}, ws, Nil{}, v, 1, 3, 0, hp, {==}, {==}), {==},
      T.go.set(G.J(), G.Rec(G.M(G.Last(0)), Ma.Add(G.K(2), G.V(G.Bank()))), Sh.Code.if{ask, G.Deliver.last(), Be.Waits(), Ma.End()}, Nil{}, ws, Nil{}, v, 3, e, room, {==}, Unit{},
        noted(Nil{}, ws, v, id, G.M(G.Last(0)), Ma.Add(G.K(2), G.V(G.Bank())), U32.add(2, bk), 3, record(Nil{}, ws, v, two, c, S.Bytes(id), hr, he, l64), T.ev.op(Sh.Bin.add{}, G.K(2), G.V(G.Bank()), Nil{}, ws, Nil{}, v, 2, bk, U32.add(2, bk), {==}, hb, {==}), f, j),
        Be.if.no(ask, G.Deliver.last(), Be.Waits(), u1, ws, Nil{}, v, 0, e, room, {==}, Unit{},
          T.ev.op(Sh.Bin.or{}, G.Entry.done(Be.Last()), Ma.Eq(G.V(G.J()), G.K(2)), u1, ws, Nil{}, v, 0, 0, 0, (%w : T.Ev(G.Entry.done(Be.Last()), u1, ws, Nil{}, v, _); ready(u1, ws, Nil{}, v, c, rd, hc8, hrd, he)), {==}, {==}), {==},
          Be.if.yes(Ma.Eq(G.V(G.J()), G.K(3)), G.Pop(), Sh.Code.if{G.Lent(), G.Leave(), G.Root.put(Be.Last(), G.V(G.GL()), G.V(G.GH()), Be.Stays()), Ma.End()}, u1, ws, Nil{}, v, 1, e, room, {==}, Unit{}, {==}, {==}, {==})))))

# What the lane knows then
# ------------------------

# the variables that Beside sets before it comes to a case
def Begin.vars() -> List<&2, U32>:
  List.append(&2, U32, Be.Start.vars(), List.append(&2, U32, Be.Walk.sets(), [G.J()]))

def stays(+vs: List<&2, U32>, +zs: List<&2, U32>, +i: U32, +x: U32, +room: Le.Room(vs), +no: {Bt.Numbers.has(Begin.vars(), i) == False{} : Bool}, st: J.Sets(vs, zs, Begin.vars()), h: S.Vars.has(vs, i, x)) -> S.Vars.has(zs, i, x):
  T.sets.stay(vs, zs, Begin.vars(), i, x, room, no, st, h)

def last.after(c: Nat, +k: Nat, +vs: List<&2, U32>, +zs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +s: S.Space, +room: Le.Room(vs), +st: J.Sets(vs, zs, Begin.vars()), h: J.Last(c, k, vs, v, two, s)) -> J.Last(c, k, zs, v, two, s):
  match c h:
    case 0n Tuple{a, e}:
      (stays(vs, zs, G.Watch(), 4294967295, room, {==}, st, a), stays(vs, zs, G.Phase(), 0, room, {==}, st, e))
    case 1n+p Tuple{+w, Tuple{a, Tuple{e, Inl{Tuple{q, Tuple{+f, Tuple{x, z}}}}}}}:
      (w, (a, (stays(vs, zs, G.Watch(), w, room, {==}, st, e), Inl{(q, (f, (x, stays(vs, zs, G.Phase(), f, room, {==}, st, z))))})))
    case 1n+p Tuple{+w, Tuple{a, Tuple{e, Inr{Tuple{q, z}}}}}:
      (w, (a, (stays(vs, zs, G.Watch(), w, room, {==}, st, e), Inr{(q, stays(vs, zs, G.Phase(), 0, room, {==}, st, z))})))

# LEMMA: the lane tracks the same task after such variables were set, and it is on no way to the call beside any more
def after(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +vs: List<&2, U32>, +zs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space, +room: Le.Room(vs), +st: J.Sets(vs, zs, Begin.vars()), +hj: S.Vars.has(zs, G.Join(), 0), tr: J.Tracks(own, es, Nil{}, False{}, True{}, vs, v, n, ms, two, cs, s)) ->
  J.Tracks(own, es, Nil{}, False{}, False{}, zs, v, n, ms, two, cs, s):
  match cs tr:
    case S.Cells{_, _, _, _} Tuple{+k, Tuple{Tuple{hr, Tuple{ho, Tuple{he, Tuple{ct, _}}}}, Tuple{la, more}}}:
      (k, ((stays(vs, zs, G.Rel(), Gr.U(Sl.Slice.links(two)), room, {==}, st, hr), (stays(vs, zs, G.On(), 1, room, {==}, st, ho), (stays(vs, zs, G.Ent(), Gr.U(J.Count(own, es, Nil{})), room, {==}, st, he),
          (Be.counted(own, es, J.Count(own, es, Nil{}), k, vs, zs, +x9 => hx => stays(vs, zs, G.Fc(), x9, room, {==}, st, hx), +x9 => hx => stays(vs, zs, G.Ripe(), x9, room, {==}, st, hx), ct), hj)))), (last.after(J.Count(own, es, Nil{}), k, vs, zs, v, two, s, room, st, la), more)))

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

# what is left is as
def left.of(+as: List<&2, S.Entry>, +e: S.Entry, +as9: List<&2, S.Entry>, ys: List<&2, S.Noted>, h: J.Popped(List.append(&2, S.Entry, as, [e]), Nil{}, as9, ys)) -> Gc.And({as9 == as : List<&2, S.Entry>}, {ys == Nil{} : List<&2, S.Noted>}):
  match h:
    case Inl{Tuple{_, Tuple{+z, +g}}}:
      K.zero.succ(Gc.And({as9 == as : List<&2, S.Entry>}, {ys == Nil{} : List<&2, S.Noted>}), List.length(&2, S.Noted, ys), Equal.trans(Nat, 0n, List.length(&2, S.Noted, List.append(&2, S.Noted, ys, [z])), 1n+List.length(&2, S.Noted, ys), Equal.cong(List<&2, S.Noted>, Nat, x => List.length(&2, S.Noted, x), Nil{}, List.append(&2, S.Noted, ys, [z]), g), Nl.snoc.len(ys, z)))
    case Inr{Tuple{Tuple{_, y}, Tuple{+e9, +g}}}:
      (Equal.trans(List<&2, S.Entry>, as9, Pd.Init(List.append(&2, S.Entry, as9, [e9])), as, Equal.sym(List<&2, S.Entry>, Pd.Init(List.append(&2, S.Entry, as9, [e9])), as9, Pd.init(as9, e9)), (%g : {Pd.Init(_) == as : List<&2, S.Entry>}; Pd.init(as, e))), y)

# From the state
# --------------

# what comes to the same end goes on in the same way
def seq.same(+a: Sh.Code, +c: Sh.Code, +d: Sh.Code, +xs: List<&2, U32>, +ys: List<&2, U32>, +v: Mm.Buffers, +e: {Me.Code.run(a, 0, 0, 0, xs, v) == Me.Code.run(c, 0, 0, 0, ys, v) : R.End()}) -> {Me.Code.run(G.Seq(a, d), 0, 0, 0, xs, v) == Me.Code.run(G.Seq(c, d), 0, 0, 0, ys, v) : R.End()}:
  %Equal.sym(R.End(), Me.Code.run(a, 0, 0, 0, xs, v), Me.Code.run(c, 0, 0, 0, ys, v), e) : {R.Then(_, d, 0, 0) == Me.Code.run(G.Seq(c, d), 0, 0, 0, ys, v) : R.End()}
  {==}

def close(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +vs: List<&2, U32>, +zs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32, +st: J.Sets(vs, zs, Begin.vars()), +run: {Me.Code.run(G.Beside(), 0, 0, 0, vs, v) == Me.Code.run(G.Pop(), 0, 0, 0, zs, v) : R.End()},
  h: J.Pops(G.Seq(G.Pop(), G.Top.late()), own, List.append(&2, S.Entry, as, [e]), Nil{}, zs, v, n, ms, two, cs, s, b)) -> Gone(own, List.append(&2, S.Entry, as, [e]), as, vs, v, n, ms, two, cs, s, b):
  (+ws, (+u, (+as9, (+ys9, (+m9, (+go, (pp, (tr, (now, (wr, (se, wi))))))))))) = h
  +lf = {left.of(as, e, as9, ys9, pp) : Gc.And({as9 == as : List<&2, S.Entry>}, {ys9 == Nil{} : List<&2, S.Noted>})}
  +ea = Wa.fst({as9 == as : List<&2, S.Entry>}, {ys9 == Nil{} : List<&2, S.Noted>}, lf)
  +ey = Wa.snd({as9 == as : List<&2, S.Entry>}, {ys9 == Nil{} : List<&2, S.Noted>}, lf)
  (ws, (u, (m9, (Equal.trans(R.End(), Me.Code.run(G.Seq(G.Beside(), G.Top.late()), 0, 0, 0, vs, v), Me.Code.run(G.Seq(G.Pop(), G.Top.late()), 0, 0, 0, zs, v), Some{Me.St{ws, u}}, seq.same(G.Beside(), G.Pop(), G.Top.late(), vs, zs, v, run), go),
    ((%ea : J.Tracks(own, _, Nil{}, False{}, False{}, ws, u, n, ms, two, S.Cells.with(cs, m9), s); %ey : J.Tracks(own, as9, _, False{}, False{}, ws, u, n, ms, two, S.Cells.with(cs, m9), s); tr),
      ((%ea : Nw.Room.now(m9, s, J.Count(own, _, Nil{})); %ey : Nw.Room.now(m9, s, J.Count(own, as9, _)); now), (wr,
        (Be.sets.wide(vs, ws, List.append(&2, U32, Begin.vars(), Con{G.Ent(), J.Top.vars()}), J.Beside.vars(), {==}, T.sets.then(vs, zs, ws, Begin.vars(), Con{G.Ent(), J.Top.vars()}, st, se)), wi))))))))

def popped(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +zs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +ob: Bool, +lane: Nat, +p: Nat, +x0: Nat, +room: Le.Room(zs), +rm: J.Room(own, List.append(&2, S.Entry, as, [e]), Nil{}), +ha: S.Vars.has(zs, G.Again(), 0), +hbk: S.Vars.has(zs, G.Bank(), Td.Bank(ob)), +hp: S.Vars.has(zs, G.Phase(), 1), +kp: J.Kept(List.append(&2, S.Entry, as, [e]), notes, v),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{J.Count(own, List.append(&2, S.Entry, as, [e]), Nil{})} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd},
  tr: J.Tracks(own, List.append(&2, S.Entry, as, [e]), Nil{}, False{}, False{}, zs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y})) -> J.Pops(G.Seq(G.Pop(), G.Top.late()), own, List.append(&2, S.Entry, as, [e]), Nil{}, zs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(ob)):
  (+k, ((+hr, (+ho, (+he, (+ct, +hj)))), (+la, (+hown, (+hoff, (+hwa, (+hsp, +hwo))))))) = tr
  Pl.offer(own, as, e, k, ob, zs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, J.Count(own, List.append(&2, S.Entry, as, [e]), Nil{}), x0, 1, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hp, hbk, hsp, hwo, e0, f0)(rm)(he)(ct)(la)(hown)(hoff)(hwa)(kp)

def opened(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +ob: Bool, +rd: U32, +lane: Nat, +p: Nat, +x0: Nat, +k: Nat, +ws: List<&2, U32>, +w: U32, +z: U32,
  +room: Le.Room(vs), +rm: J.Room(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{}), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +ha: S.Vars.has(vs, G.Again(), 0), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(ob)), +kp: J.Kept(List.append(&2, S.Entry, as, [Given(id, o, fs)]), notes, v), +j: S.Note.is(v, id, U32.add(2, Td.Bank(ob)), 3), +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: Waits(rd, J.Offered(own, as)),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +tr: J.Tracks(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{}, False{}, True{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}),
  +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{J.Count(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{})} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd},
  +he: S.Vars.has(vs, G.Ent(), Gr.U(J.Count(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{}))), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +sp: J.Split(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), k), +la: J.Last(J.Count(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{}), k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hoff: S.Offers.at(List.append(&2, S.Entry, as, [Given(id, o, fs)]), v, two, Pd.At64(S.Own.count(own))), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}),
  +hw: {Me.Read(v, 1, Ls.At(Nl.Spot(b, J.Offered(own, as)))) == Some{w} : Maybe<&2, U32>}, +hz: {Me.Read(v, 1, U32.add(U32.shrn(w, 2n), 2)) == Some{z} : Maybe<&2, U32>}, +walk: J.Runs(Be.Falls(4n), J.Walk.vars(vs, l, h, z), v, ws, v), +hc: S.Vars.has(ws, G.Came(), 1), +hg: S.Vars.has(ws, G.GL(), g), +nz: {U32.is_eq(g, 0) == False{} : Bool}, +st: J.Sets(J.Walk.vars(vs, l, h, z), ws, Be.Walk.sets())) ->
  Gone(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), as, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(ob)):
  +e = Given(id, o, fs)
  +es = {List.append(&2, S.Entry, as, [e]) : List<&2, S.Entry>}
  +a = J.Offered(own, as)
  +ea = Pd.offered.snoc(own, as, e)
  +ec = {Equal.trans(Nat, J.Count(own, es, Nil{}), J.Offered(own, es), 1n+a, K.add.zero(J.Offered(own, es)), ea) : {J.Count(own, es, Nil{}) == 1n+a : Nat}}
  +ek = split.given(own, as, id, o, fs, k, sp)
  +hp = phase.of(J.Count(own, es, Nil{}), a, k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, ec, ek, phase.at(as, id, o, fs, v, two, S.Own.count(own), hoff), la)
  +he1 = {(%ec : S.Vars.has(vs, G.Ent(), Gr.U(_)); he) : S.Vars.has(vs, G.Ent(), Gr.U(1n+a))}
  +xs = {J.Walk.vars(vs, l, h, z) : List<&2, U32>}
  +rw = Be.room.sets(xs, ws, Be.Walk.sets(), Le.room.puts(Be.Us7(l, h, z), vs, room), st)
  +zs = {Le.Puts(Js(), ws) : List<&2, U32>}
  +sz = T.sets.then(vs, xs, zs, Be.Start.vars(), List.append(&2, U32, Be.Walk.sets(), [G.J()]), Be.begun(vs, l, h, z), T.sets.then(xs, ws, zs, Be.Walk.sets(), [G.J()], st, (Js(), ({==}, ({==}, {==})))))
  +ko = Pd.kept.last(as, e, notes, v, kp)
  +f = Pd.fits(id, p, fq, Pd.reach(v, id, p, fq, pg, Wa.snd(Gc.Spots.has(notes, id, S.Record.words()), J.Reaches(v, 5n+id), ko)))
  +l64 = {Wa.snd(S.Offers.at(as, v, two, Pd.At64(S.Own.count(own))), S.Link.is(v, two, Pd.At64(a), S.Bytes(id)), Pd.last.offer(as, e, v, two, S.Own.count(own), hoff)) : S.Link.is(v, two, Pd.At64(a), S.Bytes(id))}
  +h8 = {(%ea : Gc.Le(_, 8n); Wa.snd(Gc.Le(J.Count(own, es, Nil{}), 24n), Gc.Le(J.Offered(own, es), 8n), rm)) : Gc.Le(1n+a, 8n)}
  +run = {Be.head(vs, v, ws, b, a, p, l, h, w, z, Me.Code.run(G.Pop(), 0, 0, 0, zs, v), room, fq, le, Nl.base(n, v, start, lim, b, old, r, y, hsp), he1, hl, hh, hw, hz, walk,
    none.run(ws, v, two, a, id, g, Td.Bank(ob), rd, rw, h8, Be.kept(vs, ws, l, h, z, G.Rel(), Gr.U(Sl.Slice.links(two)), room, ({==}, {==}), st, hr), Be.kept(vs, ws, l, h, z, G.Ent(), Gr.U(1n+a), room, ({==}, {==}), st, he1), hc, hg, Be.kept(vs, ws, l, h, z, G.Phase(), 1, room, ({==}, {==}), st, hp),
      Be.kept(vs, ws, l, h, z, G.Bank(), Td.Bank(ob), room, ({==}, {==}), st, hbk), Be.kept(vs, ws, l, h, z, G.Ready(), rd, room, ({==}, {==}), st, hrd), nz, l64, f, j, wt)) : {Me.Code.run(G.Beside(), 0, 0, 0, vs, v) == Me.Code.run(G.Pop(), 0, 0, 0, zs, v) : R.End()}}
  close(own, as, e, vs, zs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(ob), sz, run,
    popped(own, as, e, zs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, ob, lane, p, x0, Le.room.puts(Js(), ws, rw), rm, stays(vs, zs, G.Again(), 0, room, {==}, sz, ha), stays(vs, zs, G.Bank(), Td.Bank(ob), room, {==}, sz, hbk), stays(vs, zs, G.Phase(), 1, room, {==}, sz, hp), kp, fine, of, fq, pg, le, hb, e0, f0,
      after(own, es, vs, zs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, room, sz, Le.knows(Js(), ws, G.Join(), 0, rw, {==}, Be.left(vs, ws, l, h, z, room, st)), tr)))

# for any place of the lane
def Goal(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +ob: Bool, +lane: Nat, +base: Nat) -> Type:
  J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v) -> J.Tracks(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{}, False{}, True{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}) -> Nw.Room.now(m, S.Space{start, lim, base, old, r, y}, J.Count(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{})) -> J.Walks(vs, v, S.Space{start, lim, base, old, r, y}, J.Offered(own, as), l, h, g, gh) ->
    Gone(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), as, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, Td.Bank(ob))

def stood(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +ob: Bool, +rd: U32, +lane: Nat,
  +room: Le.Room(vs), +rm: J.Room(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{}), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +ha: S.Vars.has(vs, G.Again(), 0), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(ob)), +kp: J.Kept(List.append(&2, S.Entry, as, [Given(id, o, fs)]), notes, v), +j: S.Note.is(v, id, U32.add(2, Td.Bank(ob)), 3), +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: Waits(rd, J.Offered(own, as)),
  +hb: Gc.Le(64n, b), st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, v), +tr: J.Tracks(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{}, False{}, True{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), nu: At.Counts(m, b, J.Count(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{})), wk: J.Walks(vs, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}, J.Offered(own, as), l, h, g, gh)) ->
  Gone(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), as, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(ob)):
  (+fine, (+of, (+p, (+fq, (+pg, +le))))) = st
  (+k, ((+hr, (_, (+he, ((+sp, _), _)))), (+la, (_, (+hoff, (_, (+hsp, _))))))) = tr
  (+e0, (+x0, (+f0, _))) = nu
  (+w, (+z, (+hw, (+hz, (+ws, (+walk, (+hc, (+hg, (_, (+nz, +se)))))))))) = wk
  opened(own, as, id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, l, h, g, gh, ob, rd, lane, p, x0, k, ws, w, z, room, rm, hl, hh, ha, hbk, kp, j, hrd, wt, fine, of, fq, pg, le, hb, tr, e0, f0, he, hr, sp, la, hoff, hsp, hw, hz, walk, hc, hg, nz, se)

def from(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +ob: Bool, +rd: U32, +lane: Nat,
  +room: Le.Room(vs), +rm: J.Room(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{}), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +ha: S.Vars.has(vs, G.Again(), 0), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(ob)), +kp: J.Kept(List.append(&2, S.Entry, as, [Given(id, o, fs)]), notes, v), +j: S.Note.is(v, id, U32.add(2, Td.Bank(ob)), 3), +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: Waits(rd, J.Offered(own, as))) -> Goal(own, as, id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, ob, lane, Nat.add(960n, b)):
  +st => +tr => nu => wk => stood(own, as, id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, l, h, g, gh, ob, rd, lane, room, rm, hl, hh, ha, hbk, kp, j, hrd, wt, Nl.start.of(lane, m, shown, notes, ss, start, lim, Nat.add(960n, b), old, r, y, v, st), st, tr, At.counts(m, start, lim, b, old, r, y, J.Count(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{}), nu), wk)

def moved(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +ob: Bool, +rd: U32, +lane: Nat,
  +room: Le.Room(vs), +rm: J.Room(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{}), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +ha: S.Vars.has(vs, G.Again(), 0), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(ob)), +kp: J.Kept(List.append(&2, S.Entry, as, [Given(id, o, fs)]), notes, v), +j: S.Note.is(v, id, U32.add(2, Td.Bank(ob)), 3), +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: Waits(rd, J.Offered(own, as)), +base: Nat, le: Gc.Le(960n, base)) -> Goal(own, as, id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, ob, lane, base):
  %K.le.sub(960n, base, le) : Goal(own, as, id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, ob, lane, _)
  from(own, as, id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, Nat.sub(base, 960n), old, r, y, l, h, g, gh, ob, rd, lane, room, rm, hl, hh, ha, hbk, kp, j, hrd, wt)

def all(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, s: S.Space, +l: U32, +h: U32, +g: U32, +gh: U32, +ob: Bool, +rd: U32, +lane: Nat,
  +room: Le.Room(vs), +rm: J.Room(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{}), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +ha: S.Vars.has(vs, G.Again(), 0), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(ob)), kp: J.Kept.in(List.append(&2, S.Entry, as, [Given(id, o, fs)]), cs, v), +j: S.Note.is(v, id, U32.add(2, Td.Bank(ob)), 3), +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: Waits(rd, J.Offered(own, as)),
  st: J.Stands(lane, cs, s, v), tr: J.Tracks(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{}, False{}, True{}, vs, v, n, ms, two, cs, s), nu: Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Nil{})), wk: J.Walks(vs, v, s, J.Offered(own, as), l, h, g, gh)) ->
  Gone(own, List.append(&2, S.Entry, as, [Given(id, o, fs)]), as, vs, v, n, ms, two, cs, s, Td.Bank(ob)):
  match cs s kp st tr nu wk:
    case S.Cells{+m, +shown, +notes, +ss} S.Space{+start, +lim, +base, +old, +r, +y} +kp0 +st0 tr0 nu0 wk0:
      moved(own, as, id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, ob, rd, lane, room, rm, hl, hh, ha, hbk, kp0, j, hrd, wt, base, K.le.trans(960n, U32.to_nat(1024), base, {==}, Nl.start.of(lane, m, shown, notes, ss, start, lim, base, old, r, y, v, st0)))(st0)(tr0)(nu0)(wk0)

# for one bank and one list of entries
def Rest(+lane: Nat, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +l: U32, +h: U32, +g: U32, +gh: U32, +ready: U32, +es: List<&2, S.Entry>, +b: U32) -> Type:
  J.Room(own, es, Nil{}) -> J.Stands(lane, cs, s, v) -> J.Tracks(own, es, Nil{}, False{}, True{}, vs, v, n, ms, two, cs, s) -> Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, Nil{})) -> S.Vars.has(vs, G.KL(), l) -> S.Vars.has(vs, G.KH(), h) -> S.Vars.has(vs, G.Again(), 0) -> S.Vars.has(vs, G.Bank(), b) -> J.Kept.in(es, cs, v) ->
  J.Walks(vs, v, s, Nat.sub(J.Offered(own, es), 1n), l, h, g, gh) -> S.Note.is(v, id, U32.add(2, b), 3) -> S.Vars.has(vs, G.Ready(), ready) -> Waits(ready, Nat.sub(J.Offered(own, es), 1n)) -> Gone(own, es, as, vs, v, n, ms, two, cs, s, b)

def less(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry) -> {Nat.sub(J.Offered(own, List.append(&2, S.Entry, as, [e])), 1n) == J.Offered(own, as) : Nat}:
  %Equal.sym(Nat, J.Offered(own, List.append(&2, S.Entry, as, [e])), 1n+J.Offered(own, as), Pd.offered.snoc(own, as, e)) : {Nat.sub(_, 1n) == J.Offered(own, as) : Nat}
  Nl.sub.none(J.Offered(own, as))

def rest(+ob: Bool, +lane: Nat, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +l: U32, +h: U32, +g: U32, +gh: U32, +ready: U32, +room: Le.Room(vs)) -> Rest(lane, own, as, id, vs, v, n, ms, two, cs, s, l, h, g, gh, ready, List.append(&2, S.Entry, as, [Given(id, o, fs)]), Td.Bank(ob)):
  +e = Given(id, o, fs)
  +rm => st => tr => nu => +hl => +hh => +ha => +hbk => kp => wk => +j => +hrd => +wt =>
    all(own, as, id, o, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, ob, ready, lane, room, rm, hl, hh, ha, hbk, kp, j, hrd, (%less(own, as, e) : Waits(ready, _); wt), st, tr, nu, (%less(own, as, e) : J.Walks(vs, v, s, _, l, h, g, gh); wk))

def bank(+b: U32, e: Gc.Alt({b == 0 : U32}, {b == 1 : U32}), +lane: Nat, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +l: U32, +h: U32, +g: U32, +gh: U32, +ready: U32, +room: Le.Room(vs)) -> Rest(lane, own, as, id, vs, v, n, ms, two, cs, s, l, h, g, gh, ready, List.append(&2, S.Entry, as, [Given(id, o, fs)]), b):
  match e:
    case Inl{+q}:
      %Equal.sym(U32, b, 0, q) : Rest(lane, own, as, id, vs, v, n, ms, two, cs, s, l, h, g, gh, ready, List.append(&2, S.Entry, as, [Given(id, o, fs)]), _)
      rest(True{}, lane, own, as, id, o, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, ready, room)
    case Inr{+q}:
      %Equal.sym(U32, b, 1, q) : Rest(lane, own, as, id, vs, v, n, ms, two, cs, s, l, h, g, gh, ready, List.append(&2, S.Entry, as, [Given(id, o, fs)]), _)
      rest(False{}, lane, own, as, id, o, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, ready, room)

def by.list(+es: List<&2, S.Entry>, +b: U32, e: Gc.Alt({b == 0 : U32}, {b == 1 : U32}), +lane: Nat, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +l: U32, +h: U32, +g: U32, +gh: U32, +ready: U32, +room: Le.Room(vs), +q: J.Last.given(es, as, id, o, fs)) -> Rest(lane, own, as, id, vs, v, n, ms, two, cs, s, l, h, g, gh, ready, es, b):
  %Equal.sym(List<&2, S.Entry>, es, List.append(&2, S.Entry, as, [Given(id, o, fs)]), q) : Rest(lane, own, as, id, vs, v, n, ms, two, cs, s, l, h, g, gh, ready, _, b)
  bank(b, e, lane, own, as, id, o, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, ready, room)

# LEMMA
def none.law() -> None.law():
  +lane => +own => +es => +as => +id => +o => +fs => +vs => +v => +n => +ms => +two => +cs => +s => +l => +h => +g => +gh => +b => +ready => +q => +long => rm => st => tr => nu => hl => hh => ha => hbk => e => kp => wk => j => hrd => wt =>
    by.list(es, b, e, lane, own, as, id, o, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, ready, T.room(vs, long), q)(rm)(st)(tr)(nu)(hl)(hh)(ha)(hbk)(kp)(wk)(j)(hrd)(wt)

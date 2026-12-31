# A lane forgets its last entry
# =============================
#
# Back of ../../Machine/group.bend, when a value goes back to the last frame that the lane watches and nobody else has the call beside (S Task.waits is Back.enters).
#
# Back.pops.law of lanes_jumps.bend is false: Top writes a third thing, how many words a collection may keep, in the last word of the watched frames, and it needs more premises.
# The statement here, Law(), has them: l is the word of a frame (else it can be the one that says that there is none), the bank is 0 or 1, the records are notes in the buffer, and the
# count is in the memory. It also says that the count is there after it, and which words of the memory changed. popped() is its proof.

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
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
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
import ./lanes_pop.bend as Po
import ./lanes_told.bend as Td
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_note_run.bend as Nr
import ./lanes_top.bend as Tp
import ./lanes_now.bend as Nw
import ../../Link/proofs/ins_step.bend as In
import ../../Link/proofs/grow.bend as Gw
import ./lanes_topped.bend as Td2
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_note_law.bend as Nl
import ./lanes_atop.bend as At
import ../../Link/proofs/frames.bend as Pg
import ../../Machine/impl.bend as Ma

# The statement
# -------------

# the record of each offer is a note, and the buffer reaches it
def Kept.one(e: S.Entry, +notes: H.Spots(), +v: Mm.Buffers) -> Data:
  match e:
    case S.Entry.closed{_, _}:
      Unit
    case S.Entry{+id, _, _, _}:
      Gc.And(Gc.Spots.has(notes, id, S.Record.words()), J.Reaches(v, 5n+id))

def Kept(es: List<&2, S.Entry>, +notes: H.Spots(), +v: Mm.Buffers) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{+e, rest}:
      Gc.And(Kept.one(e, notes, v), Kept(rest, notes, v))

def Kept.in(es: List<&2, S.Entry>, c: S.Cells, +v: Mm.Buffers) -> Data:
  match c:
    case S.Cells{_, _, +notes, _}:
      Kept(es, notes, v)

# the words of the records where a lane says that it needs a value no more
def Told.spots(es: List<&2, S.Entry>) -> H.Spots():
  match es:
    case Nil{}:
      Nil{}
    case Con{S.Entry.closed{_, _}, rest}:
      Told.spots(rest)
    case Con{S.Entry{+id, _, _, _}, rest}:
      Con{Gc.Spot{4n+id, 2n}, Told.spots(rest)}

# the variables that change
def Vars() -> List<&2, U32>:
  Con{G.Ent(), At.Vars()}

# as Pops of lanes_jumps.bend
def Pops(c: Sh.Code, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, S.Entry>, as => Sigma<List<&2, S.Noted>, ys => Sigma<List<&2, Nt.Wd>, m =>
    J.Runs(c, vs, v, ws, u) & J.Popped(es, xs, as, ys) & J.Tracks(own, as, ys, False{}, False{}, ws, u, n, ms, two, S.Cells.with(cs, m), s) & Nw.Room.now(m, s, J.Count(own, as, ys)) &
      S.Wrote(S.Cells.mem(cs), m, Con{Gc.Spot{Nat.sub(S.Space.watch(s, 0n), 1n), S.Watch.words()}, Told.spots(es)}) & J.Sets(vs, ws, Vars()) &
        J.Writes(v, u, Nil{}, List.append(&2, U32, J.Dropped(es, b), [U32.sub(J.Root(s, 0n), 2), J.Root(s, 958n)]))>>>>>

def Law() -> Type:
  @+lane: Nat -> @+own: Maybe<&2, S.Own> -> @+es: List<&2, S.Entry> -> @+xs: List<&2, S.Noted> -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+cs: S.Cells -> @+s: S.Space ->
  @+f: Fl.Frame -> @+fs: S.Frames() -> @+l: U32 -> @+h: U32 -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> J.Room(own, es, xs) -> J.Stands(lane, cs, s, v) -> J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s) ->
  Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, xs)) -> S.Vars.has(vs, G.KL(), l) -> S.Vars.has(vs, G.KH(), h) -> J.Frame.word(n, cs, s, f, fs, l, h) -> S.Vars.has(vs, G.Again(), 0) -> @+b: U32 -> S.Vars.has(vs, G.Bank(), b) -> Gc.Alt({b == 0 : U32}, {b == 1 : U32}) -> Kept.in(es, cs, v) ->
  @+x: U32 -> J.Last.is(vs, x, l) -> {U32.is_eq(x, 1) == False{} : Bool} -> {U32.is_eq(x, 3) == False{} : Bool} -> Pops(G.Seq(G.Back(), G.Top.late()), own, es, xs, vs, v, n, ms, two, cs, s, b)

# What is written in the record
# -----------------------------

def Where(q: Bool, +id: Nat, +notes: H.Spots(), +p: Nat) -> Data:
  match q:
    case True{}:
      Gc.And(Gc.Spots.has(notes, id, 6n), Td.Long(id, p))
    case False{}:
      Unit

# it is a word that the statement names
def Named(q: Bool, +o: Bool, +id: Nat, +es: List<&2, S.Entry>) -> Data:
  match q:
    case True{}:
      Gc.And(J.Word.in(J.Dropped(es, Td.Bank(o)), Td.Half(id, Td.Bank(o))), S.In(Told.spots(es), Td.Place(o, id), 1n))
    case False{}:
      Unit

def there(q: Bool, +o: Bool, +id: Nat, +v: Mm.Buffers, +p: Nat, +notes: H.Spots(), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), h: Where(q, id, notes, p)) -> St.There(Td.Cs(q, o, id), v):
  match q h:
    case True{} Tuple{_, +le}:
      Td.there(True{}, o, id, v, p, fq, pg, le)
    case False{} _:
      Unit{}

def none0(q: Bool, +o: Bool, +id: Nat) -> S.Yes(Wa.None0(Td.Cs(q, o, id))):
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def words(q: Bool, +o: Bool, +id: Nat, +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +p: Nat, +notes: H.Spots(), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), h: Where(q, id, notes, p), x: Lw.Words(m, n, ms, v, 1, 0n)) -> Lw.Words(Td.Mem(q, o, id, m), n, ms, St.After(Td.Cs(q, o, id), v), 1, 0n):
  match q h:
    case True{} Tuple{_, +le}:
      Td.words(True{}, o, id, m, n, ms, v, p, fq, pg, le, x)
    case False{} _:
      x

def aside(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +e: A.Of(ss, l, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +id: Nat, h: Gc.Spots.has(notes, id, 6n)) -> Hp.Spots.apart([Gc.Spot{b, 960n}], id, 6n):
  %Nl.sub.none(b) : Hp.Spots.apart([Gc.Spot{_, 960n}], id, 6n)
  Td.aside(Tune.layout(), m, shown, notes, ss, l, S.Space{start, lim, Nat.add(960n, b), old, r, y}, e, fine, id, h)

def watched(q: Bool, +o: Bool, +id: Nat, +xs: List<&2, S.Frames()>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +p: Nat, +e: A.Of(ss, l, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), w: Where(q, id, notes, p),
  +hi: Gc.Le(1n+List.length(&2, S.Frames(), xs), 960n), h: S.Watched.at(xs, m, y, shown, Nl.Spot(b, 0n))) -> S.Watched.at(xs, Td.Mem(q, o, id, m), y, shown, Nl.Spot(b, 0n)):
  match q w:
    case True{} Tuple{+has, _}:
      %K.add.succ(b, 0n) : S.Watched.at(xs, Td.Mem(True{}, o, id, m), y, shown, _)
      Td.watched(xs, True{}, o, id, Tune.layout(), m, shown, notes, ss, l, S.Space{start, lim, Nat.add(960n, b), old, r, y}, e, fine, has, b, 1n, (%Equal.sym(Nat, Nat.add(List.length(&2, S.Frames(), xs), 1n), 1n+List.length(&2, S.Frames(), xs), K.add.comm(List.length(&2, S.Frames(), xs), 1n)) : Gc.Le(_, 960n); hi),
        aside(m, shown, notes, ss, l, start, lim, b, old, r, y, e, fine, id, has), (%Equal.sym(Nat, Nat.add(b, 1n), 1n+Nat.add(b, 0n), K.add.succ(b, 0n)) : S.Watched.at(xs, m, y, shown, _); h))
    case False{} _:
      h

def same(q: Bool, +o: Bool, +id: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +p: Nat, +e: A.Of(ss, l, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), w: Where(q, id, notes, p),
  +i: Nat, +hi: Gc.Le(1n+i, 960n)) -> {Nt.Mem.get(Td.Mem(q, o, id, m), Nat.add(i, b)) == Nt.Mem.get(m, Nat.add(i, b)) : Nt.Wd}:
  match q w:
    case True{} Tuple{+has, _}:
      %K.add.comm(b, i) : {Nt.Mem.get(Td.Mem(True{}, o, id, m), _) == Nt.Mem.get(m, _) : Nt.Wd}
      Td.same(True{}, o, id, m, b, i, hi, aside(m, shown, notes, ss, l, start, lim, b, old, r, y, e, fine, id, has))
    case False{} _:
      {==}

def told.writes(q: Bool, +o: Bool, +id: Nat, +es: List<&2, S.Entry>, h: Named(q, o, id, es)) -> J.Stores.in(Td.Cs(q, o, id), Nil{}, J.Dropped(es, Td.Bank(o))):
  match q h:
    case True{} Tuple{x, _}:
      (Inr{({==}, x)}, Unit{})
    case False{} _:
      Unit{}

def told.wrote(q: Bool, +o: Bool, +id: Nat, +m: H.Mem(), +a: Gc.Spot, +es: List<&2, S.Entry>, h: Named(q, o, id, es)) -> S.Wrote(m, Td.Mem(q, o, id, m), Con{a, Told.spots(es)}):
  match q a h:
    case True{} Gc.Spot{_, _} Tuple{_, y}:
      (Td.Puts(True{}, o, id), ({==}, (Inr{y}, Unit{})))
    case False{} Gc.Spot{_, _} _:
      (Nil{}, ({==}, Unit{}))

# LEMMA: after Back forgot the last entry, Top runs. as, ys: what is left; o: the bank
# ------------------------------------------------------------------------------------

def finish.of(+q: Bool, +o: Bool, +id: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +as: List<&2, S.Entry>, +ys: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay,
  +pp: J.Popped(es, xs, as, ys), +nd: Named(q, o, id, es), +t1: St.There(Td.Cs(q, o, id), v), +run: {Me.Code.run(G.Seq(G.Back(), G.Top.late()), 0, 0, 0, vs, v) == Me.Code.run(G.Top(), 0, 0, 0, Le.Puts(Po.Less(Gr.U(J.Count(own, as, ys))), vs), St.After(Td.Cs(q, o, id), v)) : R.End()},
  +t2: St.There(At.Cs(Le.Puts(Po.Less(Gr.U(J.Count(own, as, ys))), vs), b, J.Count(own, as, ys)), St.After(Td.Cs(q, o, id), v)),
  h: At.Tops(own, as, ys, Le.Puts(Po.Less(Gr.U(J.Count(own, as, ys))), vs), St.After(Td.Cs(q, o, id), v), n, ms, two, Td.Mem(q, o, id, m), shown, notes, ss, start, lim, b, old, r, y)) ->
  Pops(G.Seq(G.Back(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  (+us, (+top, (+ok, (+so, (+tr, +now))))) = h
  +c = J.Count(own, as, ys)
  +zs = {Po.Less(Gr.U(c)) : Le.Sets()}
  +v2 = {Le.Puts(zs, vs) : List<&2, U32>}
  +v1 = St.After(Td.Cs(q, o, id), v)
  +m1 = {Td.Mem(q, o, id, m) : H.Mem()}
  +ws = {Le.Puts(us, v2) : List<&2, U32>}
  +u = St.After(At.Cs(v2, b, c), v1)
  +a = {Gc.Spot{Nat.sub(Nl.Spot(b, 0n), 1n), 960n} : Gc.Spot}
  (ws, (u, (as, (ys, (At.Mem(v2, m1, b, c), (Equal.trans(R.End(), Me.Code.run(G.Seq(G.Back(), G.Top.late()), 0, 0, 0, vs, v), Me.Code.run(G.Top(), 0, 0, 0, v2, v1), Some{Me.St{ws, u}}, run, top), (pp, (tr, (now,
    (A.wrote.trans(m, m1, At.Mem(v2, m1, b, c), Con{a, Told.spots(es)}, told.wrote(q, o, id, m, a, es, nd), At.wrote(m1, v2, b, c, Told.spots(es))),
      (T.sets.then(vs, v2, ws, [G.Ent()], At.Vars(), (zs, ({==}, ({==}, {==}))), (us, ({==}, (ok, so)))),
        T.writes.then(v, v1, u, Nil{}, J.Dropped(es, Td.Bank(o)), Nil{}, [U32.sub(Ls.At(Nl.Spot(b, 0n)), 2), Ls.At(Nl.Spot(b, 958n))], (Td.Cs(q, o, id), ({==}, (t1, told.writes(q, o, id, es, nd)))), At.writes(v1, v2, b, c, t2)))))))))))))

def finish(+q: Bool, +o: Bool, +id: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +as: List<&2, S.Entry>, +ys: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +k: Nat, +c0: Nat, +x0: Nat,
  +room: Le.Room(vs), +hc: Gc.Le(1n+J.Count(own, as, ys), 25n), +hk: At.Went(J.Count(own, as, ys), k, J.Offered(own, as)), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b),
  +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0),
  +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))), +hwa: S.Watched.at(Nl.Watched(own, as, ys), m, y, shown, Nl.Spot(b, 0n)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n),
  +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +wh: Where(q, id, notes, p), +nd: Named(q, o, id, es), +pp: J.Popped(es, xs, as, ys),
  +back: {Me.Code.run(G.Back(), 0, 0, 0, vs, v) == Po.Popped(vs, Gr.U(J.Count(own, as, ys)), St.After(Td.Cs(q, o, id), v)) : R.End()}) ->
  Pops(G.Seq(G.Back(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  +c = J.Count(own, as, ys)
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, y} : S.Space}
  +c1 = {Td.Cs(q, o, id) : St.Stores()}
  +t1 = {there(q, o, id, v, p, notes, fq, pg, wh) : St.There(c1, v)}
  +v1 = St.After(c1, v)
  +m1 = {Td.Mem(q, o, id, m) : H.Mem()}
  +zs = {Po.Less(Gr.U(c)) : Le.Sets()}
  +v2 = {Le.Puts(zs, vs) : List<&2, U32>}
  +e = Wa.same0(c1, v, t1, none0(q, o, id))
  +pg1 = Td.pages(c1, v, p, t1, pg)
  +r2 = Le.room.puts(zs, vs, room)
  +hsp1 = Wa.space0(n, v, v1, e, s, hsp)
  +hown1 = Wa.own0(own, v, v1, e, two, hown)
  +hoff1 = Wa.offers0(as, v, v1, e, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))), hoff)
  +hr1 = {Le.knows(zs, vs, G.Rel(), Gr.U(Sl.Slice.links(two)), room, {==}, hr) : S.Vars.has(v2, G.Rel(), Gr.U(Sl.Slice.links(two)))}
  +he1 = {Le.knows(zs, vs, G.Ent(), Gr.U(c), room, {==}, {==}) : S.Vars.has(v2, G.Ent(), Gr.U(c))}
  +hwa1 = watched(q, o, id, Nl.Watched(own, as, ys), m, shown, notes, ss, lane, start, lim, b, old, r, y, p, of, fine, wh, (%Equal.sym(Nat, List.length(&2, S.Frames(), Nl.Watched(own, as, ys)), c, Nl.watched.len(own, as, ys)) : Gc.Le(1n+_, 960n); K.le.trans(1n+c, 25n, 960n, hc, {==})), hwa)
  finish.of(q, o, id, own, es, xs, as, ys, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, pp, nd, t1,
    Equal.trans(R.End(), Me.Code.run(G.Seq(G.Back(), G.Top.late()), 0, 0, 0, vs, v), Me.Code.run(G.Top(), 0, 0, 0, v2, v1), Me.Code.run(G.Top(), 0, 0, 0, v2, v1), Po.then(vs, v, v1, Gr.U(c), Le.knows(zs, vs, G.Again(), 0, room, {==}, ha), back), {==}),
    At.slots(v1, v2, b, c, p, fq, pg1, le),
    At.tops.of(own, as, ys, v2, v1, n, ms, two, m1, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, r2, hc, fine, of, fq, pg1, le, hb, hr1, Le.knows(zs, vs, G.On(), 1, room, {==}, ho), he1, Le.knows(zs, vs, G.Join(), 0, room, {==}, hj), hown1, hoff1, hwa1, hsp1,
      words(q, o, id, m, n, ms, v, p, notes, fq, pg, wh, hwo),
      Equal.trans(Nt.Wd, Nt.Mem.get(m1, b), Nt.Mem.get(m, b), Nt.Wd.num{c0}, same(q, o, id, m, shown, notes, ss, lane, start, lim, b, old, r, y, p, of, fine, wh, 0n, {==}), e0),
      Equal.trans(Nt.Wd, Nt.Mem.get(m1, Td2.Late(b)), Nt.Mem.get(m, Td2.Late(b)), Nt.Wd.num{x0}, same(q, o, id, m, shown, notes, ss, lane, start, lim, b, old, r, y, p, of, fine, wh, 959n, {==}), f0),
      At.top(c, k, J.Offered(own, as), v2, v1, n, two, start, lim, b, old, r, y, p, r2, hc, hk, fq, pg1, le, he1, Le.knows(zs, vs, G.Fc(), Gr.U(k), room, {==}, hf), hr1, hsp1, At.ends(c, own, as, v1, two, hown1, hoff1))))

# Which entry goes
# ----------------

# a list that is not empty has a last one
def Snoc.offers(+xs: List<&2, S.Entry>) -> Data:
  Hp.Ex(List<&2, S.Entry>, ys => Hp.Ex(S.Entry, z => {xs == List.append(&2, S.Entry, ys, [z]) : List<&2, S.Entry>}))

def snoc.offers.more(+x: S.Entry, +rest: List<&2, S.Entry>, h: Snoc.offers(rest)) -> Snoc.offers(Con{x, rest}):
  (+ys, (+z, +e)) = h
  (Con{x, ys}, (z, Equal.cong(List<&2, S.Entry>, List<&2, S.Entry>, r => Con{x, r}, rest, List.append(&2, S.Entry, ys, [z]), e)))

def snoc.offers(rest: List<&2, S.Entry>, +x: S.Entry) -> Snoc.offers(Con{x, rest}):
  match rest:
    case Nil{}:
      (Nil{}, (x, {==}))
    case Con{+y, +more}:
      snoc.offers.more(x, Con{y, more}, snoc.offers(more, y))

def Snoc.forks(+xs: List<&2, S.Noted>) -> Data:
  Hp.Ex(List<&2, S.Noted>, ys => Hp.Ex(S.Noted, z => {xs == List.append(&2, S.Noted, ys, [z]) : List<&2, S.Noted>}))

def snoc.forks.more(+x: S.Noted, +rest: List<&2, S.Noted>, h: Snoc.forks(rest)) -> Snoc.forks(Con{x, rest}):
  (+ys, (+z, +e)) = h
  (Con{x, ys}, (z, Equal.cong(List<&2, S.Noted>, List<&2, S.Noted>, r => Con{x, r}, rest, List.append(&2, S.Noted, ys, [z]), e)))

def snoc.forks(rest: List<&2, S.Noted>, +x: S.Noted) -> Snoc.forks(Con{x, rest}):
  match rest:
    case Nil{}:
      (Nil{}, (x, {==}))
    case Con{+y, +more}:
      snoc.forks.more(x, Con{y, more}, snoc.forks(more, y))

def entries.snoc.len(as: List<&2, S.Entry>, +e: S.Entry) -> {List.length(&2, S.Entry, List.append(&2, S.Entry, as, [e])) == 1n+List.length(&2, S.Entry, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, S.Entry, List.append(&2, S.Entry, rest, [e])), 1n+List.length(&2, S.Entry, rest), entries.snoc.len(rest, e))

def offered.snoc(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry) -> {J.Offered(own, List.append(&2, S.Entry, as, [e])) == 1n+J.Offered(own, as) : Nat}:
  %Equal.sym(Nat, List.length(&2, S.Entry, List.append(&2, S.Entry, as, [e])), 1n+List.length(&2, S.Entry, as), entries.snoc.len(as, e)) : {Nat.add(S.Own.count(own), _) == 1n+J.Offered(own, as) : Nat}
  K.add.succ(S.Own.count(own), List.length(&2, S.Entry, as))

def entries.snoc.watch(as: List<&2, S.Entry>, +e: S.Entry) -> {S.Watched.entries(List.append(&2, S.Entry, as, [e]), Nil{}) == List.append(&2, S.Frames(), S.Watched.entries(as, Nil{}), [S.Entry.watch(e)]) : List<&2, S.Frames()>}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.cong(List<&2, S.Frames()>, List<&2, S.Frames()>, x => Con{S.Entry.watch(a), x}, S.Watched.entries(List.append(&2, S.Entry, rest, [e]), Nil{}), List.append(&2, S.Frames(), S.Watched.entries(rest, Nil{}), [S.Entry.watch(e)]), entries.snoc.watch(rest, e))

def watched.snoc(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry) -> {Nl.Watched(own, List.append(&2, S.Entry, as, [e]), Nil{}) == List.append(&2, S.Frames(), Nl.Watched(own, as, Nil{}), [S.Entry.watch(e)]) : List<&2, S.Frames()>}:
  %Equal.sym(List<&2, S.Frames()>, S.Watched.entries(List.append(&2, S.Entry, as, [e]), Nil{}), List.append(&2, S.Frames(), S.Watched.entries(as, Nil{}), [S.Entry.watch(e)]), entries.snoc.watch(as, e)) : {S.Watched.own(own, False{}, _) == List.append(&2, S.Frames(), Nl.Watched(own, as, Nil{}), [S.Entry.watch(e)]) : List<&2, S.Frames()>}
  Nl.own.app(own, S.Watched.entries(as, Nil{}), S.Entry.watch(e))

# the frames before the last one
def fewer(xs: List<&2, S.Frames()>, +x: S.Frames(), +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +a: Nat, h: S.Watched.at(List.append(&2, S.Frames(), xs, [x]), m, y, shown, a)) -> S.Watched.at(xs, m, y, shown, a):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Tuple{p, more}:
      (p, fewer(rest, x, m, y, shown, 1n+a, more))

# the record of an entry; one that is closed has none
def Rec(e: S.Entry) -> Nat:
  match e:
    case S.Entry.closed{_, _}:
      0n
    case S.Entry{id, _, _, _}:
      id

def At64(+i: Nat) -> U32:
  Gr.U(Nat.add(64n, Nat.double(i)))

def last.offer.more(+rest: List<&2, S.Entry>, +e: S.Entry, +v: Mm.Buffers, +two: Nat, +i: Nat, -P: Data, x: P, h: Gc.And(S.Offers.at(rest, v, two, At64(1n+i)), S.Link.is(v, two, At64(Nat.add(1n+i, List.length(&2, S.Entry, rest))), S.Bytes(Rec(e))))) -> Gc.And(Gc.And(P, S.Offers.at(rest, v, two, U32.add(At64(i), 2))), S.Link.is(v, two, At64(Nat.add(i, 1n+List.length(&2, S.Entry, rest))), S.Bytes(Rec(e)))):
  (a, b) = h
  ((x, (%Equal.sym(U32, U32.add(At64(i), 2), At64(1n+i), At.word.next(i)) : S.Offers.at(rest, v, two, _); a)),
    (%Equal.sym(Nat, Nat.add(i, 1n+List.length(&2, S.Entry, rest)), 1n+Nat.add(i, List.length(&2, S.Entry, rest)), K.add.succ(i, List.length(&2, S.Entry, rest))) : S.Link.is(v, two, At64(_), S.Bytes(Rec(e))); b))

# LEMMA: the words of the last offer, and those of the others
def last.offer(as: List<&2, S.Entry>, e: S.Entry, +v: Mm.Buffers, +two: Nat, +i: Nat, h: S.Offers.at(List.append(&2, S.Entry, as, [e]), v, two, At64(i))) -> Gc.And(S.Offers.at(as, v, two, At64(i)), S.Link.is(v, two, At64(Nat.add(i, List.length(&2, S.Entry, as))), S.Bytes(Rec(e)))):
  match as e h:
    case Nil{} S.Entry.closed{_, _} Tuple{Tuple{x, _}, _}:
      (Unit{}, (%Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : S.Link.is(v, two, At64(_), 0); x))
    case Nil{} S.Entry{+id, _, _, _} Tuple{Tuple{x, _}, _}:
      (Unit{}, (%Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : S.Link.is(v, two, At64(_), S.Bytes(id)); x))
    case Con{S.Entry.closed{_, _}, +rest} +e0 Tuple{x, more}:
      last.offer.more(rest, e0, v, two, i, Gc.And(S.Link.is(v, two, At64(i), 0), S.Link.is(v, two, U32.inc(At64(i)), 4)), x, last.offer(rest, e0, v, two, 1n+i, (%At.word.next(i) : S.Offers.at(List.append(&2, S.Entry, rest, [e0]), v, two, _); more)))
    case Con{S.Entry{+id, _, +p, _}, +rest} +e0 Tuple{x, more}:
      last.offer.more(rest, e0, v, two, i, Gc.And(S.Link.is(v, two, At64(i), S.Bytes(id)), S.Link.is(v, two, U32.inc(At64(i)), S.Phase.number(p))), x, last.offer(rest, e0, v, two, 1n+i, (%At.word.next(i) : S.Offers.at(List.append(&2, S.Entry, rest, [e0]), v, two, _); more)))

def kept.last(as: List<&2, S.Entry>, +e: S.Entry, +notes: H.Spots(), +v: Mm.Buffers, h: Kept(List.append(&2, S.Entry, as, [e]), notes, v)) -> Kept.one(e, notes, v):
  match as h:
    case Nil{} Tuple{x, _}:
      x
    case Con{_, +rest} Tuple{_, more}:
      kept.last(rest, e, notes, v, more)

def dropped.last(as: List<&2, S.Entry>, +id: Nat, +of: S.Offer, +ph: S.Phase, +fs: S.Frames(), +b: U32) -> J.Word.in(J.Dropped(List.append(&2, S.Entry, as, [S.Entry{id, of, ph, fs}]), b), Td.Half(id, b)):
  match as:
    case Nil{}:
      Inl{{==}}
    case Con{S.Entry.closed{_, _}, +rest}:
      dropped.last(rest, id, of, ph, fs, b)
    case Con{S.Entry{_, _, _, _}, +rest}:
      Inr{dropped.last(rest, id, of, ph, fs, b)}

def told.last(as: List<&2, S.Entry>, +id: Nat, +of: S.Offer, +ph: S.Phase, +fs: S.Frames(), +o: Bool) -> S.In(Told.spots(List.append(&2, S.Entry, as, [S.Entry{id, of, ph, fs}])), Td.Place(o, id), 1n):
  match as:
    case Nil{}:
      Td.in.own(o, id)
    case Con{S.Entry.closed{_, _}, +rest}:
      told.last(rest, id, of, ph, fs, o)
    case Con{S.Entry{_, _, _, _}, +rest}:
      Inr{told.last(rest, id, of, ph, fs, o)}

# How far the buffer reaches
# --------------------------

def size(+q: Nat, +fq: Wa.Fits16(q)) -> {U32.mul(U32.from_nat(q), 16384) == Gr.U(Q.times2(14n, q)) : U32}:
  Pg.u32.mul.page(q, fq)

def pages.same(+v: Mm.Buffers, +p: Nat, +q: Nat, +fp: Wa.Fits16(p), +fq: Wa.Fits16(q), +a: Wa.Pages(v, p), +b: Wa.Pages(v, q)) -> {Q.times2(13n, p) == Q.times2(13n, q) : Nat}:
  +x = Q.times2(14n, p)
  +y = Q.times2(14n, q)
  +fx = {Fn.small(Nu.n30(), x, {==}, D0.fits.times2(14n, Nu.n16(), p, fp)) : {N.fits(Nu.n32(), x) == True{} : Bool}}
  +fy = {Fn.small(Nu.n30(), y, {==}, D0.fits.times2(14n, Nu.n16(), q, fq)) : {N.fits(Nu.n32(), y) == True{} : Bool}}
  +e = {Equal.trans(U32, Gr.U(x), U32.mul(U32.from_nat(p), 16384), Gr.U(y), Equal.sym(U32, U32.mul(U32.from_nat(p), 16384), Gr.U(x), size(p, fp)),
    Equal.trans(U32, U32.mul(U32.from_nat(p), 16384), U32.mul(U32.from_nat(q), 16384), Gr.U(y), K.some.inj(U32, U32.mul(U32.from_nat(p), 16384), U32.mul(U32.from_nat(q), 16384), Equal.trans(Maybe<&2, U32>, Some{U32.mul(U32.from_nat(p), 16384)}, W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Equal.sym(Maybe<&2, U32>, W.Size(v, 1), Some{U32.mul(U32.from_nat(p), 16384)}, a), b)), size(q, fq))) : {Gr.U(x) == Gr.U(y) : U32}}
  +d = {K.eq.nat(x, y, Equal.trans(Bool, Nat.is_eq(x, y), U32.is_eq(Gr.U(x), Gr.U(y)), True{}, Equal.sym(Bool, U32.is_eq(Gr.U(x), Gr.U(y)), Nat.is_eq(x, y), Fn.eq(x, y, fx, fy)), (%e : {U32.is_eq(Gr.U(x), _) == True{} : Bool}; Q.eq.same(Gr.U(x))))) : {x == y : Nat}}
  %T.half.double(Q.times2(13n, p)) : {_ == Q.times2(13n, q) : Nat}
  %T.half.double(Q.times2(13n, q)) : {Q.half(Nat.double(Q.times2(13n, p))) == _ : Nat}
  %Equal.sym(Nat, Nat.double(Q.times2(13n, p)), x, Q.times2.out(13n, p)) : {Q.half(_) == Q.half(Nat.double(Q.times2(13n, q))) : Nat}
  %Equal.sym(Nat, Nat.double(Q.times2(13n, q)), y, Q.times2.out(13n, q)) : {Q.half(x) == Q.half(_) : Nat}
  Equal.cong(Nat, Nat, z => Q.half(z), x, y, d)

def reach(+v: Mm.Buffers, +id: Nat, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), h: J.Reaches(v, 5n+id)) -> Td.Long(id, q):
  (+p, (+fp, (+pp, +le))) = h
  %pages.same(v, p, q, fp, fq, pp, pg) : Gc.Le(6n+id, _)
  le

def fits(+id: Nat, +q: Nat, +fq: Wa.Fits16(q), +le: Td.Long(id, q)) -> {N.fits(Nu.n32(), Nat.mul(8n, id)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.mul(8n, id), Q.times2(3n, id), T.eight(id)) : {N.fits(Nu.n32(), _) == True{} : Bool}
  D0.fits.times2(3n, Nu.n29(), id, N.fits.le(Nu.n29(), id, Q.times2(13n, q), K.le.trans(id, 6n+id, Q.times2(13n, q), K.le.right(6n, id), le), D0.fits.times2(13n, Nu.n16(), q, fq)))

# The run of Back
# ---------------

def not.no(q: Bool, h: {Bool.not(q) == False{} : Bool}) -> {q == True{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      K.ft({False{} == True{} : Bool}, h)

# the words 64 and 65 of the entry c, as Drop finds them
def rec.at(+c: Nat) -> {U32.add(64, O.Left(Gr.U(c), 1n)) == At64(c) : U32}:
  %Equal.sym(U32, O.Left(Gr.U(c), 1n), Gr.U(Nat.double(c)), Fn.left(1n, c)) : {U32.add(64, _) == At64(c) : U32}
  Gr.eq([c], [], Gr.G.a{Gr.G.k{64}, Gr.G.n{Li.E.d{Li.E.v{0n}}}}, Gr.G.n{Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{0n}}}}, {==})

def phase.at(+c: Nat) -> {U32.add(65, O.Left(Gr.U(c), 1n)) == Gr.U(Nat.add(65n, Nat.double(c))) : U32}:
  %Equal.sym(U32, O.Left(Gr.U(c), 1n), Gr.U(Nat.double(c)), Fn.left(1n, c)) : {U32.add(65, _) == Gr.U(Nat.add(65n, Nat.double(c))) : U32}
  Gr.eq([c], [], Gr.G.a{Gr.G.k{65}, Gr.G.n{Li.E.d{Li.E.v{0n}}}}, Gr.G.n{Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}}, {==})

def quiet.run(+vs: List<&2, U32>, +v: Mm.Buffers, +l: U32, +c: Nat, hj: S.Vars.has(vs, G.Join(), 0), hl: S.Vars.has(vs, G.KL(), l), hw: S.Vars.has(vs, G.Watch(), l), +hp: S.Vars.has(vs, G.Phase(), 0), he: S.Vars.has(vs, G.Ent(), Gr.U(1n+c))) -> {Me.Code.run(G.Back(), 0, 0, 0, vs, v) == Po.Popped(vs, Gr.U(c), v) : R.End()}:
  Equal.trans(R.End(), Me.Code.run(G.Back(), 0, 0, 0, vs, v), Me.Code.run(G.Pop(), 0, 0, 0, vs, v), Po.Popped(vs, Gr.U(c), v), Po.back(vs, v, l, 0, hj, hl, hw, hp, {==}, {==}),
    (%At.one.less(c) : {Me.Code.run(G.Pop(), 0, 0, 0, vs, v) == Po.Popped(vs, _, v) : R.End()}; Po.pop.quiet(vs, v, Gr.U(1n+c), he, hp)))

# whether Back writes in the record id of the last entry, which is in the phase x
def Tells(+vs: List<&2, U32>, +c: Nat, +id: Nat, +x: U32) -> Bool:
  Po.Tells(S.Bytes(id), x, T.D(vs, G.Ready()), Gr.U(c))

def drop.run(+q: Bool, +o: Bool, +id: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +c: Nat, +x: U32, +room: Le.Room(vs), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+c)), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hc: S.Link.is(v, two, At64(c), S.Bytes(id)), +hf: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(c))), x),
  +e: {Tells(vs, c, id, x) == q : Bool}, +hid: {Me.Bin.eval(Sh.Bin.shr{}, S.Bytes(id), 2) == Some{Ls.At(id)} : Maybe<&2, U32>}, +t: St.There(Td.Cs(q, o, id), v)) -> {Me.Code.run(G.Drop(Po.Index()), 0, 0, 0, vs, v) == Some{Me.St{vs, St.After(Td.Cs(q, o, id), v)}} : R.End()}:
  +rl = Gr.U(Sl.Slice.links(two))
  +rd = T.D(vs, G.Ready())
  +kn = {Po.Known(Gr.U(1n+c), rl, rd, Td.Bank(o)) : Le.Sets()}
  %Le.selfs(kn, vs, (he, (hr, (T.held(vs, G.Ready(), room, {==}), (hbk, Unit{}))))) : {Me.Code.run(G.Drop(Po.Index()), 0, 0, 0, _, v) == Some{Me.St{_, St.After(Td.Cs(q, o, id), v)}} : R.End()}
  Po.drop(q, Gr.U(1n+c), rl, rd, Td.Bank(o), vs, v, S.Bytes(id), x, Ls.At(id), Td.Half(id, Td.Bank(o)), room,
    (%Equal.sym(U32, U32.sub(Gr.U(1n+c), 1), Gr.U(c), At.one.less(c)) : {Me.Read(v, 0, Po.At(rl, 64, _)) == Some{S.Bytes(id)} : Maybe<&2, U32>}; %Equal.sym(U32, U32.add(64, O.Left(Gr.U(c), 1n)), At64(c), rec.at(c)) : {Me.Read(v, 0, U32.add(rl, _)) == Some{S.Bytes(id)} : Maybe<&2, U32>}; hc),
    (%Equal.sym(U32, U32.sub(Gr.U(1n+c), 1), Gr.U(c), At.one.less(c)) : {Me.Read(v, 0, Po.At(rl, 65, _)) == Some{x} : Maybe<&2, U32>}; %Equal.sym(U32, U32.add(65, O.Left(Gr.U(c), 1n)), Gr.U(Nat.add(65n, Nat.double(c))), phase.at(c)) : {Me.Read(v, 0, U32.add(rl, _)) == Some{x} : Maybe<&2, U32>}; hf),
    (%Equal.sym(U32, U32.sub(Gr.U(1n+c), 1), Gr.U(c), At.one.less(c)) : {Po.Tells(S.Bytes(id), x, rd, _) == q : Bool}; e), hid, {==}, t)

def told.run(+q: Bool, +o: Bool, +id: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +l: U32, +c: Nat, +x: U32, hj: S.Vars.has(vs, G.Join(), 0), hl: S.Vars.has(vs, G.KL(), l), hw: S.Vars.has(vs, G.Watch(), l), +hp: S.Vars.has(vs, G.Phase(), x), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +n0: {U32.is_ne(x, 0) == True{} : Bool}, he: S.Vars.has(vs, G.Ent(), Gr.U(1n+c)),
  hd: {Me.Code.run(G.Drop(Po.Index()), 0, 0, 0, vs, v) == Some{Me.St{vs, St.After(Td.Cs(q, o, id), v)}} : R.End()}) -> {Me.Code.run(G.Back(), 0, 0, 0, vs, v) == Po.Popped(vs, Gr.U(c), St.After(Td.Cs(q, o, id), v)) : R.End()}:
  Equal.trans(R.End(), Me.Code.run(G.Back(), 0, 0, 0, vs, v), Me.Code.run(G.Pop(), 0, 0, 0, vs, v), Po.Popped(vs, Gr.U(c), St.After(Td.Cs(q, o, id), v)), Po.back(vs, v, l, x, hj, hl, hw, hp, n1, n3),
    (%At.one.less(c) : {Me.Code.run(G.Pop(), 0, 0, 0, vs, v) == Po.Popped(vs, _, St.After(Td.Cs(q, o, id), v)) : R.End()}; Po.pop(vs, v, St.After(Td.Cs(q, o, id), v), Gr.U(1n+c), x, he, hp, n0, hd)))

# What the last entry is
# ----------------------

def last.quiet(+c: Nat, +k: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +s: S.Space, +le: Gc.Le(k, c), h: J.Last(1n+c, k, vs, v, two, s)) -> S.Vars.has(vs, G.Phase(), 0):
  match h:
    case Tuple{+w, Tuple{_, Tuple{_, Inl{Tuple{+e, _}}}}}:
      K.ft(S.Vars.has(vs, G.Phase(), 0), Equal.trans(Bool, True{}, Nat.is_eq(1n+c, k), False{}, Equal.sym(Bool, Nat.is_eq(1n+c, k), True{}, e), Wa.ne.above(k, 1n+c, le)))
    case Tuple{+w, Tuple{_, Tuple{_, Inr{Tuple{_, y}}}}}:
      y

def is.same(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      is.same(p)

def last.phase(+c: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +s: S.Space, +x: U32, +hp: S.Vars.has(vs, G.Phase(), x), h: J.Last(1n+c, 1n+c, vs, v, two, s)) -> S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(c))), x):
  match h:
    case Tuple{+w, Tuple{_, Tuple{_, Inl{Tuple{_, Tuple{+f, Tuple{a, +g}}}}}}}:
      %K.some.inj(U32, f, x, Equal.trans(Maybe<&2, U32>, Some{f}, Me.At(U32, vs, G.Phase(), 0), Some{x}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Phase(), 0), Some{f}, g), hp)) : S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(c))), _)
      a
    case Tuple{+w, Tuple{_, Tuple{_, Inr{Tuple{+e, _}}}}}:
      K.ft(S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(c))), x), Equal.trans(Bool, True{}, Nat.is_eq(c, c), False{}, Equal.sym(Bool, Nat.is_eq(c, c), True{}, is.same(c)), e))

# The cases
# ---------

# what the lane holds before, as far as it is about its entries
def Goal(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay) -> Type:
  J.Room(own, es, xs) -> S.Vars.has(vs, G.Ent(), Gr.U(J.Count(own, es, xs))) -> S.Vars.has(vs, G.Fc(), Gr.U(J.Offered(own, es))) -> J.Last(J.Count(own, es, xs), J.Offered(own, es), vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}) -> S.Own.at(own, v, two) -> S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))) ->
  S.Watched.at(Nl.Watched(own, es, xs), m, y, shown, Nl.Spot(b, 0n)) -> Kept(es, notes, v) -> Pops(G.Seq(G.Back(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o))

def fork.of(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ys: List<&2, S.Noted>, +z: S.Noted, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, es, ys), 24n), +hk: Gc.Le(J.Offered(own, es), J.Count(own, es, ys)), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, es, ys))), +hf: S.Vars.has(vs, G.Fc(), Gr.U(J.Offered(own, es))), +h0: S.Vars.has(vs, G.Phase(), 0), +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  +hwa: S.Watched.at(Nl.Watched(own, es, ys), m, y, shown, Nl.Spot(b, 0n))) -> Pops(G.Seq(G.Back(), G.Top.late()), own, es, List.append(&2, S.Noted, ys, [z]), vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  finish(False{}, o, 0n, own, es, List.append(&2, S.Noted, ys, [z]), es, ys, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, J.Offered(own, es), c0, x0, room, K.le.trans(1n+J.Count(own, es, ys), 24n, 25n, hc, {==}), Inl{({==}, hk)}, fine, of, fq, pg, le, hb, hr, ho, hf, hj, ha, hown, hoff, hwa, hsp, hwo, e0, f0, Unit{}, Unit{}, Inl{({==}, (z, {==}))},
    quiet.run(vs, v, l, J.Count(own, es, ys), hj, hl, hw, h0, he))

def fork(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ys: List<&2, S.Noted>, z: S.Noted, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}) -> Goal(own, es, List.append(&2, S.Noted, ys, [z]), o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  match z:
    case S.Noted{+f, +fs}:
      +z0 = {S.Noted{f, fs} : S.Noted}
      +c = J.Count(own, es, ys)
      +ec = Nl.more(own, es, ys, z0)
      +hk = {K.le.add(J.Offered(own, es), List.length(&2, S.Noted, ys)) : Gc.Le(J.Offered(own, es), c)}
      +rm => +he => +hf => la => +hown => +hoff => hwa => _ =>
        fork.of(own, es, ys, z0, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hl, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, (%ec : Gc.Le(_, 24n); Wa.fst(Gc.Le(J.Count(own, es, List.append(&2, S.Noted, ys, [z0])), 24n), Gc.Le(J.Offered(own, es), 8n), rm)), hk, (%ec : S.Vars.has(vs, G.Ent(), Gr.U(_)); he), hf, last.quiet(c, J.Offered(own, es), vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, hk, (%ec : J.Last(_, J.Offered(own, es), vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}); la)), hown, hoff,
          fewer(Nl.Watched(own, es, ys), Con{f, fs}, m, y, shown, Nl.Spot(b, 0n), (%Nl.watched.app(own, es, ys, f, fs) : S.Watched.at(_, m, y, shown, Nl.Spot(b, 0n)); hwa)))

# the last offer goes. id: its record, or 0; q: whether that is told
def offer.of(+q: Bool, +id: Nat, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, as, Nil{}), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, as, Nil{}))), +hf: S.Vars.has(vs, G.Fc(), Gr.U(J.Offered(own, List.append(&2, S.Entry, as, [e])))), +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  +hwa: S.Watched.at(Nl.Watched(own, as, Nil{}), m, y, shown, Nl.Spot(b, 0n)), +wh: Where(q, id, notes, p), +nd: Named(q, o, id, List.append(&2, S.Entry, as, [e])), +back: {Me.Code.run(G.Back(), 0, 0, 0, vs, v) == Po.Popped(vs, Gr.U(J.Count(own, as, Nil{})), St.After(Td.Cs(q, o, id), v)) : R.End()}) -> Pops(G.Seq(G.Back(), G.Top.late()), own, List.append(&2, S.Entry, as, [e]), Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  finish(q, o, id, own, List.append(&2, S.Entry, as, [e]), Nil{}, as, Nil{}, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, J.Offered(own, List.append(&2, S.Entry, as, [e])), c0, x0, room, K.le.trans(1n+J.Count(own, as, Nil{}), 24n, 25n, hc, {==}),
    Inr{((%Equal.sym(Nat, J.Count(own, as, Nil{}), J.Offered(own, as), K.add.zero(J.Offered(own, as))) : {J.Offered(own, List.append(&2, S.Entry, as, [e])) == 1n+_ : Nat}; offered.snoc(own, as, e)), Equal.sym(Nat, J.Count(own, as, Nil{}), J.Offered(own, as), K.add.zero(J.Offered(own, as))))},
    fine, of, fq, pg, le, hb, hr, ho, hf, hj, ha, hown, hoff, hwa, hsp, hwo, e0, f0, wh, nd, Inr{(({==}, {==}), (e, {==}))}, back)

def stands(q: Bool, +id: Nat, +notes: H.Spots(), +p: Nat, h: Gc.And(Gc.Spots.has(notes, id, 6n), Td.Long(id, p))) -> Where(q, id, notes, p):
  match q:
    case True{}:
      h
    case False{}:
      Unit{}

def named(q: Bool, +o: Bool, +id: Nat, +es: List<&2, S.Entry>, h: Gc.And(J.Word.in(J.Dropped(es, Td.Bank(o)), Td.Half(id, Td.Bank(o))), S.In(Told.spots(es), Td.Place(o, id), 1n))) -> Named(q, o, id, es):
  match q:
    case True{}:
      h
    case False{}:
      Unit{}

# it was in a phase that is not 0
def offer.told(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, e: S.Entry, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, as, Nil{}), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, as, Nil{}))), +hf: S.Vars.has(vs, G.Fc(), Gr.U(J.Offered(own, List.append(&2, S.Entry, as, [e])))), +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  +hwa: S.Watched.at(Nl.Watched(own, as, Nil{}), m, y, shown, Nl.Spot(b, 0n)), +n0: {U32.is_ne(x, 0) == True{} : Bool}, +l64: S.Link.is(v, two, At64(J.Count(own, as, Nil{})), S.Bytes(Rec(e))), +l65: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(J.Count(own, as, Nil{})))), x), kp: Kept.one(e, notes, v)) -> Pops(G.Seq(G.Back(), G.Top.late()), own, List.append(&2, S.Entry, as, [e]), Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  match e l64 kp:
    case S.Entry.closed{+f, +fs} +g _:
      +c = J.Count(own, as, Nil{})
      offer.of(False{}, 0n, own, as, S.Entry.closed{f, fs}, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hl, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, Unit{}, Unit{},
        told.run(False{}, o, 0n, vs, v, l, c, x, hj, hl, hw, hp, n1, n3, n0, he, drop.run(False{}, o, 0n, vs, v, two, c, x, room, he, hr, hbk, g, l65, Wa.and.no(U32.is_ne(x, 3)), T.place(0n, {==}), Unit{})))
    case S.Entry{+id, +of1, +ph, +fs} +g Tuple{+has, +re}:
      +c = J.Count(own, as, Nil{})
      +q = Tells(vs, c, id, x)
      +lo = {reach(v, id, p, fq, pg, re) : Td.Long(id, p)}
      +wh = {stands(q, id, notes, p, (has, lo)) : Where(q, id, notes, p)}
      offer.of(q, id, own, as, S.Entry{id, of1, ph, fs}, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hl, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, wh, named(q, o, id, List.append(&2, S.Entry, as, [S.Entry{id, of1, ph, fs}]), (dropped.last(as, id, of1, ph, fs, Td.Bank(o)), told.last(as, id, of1, ph, fs, o))),
        told.run(q, o, id, vs, v, l, c, x, hj, hl, hw, hp, n1, n3, n0, he, drop.run(q, o, id, vs, v, two, c, x, room, he, hr, hbk, g, l65, {==}, T.place(id, fits(id, p, fq, lo)), there(q, o, id, v, p, notes, fq, pg, wh))))

def offer.if(q: Bool, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, as, Nil{}), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, as, Nil{}))), +hf: S.Vars.has(vs, G.Fc(), Gr.U(J.Offered(own, List.append(&2, S.Entry, as, [e])))), +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  +hwa: S.Watched.at(Nl.Watched(own, as, Nil{}), m, y, shown, Nl.Spot(b, 0n)), +n0: {U32.is_ne(x, 0) == q : Bool}, +l64: S.Link.is(v, two, At64(J.Count(own, as, Nil{})), S.Bytes(Rec(e))), +l65: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(J.Count(own, as, Nil{})))), x), kp: Kept.one(e, notes, v)) -> Pops(G.Seq(G.Back(), G.Top.late()), own, List.append(&2, S.Entry, as, [e]), Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  match q:
    case True{}:
      offer.told(own, as, e, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hl, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, n0, l64, l65, kp)
    case False{}:
      offer.of(False{}, 0n, own, as, e, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hl, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, Unit{}, Unit{}, quiet.run(vs, v, l, J.Count(own, as, Nil{}), hj, hl, hw, (%Q.eq.of(x, 0, not.no(U32.is_eq(x, 0), n0)) : S.Vars.has(vs, G.Phase(), _); hp), he))

def offer.at(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, as, Nil{}), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, as, Nil{}))), +hf: S.Vars.has(vs, G.Fc(), Gr.U(J.Offered(own, List.append(&2, S.Entry, as, [e])))), +hown: S.Own.at(own, v, two),
  +hwa: S.Watched.at(Nl.Watched(own, as, Nil{}), m, y, shown, Nl.Spot(b, 0n)), +l65: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(J.Count(own, as, Nil{})))), x), kp: Kept.one(e, notes, v), h: Gc.And(S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))), S.Link.is(v, two, At64(J.Offered(own, as)), S.Bytes(Rec(e))))) -> Pops(G.Seq(G.Back(), G.Top.late()), own, List.append(&2, S.Entry, as, [e]), Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  (+hoff, +l64) = h
  offer.if(U32.is_ne(x, 0), own, as, e, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hl, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, {==}, (%Equal.sym(Nat, J.Count(own, as, Nil{}), J.Offered(own, as), K.add.zero(J.Offered(own, as))) : S.Link.is(v, two, At64(_), S.Bytes(Rec(e))); l64), l65, kp)

def offer(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}) -> Goal(own, List.append(&2, S.Entry, as, [e]), Nil{}, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  +c = J.Count(own, as, Nil{})
  +k = J.Offered(own, List.append(&2, S.Entry, as, [e]))
  +ek = {(%Equal.sym(Nat, c, J.Offered(own, as), K.add.zero(J.Offered(own, as))) : {k == 1n+_ : Nat}; offered.snoc(own, as, e)) : {k == 1n+c : Nat}}
  +ec = {Equal.trans(Nat, J.Count(own, List.append(&2, S.Entry, as, [e]), Nil{}), k, 1n+c, K.add.zero(k), ek) : {J.Count(own, List.append(&2, S.Entry, as, [e]), Nil{}) == 1n+c : Nat}}
  +rm => +he => +hf => la => +hown => hoff => hwa => kp =>
    offer.at(own, as, e, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hl, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, (%ec : Gc.Le(_, 24n); Wa.fst(Gc.Le(J.Count(own, List.append(&2, S.Entry, as, [e]), Nil{}), 24n), Gc.Le(k, 8n), rm)), (%ec : S.Vars.has(vs, G.Ent(), Gr.U(_)); he), hf, hown,
      fewer(Nl.Watched(own, as, Nil{}), S.Entry.watch(e), m, y, shown, Nl.Spot(b, 0n), (%watched.snoc(own, as, e) : S.Watched.at(_, m, y, shown, Nl.Spot(b, 0n)); hwa)),
      last.phase(c, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, x, hp, (%ek : J.Last(1n+c, _, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}); %ec : J.Last(_, k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}); la)), kept.last(as, e, notes, v, kp), last.offer(as, e, v, two, S.Own.count(own), hoff))

# there is no word at the place that the word for no frame says
def past.end(+v: Mm.Buffers, h: W.In(v, 1, 1073741824)) -> Empty:
  (+z, (_, +e)) = h
  K.ff(Empty, K.and.l(U32.is_lt(1073741824, 1073741824), U32.is_lt(1073741824, z), e))

def no.frame(+v: Mm.Buffers, +l: U32, +hw: {l == 4294967295 : U32}, h: Fr.Flags.read(v, l)) -> Empty:
  past.end(v, T.in.some(v, 1, 1073741824, (%hw : Fr.Flags.read(v, _); h)))

def own.phase(+v: Mm.Buffers, +two: Nat, +a: U32, h: Gc.And(S.Link.is(v, two, 64, a), Gc.And(S.Link.is(v, two, 65, 3), S.Link.is(v, two, G.At.own(), a)))) -> S.Link.is(v, two, 65, 3):
  (_, (e, _)) = h
  e

def fork.from(+xs: List<&2, S.Noted>, h: Snoc.forks(xs), +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}) -> Goal(own, es, xs, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  (+ys, (+z, +e)) = h
  %Equal.sym(List<&2, S.Noted>, xs, List.append(&2, S.Noted, ys, [z]), e) : Goal(own, es, _, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y)
  fork(own, es, ys, z, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hl, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0)

def offer.from(+es: List<&2, S.Entry>, h: Snoc.offers(es), +own: Maybe<&2, S.Own>, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}) -> Goal(own, es, Nil{}, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  (+as, (+a, +q)) = h
  %Equal.sym(List<&2, S.Entry>, es, List.append(&2, S.Entry, as, [a]), q) : Goal(own, _, Nil{}, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y)
  offer(own, as, a, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hl, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0)

# LEMMA: a lane that watches no frame, or only that of its own work, does not come here
def empty(own: Maybe<&2, S.Own>, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, fl: Fr.Flags.read(v, l)) -> Goal(own, Nil{}, Nil{}, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  match own:
    case None{}:
      rm => he => hf => la => hown => hoff => hwa => kp =>
        Empty.absurd(Pops(G.Seq(G.Back(), G.Top.late()), None{}, Nil{}, Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)), no.frame(v, l, K.some.inj(U32, l, 4294967295, Equal.trans(Maybe<&2, U32>, Some{l}, Me.At(U32, vs, G.Watch(), 0), Some{4294967295}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Watch(), 0), Some{l}, hw), K.p2.fst(S.Vars.has(vs, G.Watch(), 4294967295), S.Vars.has(vs, G.Phase(), 0), la))), fl))
    case Some{S.Own{+id, +of1, +gs}}:
      rm => he => hf => la => +hown => hoff => hwa => kp =>
        K.ft(Pops(G.Seq(G.Back(), G.Top.late()), Some{S.Own{id, of1, gs}}, Nil{}, Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)), (%K.some.inj(U32, x, 3, Equal.trans(Maybe<&2, U32>, Some{x}, S.Link(v, two, 65), Some{3}, Equal.sym(Maybe<&2, U32>, S.Link(v, two, 65), Some{x}, last.phase(0n, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, x, hp, la)), own.phase(v, two, S.Bytes(id), hown))) : {U32.is_eq(_, 3) == False{} : Bool}; n3))

def by.offers(es: List<&2, S.Entry>, +own: Maybe<&2, S.Own>, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, fl: Fr.Flags.read(v, l)) -> Goal(own, es, Nil{}, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  match es:
    case Nil{}:
      empty(own, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hl, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, fl)
    case Con{+e, +rest}:
      offer.from(Con{e, rest}, snoc.offers(rest, e), own, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hl, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0)

def by.forks(xs: List<&2, S.Noted>, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, fl: Fr.Flags.read(v, l)) -> Goal(own, es, xs, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  match xs:
    case Nil{}:
      by.offers(es, own, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hl, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, fl)
    case Con{+z, +rest}:
      fork.from(Con{z, rest}, snoc.forks(rest, z), own, es, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hl, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0)

# The statement is proven
# -----------------------

def opened(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +f: Fl.Frame, +fs: S.Frames(), +h: U32, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +x: U32, +room: Le.Room(vs), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +rm: J.Room(own, es, xs), +kp: Kept(es, notes, v), +p: Nat, +c0: Nat, +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), nu: At.Counts(m, b, c0), +fw: J.Frame.word(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, l, h)) ->
  Pops(G.Seq(G.Back(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  ((+hr, (+ho, (+he, (+hf, +hj)))), (+la, (+hown, (+hoff, (+hwa, (+hsp, +hwo)))))) = tr
  (+e0, (+x0, (+f0, _))) = nu
  by.forks(xs, own, es, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, hl, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, Fr.flags(n, ms, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, l, h, v, p, fq, pg, fw, hwo))(rm)(he)(hf)(la)(hown)(hoff)(hwa)(kp)

def stood.of(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +f: Fl.Frame, +fs: S.Frames(), +h: U32, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +x: U32, +room: Le.Room(vs), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +rm: J.Room(own, es, xs), +kp: Kept(es, notes, v), st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, v), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), nu: At.Counts(m, b, J.Count(own, es, xs)), +fw: J.Frame.word(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, l, h)) ->
  Pops(G.Seq(G.Back(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  (+fine, (+of, (+p, (+fq, (+pg, +le))))) = st
  opened(own, es, xs, lane, f, fs, h, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, l, x, room, ha, hl, hp, hw, n1, n3, hbk, rm, kp, p, J.Count(own, es, xs), fine, of, fq, pg, le, Nl.start.of(lane, m, shown, notes, ss, start, lim, Nat.add(960n, b), old, r, y, v, (fine, (of, (p, (fq, (pg, le)))))), tr, nu, fw)

def Stood(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +f: Fl.Frame, +fs: S.Frames(), +h: U32, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +base: Nat) -> Type:
  J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v) -> J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}) -> Nw.Room.now(m, S.Space{start, lim, base, old, r, y}, J.Count(own, es, xs)) -> J.Frame.word(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, f, fs, l, h) ->
    Pops(G.Seq(G.Back(), G.Top.late()), own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, Td.Bank(o))

def stood(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +f: Fl.Frame, +fs: S.Frames(), +h: U32, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +x: U32, +room: Le.Room(vs), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +rm: J.Room(own, es, xs), +kp: Kept(es, notes, v)) -> Stood(own, es, xs, lane, f, fs, h, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, Nat.add(960n, b)):
  st => +tr => nu => +fw => stood.of(own, es, xs, lane, f, fs, h, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, l, x, room, ha, hl, hp, hw, n1, n3, hbk, rm, kp, st, tr, At.counts(m, start, lim, b, old, r, y, J.Count(own, es, xs), nu), fw)

def moved(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +f: Fl.Frame, +fs: S.Frames(), +h: U32, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +x: U32, +room: Le.Room(vs), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +rm: J.Room(own, es, xs), +kp: Kept(es, notes, v), +base: Nat, le: Gc.Le(960n, base)) -> Stood(own, es, xs, lane, f, fs, h, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, base):
  %K.le.sub(960n, base, le) : Stood(own, es, xs, lane, f, fs, h, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, _)
  stood(own, es, xs, lane, f, fs, h, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, Nat.sub(base, 960n), old, r, y, l, x, room, ha, hl, hp, hw, n1, n3, hbk, rm, kp)

def all(+o: Bool, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +f: Fl.Frame, +fs: S.Frames(), +h: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, s: S.Space, +l: U32, +x: U32, +room: Le.Room(vs), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +rm: J.Room(own, es, xs), kp: Kept.in(es, cs, v), +st: J.Stands(lane, cs, s, v), tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s), nu: Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, xs)), fw: J.Frame.word(n, cs, s, f, fs, l, h)) ->
  Pops(G.Seq(G.Back(), G.Top.late()), own, es, xs, vs, v, n, ms, two, cs, s, Td.Bank(o)):
  match cs s kp st tr nu fw:
    case S.Cells{+m, +shown, +notes, +ss} S.Space{+start, +lim, +base, +old, +r, +y} +kp0 +st0 tr0 nu0 fw0:
      moved(own, es, xs, lane, f, fs, h, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, x, room, ha, hl, hp, hw, n1, n3, hbk, rm, kp0, base, K.le.trans(960n, U32.to_nat(1024), base, {==}, Nl.start.of(lane, m, shown, notes, ss, start, lim, base, old, r, y, v, st0)))(st0)(tr0)(nu0)(fw0)

# for one bank
def Banked(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +f: Fl.Frame, +fs: S.Frames(), +h: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32) -> Type:
  S.Vars.has(vs, G.Bank(), b) -> Pops(G.Seq(G.Back(), G.Top.late()), own, es, xs, vs, v, n, ms, two, cs, s, b)

def banked(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +f: Fl.Frame, +fs: S.Frames(), +h: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +l: U32, +x: U32, +room: Le.Room(vs), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +la: J.Last.is(vs, x, l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +rm: J.Room(own, es, xs), +kp: Kept.in(es, cs, v), +st: J.Stands(lane, cs, s, v),
  +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s), +nu: Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, xs)), +fw: J.Frame.word(n, cs, s, f, fs, l, h), +b: U32, e: Gc.Alt({b == 0 : U32}, {b == 1 : U32})) -> Banked(own, es, xs, lane, f, fs, h, vs, v, n, ms, two, cs, s, b):
  match e:
    case Inl{+q}:
      %Equal.sym(U32, b, 0, q) : Banked(own, es, xs, lane, f, fs, h, vs, v, n, ms, two, cs, s, _)
      +hbk => all(True{}, own, es, xs, lane, f, fs, h, vs, v, n, ms, two, cs, s, l, x, room, ha, hl, K.p2.fst(S.Vars.has(vs, G.Phase(), x), S.Vars.has(vs, G.Watch(), l), la), K.p2.snd(S.Vars.has(vs, G.Phase(), x), S.Vars.has(vs, G.Watch(), l), la), n1, n3, hbk, rm, kp, st, tr, nu, fw)
    case Inr{+q}:
      %Equal.sym(U32, b, 1, q) : Banked(own, es, xs, lane, f, fs, h, vs, v, n, ms, two, cs, s, _)
      +hbk => all(False{}, own, es, xs, lane, f, fs, h, vs, v, n, ms, two, cs, s, l, x, room, ha, hl, K.p2.fst(S.Vars.has(vs, G.Phase(), x), S.Vars.has(vs, G.Watch(), l), la), K.p2.snd(S.Vars.has(vs, G.Phase(), x), S.Vars.has(vs, G.Watch(), l), la), n1, n3, hbk, rm, kp, st, tr, nu, fw)

# LEMMA
def popped() -> Law():
  +lane => +own => +es => +xs => +vs => +v => +n => +ms => +two => +cs => +s => +f => +fs => +l => +h => +long => +rm => +st => +tr => +nu => +hl => hh => +fw => +ha => +b => hbk => e => +kp => +x => +la => +n1 => +n3 =>
    banked(own, es, xs, lane, f, fs, h, vs, v, n, ms, two, cs, s, l, x, T.room(vs, long), ha, hl, la, n1, n3, rm, kp, st, tr, nu, fw, b, e)(hbk)

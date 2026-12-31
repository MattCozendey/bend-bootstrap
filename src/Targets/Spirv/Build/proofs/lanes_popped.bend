# A lane forgets its last entry
# =============================
#
# Back of ../../Machine/group.bend, when a value goes back to the last frame that the lane watches and nobody else has the call beside (S Task.waits is Back.enters).
#
# The proof of Back.pops of ./lanes_jumps.bend, from the run of ./lanes_pop.bend, the memory of ./lanes_told.bend, and Top of ./lanes_atop.bend.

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
import ./lanes_jumps_proof.bend as Jp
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
      Gc.And(J.Word.in(J.Dropped(es, Td.Bank(o)), Td.Half(id, Td.Bank(o))), S.In(J.Told.spots(es), Td.Place(o, id), 1n))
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

def told.wrote(q: Bool, +o: Bool, +id: Nat, +m: H.Mem(), +a: Gc.Spot, +es: List<&2, S.Entry>, h: Named(q, o, id, es)) -> S.Wrote(m, Td.Mem(q, o, id, m), Con{a, J.Told.spots(es)}):
  match q a h:
    case True{} Gc.Spot{_, _} Tuple{_, y}:
      (Td.Puts(True{}, o, id), ({==}, (Inr{y}, Unit{})))
    case False{} Gc.Spot{_, _} _:
      (Nil{}, ({==}, Unit{}))

# LEMMA: Back forgets the last entry, and then Top runs, also when other variables have changed in between. as, ys: what is left; o: the bank
# --------------------------------------------------------------------------------------------------------------------------------

def No(+js: List<&2, U32>, +i: U32) -> Data:
  {Bt.Numbers.has(js, i) == False{} : Bool}

# here the code runs as Pop does. Back does, when a value comes to the frame of the last entry
def As.pop(+code: Sh.Code, +vs: List<&2, U32>, +v: Mm.Buffers) -> Data:
  {Me.Code.run(code, 0, 0, 0, vs, v) == Me.Code.run(G.Pop(), 0, 0, 0, vs, v) : R.End()}

# js has no variable that Top reads of the entries. The turn of the lane does its operation between Back and Top, and that one sets such variables only
def Idle(+js: List<&2, U32>) -> Data:
  Gc.And(No(js, G.Rel()), Gc.And(No(js, G.On()), Gc.And(No(js, G.Ent()), Gc.And(No(js, G.Fc()), Gc.And(No(js, G.Ripe()), No(js, G.Join()))))))

# Top from the variables qs. v: the buffers before Back, u: after it. es, xs: the entries before Back
def Topped(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +qs: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, w => Sigma<List<&2, S.Entry>, as => Sigma<List<&2, S.Noted>, ys => Sigma<List<&2, Nt.Wd>, m =>
    J.Runs(G.Top(), qs, u, ws, w) & J.Popped(es, xs, as, ys) & J.Tracks(own, as, ys, False{}, False{}, ws, w, n, ms, two, S.Cells.with(cs, m), s) & Nw.Room.now(m, s, J.Count(own, as, ys)) &
      S.Wrote(S.Cells.mem(cs), m, Con{J.Watch.spot(s), J.Told.spots(es)}) & J.Sets(qs, ws, J.Top.vars()) & J.Writes(v, w, Nil{}, List.append(&2, U32, J.Dropped(es, b), J.Top.words(s)))>>>>>

# zs: the variables after Back, with Again still 0. Back sets it, and Top.late begins with 0
def Held(+code: Sh.Code, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32) -> Type:
  Sigma<List<&2, U32>, zs => Sigma<Mm.Buffers, u => J.Runs(code, vs, v, Me.With(U32, zs, G.Again(), 0, 1), u) & J.Sets(vs, zs, [G.Ent()]) & S.Vars.has(zs, G.Again(), 0) & J.Writes(v, u, Nil{}, J.Dropped(es, b)) &
    @+js: List<&2, U32> -> Idle(js) -> @+qs: List<&2, U32> -> J.Sets(zs, qs, js) -> Topped(own, es, xs, qs, v, u, n, ms, two, cs, s, b)>>

def topped.of(+q: Bool, +o: Bool, +id: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +as: List<&2, S.Entry>, +ys: List<&2, S.Noted>, +qs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay,
  +pp: J.Popped(es, xs, as, ys), +nd: Named(q, o, id, es), +t1: St.There(Td.Cs(q, o, id), v), +t2: St.There(At.Cs(qs, b, J.Count(own, as, ys)), St.After(Td.Cs(q, o, id), v)),
  h: At.Tops(own, as, ys, qs, St.After(Td.Cs(q, o, id), v), n, ms, two, Td.Mem(q, o, id, m), shown, notes, ss, start, lim, b, old, r, y)) ->
  Topped(own, es, xs, qs, v, St.After(Td.Cs(q, o, id), v), n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  (+us, (+top, (+ok, (+so, (+tr, +now))))) = h
  +c = J.Count(own, as, ys)
  +v1 = St.After(Td.Cs(q, o, id), v)
  +m1 = {Td.Mem(q, o, id, m) : H.Mem()}
  +u = St.After(At.Cs(qs, b, c), v1)
  +a = {Gc.Spot{Nat.sub(Nl.Spot(b, 0n), 1n), 960n} : Gc.Spot}
  (Le.Puts(us, qs), (u, (as, (ys, (At.Mem(qs, m1, b, c), (top, (pp, (tr, (now,
    (A.wrote.trans(m, m1, At.Mem(qs, m1, b, c), Con{a, J.Told.spots(es)}, told.wrote(q, o, id, m, a, es, nd), At.wrote(m1, qs, b, c, J.Told.spots(es))),
      ((us, ({==}, (ok, so))),
        T.writes.then(v, v1, u, Nil{}, J.Dropped(es, Td.Bank(o)), Nil{}, [U32.sub(Ls.At(Nl.Spot(b, 0n)), 2), Ls.At(Nl.Spot(b, 958n))], (Td.Cs(q, o, id), ({==}, (t1, told.writes(q, o, id, es, nd)))), At.writes(v1, qs, b, c, t2)))))))))))))

def room.sets(+vs: List<&2, U32>, +ws: List<&2, U32>, +js: List<&2, U32>, +r: Le.Room(vs), h: J.Sets(vs, ws, js)) -> Le.Room(ws):
  (+us, (+e, _)) = h
  %Equal.sym(List<&2, U32>, ws, Le.Puts(us, vs), e) : Le.Room(_)
  Le.room.puts(us, vs, r)

def later(+q: Bool, +o: Bool, +id: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +as: List<&2, S.Entry>, +ys: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +k: Nat, +k1: Nat, +c0: Nat, +x0: Nat,
  +room: Le.Room(vs), +hc: Gc.Le(1n+J.Count(own, as, ys), 25n), +hk: At.Went(J.Count(own, as, ys), k, k1), +sp: J.Split(own, as, k1), +lo: Gc.Le(J.Offered(own, as), J.Count(own, as, ys)), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b),
  +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0),
  +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))), +hwa: S.Watched.at(Nl.Watched(own, as, ys), m, y, shown, Nl.Spot(b, 0n)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n),
  +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +wh: Where(q, id, notes, p), +nd: Named(q, o, id, es), +pp: J.Popped(es, xs, as, ys),
  +fw: At.Fewer(J.Offered(own, as), J.Count(own, as, ys), T.D(vs, G.Ripe())), +js: List<&2, U32>, +qs: List<&2, U32>, idle: Idle(js), +j: J.Sets(Le.Puts(Po.Less(Gr.U(J.Count(own, as, ys))), vs), qs, js)) ->
  Topped(own, es, xs, qs, v, St.After(Td.Cs(q, o, id), v), n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  (+x1, (+rx, +ri)) = fw
  (i1, (i2, (i3, (i4, (i5, i6))))) = idle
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
  +rz = {Le.room.puts(zs, vs, room) : Le.Room(v2)}
  +r2 = {room.sets(v2, qs, js, rz, j) : Le.Room(qs)}
  +hsp1 = Wa.space0(n, v, v1, e, s, hsp)
  +hown1 = Wa.own0(own, v, v1, e, two, hown)
  +hoff1 = Wa.offers0(as, v, v1, e, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))), hoff)
  +hr1 = {T.sets.stay(v2, qs, js, G.Rel(), Gr.U(Sl.Slice.links(two)), rz, i1, j, Le.knows(zs, vs, G.Rel(), Gr.U(Sl.Slice.links(two)), room, {==}, hr)) : S.Vars.has(qs, G.Rel(), Gr.U(Sl.Slice.links(two)))}
  +he1 = {T.sets.stay(v2, qs, js, G.Ent(), Gr.U(c), rz, i3, j, Le.knows(zs, vs, G.Ent(), Gr.U(c), room, {==}, {==})) : S.Vars.has(qs, G.Ent(), Gr.U(c))}
  +rp = {T.sets.stay(v2, qs, js, G.Ripe(), T.D(vs, G.Ripe()), rz, i5, j, Le.knows(zs, vs, G.Ripe(), T.D(vs, G.Ripe()), room, {==}, T.held(vs, G.Ripe(), room, {==}))) : S.Vars.has(qs, G.Ripe(), T.D(vs, G.Ripe()))}
  +hwa1 = watched(q, o, id, Nl.Watched(own, as, ys), m, shown, notes, ss, lane, start, lim, b, old, r, y, p, of, fine, wh, (%Equal.sym(Nat, List.length(&2, S.Frames(), Nl.Watched(own, as, ys)), c, Nl.watched.len(own, as, ys)) : Gc.Le(1n+_, 960n); K.le.trans(1n+c, 25n, 960n, hc, {==})), hwa)
  topped.of(q, o, id, own, es, xs, as, ys, qs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, pp, nd, t1,
    At.slots(v1, qs, b, c, p, fq, pg1, le),
    At.tops.of(own, as, ys, qs, v1, n, ms, two, m1, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, k1, x1, r2, hc, fine, of, fq, pg1, le, hb, hr1, T.sets.stay(v2, qs, js, G.On(), 1, rz, i2, j, Le.knows(zs, vs, G.On(), 1, room, {==}, ho)), he1, T.sets.stay(v2, qs, js, G.Join(), 0, rz, i6, j, Le.knows(zs, vs, G.Join(), 0, room, {==}, hj)), sp, (%Equal.sym(U32, T.D(qs, G.Ripe()), T.D(vs, G.Ripe()), At.held.is(qs, G.Ripe(), T.D(vs, G.Ripe()), rp)) : {Tp.Min(Gr.U(c), _) == Gr.U(x1) : U32}; rx), ri, hown1, hoff1, hwa1, hsp1,
      words(q, o, id, m, n, ms, v, p, notes, fq, pg, wh, hwo),
      Equal.trans(Nt.Wd, Nt.Mem.get(m1, b), Nt.Mem.get(m, b), Nt.Wd.num{c0}, same(q, o, id, m, shown, notes, ss, lane, start, lim, b, old, r, y, p, of, fine, wh, 0n, {==}), e0),
      Equal.trans(Nt.Wd, Nt.Mem.get(m1, Td2.Late(b)), Nt.Mem.get(m, Td2.Late(b)), Nt.Wd.num{x0}, same(q, o, id, m, shown, notes, ss, lane, start, lim, b, old, r, y, p, of, fine, wh, 959n, {==}), f0),
      At.top(c, k, k1, qs, v1, n, two, start, lim, b, old, r, y, p, r2, hc, hk, fq, pg1, le, he1, T.sets.stay(v2, qs, js, G.Fc(), Gr.U(k), rz, i4, j, Le.knows(zs, vs, G.Fc(), Gr.U(k), room, {==}, hf)), hr1, hsp1, At.ends(c, own, as, k1, v1, two, At.split.le(own, as, k1, sp), lo, hown1, hoff1))))

def finish(+code: Sh.Code, +q: Bool, +o: Bool, +id: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +as: List<&2, S.Entry>, +ys: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +k: Nat, +k1: Nat, +c0: Nat, +x0: Nat,
  +room: Le.Room(vs), +hc: Gc.Le(1n+J.Count(own, as, ys), 25n), +hk: At.Went(J.Count(own, as, ys), k, k1), +sp: J.Split(own, as, k1), +lo: Gc.Le(J.Offered(own, as), J.Count(own, as, ys)), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b),
  +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0),
  +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))), +hwa: S.Watched.at(Nl.Watched(own, as, ys), m, y, shown, Nl.Spot(b, 0n)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n),
  +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +wh: Where(q, id, notes, p), +nd: Named(q, o, id, es), +pp: J.Popped(es, xs, as, ys),
  +back: {Me.Code.run(code, 0, 0, 0, vs, v) == Po.Popped(vs, Gr.U(J.Count(own, as, ys)), St.After(Td.Cs(q, o, id), v)) : R.End()}, +fw: At.Fewer(J.Offered(own, as), J.Count(own, as, ys), T.D(vs, G.Ripe()))) ->
  Held(code, own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  +zs = {Po.Less(Gr.U(J.Count(own, as, ys))) : Le.Sets()}
  (Le.Puts(zs, vs), (St.After(Td.Cs(q, o, id), v), (back, ((zs, ({==}, ({==}, {==}))), (Le.knows(zs, vs, G.Again(), 0, room, {==}, ha), ((Td.Cs(q, o, id), ({==}, (there(q, o, id, v, p, notes, fq, pg, wh), told.writes(q, o, id, es, nd)))),
    +js => idle => +qs => j => later(q, o, id, own, es, xs, as, ys, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, k, k1, c0, x0, room, hc, hk, sp, lo, fine, of, fq, pg, le, hb, hr, ho, hf, hj, ha, hown, hoff, hwa, hsp, hwo, e0, f0, wh, nd, pp, fw, js, qs, idle, j)))))))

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

def kept.last(as: List<&2, S.Entry>, +e: S.Entry, +notes: H.Spots(), +v: Mm.Buffers, h: J.Kept(List.append(&2, S.Entry, as, [e]), notes, v)) -> J.Kept.one(e, notes, v):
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

def told.last(as: List<&2, S.Entry>, +id: Nat, +of: S.Offer, +ph: S.Phase, +fs: S.Frames(), +o: Bool) -> S.In(J.Told.spots(List.append(&2, S.Entry, as, [S.Entry{id, of, ph, fs}])), Td.Place(o, id), 1n):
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

def quiet.run(+vs: List<&2, U32>, +v: Mm.Buffers, +code: Sh.Code, +c: Nat, n1: As.pop(code, vs, v), +hp: S.Vars.has(vs, G.Phase(), 0), he: S.Vars.has(vs, G.Ent(), Gr.U(1n+c))) -> {Me.Code.run(code, 0, 0, 0, vs, v) == Po.Popped(vs, Gr.U(c), v) : R.End()}:
  Equal.trans(R.End(), Me.Code.run(code, 0, 0, 0, vs, v), Me.Code.run(G.Pop(), 0, 0, 0, vs, v), Po.Popped(vs, Gr.U(c), v), n1,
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

def told.run(+q: Bool, +o: Bool, +id: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +code: Sh.Code, +c: Nat, +x: U32, +hp: S.Vars.has(vs, G.Phase(), x), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +n0: {U32.is_ne(x, 0) == True{} : Bool}, he: S.Vars.has(vs, G.Ent(), Gr.U(1n+c)),
  hd: {Me.Code.run(G.Drop(Po.Index()), 0, 0, 0, vs, v) == Some{Me.St{vs, St.After(Td.Cs(q, o, id), v)}} : R.End()}) -> {Me.Code.run(code, 0, 0, 0, vs, v) == Po.Popped(vs, Gr.U(c), St.After(Td.Cs(q, o, id), v)) : R.End()}:
  Equal.trans(R.End(), Me.Code.run(code, 0, 0, 0, vs, v), Me.Code.run(G.Pop(), 0, 0, 0, vs, v), Po.Popped(vs, Gr.U(c), St.After(Td.Cs(q, o, id), v)), n1,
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

# what the lane holds before, as far as it is about its entries. k: how many are before the first open one
def Goal(+code: Sh.Code, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay) -> Type:
  J.Room(own, es, xs) -> S.Vars.has(vs, G.Ent(), Gr.U(J.Count(own, es, xs))) -> J.Counted(own, es, J.Count(own, es, xs), k, vs) -> J.Last(J.Count(own, es, xs), k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}) -> S.Own.at(own, v, two) -> S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))) ->
  S.Watched.at(Nl.Watched(own, es, xs), m, y, shown, Nl.Spot(b, 0n)) -> J.Kept(es, notes, v) -> Held(code, own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o))

def fork.of(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ys: List<&2, S.Noted>, +z: S.Noted, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, es, ys), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, es, ys))), +la: J.Last(1n+J.Count(own, es, ys), k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  +hwa: S.Watched.at(Nl.Watched(own, es, ys), m, y, shown, Nl.Spot(b, 0n)), ct: J.Counted(own, es, 1n+J.Count(own, es, ys), k, vs)) -> Held(code, own, es, List.append(&2, S.Noted, ys, [z]), vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  (+sp, (+hf, (+x1, (+hx, +ri)))) = ct
  +c = J.Count(own, es, ys)
  +lo = {K.le.add(J.Offered(own, es), List.length(&2, S.Noted, ys)) : Gc.Le(J.Offered(own, es), c)}
  +lk = {K.le.trans(k, J.Offered(own, es), c, At.split.le(own, es, k, sp), lo) : Gc.Le(k, c)}
  +hc2 = {K.le.trans(1n+c, 24n, 25n, hc, {==}) : Gc.Le(1n+c, 25n)}
  finish(code, False{}, o, 0n, own, es, List.append(&2, S.Noted, ys, [z]), es, ys, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, k, k, c0, x0, room, hc2, Inl{({==}, lk)}, sp, lo, fine, of, fq, pg, le, hb, hr, ho, hf, hj, ha, hown, hoff, hwa, hsp, hwo, e0, f0, Unit{}, Unit{}, Inl{({==}, (z, {==}))},
    quiet.run(vs, v, code, c, n1, last.quiet(c, k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, lk, la), he), At.ripe.fork(c, J.Offered(own, es), x1, T.D(vs, G.Ripe()), hc2, lo, At.held.is(vs, G.Ripe(), Gr.U(x1), hx), ri))

def fork(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ys: List<&2, S.Noted>, z: S.Noted, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}) -> Goal(code, own, es, List.append(&2, S.Noted, ys, [z]), k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  match z:
    case S.Noted{+f, +fs}:
      +z0 = {S.Noted{f, fs} : S.Noted}
      +ec = Nl.more(own, es, ys, z0)
      +rm => +he => ct => la => +hown => +hoff => hwa => _ =>
        fork.of(own, es, ys, z0, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, (%ec : Gc.Le(_, 24n); Wa.fst(Gc.Le(J.Count(own, es, List.append(&2, S.Noted, ys, [z0])), 24n), Gc.Le(J.Offered(own, es), 8n), rm)), (%ec : S.Vars.has(vs, G.Ent(), Gr.U(_)); he), (%ec : J.Last(_, k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}); la), hown, hoff,
          fewer(Nl.Watched(own, es, ys), Con{f, fs}, m, y, shown, Nl.Spot(b, 0n), (%Nl.watched.app(own, es, ys, f, fs) : S.Watched.at(_, m, y, shown, Nl.Spot(b, 0n)); hwa)), (%ec : J.Counted(own, es, _, k, vs); ct))

# The last offer
# --------------

# all but the last one
def Init(es: List<&2, S.Entry>) -> List<&2, S.Entry>:
  match es:
    case Nil{}:
      Nil{}
    case Con{_, Nil{}}:
      Nil{}
    case Con{+a, Con{+b, +rest}}:
      Con{a, Init(Con{b, rest})}

def init.more(+a: S.Entry, xs: List<&2, S.Entry>, +e: S.Entry) -> {Init(Con{a, List.append(&2, S.Entry, xs, [e])}) == Con{a, Init(List.append(&2, S.Entry, xs, [e]))} : List<&2, S.Entry>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def init(as: List<&2, S.Entry>, +e: S.Entry) -> {Init(List.append(&2, S.Entry, as, [e])) == as : List<&2, S.Entry>}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.trans(List<&2, S.Entry>, Init(Con{a, List.append(&2, S.Entry, rest, [e])}), Con{a, Init(List.append(&2, S.Entry, rest, [e]))}, Con{a, rest}, init.more(a, rest, e), Equal.cong(List<&2, S.Entry>, List<&2, S.Entry>, z => Con{a, z}, Init(List.append(&2, S.Entry, rest, [e])), rest, init(rest, e)))

def app.nil(xs: List<&2, S.Entry>) -> {List.append(&2, S.Entry, xs, Nil{}) == xs : List<&2, S.Entry>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, S.Entry>, List<&2, S.Entry>, z => Con{x, z}, List.append(&2, S.Entry, rest, Nil{}), rest, app.nil(rest))

def app.assoc(xs: List<&2, S.Entry>, +ys: List<&2, S.Entry>, +zs: List<&2, S.Entry>) -> {List.append(&2, S.Entry, xs, List.append(&2, S.Entry, ys, zs)) == List.append(&2, S.Entry, List.append(&2, S.Entry, xs, ys), zs) : List<&2, S.Entry>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, S.Entry>, List<&2, S.Entry>, z => Con{x, z}, List.append(&2, S.Entry, rest, List.append(&2, S.Entry, ys, zs)), List.append(&2, S.Entry, List.append(&2, S.Entry, rest, ys), zs), app.assoc(rest, ys, zs))

def Open.none(xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def open.less(as: List<&2, S.Entry>, +e: S.Entry, +h: {S.Entries.open(List.append(&2, S.Entry, as, [e])) == Nil{} : List<&2, Nat>}) -> {S.Entries.open(as) == Nil{} : List<&2, Nat>}:
  match as:
    case Nil{}:
      {==}
    case Con{S.Entry{+id, _, S.Phase.open{}, _}, +rest}:
      K.ff({Con{id, S.Entries.open(rest)} == Nil{} : List<&2, Nat>}, Equal.cong(List<&2, Nat>, Bool, z => Open.none(z), Con{id, S.Entries.open(List.append(&2, S.Entry, rest, [e]))}, Nil{}, h))
    case Con{S.Entry{_, _, S.Phase.given{}, _}, +rest}:
      open.less(rest, e, h)
    case Con{S.Entry{_, _, S.Phase.self{_}, _}, +rest}:
      open.less(rest, e, h)
    case Con{S.Entry.closed{_, _}, +rest}:
      open.less(rest, e, h)

def wait.less(as: List<&2, S.Entry>, +e: S.Entry, h: Nw.Entries.wait(List.append(&2, S.Entry, as, [e]))) -> Nw.Entries.wait(as):
  match as h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry{_, _, S.Phase.open{}, _}, +rest} h0:
      wait.less(rest, e, h0)
    case Con{S.Entry{_, _, S.Phase.given{}, _}, _} h0:
      h0
    case Con{S.Entry{_, _, S.Phase.self{_}, _}, _} h0:
      h0
    case Con{S.Entry.closed{_, _}, +rest} h0:
      wait.less(rest, e, h0)

# LEMMA: it is after the first open one, or it is the last one before that
def Splits(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +k: Nat) -> Data:
  Gc.Alt(J.Split(own, as, k), Gc.And({k == 1n+J.Offered(own, as) : Nat}, J.Split(own, as, J.Offered(own, as))))

def split.snoc(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +k: Nat, +ds: List<&2, S.Entry>, +os: List<&2, S.Entry>, h: Snoc.offers(os), +q: {List.append(&2, S.Entry, as, [e]) == List.append(&2, S.Entry, ds, os) : List<&2, S.Entry>}, +op: {S.Entries.open(ds) == Nil{} : List<&2, Nat>}, wa: Nw.Entries.wait(os), +f: {k == Nat.add(S.Own.count(own), List.length(&2, S.Entry, ds)) : Nat}) -> Splits(own, as, k):
  (+ot, (+e1, +g)) = h
  Inl{(ds, (ot, (Equal.trans(List<&2, S.Entry>, as, Init(List.append(&2, S.Entry, as, [e])), List.append(&2, S.Entry, ds, ot), Equal.sym(List<&2, S.Entry>, Init(List.append(&2, S.Entry, as, [e])), as, init(as, e)),
      Equal.trans(List<&2, S.Entry>, Init(List.append(&2, S.Entry, as, [e])), Init(List.append(&2, S.Entry, List.append(&2, S.Entry, ds, ot), [e1])), List.append(&2, S.Entry, ds, ot),
        Equal.cong(List<&2, S.Entry>, List<&2, S.Entry>, z => Init(z), List.append(&2, S.Entry, as, [e]), List.append(&2, S.Entry, List.append(&2, S.Entry, ds, ot), [e1]), Equal.trans(List<&2, S.Entry>, List.append(&2, S.Entry, as, [e]), List.append(&2, S.Entry, ds, os), List.append(&2, S.Entry, List.append(&2, S.Entry, ds, ot), [e1]), q,
          (%Equal.sym(List<&2, S.Entry>, os, List.append(&2, S.Entry, ot, [e1]), g) : {List.append(&2, S.Entry, ds, _) == List.append(&2, S.Entry, List.append(&2, S.Entry, ds, ot), [e1]) : List<&2, S.Entry>}; app.assoc(ds, ot, [e1])))), init(List.append(&2, S.Entry, ds, ot), e1))),
    (op, (wait.less(ot, e1, (%g : Nw.Entries.wait(_); wa)), f)))))}

def split.at(os: List<&2, S.Entry>, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +k: Nat, +ds: List<&2, S.Entry>, +q: {List.append(&2, S.Entry, as, [e]) == List.append(&2, S.Entry, ds, os) : List<&2, S.Entry>}, +op: {S.Entries.open(ds) == Nil{} : List<&2, Nat>}, wa: Nw.Entries.wait(os), +f: {k == Nat.add(S.Own.count(own), List.length(&2, S.Entry, ds)) : Nat}) -> Splits(own, as, k):
  match os:
    case Nil{}:
      +g = {Equal.trans(List<&2, S.Entry>, List.append(&2, S.Entry, as, [e]), List.append(&2, S.Entry, ds, Nil{}), ds, q, app.nil(ds)) : {List.append(&2, S.Entry, as, [e]) == ds : List<&2, S.Entry>}}
      Inr{(Equal.trans(Nat, k, Nat.add(S.Own.count(own), List.length(&2, S.Entry, ds)), 1n+J.Offered(own, as), f, (%g : {Nat.add(S.Own.count(own), List.length(&2, S.Entry, _)) == 1n+J.Offered(own, as) : Nat}; offered.snoc(own, as, e))),
        (as, (Nil{}, (Equal.sym(List<&2, S.Entry>, List.append(&2, S.Entry, as, Nil{}), as, app.nil(as)), (open.less(as, e, (%Equal.sym(List<&2, S.Entry>, List.append(&2, S.Entry, as, [e]), ds, g) : {S.Entries.open(_) == Nil{} : List<&2, Nat>}; op)), (Unit{}, {==}))))))}
    case Con{+x, +rest}:
      split.snoc(own, as, e, k, ds, Con{x, rest}, snoc.offers(rest, x), q, op, wa, f)

def splits(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +k: Nat, h: J.Split(own, List.append(&2, S.Entry, as, [e]), k)) -> Splits(own, as, k):
  (+ds, (+os, (+q, (+op, (wa, +f))))) = h
  split.at(os, own, as, e, k, ds, q, op, wa, f)

# the last offer goes. id: its record, or 0; q: whether that is told
def offer.of(+code: Sh.Code, +q: Bool, +id: Nat, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +k: Nat, +k1: Nat, +hk: At.Went(J.Count(own, as, Nil{}), k, k1), +sp: J.Split(own, as, k1), +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, as, Nil{}), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, as, Nil{}))), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  +hwa: S.Watched.at(Nl.Watched(own, as, Nil{}), m, y, shown, Nl.Spot(b, 0n)), +fw: At.Fewer(J.Offered(own, as), J.Count(own, as, Nil{}), T.D(vs, G.Ripe())),
  +wh: Where(q, id, notes, p), +nd: Named(q, o, id, List.append(&2, S.Entry, as, [e])), +back: {Me.Code.run(code, 0, 0, 0, vs, v) == Po.Popped(vs, Gr.U(J.Count(own, as, Nil{})), St.After(Td.Cs(q, o, id), v)) : R.End()}) -> Held(code, own, List.append(&2, S.Entry, as, [e]), Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  finish(code, q, o, id, own, List.append(&2, S.Entry, as, [e]), Nil{}, as, Nil{}, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, k, k1, c0, x0, room, K.le.trans(1n+J.Count(own, as, Nil{}), 24n, 25n, hc, {==}), hk, sp, K.le.add(J.Offered(own, as), 0n),
    fine, of, fq, pg, le, hb, hr, ho, hf, hj, ha, hown, hoff, hwa, hsp, hwo, e0, f0, wh, nd, Inr{(({==}, {==}), (e, {==}))}, back, fw)

def stands(q: Bool, +id: Nat, +notes: H.Spots(), +p: Nat, h: Gc.And(Gc.Spots.has(notes, id, 6n), Td.Long(id, p))) -> Where(q, id, notes, p):
  match q:
    case True{}:
      h
    case False{}:
      Unit{}

def named(q: Bool, +o: Bool, +id: Nat, +es: List<&2, S.Entry>, h: Gc.And(J.Word.in(J.Dropped(es, Td.Bank(o)), Td.Half(id, Td.Bank(o))), S.In(J.Told.spots(es), Td.Place(o, id), 1n))) -> Named(q, o, id, es):
  match q:
    case True{}:
      h
    case False{}:
      Unit{}

# it was in a phase that is not 0
def offer.told(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, e: S.Entry, +k: Nat, +k1: Nat, +hk: At.Went(J.Count(own, as, Nil{}), k, k1), +sp: J.Split(own, as, k1), +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, as, Nil{}), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, as, Nil{}))), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  +hwa: S.Watched.at(Nl.Watched(own, as, Nil{}), m, y, shown, Nl.Spot(b, 0n)), +fw: At.Fewer(J.Offered(own, as), J.Count(own, as, Nil{}), T.D(vs, G.Ripe())),
  +n0: {U32.is_ne(x, 0) == True{} : Bool}, +l64: S.Link.is(v, two, At64(J.Count(own, as, Nil{})), S.Bytes(Rec(e))), +l65: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(J.Count(own, as, Nil{})))), x), kp: J.Kept.one(e, notes, v)) -> Held(code, own, List.append(&2, S.Entry, as, [e]), Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  match e l64 kp:
    case S.Entry.closed{+f, +fs} +g _:
      +c = J.Count(own, as, Nil{})
      offer.of(code, False{}, 0n, own, as, S.Entry.closed{f, fs}, k, k1, hk, sp, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, fw, Unit{}, Unit{},
        told.run(False{}, o, 0n, vs, v, code, c, x, hp, n1, n3, n0, he, drop.run(False{}, o, 0n, vs, v, two, c, x, room, he, hr, hbk, g, l65, Wa.and.no(U32.is_ne(x, 3)), T.place(0n, {==}), Unit{})))
    case S.Entry{+id, +of1, +ph, +fs} +g Tuple{+has, +re}:
      +c = J.Count(own, as, Nil{})
      +q = Tells(vs, c, id, x)
      +lo = {reach(v, id, p, fq, pg, re) : Td.Long(id, p)}
      +wh = {stands(q, id, notes, p, (has, lo)) : Where(q, id, notes, p)}
      offer.of(code, q, id, own, as, S.Entry{id, of1, ph, fs}, k, k1, hk, sp, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, fw, wh, named(q, o, id, List.append(&2, S.Entry, as, [S.Entry{id, of1, ph, fs}]), (dropped.last(as, id, of1, ph, fs, Td.Bank(o)), told.last(as, id, of1, ph, fs, o))),
        told.run(q, o, id, vs, v, code, c, x, hp, n1, n3, n0, he, drop.run(q, o, id, vs, v, two, c, x, room, he, hr, hbk, g, l65, {==}, T.place(id, fits(id, p, fq, lo)), there(q, o, id, v, p, notes, fq, pg, wh))))

def offer.if(q: Bool, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +k: Nat, +k1: Nat, +hk: At.Went(J.Count(own, as, Nil{}), k, k1), +sp: J.Split(own, as, k1), +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, as, Nil{}), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, as, Nil{}))), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  +hwa: S.Watched.at(Nl.Watched(own, as, Nil{}), m, y, shown, Nl.Spot(b, 0n)), +fw: At.Fewer(J.Offered(own, as), J.Count(own, as, Nil{}), T.D(vs, G.Ripe())),
  +n0: {U32.is_ne(x, 0) == q : Bool}, +l64: S.Link.is(v, two, At64(J.Count(own, as, Nil{})), S.Bytes(Rec(e))), +l65: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(J.Count(own, as, Nil{})))), x), kp: J.Kept.one(e, notes, v)) -> Held(code, own, List.append(&2, S.Entry, as, [e]), Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  match q:
    case True{}:
      offer.told(own, as, e, k, k1, hk, sp, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, fw, n0, l64, l65, kp)
    case False{}:
      offer.of(code, False{}, 0n, own, as, e, k, k1, hk, sp, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, fw, Unit{}, Unit{}, quiet.run(vs, v, code, J.Count(own, as, Nil{}), n1, (%Q.eq.of(x, 0, not.no(U32.is_eq(x, 0), n0)) : S.Vars.has(vs, G.Phase(), _); hp), he))

# after the first open one it is in no phase, and nobody is told; before it, Back may tell the record
def offer.way(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, as, Nil{}), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, as, Nil{}))), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  +hwa: S.Watched.at(Nl.Watched(own, as, Nil{}), m, y, shown, Nl.Spot(b, 0n)), +fw: At.Fewer(J.Offered(own, as), J.Count(own, as, Nil{}), T.D(vs, G.Ripe())),
  +la: J.Last(1n+J.Count(own, as, Nil{}), k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +l64: S.Link.is(v, two, At64(J.Count(own, as, Nil{})), S.Bytes(Rec(e))), kp: J.Kept.one(e, notes, v), +ci: {J.Count(own, as, Nil{}) == J.Offered(own, as) : Nat}, h: Splits(own, as, k)) -> Held(code, own, List.append(&2, S.Entry, as, [e]), Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  match h:
    case Inl{+sp}:
      +c = J.Count(own, as, Nil{})
      +lk = {(%Equal.sym(Nat, c, J.Offered(own, as), ci) : Gc.Le(k, _); At.split.le(own, as, k, sp)) : Gc.Le(k, c)}
      offer.of(code, False{}, 0n, own, as, e, k, k, Inl{({==}, lk)}, sp, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, fw, Unit{}, Unit{}, quiet.run(vs, v, code, c, n1, last.quiet(c, k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, lk, la), he))
    case Inr{Tuple{+g, +sp}}:
      +c = J.Count(own, as, Nil{})
      +gk = {(%Equal.sym(Nat, c, J.Offered(own, as), ci) : {k == 1n+_ : Nat}; g) : {k == 1n+c : Nat}}
      offer.if(U32.is_ne(x, 0), own, as, e, k, c, Inr{(gk, {==})}, (%Equal.sym(Nat, c, J.Offered(own, as), ci) : J.Split(own, as, _); sp), o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, fw, {==}, l64,
        last.phase(c, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, x, hp, (%gk : J.Last(1n+c, _, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}); la)), kp)

def offer.split(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, as, Nil{}), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, as, Nil{}))), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))),
  +hwa: S.Watched.at(Nl.Watched(own, as, Nil{}), m, y, shown, Nl.Spot(b, 0n)), +fw: At.Fewer(J.Offered(own, as), J.Count(own, as, Nil{}), T.D(vs, G.Ripe())),
  +la: J.Last(1n+J.Count(own, as, Nil{}), k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +l64: S.Link.is(v, two, At64(J.Offered(own, as)), S.Bytes(Rec(e))), kp: J.Kept.one(e, notes, v), h: Splits(own, as, k)) -> Held(code, own, List.append(&2, S.Entry, as, [e]), Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  +c = J.Count(own, as, Nil{})
  +ci = {K.add.zero(J.Offered(own, as)) : {c == J.Offered(own, as) : Nat}}
  offer.way(own, as, e, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, fw, la, (%Equal.sym(Nat, c, J.Offered(own, as), ci) : S.Link.is(v, two, At64(_), S.Bytes(Rec(e))); l64), kp, ci, h)

def offer.at(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +hc: Gc.Le(1n+J.Count(own, as, Nil{}), 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Count(own, as, Nil{}))), +hown: S.Own.at(own, v, two),
  +hwa: S.Watched.at(Nl.Watched(own, as, Nil{}), m, y, shown, Nl.Spot(b, 0n)), +la: J.Last(1n+J.Count(own, as, Nil{}), k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}), kp: J.Kept.one(e, notes, v), ct: J.Counted(own, List.append(&2, S.Entry, as, [e]), 1n+J.Count(own, as, Nil{}), k, vs), h: Gc.And(S.Offers.at(as, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))), S.Link.is(v, two, At64(J.Offered(own, as)), S.Bytes(Rec(e))))) -> Held(code, own, List.append(&2, S.Entry, as, [e]), Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  (+sp, (+hf, (+x1, (+hx, +ri)))) = ct
  (+hoff, +l64) = h
  +c = J.Count(own, as, Nil{})
  +ek = {(%Equal.sym(Nat, c, J.Offered(own, as), K.add.zero(J.Offered(own, as))) : {J.Offered(own, List.append(&2, S.Entry, as, [e])) == 1n+_ : Nat}; offered.snoc(own, as, e)) : {J.Offered(own, List.append(&2, S.Entry, as, [e])) == 1n+c : Nat}}
  +fw = {(%K.add.zero(J.Offered(own, as)) : At.Fewer(_, c, T.D(vs, G.Ripe())); At.ripe.offer(c, x1, T.D(vs, G.Ripe()), K.le.trans(1n+c, 24n, 25n, hc, {==}), At.held.is(vs, G.Ripe(), Gr.U(x1), hx), (%ek : J.Ripe.is(_, 1n+c, x1); ri))) : At.Fewer(J.Offered(own, as), c, T.D(vs, G.Ripe()))}
  offer.split(own, as, e, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, hc, he, hf, hown, hoff, hwa, fw, la, l64, kp, splits(own, as, e, k, sp))

def offer(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +e: S.Entry, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}) -> Goal(code, own, List.append(&2, S.Entry, as, [e]), Nil{}, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  +c = J.Count(own, as, Nil{})
  +oa = J.Offered(own, List.append(&2, S.Entry, as, [e]))
  +ek = {(%Equal.sym(Nat, c, J.Offered(own, as), K.add.zero(J.Offered(own, as))) : {oa == 1n+_ : Nat}; offered.snoc(own, as, e)) : {oa == 1n+c : Nat}}
  +ec = {Equal.trans(Nat, J.Count(own, List.append(&2, S.Entry, as, [e]), Nil{}), oa, 1n+c, K.add.zero(oa), ek) : {J.Count(own, List.append(&2, S.Entry, as, [e]), Nil{}) == 1n+c : Nat}}
  +rm => +he => ct => la => +hown => hoff => hwa => kp =>
    offer.at(own, as, e, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, (%ec : Gc.Le(_, 24n); Wa.fst(Gc.Le(J.Count(own, List.append(&2, S.Entry, as, [e]), Nil{}), 24n), Gc.Le(oa, 8n), rm)), (%ec : S.Vars.has(vs, G.Ent(), Gr.U(_)); he), hown,
      fewer(Nl.Watched(own, as, Nil{}), S.Entry.watch(e), m, y, shown, Nl.Spot(b, 0n), (%watched.snoc(own, as, e) : S.Watched.at(_, m, y, shown, Nl.Spot(b, 0n)); hwa)),
      (%ec : J.Last(_, k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}); la), kept.last(as, e, notes, v, kp), (%ec : J.Counted(own, List.append(&2, S.Entry, as, [e]), _, k, vs); ct), last.offer(as, e, v, two, S.Own.count(own), hoff))

# there is no word at the place that the word for no frame says
def past.end(+v: Mm.Buffers, h: W.In(v, 1, 1073741824)) -> Empty:
  (+z, (_, +e)) = h
  K.ff(Empty, K.and.l(U32.is_lt(1073741824, 1073741824), U32.is_lt(1073741824, z), e))

# the word l is not the one that says that there is no frame
def Ne(+l: U32) -> Data:
  {U32.is_eq(l, 4294967295) == False{} : Bool}

def no.frame(+l: U32, hw: {l == 4294967295 : U32}, +ne: Ne(l)) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(l, 4294967295), False{}, (%Equal.sym(U32, l, 4294967295, hw) : {True{} == U32.is_eq(_, 4294967295) : Bool}; {==}), ne))

def ne.if(b: Bool, +v: Mm.Buffers, +l: U32, +e: {U32.is_eq(l, 4294967295) == b : Bool}, h: Fr.Flags.read(v, l)) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, past.end(v, T.in.some(v, 1, 1073741824, (%Q.eq.of(l, 4294967295, e) : Fr.Flags.read(v, _); h))))
    case False{}:
      {==}

def words.of(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +hole: Bool, +enters: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space, t: J.Tracks(own, es, xs, hole, enters, vs, v, n, ms, two, cs, s)) -> Lw.Words(S.Cells.mem(cs), n, ms, v, 1, 0n):
  match cs t:
    case S.Cells{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, w}}}}}}}:
      w

# the word of a frame is none
def ne(+lane: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +v: Mm.Buffers, st: J.Stands(lane, cs, s, v), fw: J.Frame.word(n, cs, s, f, fs, l, h), ws: Lw.Words(S.Cells.mem(cs), n, ms, v, 1, 0n)) -> Ne(l):
  match st:
    case Tuple{_, Tuple{_, Tuple{+p, Tuple{+fq, Tuple{+pg, _}}}}}:
      ne.if(U32.is_eq(l, 4294967295), v, l, {==}, Fr.flags(n, ms, cs, s, f, fs, l, h, v, p, fq, pg, fw, ws))

def own.split.of(+a: S.Own, +k: Nat, h: J.Split(Some{a}, Nil{}, k), +le: Gc.Le(k, 1n)) -> {k == 1n : Nat}:
  (+ds, (_, (_, (_, (_, +f))))) = h
  Li.le.eq(k, 1n, le, (%Equal.sym(Nat, k, 1n+List.length(&2, S.Entry, ds), f) : Gc.Le(1n, _); K.le.of_zero(List.length(&2, S.Entry, ds))))

# the own work alone is before each open offer
def own.split(+a: S.Own, +k: Nat, +h: J.Split(Some{a}, Nil{}, k)) -> {k == 1n : Nat}:
  own.split.of(a, k, h, At.split.le(Some{a}, Nil{}, k, h))

def own.phase(+v: Mm.Buffers, +two: Nat, +a: U32, h: Gc.And(S.Link.is(v, two, 64, a), Gc.And(S.Link.is(v, two, 65, 3), S.Link.is(v, two, G.At.own(), a)))) -> S.Link.is(v, two, 65, 3):
  (_, (e, _)) = h
  e

def fork.from(+xs: List<&2, S.Noted>, h: Snoc.forks(xs), +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}) -> Goal(code, own, es, xs, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  (+ys, (+z, +e)) = h
  %Equal.sym(List<&2, S.Noted>, xs, List.append(&2, S.Noted, ys, [z]), e) : Goal(code, own, es, _, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y)
  fork(own, es, ys, z, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0)

def offer.from(+es: List<&2, S.Entry>, h: Snoc.offers(es), +own: Maybe<&2, S.Own>, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}) -> Goal(code, own, es, Nil{}, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  (+as, (+a, +q)) = h
  %Equal.sym(List<&2, S.Entry>, es, List.append(&2, S.Entry, as, [a]), q) : Goal(code, own, _, Nil{}, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y)
  offer(own, as, a, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0)

# LEMMA: a lane that watches no frame, or only that of its own work, does not come here
def empty(own: Maybe<&2, S.Own>, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, fl: Ne(l)) -> Goal(code, own, Nil{}, Nil{}, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  match own:
    case None{}:
      rm => he => ct => la => hown => hoff => hwa => kp =>
        Empty.absurd(Held(code, None{}, Nil{}, Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)), no.frame(l, K.some.inj(U32, l, 4294967295, Equal.trans(Maybe<&2, U32>, Some{l}, Me.At(U32, vs, G.Watch(), 0), Some{4294967295}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Watch(), 0), Some{l}, hw), K.p2.fst(S.Vars.has(vs, G.Watch(), 4294967295), S.Vars.has(vs, G.Phase(), 0), la))), fl))
    case Some{S.Own{+id, +of1, +gs}}:
      rm => he => ct => la => +hown => hoff => hwa => kp =>
        K.ft(Held(code, Some{S.Own{id, of1, gs}}, Nil{}, Nil{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)), (%K.some.inj(U32, x, 3, Equal.trans(Maybe<&2, U32>, Some{x}, S.Link(v, two, 65), Some{3}, Equal.sym(Maybe<&2, U32>, S.Link(v, two, 65), Some{x}, last.phase(0n, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, x, hp, (%own.split(S.Own{id, of1, gs}, k, Wa.fst(J.Split(Some{S.Own{id, of1, gs}}, Nil{}, k), Gc.And(S.Vars.has(vs, G.Fc(), Gr.U(k)), Hp.Ex(Nat, x1 => Gc.And(S.Vars.has(vs, G.Ripe(), Gr.U(x1)), J.Ripe.is(1n, 1n, x1)))), ct)) : J.Last(1n, _, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}); la))), own.phase(v, two, S.Bytes(id), hown))) : {U32.is_eq(_, 3) == False{} : Bool}; n3))

def by.offers(es: List<&2, S.Entry>, +own: Maybe<&2, S.Own>, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, fl: Ne(l)) -> Goal(code, own, es, Nil{}, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  match es:
    case Nil{}:
      empty(own, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, fl)
    case Con{+e, +rest}:
      offer.from(Con{e, rest}, snoc.offers(rest, e), own, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0)

def by.forks(xs: List<&2, S.Noted>, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +k: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +c0: Nat, +x0: Nat, +l: U32, +x: U32, +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +hj: S.Vars.has(vs, G.Join(), 0), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, fl: Ne(l)) -> Goal(code, own, es, xs, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  match xs:
    case Nil{}:
      by.offers(es, own, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, fl)
    case Con{+z, +rest}:
      fork.from(Con{z, rest}, snoc.forks(rest, z), own, es, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0)

# The statement is proven
# -----------------------

def opened(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +x: U32, +room: Le.Room(vs), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +rm: J.Room(own, es, xs), +kp: J.Kept(es, notes, v), +p: Nat, +c0: Nat, +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b), tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), nu: At.Counts(m, b, c0), +fw: Ne(l)) ->
  Held(code, own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  (+k, ((+hr, (+ho, (+he, (+ct, +hj)))), (+la, (+hown, (+hoff, (+hwa, (+hsp, +hwo))))))) = tr
  (+e0, (+x0, (+f0, _))) = nu
  by.forks(xs, own, es, k, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, c0, x0, l, x, room, fine, of, fq, pg, le, hb, hr, ho, hj, ha, code, hp, hw, n1, n3, hbk, hsp, hwo, e0, f0, fw)(rm)(he)(ct)(la)(hown)(hoff)(hwa)(kp)

def stood.of(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +x: U32, +room: Le.Room(vs), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +rm: J.Room(own, es, xs), +kp: J.Kept(es, notes, v), st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, v), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), nu: At.Counts(m, b, J.Count(own, es, xs)), +fw: Ne(l)) ->
  Held(code, own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(o)):
  (+fine, (+of, (+p, (+fq, (+pg, +le))))) = st
  opened(own, es, xs, lane, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, l, x, room, ha, code, hp, hw, n1, n3, hbk, rm, kp, p, J.Count(own, es, xs), fine, of, fq, pg, le, Nl.start.of(lane, m, shown, notes, ss, start, lim, Nat.add(960n, b), old, r, y, v, (fine, (of, (p, (fq, (pg, le)))))), tr, nu, fw)

def Stood(+code: Sh.Code, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +base: Nat) -> Type:
  J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v) -> J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}) -> Nw.Room.now(m, S.Space{start, lim, base, old, r, y}, J.Count(own, es, xs)) -> Ne(l) ->
    Held(code, own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, Td.Bank(o))

def stood(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +x: U32, +room: Le.Room(vs), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +rm: J.Room(own, es, xs), +kp: J.Kept(es, notes, v)) -> Stood(code, own, es, xs, lane, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, Nat.add(960n, b)):
  st => +tr => nu => +fw => stood.of(own, es, xs, lane, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, l, x, room, ha, code, hp, hw, n1, n3, hbk, rm, kp, st, tr, At.counts(m, start, lim, b, old, r, y, J.Count(own, es, xs), nu), fw)

def moved(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +o: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +x: U32, +room: Le.Room(vs), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +rm: J.Room(own, es, xs), +kp: J.Kept(es, notes, v), +base: Nat, le: Gc.Le(960n, base)) -> Stood(code, own, es, xs, lane, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, base):
  %K.le.sub(960n, base, le) : Stood(code, own, es, xs, lane, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, _)
  stood(own, es, xs, lane, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, Nat.sub(base, 960n), old, r, y, l, x, room, ha, code, hp, hw, n1, n3, hbk, rm, kp)

def all(+o: Bool, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, s: S.Space, +l: U32, +x: U32, +room: Le.Room(vs), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +hp: S.Vars.has(vs, G.Phase(), x), +hw: S.Vars.has(vs, G.Watch(), l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(o)), +rm: J.Room(own, es, xs), kp: J.Kept.in(es, cs, v), +st: J.Stands(lane, cs, s, v), tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s), nu: Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, xs)), fw: Ne(l)) ->
  Held(code, own, es, xs, vs, v, n, ms, two, cs, s, Td.Bank(o)):
  match cs s kp st tr nu fw:
    case S.Cells{+m, +shown, +notes, +ss} S.Space{+start, +lim, +base, +old, +r, +y} +kp0 +st0 tr0 nu0 fw0:
      moved(own, es, xs, lane, o, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, x, room, ha, code, hp, hw, n1, n3, hbk, rm, kp0, base, K.le.trans(960n, U32.to_nat(1024), base, {==}, Nl.start.of(lane, m, shown, notes, ss, start, lim, base, old, r, y, v, st0)))(st0)(tr0)(nu0)(fw0)

# for one bank
def Banked(+code: Sh.Code, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32) -> Type:
  S.Vars.has(vs, G.Bank(), b) -> Held(code, own, es, xs, vs, v, n, ms, two, cs, s, b)

def banked(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +l: U32, +x: U32, +room: Le.Room(vs), +ha: S.Vars.has(vs, G.Again(), 0), +code: Sh.Code, +la: J.Last.is(vs, x, l), +n1: As.pop(code, vs, v), +n3: {U32.is_eq(x, 3) == False{} : Bool}, +rm: J.Room(own, es, xs), +kp: J.Kept.in(es, cs, v), +st: J.Stands(lane, cs, s, v),
  +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s), +nu: Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, xs)), +fw: Ne(l), +b: U32, e: Gc.Alt({b == 0 : U32}, {b == 1 : U32})) -> Banked(code, own, es, xs, lane, vs, v, n, ms, two, cs, s, b):
  match e:
    case Inl{+q}:
      %Equal.sym(U32, b, 0, q) : Banked(code, own, es, xs, lane, vs, v, n, ms, two, cs, s, _)
      +hbk => all(True{}, own, es, xs, lane, vs, v, n, ms, two, cs, s, l, x, room, ha, code, K.p2.fst(S.Vars.has(vs, G.Phase(), x), S.Vars.has(vs, G.Watch(), l), la), K.p2.snd(S.Vars.has(vs, G.Phase(), x), S.Vars.has(vs, G.Watch(), l), la), n1, n3, hbk, rm, kp, st, tr, nu, fw)
    case Inr{+q}:
      %Equal.sym(U32, b, 1, q) : Banked(code, own, es, xs, lane, vs, v, n, ms, two, cs, s, _)
      +hbk => all(False{}, own, es, xs, lane, vs, v, n, ms, two, cs, s, l, x, room, ha, code, K.p2.fst(S.Vars.has(vs, G.Phase(), x), S.Vars.has(vs, G.Watch(), l), la), K.p2.snd(S.Vars.has(vs, G.Phase(), x), S.Vars.has(vs, G.Watch(), l), la), n1, n3, hbk, rm, kp, st, tr, nu, fw)

def pops.end(+code: Sh.Code, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +zs: List<&2, U32>, +u: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32, +back: J.Runs(code, vs, v, Me.With(U32, zs, G.Again(), 0, 1), u), +j: J.Sets(vs, zs, [G.Ent()]), +ha: S.Vars.has(zs, G.Again(), 0),
  h: Topped(own, es, xs, zs, v, u, n, ms, two, cs, s, b)) -> J.Pops(G.Seq(code, G.Top.late()), own, es, xs, vs, v, n, ms, two, cs, s, b):
  (+ws, h1) = h
  (+w, h2) = h1
  (+as, h3) = h2
  (+ys, h4) = h3
  (+m, h5) = h4
  (+top, h6) = h5
  (pp, h7) = h6
  (tr, h8) = h7
  (now, h9) = h8
  (wr, h10) = h9
  (js, wt) = h10
  +ds = {Me.With(U32, zs, G.Again(), 0, 1) : List<&2, U32>}
  (ws, (w, (as, (ys, (m, (Equal.trans(R.End(), Me.Code.run(G.Seq(code, G.Top.late()), 0, 0, 0, vs, v), Me.Code.run(G.Top.late(), 0, 0, 0, ds, u), Some{Me.St{ws, w}}, Le.seq(code, G.Top.late(), 0, vs, v, ds, u, back),
    Equal.trans(R.End(), Me.Code.run(G.Top.late(), 0, 0, 0, ds, u), Me.Code.run(G.Top(), 0, 0, 0, zs, u), Some{Me.St{ws, w}}, Nr.late(zs, u, ha), top)), (pp, (tr, (now, (wr, (T.sets.then(vs, zs, ws, [G.Ent()], J.Top.vars(), j, js), wt)))))))))))

# Nothing changes between them
def pops.of(+code: Sh.Code, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32, h: Held(code, own, es, xs, vs, v, n, ms, two, cs, s, b)) -> J.Pops(G.Seq(code, G.Top.late()), own, es, xs, vs, v, n, ms, two, cs, s, b):
  (+zs, h1) = h
  (+u, h2) = h1
  (+back, h3) = h2
  (+j, h4) = h3
  (+ha, h5) = h4
  (_, next) = h5
  pops.end(code, own, es, xs, vs, v, zs, u, n, ms, two, cs, s, b, back, j, ha, next(Nil{})(({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))(zs)(T.sets.none(zs, Nil{})))

# Back, when a value comes to the frame l of the last entry, which is in the phase x
def held(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +lane: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +l: U32, +x: U32, +room: Le.Room(vs), +ha: S.Vars.has(vs, G.Again(), 0), +hl: S.Vars.has(vs, G.KL(), l), +la: J.Last.is(vs, x, l), +n1: {U32.is_eq(x, 1) == False{} : Bool}, +n3: {U32.is_eq(x, 3) == False{} : Bool}, +rm: J.Room(own, es, xs), +kp: J.Kept.in(es, cs, v), +st: J.Stands(lane, cs, s, v),
  +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s), +nu: Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, xs)), +fw: Ne(l), +b: U32, e: Gc.Alt({b == 0 : U32}, {b == 1 : U32})) -> Banked(G.Back(), own, es, xs, lane, vs, v, n, ms, two, cs, s, b):
  banked(own, es, xs, lane, vs, v, n, ms, two, cs, s, l, x, room, ha, G.Back(), la, Po.back(vs, v, l, x, Jp.joined(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s, tr), hl, K.p2.snd(S.Vars.has(vs, G.Phase(), x), S.Vars.has(vs, G.Watch(), l), la), K.p2.fst(S.Vars.has(vs, G.Phase(), x), S.Vars.has(vs, G.Watch(), l), la), n1, n3), n3, rm, kp, st, tr, nu, fw, b, e)

# LEMMA
def back.pops.law() -> J.Back.pops.law():
  +lane => +own => +es => +xs => +vs => +v => +n => +ms => +two => +cs => +s => +f => +fs => +l => +h => +long => +rm => +st => +tr => +nu => +hl => hh => +fw => +ha => +b => hbk => e => +kp => +x => +la => +n1 => +n3 =>
    pops.of(G.Back(), own, es, xs, vs, v, n, ms, two, cs, s, b, held(own, es, xs, lane, vs, v, n, ms, two, cs, s, l, x, T.room(vs, long), ha, hl, la, n1, n3, rm, kp, st, tr, nu, ne(lane, n, ms, cs, s, f, fs, l, h, v, st, fw, words.of(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s, tr)), b, e)(hbk))

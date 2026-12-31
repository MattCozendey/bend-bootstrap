# A fork is noted, and the lane looks at its last frame later
# ===========================================================
#
# J.Note.law of ./lanes_jumps.bend has Note and Top.late in one run. In a pass the operation of the jump stands between the two. LEMMA held: Note ends with Again set, or it does nothing; and from all variables that differ then in
# others than those of the task (Idle), Top gives what Note.law says. As held of ./lanes_popped.bend does it for Pop.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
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
import ./lanes_note_law.bend as Nl
import ./lanes_atop.bend as At
import ./lanes_top.bend as Tp
import ./lanes_topped.bend as Td2
import ./lanes_now.bend as Nw
import ./lanes_told.bend as Td
import ../../Machine/impl.bend as Ma
import ./lanes_noted.bend as Nd
import ./lanes_popped.bend as P

# after Top from the variables qs. v: before the note, u: after it
def Topped(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +qs: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames()) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, w => Sigma<List<&2, Nt.Wd>, m =>
    J.Runs(G.Top(), qs, u, ws, w) & J.Room(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}])) & J.Tracks(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}]), False{}, False{}, ws, w, n, ms, two, S.Cells.with(cs, m), s) & Nw.Room.now(m, s, J.Count(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}]))) &
      S.Wrote(S.Cells.mem(cs), m, [J.Watch.spot(s)]) & J.Sets(qs, ws, J.Top.vars()) & J.Writes(v, w, Nil{}, J.Note.words(s, J.Count(own, es, xs)))>>>

# a: whether the lane notes the frame
def Held(a: Bool, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames()) -> Type:
  match a:
    case False{}:
      J.Runs(G.Note(), vs, v, vs, v)
    case True{}:
      Sigma<List<&2, U32>, zs => Sigma<Mm.Buffers, u => J.Runs(G.Note(), vs, v, Me.With(U32, zs, G.Again(), 0, 1), u) & J.Sets(vs, zs, [G.Ent(), G.U0()]) & S.Vars.has(zs, G.Again(), 0) & J.Writes(v, u, Nil{}, J.Note.words(s, J.Count(own, es, xs))) &
        @+js: List<&2, U32> -> P.Idle(js) -> @+qs: List<&2, U32> -> J.Sets(zs, qs, js) -> Topped(own, es, xs, qs, v, u, n, ms, two, cs, s, f, fs)>>

def topped.of(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +w: Nt.Wd, +hc: Gc.Le(1n+J.Count(own, es, xs), 24n), +t1: St.There(Nd.Cs(b, J.Count(own, es, xs), l, h), v), +rm: J.Room(own, es, xs), +qs: List<&2, U32>,
  +t2: St.There(At.Cs(qs, b, J.Count(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}]))), St.After(Nd.Cs(b, J.Count(own, es, xs), l, h), v)),
  x: At.Tops(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}]), qs, St.After(Nd.Cs(b, J.Count(own, es, xs), l, h), v), n, ms, two, Nd.Mem(m, b, J.Count(own, es, xs), w), shown, notes, ss, start, lim, b, old, r, y)) -> Topped(own, es, xs, qs, v, St.After(Nd.Cs(b, J.Count(own, es, xs), l, h), v), n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs):
  (+us, (+top, (+ok, (+so, (+tr, +now))))) = x
  +c = J.Count(own, es, xs)
  +c2 = J.Count(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}]))
  +p = {Ls.At(Nl.Spot(b, c)) : U32}
  +v1 = St.After(Nd.Cs(b, c, l, h), v)
  +m1 = {Nd.Mem(m, b, c, w) : H.Mem()}
  +u = St.After(At.Cs(qs, b, c2), v1)
  +a = {Gc.Spot{Nat.sub(Nl.Spot(b, 0n), 1n), 960n} : Gc.Spot}
  (Le.Puts(us, qs), (u, (At.Mem(qs, m1, b, c2), (top,
    ((%Equal.sym(Nat, c2, 1n+c, Nl.more(own, es, xs, S.Noted{f, fs})) : Gc.And(Gc.Le(_, 24n), Gc.Le(J.Offered(own, es), 8n)); (hc, K.p2.snd(Gc.Le(c, 24n), Gc.Le(J.Offered(own, es), 8n), rm))), (tr, (now,
      (A.wrote.trans(m, m1, At.Mem(qs, m1, b, c2), [a], Nd.wrote(m, b, c, w, hc), At.wrote(m1, qs, b, c2, Nil{})), ((us, ({==}, (ok, so))),
        T.writes.then(v, v1, u, Nil{}, [p, U32.inc(p)], Nil{}, [U32.sub(Ls.At(Nl.Spot(b, 0n)), 2), Ls.At(Nl.Spot(b, 958n))], (Nd.Cs(b, c, l, h), ({==}, (t1, (Inr{({==}, Inr{Inl{Oi.u32.inc_eq(p)}})}, (Inr{({==}, Inl{{==}})}, Unit{}))))), At.writes(v1, qs, b, c2, t2)))))))))))

def later(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +lane: Nat, +q: Nat, +w: Nt.Wd, +g: U32, +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), +nu: At.Counts(m, b, J.Count(own, es, xs)), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hw: Lr.Is(n, w, l, h), +hho: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w), +fg: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, +qq: {Nr.Notes(g, Gr.U(J.Count(own, es, xs)), l, T.D(vs, G.Watch()), T.D(vs, G.Mode())) == True{} : Bool}, +js: List<&2, U32>, +qs: List<&2, U32>, idle: P.Idle(js), +j: J.Sets(Le.Puts(Nd.Zs(J.Count(own, es, xs), Ls.At(Nl.Spot(b, J.Count(own, es, xs)))), vs), qs, js)) -> Topped(own, es, xs, qs, v, St.After(Nd.Cs(b, J.Count(own, es, xs), l, h), v), n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs):
  (+e0, (+x0, (+f0, _))) = nu
  (+k, ((+hr, (+ho, (+he, ((+sp, (+hf, (+x1, (+hx, +ri)))), +hj)))), (_, (+hown, (+hoff, (+hwa, (+hsp, +hwo))))))) = tr
  (d1, (d2, (d3, (d4, (d5, d6))))) = idle
  +c = J.Count(own, es, xs)
  +c2 = J.Count(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}]))
  +ko = J.Offered(own, es)
  +p = {Ls.At(Nl.Spot(b, c)) : U32}
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, y} : S.Space}
  +hc = {Nl.below(c, K.p2.fst(Gc.Le(c, 24n), Gc.Le(ko, 8n), rm), Nl.free(g, Gr.U(c), l, T.D(vs, G.Watch()), T.D(vs, G.Mode()), qq)) : Gc.Le(1n+c, 24n)}
  +ec = {Nl.more(own, es, xs, S.Noted{f, fs}) : {c2 == 1n+c : Nat}}
  +hc2 = {(%Equal.sym(Nat, c2, 1n+c, ec) : Gc.Le(1n+_, 25n); hc) : Gc.Le(1n+c2, 25n)}
  +cs = {Nd.Cs(b, c, l, h) : St.Stores()}
  +t1 = {Nd.slots(v, b, c, q, hc, le, fq, pg, l, h) : St.There(cs, v)}
  +i2 = K.p2.fst(W.In(v, 1, U32.add(p, 1)), St.There([St.Store{1, p, l}], v), t1)
  +i1 = K.p2.fst(W.In(v, 1, p), Unit, K.p2.snd(W.In(v, 1, U32.add(p, 1)), St.There([St.Store{1, p, l}], v), t1))
  +v1 = St.After(cs, v)
  +m1 = {Nd.Mem(m, b, c, w) : H.Mem()}
  +zs = {Nd.Zs(c, p) : Le.Sets()}
  +v2 = {Le.Puts(zs, vs) : List<&2, U32>}
  +e = Wa.same0(cs, v, t1, {==})
  +pg1 = {Td.pages(cs, v, q, t1, pg) : Wa.Pages(v1, q)}
  +r2 = Le.room.puts(zs, vs, room)
  +hsp1 = Wa.space0(n, v, v1, e, s, hsp)
  +hown1 = Wa.own0(own, v, v1, e, two, hown)
  +hoff1 = Wa.offers0(es, v, v1, e, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))), hoff)
  +hr1 = {Le.knows(zs, vs, G.Rel(), Gr.U(Sl.Slice.links(two)), room, {==}, hr) : S.Vars.has(v2, G.Rel(), Gr.U(Sl.Slice.links(two)))}
  +he1 = {(%Equal.sym(Nat, c2, 1n+c, ec) : S.Vars.has(v2, G.Ent(), Gr.U(_)); %Nl.next(c) : S.Vars.has(v2, G.Ent(), _); Le.knows(zs, vs, G.Ent(), U32.add(Gr.U(c), 1), room, {==}, {==})) : S.Vars.has(v2, G.Ent(), Gr.U(c2))}
  +kl = {At.split.le(own, es, k, sp) : Gc.Le(k, ko)}
  +rr = {At.ripe.more(c2, ko, c, x1, T.D(vs, G.Ripe()), hc2, (%Equal.sym(Nat, c2, 1n+c, ec) : Gc.Le(c, _); K.le.right(1n, c)), K.le.add(ko, List.length(&2, S.Noted, xs)), K.some.inj(U32, T.D(vs, G.Ripe()), Gr.U(x1), Equal.trans(Maybe<&2, U32>, Some{T.D(vs, G.Ripe())}, Me.At(U32, vs, G.Ripe(), 0), Some{Gr.U(x1)}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Ripe(), 0), Some{T.D(vs, G.Ripe())}, T.held(vs, G.Ripe(), room, {==})), hx)), ri) : Gc.And({Tp.Min(Gr.U(c2), T.D(vs, G.Ripe())) == Gr.U(x1) : U32}, J.Ripe.is(ko, c2, x1))}
  +hk = {(%Equal.sym(Nat, c2, 1n+c, ec) : Gc.Le(ko, _); K.le.succ(ko, c, K.le.add(ko, List.length(&2, S.Noted, xs)))) : Gc.Le(ko, c2)}
  +r3 = {P.room.sets(v2, qs, js, r2, j) : Le.Room(qs)}
  +hrq = {T.sets.stay(v2, qs, js, G.Rel(), Gr.U(Sl.Slice.links(two)), r2, d1, j, hr1) : S.Vars.has(qs, G.Rel(), Gr.U(Sl.Slice.links(two)))}
  +heq = {T.sets.stay(v2, qs, js, G.Ent(), Gr.U(c2), r2, d3, j, he1) : S.Vars.has(qs, G.Ent(), Gr.U(c2))}
  +rp = {T.sets.stay(v2, qs, js, G.Ripe(), T.D(vs, G.Ripe()), r2, d5, j, Le.knows(zs, vs, G.Ripe(), T.D(vs, G.Ripe()), room, {==}, T.held(vs, G.Ripe(), room, {==}))) : S.Vars.has(qs, G.Ripe(), T.D(vs, G.Ripe()))}
  +dq = {(%Equal.sym(U32, T.D(qs, G.Ripe()), T.D(vs, G.Ripe()), At.held.is(qs, G.Ripe(), T.D(vs, G.Ripe()), rp)) : {Tp.Min(Gr.U(c2), _) == Gr.U(x1) : U32}; Wa.fst({Tp.Min(Gr.U(c2), T.D(vs, G.Ripe())) == Gr.U(x1) : U32}, J.Ripe.is(ko, c2, x1), rr)) : {Tp.Min(Gr.U(c2), T.D(qs, G.Ripe())) == Gr.U(x1) : U32}}
  topped.of(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, w, hc, t1, rm, qs,
    At.slots(v1, qs, b, c2, q, fq, pg1, le),
    At.tops.of(own, es, List.append(&2, S.Noted, xs, [S.Noted{f, fs}]), qs, v1, n, ms, two, m1, shown, notes, ss, start, lim, b, old, r, y, lane, q, c, x0, k, x1, r3, hc2, fine, of, fq, pg1, le, hb, hrq, T.sets.stay(v2, qs, js, G.On(), 1, r2, d2, j, Le.knows(zs, vs, G.On(), 1, room, {==}, ho)), heq, T.sets.stay(v2, qs, js, G.Join(), 0, r2, d6, j, Le.knows(zs, vs, G.Join(), 0, room, {==}, hj)), sp, dq, Wa.snd({Tp.Min(Gr.U(c2), T.D(vs, G.Ripe())) == Gr.U(x1) : U32}, J.Ripe.is(ko, c2, x1), rr), hown1, hoff1,
      Nd.watched(own, es, xs, m, shown, b, y, f, fs, w, Wa.keeps(Tune.layout(), m, shown, notes, ss, lane, s, of, fine, Nd.Puts(b, c, w), Nd.in.area(start, lim, b, old, r, y, c, w, hc)), Nd.grows(m, b, c, w, hb), hho, hwa), hsp1,
      Nd.words(m, n, ms, v, b, c, q, l, h, w, hc, le, fq, pg, Fr.held(S.Cells{m, shown, notes, ss}, s, f, fs, n, ms, w, l, h, hw, hho), hwo, t1),
      Equal.trans(Nt.Wd, Nt.Mem.get(m1, b), Nt.Mem.get(m, b), Nt.Wd.num{c}, M.get.other(m, Nl.Spot(b, c), b, w, Wa.ne.above(b, Nl.Spot(b, c), Li.le([b, c], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}))), e0),
      Equal.trans(Nt.Wd, Nt.Mem.get(m1, Td2.Late(b)), Nt.Mem.get(m, Td2.Late(b)), Nt.Wd.num{x0}, M.get.other(m, Nl.Spot(b, c), Td2.Late(b), w, K.lt.ne(Nl.Spot(b, c), Td2.Late(b), K.le.lt(Nl.Spot(b, c), Td2.Late(b),
        Li.le([b, c], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, (hc, Unit{}), {==})))), f0),
      At.top(c2, k, k, qs, v1, n, two, start, lim, b, old, r, y, q, r3, hc2, Inl{({==}, K.le.trans(k, ko, c2, kl, hk))}, fq, pg1, le, heq, T.sets.stay(v2, qs, js, G.Fc(), Gr.U(k), r2, d4, j, Le.knows(zs, vs, G.Fc(), Gr.U(k), room, {==}, hf)), hrq, hsp1, At.ends(c2, own, es, k, v1, two, kl, hk, hown1, hoff1))))

def yes(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +lane: Nat, +q: Nat, +w: Nt.Wd, +g: U32, +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), +nu: At.Counts(m, b, J.Count(own, es, xs)), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hw: Lr.Is(n, w, l, h), +hho: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w), +fg: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, +qq: {Nr.Notes(g, Gr.U(J.Count(own, es, xs)), l, T.D(vs, G.Watch()), T.D(vs, G.Mode())) == True{} : Bool}) -> Held(True{}, own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs):
  (+k, ((+hr, (+ho, (+he, ((+sp, (+hf, _)), _)))), (_, (_, (_, (_, (+hsp, _))))))) = tr
  +c = J.Count(own, es, xs)
  +p = {Ls.At(Nl.Spot(b, c)) : U32}
  +hc = {Nl.below(c, K.p2.fst(Gc.Le(c, 24n), Gc.Le(J.Offered(own, es), 8n), rm), Nl.free(g, Gr.U(c), l, T.D(vs, G.Watch()), T.D(vs, G.Mode()), qq)) : Gc.Le(1n+c, 24n)}
  +t1 = {Nd.slots(v, b, c, q, hc, le, fq, pg, l, h) : St.There(Nd.Cs(b, c, l, h), v)}
  +i2 = K.p2.fst(W.In(v, 1, U32.add(p, 1)), St.There([St.Store{1, p, l}], v), t1)
  +i1 = K.p2.fst(W.In(v, 1, p), Unit, K.p2.snd(W.In(v, 1, U32.add(p, 1)), St.There([St.Store{1, p, l}], v), t1))
  +v1 = St.After(Nd.Cs(b, c, l, h), v)
  +zs = {Nd.Zs(c, p) : Le.Sets()}
  +v2 = {Le.Puts(zs, vs) : List<&2, U32>}
  (v2, (v1, ((%Nd.known(vs, Gr.U(c), Gr.U(k), l, h, room, he, hf, hl, hh, ho) : {Me.Code.run(G.Note(), 0, 0, 0, _, v) == Some{Me.St{Me.With(U32, Le.Puts(zs, _), G.Again(), 0, 1), v1}} : R.End()};
          Nr.writes(Gr.U(c), Gr.U(k), l, h, T.D(vs, G.Watch()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), vs, v, g, Cd.Low8(Nat.add(960n, b)), Ls.At(Nat.add(960n, b)), p, room, fg, qq, Nl.base(n, v, start, lim, b, old, r, y, hsp), Nl.base.shr(b, q, fq, le), Nl.root(b, c), i1, i2)),
    ((zs, ({==}, ({==}, {==}))), (Le.knows(zs, vs, G.Again(), 0, room, {==}, h84), ((Nd.Cs(b, c, l, h), ({==}, (t1, (Inr{({==}, Inr{Inl{Oi.u32.inc_eq(p)}})}, (Inr{({==}, Inl{{==}})}, Unit{}))))),
      +js => idle => +qs => +j => later(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, room, rm, hl, hh, h84, lane, q, w, g, fine, of, fq, pg, le, hb, nu, tr, hw, hho, fg, qq, js, qs, idle, j)))))))

# Left out
# --------

def no(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +lane: Nat, +q: Nat, +w: Nt.Wd, +g: U32, +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), +nu: At.Counts(m, b, J.Count(own, es, xs)), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hw: Lr.Is(n, w, l, h), +hho: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w), +fg: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, +qq: {Nr.Notes(g, Gr.U(J.Count(own, es, xs)), l, T.D(vs, G.Watch()), T.D(vs, G.Mode())) == False{} : Bool}) -> Held(False{}, own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs):
  (+k, ((_, (+ho, (+he, ((_, (+hf, _)), _)))), _)) = tr
  +e = {Gr.U(J.Count(own, es, xs)) : U32}
  +us = {Nr.Vals(e, Gr.U(k), l, h, T.D(vs, G.Watch()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready())) : Le.Sets()}
  %Nd.known(vs, e, Gr.U(k), l, h, room, he, hf, hl, hh, ho) : J.Runs(G.Note(), _, v, _, v)
  T.go.no(Nr.Ask(), G.Root.put(G.V(G.Ent()), G.V(G.KL()), G.V(G.KH()), Ma.Let(G.Ent(), Ma.Add(G.V(G.Ent()), G.K(1)), G.Tops())), us, vs, Nil{}, v, Me.Bit(Nr.Notes(g, e, l, T.D(vs, G.Watch()), T.D(vs, G.Mode()))), room, {==}, Unit{},
    Nr.asked(e, Gr.U(k), l, h, T.D(vs, G.Watch()), T.D(vs, G.Mode()), T.D(vs, G.Aged()), T.D(vs, G.Ripe()), T.D(vs, G.Spec()), T.D(vs, G.Ready()), vs, v, g, fg), Wo.bit.no(Nr.Notes(g, e, l, T.D(vs, G.Watch()), T.D(vs, G.Mode())), qq))

# The law
# -------

def either(q0: Bool, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +lane: Nat, +q: Nat, +w: Nt.Wd, +g: U32, +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), +nu: At.Counts(m, b, J.Count(own, es, xs)), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hw: Lr.Is(n, w, l, h), +hho: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w), +fg: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, +qq: {Nr.Notes(g, Gr.U(J.Count(own, es, xs)), l, T.D(vs, G.Watch()), T.D(vs, G.Mode())) == q0 : Bool}) -> Sigma<Bool, a => Held(a, own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs)>:
  match q0:
    case True{}:
      (True{}, yes(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, room, rm, hl, hh, h84, lane, q, w, g, fine, of, fq, pg, le, hb, nu, tr, hw, hho, fg, qq))
    case False{}:
      (False{}, no(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, room, rm, hl, hh, h84, lane, q, w, g, fine, of, fq, pg, le, hb, nu, tr, hw, hho, fg, qq))

def cells(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y})) -> Lw.Words(m, n, ms, v, 1, 0n):
  (_, (_, (_, (_, (_, (_, (_, x))))))) = tr
  x

def flag(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +lane: Nat, +q: Nat, +w: Nt.Wd, +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), +nu: At.Counts(m, b, J.Count(own, es, xs)), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hw: Lr.Is(n, w, l, h), +hho: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w), fg: Fr.Flags.read(v, l)) -> Sigma<Bool, a => Held(a, own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs)>:
  (+g, +e) = fg
  either(Nr.Notes(g, Gr.U(J.Count(own, es, xs)), l, T.D(vs, G.Watch()), T.D(vs, G.Mode())), own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, room, rm, hl, hh, h84, lane, q, w, g, fine, of, fq, pg, le, hb, nu, tr, hw, hho, e, {==})

def opened(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +lane: Nat, st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, v), +tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), nu: Nw.Room.now(m, S.Space{start, lim, Nat.add(960n, b), old, r, y}, J.Count(own, es, xs)), fw: J.Frame.word(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, l, h)) -> Sigma<Bool, a => Held(a, own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs)>:
  (+fine, (+of, (+q, (+fq, (+pg, +le))))) = st
  (+w, (+hw, +hho)) = fw
  flag(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, room, rm, hl, hh, h84, lane, q, w, fine, of, fq, pg, le, Nl.start.of(lane, m, shown, notes, ss, start, lim, Nat.add(960n, b), old, r, y, v, (fine, (of, (q, (fq, (pg, le)))))), At.counts(m, start, lim, b, old, r, y, J.Count(own, es, xs), nu), tr, hw, hho,
    Fr.flags(n, ms, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, f, fs, l, h, v, q, fq, pg, (w, (hw, hho)), cells(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, tr)))

def Goal(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +lane: Nat, +base: Nat) -> Type:
  J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v) -> J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}) -> Nw.Room.now(m, S.Space{start, lim, base, old, r, y}, J.Count(own, es, xs)) -> J.Frame.word(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, f, fs, l, h) ->
    Sigma<Bool, a => Held(a, own, es, xs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, f, fs)>

def from(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +lane: Nat) -> Goal(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, f, fs, l, h, lane, Nat.add(960n, b)):
  st => +tr => nu => fw => opened(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, f, fs, l, h, room, rm, hl, hh, h84, lane, st, tr, nu, fw)

def moved(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +lane: Nat, +base: Nat, le: Gc.Le(960n, base)) -> Goal(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, f, fs, l, h, lane, base):
  %K.le.sub(960n, base, le) : Goal(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, f, fs, l, h, lane, _)
  from(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, Nat.sub(base, 960n), old, r, y, f, fs, l, h, room, rm, hl, hh, h84, lane)

def all(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +lane: Nat, +room: Le.Room(vs), +rm: J.Room(own, es, xs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), +st: J.Stands(lane, cs, s, v), tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s),
  nu: Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, xs)), fw: J.Frame.word(n, cs, s, f, fs, l, h)) -> Sigma<Bool, a => Held(a, own, es, xs, vs, v, n, ms, two, cs, s, f, fs)>:
  match cs s st tr nu fw:
    case S.Cells{+m, +shown, +notes, +ss} S.Space{+start, +lim, +base, +old, +r, +y} +st0 tr0 nu0 fw0:
      moved(own, es, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, f, fs, l, h, room, rm, hl, hh, h84, lane, base, K.le.trans(960n, U32.to_nat(1024), base, {==}, Nl.start.of(lane, m, shown, notes, ss, start, lim, base, old, r, y, v, st0)))(st0)(tr0)(nu0)(fw0)

# LEMMA. l, h: the frame of the jump
def held(+lane: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +long: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +rm: J.Room(own, es, xs), +st: J.Stands(lane, cs, s, v), tr: J.Tracks(own, es, xs, False{}, False{}, vs, v, n, ms, two, cs, s),
  nu: Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, xs)), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h84: S.Vars.has(vs, G.Again(), 0), fw: J.Frame.word(n, cs, s, f, fs, l, h)) -> Sigma<Bool, a => Held(a, own, es, xs, vs, v, n, ms, two, cs, s, f, fs)>:
  all(own, es, xs, vs, v, n, ms, two, cs, s, f, fs, l, h, lane, T.room(vs, long), rm, hl, hh, h84, st, tr, nu, fw)

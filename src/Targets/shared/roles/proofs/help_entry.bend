# roles: how a row starts, in a helper
# =====================================
#
# Fun.run of ../worker.bend writes the bottom frame, which is there already but in the first step, and goes to the commands. Loop holds then.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Sm
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/turn_spec.bend as Tn
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../names.bend as Nm
import ../codec.bend as Cd
import ../slots.bend as Ss
import ../commands.bend as Cm
import ../main.bend as Ma
import ../worker.bend as Wk
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_number.bend as Nu
import ./row_bytes.bend as Rb
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./mark.bend as Mk
import ./state.bend as Sa
import ./work_row_spec.bend as W
import ./commands_held.bend as Hd
import ./commands_evict.bend as Ev
import ./help_state.bend as Cs
import ./help_slot.bend as Sl2
import ./help_block.bend as Bk
import ./help_handle.bend as Hh
import ./help_known.bend as Kn
import ../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ../../../Pair/partner.bend as Pa
import ./slots_free.bend as Fe
import ./says_row.bend as Sr
import ./queue_spec.bend as Q
import ./queue_laws.bend as Ql
import ./commands_kids.bend as Kd
import ./help_read.bend as Rd
import ./help_loop.bend as Lo
import ./help_commands.bend as Co
import ./help_evict.bend as Et
import ./help_queue.bend as Hq
import ./names_spec.bend as Ns
import ./read_words.bend as Rw
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ./help_submit.bend as Hs
import ./help_end.bend as He
import ../block.bend as Bl
import ../message.bend as Msg
import ../collect.bend as Col
import ./call_spec.bend as C
import ./help_rows.bend as Hr
import ../../../../Compiler/Select/proofs/turn_begin.bend as Tb
import ../../../../Compiler/Runtime/proofs/gc_new.bend as Gn
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ./help_linked.bend as Hl

# The bottom frame
# ----------------

# the word i of a cell, when it is no tree of its own
def leaf.load(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Cs.Spots(), +old: Cs.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +zs: Gc.Tree, +w: Nt.Wd, +holds: Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, zs}, m, new, old, w), +i: Nat, +k: Nt.Wd, +at: {Hp.Tree.at(zs, i) == Some{Gc.Tree.leaf{k}} : Maybe<&2, Gc.Tree>}) ->
  {Nt.Mem.load(m, Hp.Eng.pages(g), w, i) == Some{k} : Maybe<&2, Nt.Wd>}:
  He.loaded.is(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), k, m, new, old, Ah.load(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.frame{}, False{}, zs, w, Sh.solid(Sm.Here{m, r, g, new, old}, Nt.Cell.frame{}, {==}, False{}, zs, w, holds), i, Gc.Tree.leaf{k}, at))

def Hdr() -> Nt.Wd:
  Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}

def bottom.one(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Cs.Spots(), +old: Cs.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +holds: Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Tn.Turn.frame()), +i: Nat, +k: Nt.Wd,
  +at: {Hp.Tree.at(Re.Pair.trees(Gc.Tree.leaf{Hdr()}, Gc.Tree.leaf{Nt.Wd.none{}}), i) == Some{Gc.Tree.leaf{k}} : Maybe<&2, Gc.Tree>}, +end: Nat, +ep: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(4n, end), +lt: Gc.Le(1n+i, 2n)) -> {Nt.Mem.get(m, Nat.add(i, 2n)) == k : Nt.Wd}:
  K.some.inj(Nt.Wd, Nt.Mem.get(m, Nat.add(i, 2n)), k, Equal.trans(Maybe<&2, Nt.Wd>, Some{Nt.Mem.get(m, Nat.add(i, 2n))}, Nt.Mem.load(m, Hp.Eng.pages(g), Tn.Turn.frame(), i), Some{k},
    Equal.sym(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, Hp.Eng.pages(g), Tn.Turn.frame(), i), Some{Nt.Mem.get(m, Nat.add(i, 2n))}, Gn.load.run(m, Hp.Eng.pages(g), end, Nt.Cell.frame{}, False{}, 2n, False{}, i, 2n, ep, lt, le)),
    leaf.load(y, fine, q, max, m, r, g, new, old, live, Re.Pair.trees(Gc.Tree.leaf{Hdr()}, Gc.Tree.leaf{Nt.Wd.none{}}), Tn.Turn.frame(), holds, i, k, at)))

# the memory after Fun.run
def Nm(+m: T.Mem()) -> T.Mem():
  Tb.Bottom.put(m)

def bottom.words(+m: T.Mem(), +e2: {Nt.Mem.get(m, 2n) == Hdr() : Nt.Wd}, +e3: {Nt.Mem.get(m, 3n) == Nt.Wd.none{} : Nt.Wd}) -> {Hp.Mem.words(2n, Nm(m), 2n) == Hp.Mem.words(2n, m, 2n) : T.Mem()}:
  Equal.trans(T.Mem(), Hp.Mem.words(2n, Nm(m), 2n), [Hdr(), Nt.Wd.none{}], Hp.Mem.words(2n, m, 2n), Hp.put.words([Hdr(), Nt.Wd.none{}], m, 2n),
    (%Equal.sym(Nt.Wd, Nt.Mem.get(m, 2n), Hdr(), e2) : {[Hdr(), Nt.Wd.none{}] == [_, Nt.Mem.get(m, 3n)] : T.Mem()}; %Equal.sym(Nt.Wd, Nt.Mem.get(m, 3n), Nt.Wd.none{}, e3) : {[Hdr(), Nt.Wd.none{}] == [Hdr(), _] : T.Mem()}; {==}))

# FACT: when the frame was there, all words hold what they held
def bottom.keeps(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Cs.Spots(), +old: Cs.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +holds: Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Tn.Turn.frame()), +end: Nat, +ep: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(4n, end)) ->
  Ah.Keeps(m, new, old, Nm(m), new, old):
  +low = {Tb.low.of(y, fine) : Gc.And(Gc.Le(4n, Rt.Layout.start(y)), Gc.Le(4n, Rt.Layout.old(y)))}
  +past = {Tb.past.of(y, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live), L.fst(Gc.Le(4n, Rt.Layout.start(y)), Gc.Le(4n, Rt.Layout.old(y)), low), L.snd(Gc.Le(4n, Rt.Layout.start(y)), Gc.Le(4n, Rt.Layout.old(y)), low)) : Tb.Past(new, old)}
  +stay = {Tb.stay.of(new, old, m, past) : Gc.And(Hp.Spots.same(new, m, Nm(m)), Hp.Spots.same(old, m, Nm(m)))}
  +e2 = {bottom.one(y, fine, q, max, m, r, g, new, old, live, holds, 0n, Hdr(), {==}, end, ep, le, {==}) : {Nt.Mem.get(m, 2n) == Hdr() : Nt.Wd}}
  +e3 = {bottom.one(y, fine, q, max, m, r, g, new, old, live, holds, 1n, Nt.Wd.none{}, {==}, end, ep, le, {==}) : {Nt.Mem.get(m, 3n) == Nt.Wd.none{} : Nt.Wd}}
  ((L.fst(Hp.Spots.same(new, m, Nm(m)), Hp.Spots.same(old, m, Nm(m)), stay), (L.snd(Hp.Spots.same(new, m, Nm(m)), Hp.Spots.same(old, m, Nm(m)), stay), ((Nil{}, {==}), ((Nil{}, {==}), bottom.words(m, e2, e3))))), Inl{Tb.bottom.flat(m)})

# a word past it stays
def past.get(+m: T.Mem(), +i: Nat, +n2: {Nat.is_eq(2n, i) == False{} : Bool}, +n3: {Nat.is_eq(3n, i) == False{} : Bool}) -> {Nt.Mem.get(Nm(m), i) == Nt.Mem.get(m, i) : Nt.Wd}:
  +m1 = {Nt.Wds.set(m, 2n, Hdr()) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Nm(m), i), Nt.Mem.get(m1, i), Nt.Mem.get(m, i), Me.get.other(m1, 3n, i, Nt.Wd.none{}, n3), Me.get.other(m, 2n, i, Hdr(), n2))

def past.words(+m: T.Mem(), +k: Nat, +e: Nat, +le: Gc.Le(4n, e)) -> {Hp.Mem.words(k, Nm(m), e) == Hp.Mem.words(k, m, e) : T.Mem()}:
  +m1 = {Nt.Wds.set(m, 2n, Hdr()) : T.Mem()}
  Equal.trans(T.Mem(), Hp.Mem.words(k, Nm(m), e), Hp.Mem.words(k, m1, e), Hp.Mem.words(k, m, e), Ev.words.set(k, m1, 3n, Nt.Wd.none{}, e, le), Ev.words.set(k, m, 2n, Hdr(), e, K.le.trans(3n, 4n, e, {==}, le)))

# The first Loop
# --------------

def at.self(g: Gc.Regs) -> {Hp.Regs.at(g, Gc.Regs.hp(g)) == g : Gc.Regs}:
  match g:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def P0(+m: T.Mem(), +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>) -> Lo.Par:
  Lo.P{Nt.Mem.get(m, Wk.Made.at()), run, c}

def D1(+g: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots()) -> Lo.Dyn:
  Lo.D{g, Gc.Regs.hp(g), Nm(m), new, old, ss, xs}

# FACT
def first(+s: Lo.Sta, +g: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +fine: Lo.Fine(s, g), +live: Hp.Live(Lo.S.y(s), Lo.S.l(s), Lo.S.max(s), g, Lo.S.g(s), new, old),
  +flats: Ah.Flats(m, Lo.S.max(s)), +row: By.words(Lo.S.all(s), m, Lo.S.e(s)), +le: Gc.Le(4n, Lo.S.e(s)), +tb: H.Table(ss, xs, Nm(m), new, old, Lo.S.a(s), Lo.S.c(s)), +has: H.Worker.has(t, Lo.S.cs(s), run, Nil{}, qs, ss, m), +talk: Sa.Work.talk(t), +next: Ah.Holds(Sa.Stop.tree(Lo.S.b(s), c), Nm(m), new, old, Mk.Regs.next(g))) ->
  Lo.Loop(s, P0(m, run, c), D1(g, m, new, old, ss, xs), t, run, c, qs):
  +n = {Nm(m) : T.Mem()}
  +j = Nt.Byte.words(By.len(Lo.S.all(s)))
  ((fine, ((K.le.refl(Gc.Regs.hp(g)), (%Equal.sym(Gc.Regs, Hp.Regs.at(g, Gc.Regs.hp(g)), g, at.self(g)) : Hp.Live(Lo.S.y(s), Lo.S.l(s), Lo.S.max(s), _, Lo.S.g(s), new, old); live)),
      (Hd.evens.refl(Lo.S.k(s), ss), (Ah.flats.move(m, n, Lo.S.max(s), Tb.bottom.flat(m), flats), (tb, (Equal.trans(T.Mem(), Hp.Mem.words(j, n, Lo.S.e(s)), Hp.Mem.words(j, m, Lo.S.e(s)), Nt.Bytes.words(Lo.S.all(s)), past.words(m, j, Lo.S.e(s), le), row), (Ah.keeps.refl(n, new, old), Hd.lows.refl(Lo.S.a(s), n)))))))),
    (He.words.has(t, Lo.S.cs(s), run, qs, ss, m, n, past.get(m, 32n, {==}, {==}), past.get(m, 33n, {==}, {==}), past.get(m, 36n, {==}, {==}), past.get(m, 37n, {==}, {==}), has), ((talk, (past.get(m, 38n, {==}, {==}), Inl{({==}, {==})})), (Tb.bottom.holds(m, new, old), next))))

# The run
# -------

def D.goes(+s: Lo.Sta, +q: Nat, +g: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots()) -> {Lo.Run(s, q, 0n, D1(g, m, new, old, ss, xs)) == Gc.Fn.run(q, Nt.Fn.rt{Wk.Code.commands(Lo.S.b(s))}, [Nt.Wd.adr{Lo.S.e(s)}, Nt.Wd.num{0n}], R.St(Nm(m), g, Lo.S.g(s)), Lo.S.gs(s)) : Nt.Res}:
  %Equal.sym(Gc.Regs, Hp.Regs.at(g, Gc.Regs.hp(g)), g, at.self(g)) : {Gc.Fn.run(q, Nt.Fn.rt{Wk.Code.commands(Lo.S.b(s))}, [Nt.Wd.adr{Lo.S.e(s)}, Nt.Wd.num{0n}], R.St(Nm(m), _, Lo.S.g(s)), Lo.S.gs(s)) == Gc.Fn.run(q, Nt.Fn.rt{Wk.Code.commands(Lo.S.b(s))}, [Nt.Wd.adr{Lo.S.e(s)}, Nt.Wd.num{0n}], R.St(Nm(m), g, Lo.S.g(s)), Lo.S.gs(s)) : Nt.Res}
  {==}

# FACT: the run comes to the commands
def enters(+s: Lo.Sta, +q: Nat, +g: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +n: Nat, +found: {Nt.Fun.find(Lo.S.gs(s), Nt.Fn.rt{Rt.Rt.run()}) == Some{Wk.Fun.run(Lo.S.b(s))} : Maybe<&2, Nt.Fun>}, +ep: {Lo.S.end(s) == Nat.mul(Hp.Eng.pages(Lo.S.g(s)), Nt.Page.words()) : Nat}, +le: Gc.Le(4n, Lo.S.end(s))) ->
  {Gc.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{Lo.S.e(s)}, Nt.Wd.num{n}], R.St(m, g, Lo.S.g(s)), Lo.S.gs(s)) == Lo.Run(s, q, 0n, D1(g, m, new, old, ss, xs)) : Nt.Res}:
  +z = {Lo.Run(s, q, 0n, D1(g, m, new, old, ss, xs)) : Nt.Res}
  +e = Lo.S.g(s)
  +m1 = {Nt.Wds.set(m, 2n, Hdr()) : T.Mem()}
  Do.fun.run(Wk.Fun.run(Lo.S.b(s)), q, [Nt.Wd.adr{Lo.S.e(s)}, Nt.Wd.num{n}], R.St(m, g, e), Lo.S.gs(s), z, found, {==},
    (2n, (Hdr(), (R.St(m1, g, e), ({==}, ({==}, (O.store(m, g, e, Lo.S.end(s), 2n, Hdr(), ep, K.le.trans(3n, 4n, Lo.S.end(s), {==}, le), {==}),
      (3n, (Nt.Wd.none{}, (R.St(Nm(m), g, e), ({==}, ({==}, (O.store(m1, g, e, Lo.S.end(s), 3n, Nt.Wd.none{}, ep, le, {==}),
        ([Nt.Wd.adr{Lo.S.e(s)}, Nt.Wd.num{0n}], ({==}, Equal.sym(Nt.Res, z, Gc.Fn.run(q, Nt.Fn.rt{Wk.Code.commands(Lo.S.b(s))}, [Nt.Wd.adr{Lo.S.e(s)}, Nt.Wd.num{0n}], R.St(Nm(m), g, e), Lo.S.gs(s)), D.goes(s, q, g, m, new, old, ss, xs)))))))))))))))))

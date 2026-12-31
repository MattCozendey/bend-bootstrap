# roles: from the bytes of the row to Rt.run in a main
# =====================================================
#
# What Main.enter.law of steps.bend says, for the first row and for each row after an offer, a wait or a request. Between two steps of a main
# (Sa.Main.rests) its low words and its slots say what it does. Rt.alloc keeps these, and so do the bytes of the row (LEMMA put). Kept is what
# all heaps after that have, whatever the main waits for.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/rel_pure.bend as Rp
import ../../../../Compiler/Select/proofs/run_start.bend as Rs
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../target.bend as T
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Tus
import ../block.bend as Bl
import ../codec.bend as Cd
import ../collect.bend as Co
import ../commands.bend as Cm2
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ../slots.bend as Sl
import ./alloc_any.bend as Aa
import ./asks_role.bend as Ar
import ./collect_bottom.bend as Cb
import ./collect_here.bend as Chr
import ./collect_keeps.bend as Ck
import ./collect_main.bend as Cmn
import ./collect_role.bend as Cl
import ./collect_room.bend as Cm
import ./collect_run.bend as Cr
import ./collect_start.bend as Cs
import ./collect_talk.bend as Ck2
import ./commands_held.bend as Ch
import ./enter_ends.bend as Ee
import ./enter_first.bend as Ei
import ./enter_funs.bend as Eu
import ./enter_helper.bend as Eh
import ./enter_low.bend as El
import ./enter_way.bend as Ew
import ./enter_work.bend as Ek
import ./main_end_spec.bend as Wm
import ./main_row_spec.bend as Ms
import ./main_run.bend as Mr
import ./mark.bend as Mk
import ./role_fine.bend as Rf
import ./slots_table.bend as St
import ./state.bend as Sa
import ./steps.bend as Sp
import ./talk_held.bend as Th

def Ws() -> Data:
  List<&2, Nt.Wd>

# What stays
# ----------

def Low.to(+m0: Ws(), h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, _, _, _, _}:
      El.Low(m0, m)

# the slots stand for ss, Reg.next holds the tree z, and the low words are those of m0
def Kept(+x: Ss.Fix, +s: Sl.Slots, +ss: Th.Seens(), +z: Gc.Tree, +m0: Ws(), +h: Ss.Here) -> Data:
  Gc.And(Sa.Table.at(s, ss, h), Gc.And(Sa.Spans.at(h), Gc.And(Ss.Here.live(x, h), Gc.And(Sa.Next.holds(h, z), Low.to(m0, h)))))

# LEMMA: also with the bytes of the row
def put(+y: Rt.Layout, +x: Ss.Fix, +s: Sl.Slots, +ss: Th.Seens(), +z: Gc.Tree, +m0: Ws(), +laid: El.Laid(y, s), h: Ss.Here, +a: Nat, +bs: T.Bytes(), +sp: Ew.Space(y, h, a, By.len(bs)), own: Kept(x, s, ss, z, m0, h)) -> Kept(x, s, ss, z, m0, Ew.Here.row(h, a, bs)):
  match h sp own:
    case Ss.Here{+m, +r, +g, +new, +old} +sp Tuple{table, Tuple{spans, Tuple{live, Tuple{next, low}}}}:
      +i = {Ss.Here{m, r, g, new, old} : Ss.Here}
      +st = Rt.Layout.start(y)
      +n = Nt.Mem.put(Nt.Bytes.words(bs), m, a)
      +at = {El.space.start(y, i, a, By.len(bs), sp) : Gc.And(Gc.Le(4n, a), Gc.Le(st, a))}
      +sa = {L.snd(Gc.Le(4n, a), Gc.Le(st, a), at) : Gc.Le(st, a)}
      +k = {Ew.row.kept(y, i, a, bs, Mr.Lw{0n, st}, sp, (%Equal.sym(Nat, Nat.add(st, 0n), st, K.add.zero(st)) : Gc.Le(_, a); sa)) : Mr.Kept(i, Ss.Here{n, r, g, new, old}, Mr.Lw{0n, st})}
      +keeps = {L.fst(Ah.Keeps(m, new, old, n, new, old), Ch.First(st, m, n), k) : Ah.Keeps(m, new, old, n, new, old)}
      (El.table.row(y, s, ss, m, r, g, new, old, n, laid, keeps, L.snd(Ah.Keeps(m, new, old, n, new, old), Ch.First(st, m, n), k), table), (El.spans.row(m, r, g, new, old, n, spans),
        (El.live.row(x, m, r, g, new, old, Nt.Bytes.words(bs), a, L.fst(Gc.Le(4n, a), Gc.Le(st, a), at), live), (Ah.keep(z, m, new, old, n, new, old, keeps, Mk.Regs.next(r), next),
          Equal.trans(Ws(), Hp.Mem.words(38n, n, 2n), Hp.Mem.words(38n, m, 2n), Hp.Mem.words(38n, m0, 2n), El.low.row(y, i, a, bs, sp, K.le.trans(40n, st, a, El.laid.start(y, s, laid), sa)), low)))))

# What Rt.alloc gives
# -------------------

# nothing moved
def free(+z: Rt.Layout, +fine: Gc.Layout.fine(z), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +s: Sl.Slots, +ss: Th.Seens(), +tr: Gc.Tree, +m0: Ws(), +laid: El.Laid(z, s), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(),
  own: Kept(Ek.Fix(z, max, st, ps), s, ss, tr, m0, Ss.Here{m, r, g, new, old}), +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat, +k: Nat, +res: Nt.Res, h: Cs.Free(z, m, r, g, new, old, By.len(bs), res)) -> Ew.Got(z, bs, e => Kept(Ek.Fix(z, max, st, ps), s, ss, tr, m0, e), k, n, res):
  (table, (spans, ((+live, flats), (next, low)))) = own
  (run1, (+fit, (+le, (an, (ao, behind))))) = h
  +w = Nt.Byte.words(By.len(bs))
  +a = Gc.Regs.hp(r)
  +r2 = Hp.Regs.at(r, Nat.add(w, a))
  +ok = {Gr.live.engine(z, Gc.Lim.none{}, max, r, g, new, old, live) : En.Engine(g)}
  +pg = {Ee.live.pages(z, Gc.Lim.none{}, max, r, g, new, old, live) : {Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
  +em = {Ee.live.max(z, Gc.Lim.none{}, max, r, g, new, old, live) : {Hp.Eng.max(g) == max : Nat}}
  +pg2 = {Equal.trans(Nat, Gc.Regs.end(r2), Gc.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), Ek.at.end(r, Nat.add(w, a)), pg) : {Gc.Regs.end(r2) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
  +i = {Ss.Here{m, r2, g, new, old} : Ss.Here}
  +sp = {Ee.space(z, fine, By.len(bs), some, a, m, r2, g, new, old, pg2, ok, an, ao, (%Equal.sym(Nat, Gc.Regs.end(r2), Gc.Regs.end(r), Ek.at.end(r, Nat.add(w, a))) : Gc.Le(Nat.add(w, a), _); le), behind) : Ew.Space(z, i, a, By.len(bs))}
  Inr{Inr{(i, (a, (run1, (sp, put(z, Ek.Fix(z, max, st, ps), s, ss, tr, m0, laid, i, a, bs, sp,
    (table, (Ek.spans.to(r2, m, g, new, old, Ek.at.spans(r, Nat.add(w, a), Ek.spans.from(r, m, g, new, old, spans))), ((Ee.live.at(z, max, m, r2, g, new, old, fit, pg2, ok, em), flats),
      ((%Ek.at.next(r, Nat.add(w, a)) : Ah.Holds(tr, m, new, old, _); next), low))))))))) }}

# after a collection
def moved(+z: Rt.Layout, +fine: Gc.Layout.fine(z), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +s: Sl.Slots, +ss: Th.Seens(), +tr: Gc.Tree, +m0: Ws(), +laid: El.Laid(z, s), +g0: Hp.Eng, +em: {Hp.Eng.max(g0) == max : Nat},
  +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat, +k: Nat, +res: Nt.Res, h: Ck2.RowEnds(z, s, m0, g0, tr, ss, By.len(bs), res)) -> Ew.Got(z, bs, e => Kept(Ek.Fix(z, max, st, ps), s, ss, tr, m0, e), k, n, res):
  match h:
    case Inl{Tuple{+w, Tuple{e, _}}}:
      Inl{(w, e)}
    case Inr{Tuple{+a, Tuple{+m, Tuple{+r, Tuple{+g, Tuple{run1, Tuple{+cells, Tuple{+sl, Tuple{+fit, Tuple{+pg, Tuple{+ok, Tuple{gr, Tuple{spans, Tuple{flats, Tuple{next, Tuple{table, Tuple{lows, Tuple{+le, Tuple{ao, behind}}}}}}}}}}}}}}}}}}}:
      +i = {Ss.Here{m, r, g, Nil{}, cells} : Ss.Here}
      +sp = {Ee.space(z, fine, By.len(bs), some, a, m, r, g, Nil{}, cells, pg, ok, Unit{}, ao, le, behind) : Ew.Space(z, i, a, By.len(bs))}
      Inr{Inr{(i, (a, (run1, (sp, put(z, Ek.Fix(z, max, st, ps), s, ss, tr, m0, laid, i, a, bs, sp,
        ((sl, table), (Ek.spans.to(r, m, g, Nil{}, cells, spans), ((Ee.live.at(z, max, m, r, g, Nil{}, cells, fit, pg, ok, Equal.trans(Nat, Hp.Eng.max(g), Hp.Eng.max(g0), max, Ek.grown.max(g0, g, gr), em)), (%em : Ah.Flats(m, _); flats)),
          ((%Ek.next.same(r) : Ah.Holds(tr, m, Nil{}, cells, _); next), Ek.low.of(z, s, m0, m, laid, lows)))))))))) }}

# the functions of a main: y is the layout of the target, b the number of its first function
def Has(+y: Rt.Layout, +b: Nat, +fs: Cr.Fs()) -> Data:
  Gc.And(Gc.Funs.in(Cmn.Funs(b, y, Tu.pays()), fs), {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(Ma.Code.collect(b))}) == Some{Co.Fun.alloc(Ma.Code.collect(b), Sl.Slots.of(y), Sl.Layout.role(y))} : Maybe<&2, Nt.Fun>})

# a row that is too long
def big.collect(+q: Nat, +b0: Nat, +y: Rt.Layout, +fs: Cr.Fs(), +other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, Sl.Slots.of(y), Sl.Layout.role(y))} : Maybe<&2, Nt.Fun>}, +b: Nat, +big: Gc.Le(1n+Rt.Layout.input(Sl.Layout.role(y)), b), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng) ->
  {Cs.Collect(1n+q, b0, b, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, Cr.St(m, r, g)} : Nt.Res}:
  D.fun.run(Co.Fun.alloc(b0, Sl.Slots.of(y), Sl.Layout.role(y)), q, [Nt.Wd.num{b}], Cr.St(m, r, g), fs, Nt.Res.ret{Nt.Wd.none{}, Cr.St(m, r, g)}, other, {==},
    Inl{(O.less.yes(Rt.Layout.input(Sl.Layout.role(y)), b, big), (Nt.Wd.none{}, ({==}, {==})))})

def big.run(+q: Nat, +b0: Nat, +y: Rt.Layout, +fs: Cr.Fs(), +found: Cs.Found(fs, b0, Sl.Layout.role(y)), +other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, Sl.Slots.of(y), Sl.Layout.role(y))} : Maybe<&2, Nt.Fun>}, +b: Nat, +big: Gc.Le(1n+Rt.Layout.input(Sl.Layout.role(y)), b), +m: Ws(), r: Gc.Regs, +g: Hp.Eng,
  at: Gc.Le(Rt.Layout.start(Sl.Layout.role(y)), Gc.Regs.hp(r))) -> {Cs.Alloc(2n+q, b, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, Cr.St(m, r, g)} : Nt.Res}:
  match r at:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} +at:
      +z = Sl.Layout.role(y)
      +r1 = {Gc.Regs{hp, lim, from, to, top, full, end, next} : Gc.Regs}
      Equal.trans(Nt.Res, Cs.Alloc(2n+q, b, m, r1, g, fs), Cs.Collect(1n+q, b0, b, m, r1, g, fs), Nt.Res.ret{Nt.Wd.none{}, Cr.St(m, r1, g)},
        D.fun.run(Co.Fun.start(b0, z), 1n+q, [Nt.Wd.num{b}], Cr.St(m, r1, g), fs, Cs.Collect(1n+q, b0, b, m, r1, g, fs), found, {==},
          Inr{(O.lt.no(hp, Rt.Layout.start(z), at), Inl{(O.less.yes(Rt.Layout.input(z), b, big), ([Nt.Wd.num{b}], ({==}, {==})))})}),
        big.collect(q, b0, y, fs, other, b, big, m, r1, g))

def fit.start(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +r: Gc.Regs, +new: Ch.Spots(), +old: Ch.Spots(), fit: Gc.Regs.fit(y, r, new, old)) -> Gc.Le(Rt.Layout.start(y), Gc.Regs.hp(r)):
  Cl.hp.start(y, r, new, old, fit)

# Between two steps
# -----------------

def ran.got(+z: Rt.Layout, +fine: Gc.Layout.fine(z), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +s: Sl.Slots, +ss: Th.Seens(), +tr: Gc.Tree, +laid: El.Laid(z, s), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +em: {Hp.Eng.max(g) == max : Nat},
  own: Kept(Ek.Fix(z, max, st, ps), s, ss, tr, m, Ss.Here{m, r, g, new, old}), +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat, +k: Nat, +res: Nt.Res, h: Aa.Ran(z, s, m, r, g, new, old, tr, ss, By.len(bs), n, k, res)) -> Ew.Got(z, bs, e => Kept(Ek.Fix(z, max, st, ps), s, ss, tr, m, e), 6n+k, n, res):
  match h:
    case Inl{more}:
      Inr{Inl{more}}
    case Inr{Inl{one}}:
      free(z, fine, max, st, ps, s, ss, tr, m, laid, m, r, g, new, old, own, bs, some, n, 6n+k, res, one)
    case Inr{Inr{ends}}:
      moved(z, fine, max, st, ps, s, ss, tr, m, laid, g, em, bs, some, n, 6n+k, res, ends)

def small.two(+y: Rt.Layout, +fits: Eh.Fits(y), +fine: Gc.Layout.fine(Sl.Layout.role(y)), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +has: Has(y, b, gs), +ss: Th.Seens(), +tr: Gc.Tree, +pure: Ak.Pure(tr), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(),
  own: Kept(Ek.Fix(Sl.Layout.role(y), max, st, ps), Sl.Slots.of(y), ss, tr, m, Ss.Here{m, r, g, new, old}), +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +le: Gc.Le(By.len(bs), Rt.Layout.input(Sl.Layout.role(y))), +n: Nat) ->
  Ew.Got(Sl.Layout.role(y), bs, e => Kept(Ek.Fix(Sl.Layout.role(y), max, st, ps), Sl.Slots.of(y), ss, tr, m, e), 6n+Eh.Enough(max), 1n+n, Cs.Alloc(1n+n, By.len(bs), m, r, g, gs)):
  match fits has own:
    case Tuple{+laid, Tuple{+four, _}} Tuple{+linked, +other} Tuple{Tuple{+sl, +table}, Tuple{+spans, Tuple{Tuple{+live, +flats}, Tuple{+next, +low}}}}:
      +z = Sl.Layout.role(y)
      +s = Sl.Slots.of(y)
      +c = By.len(bs)
      +b0 = Ma.Code.collect(b)
      +fit = {Ee.live.fit(z, Gc.Lim.none{}, max, r, g, new, old, live) : Gc.Regs.fit(z, r, new, old)}
      +pg = {Ee.live.pages(z, Gc.Lim.none{}, max, r, g, new, old, live) : {Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
      +em = {Ee.live.max(z, Gc.Lim.none{}, max, r, g, new, old, live) : {Hp.Eng.max(g) == max : Nat}}
      +ok = {Gr.live.engine(z, Gc.Lim.none{}, max, r, g, new, old, live) : En.Engine(g)}
      +sp = {Ek.spans.from(r, m, g, new, old, spans) : Ck.Spans(r)}
      +k = Eh.Enough(max)
      ran.got(z, fine, max, st, ps, s, ss, tr, Eh.laid.low(y, laid), m, r, g, new, old, em, ((sl, table), (spans, ((live, flats), (next, low)))), bs, some, 1n+n, k, Cs.Alloc(1n+n, c, m, r, g, gs),
        Aa.alloc(z, s, k, gs, Cmn.core(b, y, Tu.pays(), gs, linked), b0, other, m, r, g, new, old, tr, ss, sl, c, (le, (some, four)), (fine, (fit, (pg, (ok, Eh.much(g, max, em))))), sp, pure, (%Equal.sym(Nat, Hp.Eng.max(g), max, em) : Ah.Flats(m, _); flats),
          (%Equal.sym(Nt.Wd, Gc.Regs.next(r), Mk.Regs.next(r), Ek.next.same(r)) : Ah.Holds(tr, m, new, old, _); next), table, Cm.room(y, laid, 0n, {==}), n,
          Cs.either.run(n, b0, z, fine, gs, Cmn.start(b, y, Tu.pays(), gs, linked), c, le, Gb.alloc.ask(z, fine, c, le), m, r, g, sp, En.cap.of(g, Gc.Regs.end(r), ok, pg), Cs.around.of(z, fine, r, new, old, fit))))

def any.two(+y: Rt.Layout, +fits: Eh.Fits(y), +fine: Gc.Layout.fine(Sl.Layout.role(y)), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +has: Has(y, b, gs), +ss: Th.Seens(), +tr: Gc.Tree, +pure: Ak.Pure(tr), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(),
  own: Kept(Ek.Fix(Sl.Layout.role(y), max, st, ps), Sl.Slots.of(y), ss, tr, m, Ss.Here{m, r, g, new, old}), +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat, o: Gc.Alt(Gc.Le(By.len(bs), Rt.Layout.input(Sl.Layout.role(y))), Gc.Le(1n+Rt.Layout.input(Sl.Layout.role(y)), By.len(bs)))) ->
  Ew.Got(Sl.Layout.role(y), bs, e => Kept(Ek.Fix(Sl.Layout.role(y), max, st, ps), Sl.Slots.of(y), ss, tr, m, e), 6n+Eh.Enough(max), 2n+n, Cs.Alloc(2n+n, By.len(bs), m, r, g, gs)):
  match has own o:
    case +has own Inl{+le}:
      small.two(y, fits, fine, max, st, ps, gs, b, has, ss, tr, pure, m, r, g, new, old, own, bs, some, le, 1n+n)
    case Tuple{+linked, +other} Tuple{_, Tuple{_, Tuple{Tuple{+live, _}, _}}} Inr{+big}:
      Inl{(Cr.St(m, r, g), big.run(n, Ma.Code.collect(b), y, gs, Cmn.start(b, y, Tu.pays(), gs, linked), other, By.len(bs), big, m, r, g, Cl.hp.start(Sl.Layout.role(y), r, new, old, Ee.live.fit(Sl.Layout.role(y), Gc.Lim.none{}, max, r, g, new, old, live))))}

def Here.words(h: Ss.Here) -> Ws():
  match h:
    case Ss.Here{m, _, _, _, _}:
      m

# LEMMA
def between(+y: Rt.Layout, +fits: Eh.Fits(y), +fine: Gc.Layout.fine(Sl.Layout.role(y)), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +has: Has(y, b, gs), +ss: Th.Seens(), +tr: Gc.Tree, +pure: Ak.Pure(tr), h: Ss.Here,
  +own: Kept(Ek.Fix(Sl.Layout.role(y), max, st, ps), Sl.Slots.of(y), ss, tr, Here.words(h), h), +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat) ->
  Ew.Got(Sl.Layout.role(y), bs, e => Kept(Ek.Fix(Sl.Layout.role(y), max, st, ps), Sl.Slots.of(y), ss, tr, Here.words(h), e), 6n+Eh.Enough(max), n, Ew.Alloc(gs, n, bs, Ss.Here.state(h))):
  match h own:
    case Ss.Here{+m, +r, +g, +new, +old} +own:
      +z = Sl.Layout.role(y)
      Eh.from.two(n, z, bs, e => Kept(Ek.Fix(z, max, st, ps), Sl.Slots.of(y), ss, tr, m, e), Eh.Enough(max), Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{By.len(bs)}], Cr.St(m, r, g), gs,
        +i => any.two(y, fits, fine, max, st, ps, gs, b, has, ss, tr, pure, m, r, g, new, old, own, bs, some, i, M.le.or(By.len(bs), Rt.Layout.input(z))))

# The first row
# -------------

def First.mem() -> Ws():
  Nt.Wds.set(Nil{}, Sl.Used.at(), Nt.Wd.num{0n})

# no cell is there, and no slot is used
def New(+y: Rt.Layout, +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +h: Ss.Here) -> Data:
  Kept(Ek.Fix(Sl.Layout.role(y), max, st, ps), Sl.Slots.of(y), Nil{}, Gc.Tree.leaf{Nt.Wd.nil{}}, First.mem(), h)

def late.got(+z: Rt.Layout, +fine: Gc.Layout.fine(z), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +s: Sl.Slots, +ss: Th.Seens(), +tr: Gc.Tree, +laid: El.Laid(z, s), +m: Ws(), +g: Hp.Eng, +em: {Hp.Eng.max(g) == max : Nat},
  +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat, +k: Nat, +res: Nt.Res, h: Aa.Late(z, s, m, g, tr, ss, By.len(bs), n, k, res)) -> Ew.Got(z, bs, e => Kept(Ek.Fix(z, max, st, ps), s, ss, tr, m, e), 6n+k, 1n+n, res):
  match h:
    case Inl{more}:
      Inr{Inl{more}}
    case Inr{ends}:
      moved(z, fine, max, st, ps, s, ss, tr, m, laid, g, em, bs, some, 1n+n, 6n+k, res, ends)

def first.two(+y: Rt.Layout, +fits: Eh.Fits(y), +fine: Gc.Layout.fine(Sl.Layout.role(y)), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +has: Has(y, b, gs), +oks: List<&2, Bool>, +le: Gc.Le(Rt.Layout.pages(y), max), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())),
  +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat, o: Gc.Alt(Gc.Le(By.len(bs), Rt.Layout.input(Sl.Layout.role(y))), Gc.Le(1n+Rt.Layout.input(Sl.Layout.role(y)), By.len(bs)))) ->
  Ew.Got(Sl.Layout.role(y), bs, e => New(y, max, st, ps, e), 6n+Eh.Enough(max), 2n+n, Cs.Collect(1n+n, Ma.Code.collect(b), By.len(bs), First.mem(), Cm.First.regs(y), Ei.Eng(y, max, oks), gs)):
  match fits has o:
    case Tuple{+laid, Tuple{+four, _}} Tuple{+linked, +other} Inl{+small}:
      +z = Sl.Layout.role(y)
      +s = Sl.Slots.of(y)
      +m = First.mem()
      +g = Ei.Eng(y, max, oks)
      +k = Eh.Enough(max)
      +b0 = Ma.Code.collect(b)
      +both = {Cm.first.heap(y, laid, fine, max, oks, le, most, k, Eh.much(g, max, {==})) : Gc.And(Ck.Heap(z, Cm.First.regs(y), g, Nil{}, Nil{}, k), Ck.Spans(Cm.First.regs(y)))}
      +flats = {Ah.flats.move(Nil{}, m, max, {==}, Rs.start.flats(z, fine, max, Eh.pages.role(y, max, laid, le))) : Ah.Flats(m, max)}
      late.got(z, fine, max, st, ps, s, Nil{}, Gc.Tree.leaf{Nt.Wd.nil{}}, Eh.laid.low(y, laid), m, g, {==}, bs, some, 1n+n, k, Cs.Collect(1n+n, b0, By.len(bs), m, Cm.First.regs(y), g, gs),
        Aa.collect(z, s, k, gs, Cmn.core(b, y, Tu.pays(), gs, linked), b0, other, m, Cm.First.regs(y), g, Nil{}, Nil{}, Gc.Tree.leaf{Nt.Wd.nil{}}, Nil{}, Nil{}, By.len(bs), (small, (some, four)), L.fst(Ck.Heap(z, Cm.First.regs(y), g, Nil{}, Nil{}, k), Ck.Spans(Cm.First.regs(y)), both),
          L.snd(Ck.Heap(z, Cm.First.regs(y), g, Nil{}, Nil{}, k), Ck.Spans(Cm.First.regs(y)), both), {==}, flats, Inl{({==}, {==})}, (({==}, (K.le.of_zero(Sl.Slots.most(s)), Unit{})), (Unit{}, Unit{})), Cm.room(y, laid, 0n, {==}), 1n+n))
    case _ Tuple{_, +other} Inr{+big}:
      Inl{(Cr.St(First.mem(), Cm.First.regs(y), Ei.Eng(y, max, oks)), big.collect(n, Ma.Code.collect(b), y, gs, other, By.len(bs), big, First.mem(), Cm.First.regs(y), Ei.Eng(y, max, oks)))}

def starts(+q: Nat, +b0: Nat, +y: Rt.Layout, +laid: Cm.Laid(y), +l40: Gc.Le(40n, Nat.mul(Rt.Layout.pages(y), Nt.Page.words())), +fs: Cr.Fs(), +found: Cs.Found(fs, b0, Sl.Layout.role(y)), +c: Nat, +max: Nat, +oks: List<&2, Bool>) ->
  {Gc.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{c}], Gc.Start.state(y, max, oks), fs) == Cs.Collect(q, b0, c, First.mem(), Cm.First.regs(y), Ei.Eng(y, max, oks), fs) : Nt.Res}:
  +full = Nat.add(Rt.Layout.slack(y), Rt.Layout.old(y))
  +end = Nat.mul(Rt.Layout.pages(y), Nt.Page.words())
  Cs.first.run(q, b0, Sl.Layout.role(y), fs, found, c, Nil{}, Rt.Layout.start(y), Rt.Layout.lim(y), Nt.Wd.adr{Rt.Layout.old(y)}, Nt.Wd.adr{full}, Rt.Layout.old(y), full, end, Nt.Wd.nil{}, Ei.Eng(y, max, oks), {==}, Ei.start.lt(y, laid), K.le.trans(32n, 40n, end, {==}, l40))

# LEMMA
def begins(+y: Rt.Layout, +fits: Eh.Fits(y), +fine: Gc.Layout.fine(Sl.Layout.role(y)), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +has: Has(y, b, gs), +oks: List<&2, Bool>, +le: Gc.Le(Rt.Layout.pages(y), max), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())),
  +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat) -> Ew.Got(Sl.Layout.role(y), bs, e => New(y, max, st, ps, e), 6n+Eh.Enough(max), n, Ew.Alloc(gs, n, bs, Gc.Start.state(y, max, oks))):
  (+laid, (_, +l40)) = fits
  (+linked, _) = has
  +c = By.len(bs)
  +b0 = Ma.Code.collect(b)
  +z = Sl.Layout.role(y)
  Eh.from.two(n, z, bs, e => New(y, max, st, ps, e), Eh.Enough(max), Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{c}], Gc.Start.state(y, max, oks), gs,
    +i => (%Equal.sym(Nt.Res, Gc.Fn.run(2n+i, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{c}], Gc.Start.state(y, max, oks), gs), Cs.Collect(1n+i, b0, c, First.mem(), Cm.First.regs(y), Ei.Eng(y, max, oks), gs), starts(1n+i, b0, y, laid, l40, gs, Cmn.start(b, y, Tu.pays(), gs, linked), c, max, oks)) :
        Ew.Got(z, bs, e => New(y, max, st, ps, e), 6n+Eh.Enough(max), 2n+i, _);
      first.two(y, fits, fine, max, st, ps, gs, b, has, oks, le, most, bs, some, i, M.le.or(c, Rt.Layout.input(z)))))

# What a main knows
# -----------------

def got.map(-P: Ss.Here -> Data, -Q: Ss.Here -> Data, f: @+h: Ss.Here -> P(h) -> Q(h), +y: Rt.Layout, +bs: T.Bytes(), +b: Nat, +n: Nat, +res: Nt.Res, got: Ew.Got(y, bs, P, b, n, res)) -> Ew.Got(y, bs, Q, b, n, res):
  match got:
    case Inl{none}:
      Inl{none}
    case Inr{Inl{more}}:
      Inr{Inl{more}}
    case Inr{Inr{Tuple{+h, Tuple{+a, Tuple{e, Tuple{space, p}}}}}}:
      Inr{Inr{(h, (a, (e, (space, f(Ew.Here.row(h, a, bs))(p)))))}}

def cell.pure(+w: Nt.Wd, +zs: Gc.Tree, +no: {Gc.Wd.is_arr(w) == False{} : Bool}, h: Ak.Pure(zs)) -> Ak.Pure(Sa.Kept.tree(w, zs)):
  (no, h)

def maybe.pure(k: Maybe<&2, Nt.Fn>) -> Ak.Pure(Sa.Maybe.tree(k)):
  match k:
    case Some{+g}:
      Rp.value(Sa.Fun.val(g), False{})
    case None{}:
      Unit{}

def rest.pure(+b: Nat, s: Sa.Rest, +rs: List<&2, Sa.Row>) -> Ak.Pure(Sa.Rest.tree(b, s, rs)):
  match s:
    case Sa.Rest.new{}:
      {==}
    case Sa.Rest.offered{+c}:
      +d = Sa.Call.on(c, Sa.Rows.under(b, rs))
      +zs = Ss.Call.trees(d)
      cell.pure(Nt.Wd.hdr{2n+Gc.Tree.count(zs), Ss.Call.fn(c)}, Gc.Tree.con{Sa.Maybe.tree(Sa.Rows.cut(rs)), zs}, {==}, (maybe.pure(Sa.Rows.cut(rs)), Rp.call(d)))
    case Sa.Rest.waits{+v}:
      cell.pure(Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}, Re.Pair.trees(Re.Frames.tree(Sa.Rows.role(b, rs)), Re.Tree.of(v)), {==}, (Rp.frames(Sa.Rows.role(b, rs)), (Rp.value(v, False{}), Unit{})))
    case Sa.Rest.asked{+k}:
      Rp.value(k, False{})

# a low word
def low.word(h: Ss.Here, k: Ss.Here, +i: Nat, +v: Nat, +lt: Gc.Le(1n+i, 38n), +low: Low.to(Here.words(h), k), e: Sa.Low.at(h, Nat.add(i, 2n), v)) -> Sa.Low.at(k, Nat.add(i, 2n), v):
  match h k low:
    case Ss.Here{+m, _, _, _, _} Ss.Here{+n, _, _, _, _} +low:
      El.low.is(i, m, n, lt, low, Nt.Wd.num{v}, e)

def free.low(+h: Ss.Here, +k: Ss.Here, +low: Low.to(Here.words(h), k), f: Sa.Free.at(h)) -> Sa.Free.at(k):
  (+d, (+c, (+m, ((a, (b, e)), rest)))) = f
  (d, (c, (m, ((low.word(h, k, 23n, d, {==}, low, a), (low.word(h, k, 26n, c, {==}, low, b), low.word(h, k, 36n, m, {==}, low, e))), rest))))

def has.low(t: Ro.Talk, +ms: List<&2, Th.Mine>, +ss: Th.Seens(), +m: Ws(), +n: Ws(), +low: El.Low(m, n), g: Th.Main.has(t, ms, ss, m)) -> Th.Main.has(t, ms, ss, n):
  match t g:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{a, Tuple{b, Tuple{c, d}}}:
      (a, (b, (El.low.is(24n, m, n, {==}, low, Nt.Wd.num{1n+List.length(&2, Th.Mine, ms)}, c), d)))

# the parts of Sa.Main.rests that are words of the source or low words
def Knows(+b: Nat, +cs: List<&2, Cu.Cut>, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +ss: Th.Seens(), +h: Ss.Here) -> Data:
  Gc.And(Gc.And(Sa.Main.talk(t, s, p, rs), Gc.And(Sa.Rest.is_at(s, run, p, rs), Gc.And(Sa.Rest.fine(b, s, rs), Sa.Rows.fine(cs, run, rs)))), Gc.And(Sa.Free.at(h), Gc.And(Th.Main.has(t, Sa.Rows.mines(rs), ss, Here.words(h)), Gc.And(Sa.Low.at(h, Ma.Rest.at(), Sa.Rest.number(s)), Cb.Words(Here.words(h))))))

def Parts(+z: Rt.Layout, +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +sl: Sl.Slots, +b: Nat, +cs: List<&2, Cu.Cut>, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +h: Ss.Here) -> Data:
  Hp.Ex(Th.Seens(), ss => Gc.And(Knows(b, cs, run, t, p, s, rs, ss, h), Kept(Ek.Fix(z, max, st, ps), sl, ss, Sa.Rest.tree(b, s, rs), Here.words(h), h)))

def parts(+z: Rt.Layout, +fine: Gc.Layout.fine(z), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, h: Ss.Here,
  r: Sa.Main.rests(Sa.Role{Ek.Fix(z, max, st, ps), gs, b, sl, cs, q}, run, t, p, s, rs, h)) -> Parts(z, max, st, ps, sl, b, cs, run, t, p, s, rs, h):
  match h r:
    case Ss.Here{+m, +g, +e, +new, +old} Tuple{talk, Tuple{is_at, Tuple{fines, Tuple{Tuple{fr, Tuple{+ss, Tuple{table, Tuple{has, Tuple{bottom, spans}}}}}, Tuple{low, Tuple{Tuple{+live, flats}, next}}}}}}:
      (ss, (((talk, (is_at, fines)), (fr, (has, (low, Cb.words(z, fine, g, m, new, old, Ee.live.fit(z, Gc.Lim.none{}, max, g, e, new, old, live), bottom))))), (table, (spans, ((live, flats), (next, {==}))))))

# and back in the heap k
def Ends(+x: Ss.Fix, +gs: Cr.Fs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +k: Ss.Here) -> Data:
  Gc.And(Sa.Main.rests(Sa.Role{x, gs, b, sl, cs, q}, run, t, p, s, rs, k), Ms.Bottom.at(k))

def back(+x: Ss.Fix, +gs: Cr.Fs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +ss: Th.Seens(), h: Ss.Here, k: Ss.Here, a: Knows(b, cs, run, t, p, s, rs, ss, h), kept: Kept(x, sl, ss, Sa.Rest.tree(b, s, rs), Here.words(h), k)) -> Ends(x, gs, b, sl, cs, q, run, t, p, s, rs, k):
  match h k a kept:
    case Ss.Here{+m, +g, +e, +new, +old} Ss.Here{+n, +g2, +e2, +new2, +old2} Tuple{Tuple{talk, Tuple{is_at, fines}}, Tuple{fr, Tuple{has, Tuple{num, words}}}} Tuple{table, Tuple{spans, Tuple{live, Tuple{next, +low}}}}:
      +h1 = {Ss.Here{m, g, e, new, old} : Ss.Here}
      +k1 = {Ss.Here{n, g2, e2, new2, old2} : Ss.Here}
      +bottom = {Cb.make(n, new2, old2, Ek.words.move(m, n, low, words)) : Ah.Holds(Re.Frames.tree(Nil{}), n, new2, old2, Cb.Place())}
      ((talk, (is_at, (fines, ((free.low(h1, k1, low, fr), (ss, (table, (has.low(t, Sa.Rows.mines(rs), ss, m, n, low, has), (bottom, spans))))), (low.word(h1, k1, 28n, Sa.Rest.number(s), {==}, low, num), (live, next)))))), bottom)

# Sa.Main.rests is for these only
def Old(s: Sa.Rest) -> Data:
  match s:
    case Sa.Rest.new{}:
      Empty
    case _:
      Unit

def steps.of(+r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, s: Sa.Rest, +rs: List<&2, Sa.Row>, +k: Ss.Here, old: Old(s), h: Gc.And(Sa.Main.rests(r, run, t, p, s, rs, k), Ms.Bottom.at(k))) -> Ms.Main.steps(r, run, t, p, s, rs, k):
  match s old:
    case Sa.Rest.new{} old:
      Empty.absurd(Ms.Main.steps(r, run, t, p, Sa.Rest.new{}, rs, k), old)
    case Sa.Rest.offered{+c} _:
      h
    case Sa.Rest.waits{+v} _:
      h
    case Sa.Rest.asked{+f} _:
      h

# The first state
# ---------------

def Place.us(p: Sa.Place) -> List<&2, T.Bytes()>:
  match p:
    case Sa.Place{_, _, _, _, us, _}:
      us

def Place.asked(p: Sa.Place) -> List<&2, T.Bytes()>:
  match p:
    case Sa.Place{_, _, _, _, _, asked}:
      asked

def new.steps(+x: Ss.Fix, +gs: Cr.Fs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, run: Ro.Run, +t: Ro.Talk, p: Sa.Place, +rs: List<&2, Sa.Row>, et: Sa.Talk.first(run, True{}, t), at: Sa.Rest.is_at(Sa.Rest.new{}, run, p, rs), +k: Ss.Here,
  kept: Kept(x, sl, Nil{}, Gc.Tree.leaf{Nt.Wd.nil{}}, First.mem(), k)) -> Ms.Main.steps(Sa.Role{x, gs, b, sl, cs, q}, run, t, p, Sa.Rest.new{}, rs, k):
  match run p et at kept:
    case Ro.Run{+q2, +y, +i, +us} Sa.Place{+tt, +m, +f, +j, +vs, +asked} +et Tuple{+er, +ep} Tuple{table, Tuple{spans, Tuple{live, Tuple{next, _}}}}:
      +p1 = {Sa.Place{tt, m, f, j, vs, asked} : Sa.Place}
      +p0 = {Sa.Place{0n, 0n, None{}, i, us, Nil{}} : Sa.Place}
      %Equal.sym(Ro.Talk, t, Ro.Talk.new(True{}, us), et) : Ms.Main.steps(Sa.Role{x, gs, b, sl, cs, q}, Ro.Run{q2, y, i, us}, _, p1, Sa.Rest.new{}, rs, k)
      ((Equal.sym(List<&2, T.Bytes()>, vs, us, Equal.cong(Sa.Place, List<&2, T.Bytes()>, z => Place.us(z), p1, p0, ep)), (Equal.sym(List<&2, T.Bytes()>, asked, Nil{}, Equal.cong(Sa.Place, List<&2, T.Bytes()>, z => Place.asked(z), p1, p0, ep)), {==})),
        ((er, ep), (((Nil{}, table), ({==}, ({==}, {==}))), (live, next))))

# From the state before the row
# -----------------------------

# Main.before of steps.bend, where Main.rests is for a state after a step
def Before(+y: Rt.Layout, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +st: Nt.State) -> Data:
  Gc.Alt(Gc.And(Sa.Role.starts(y, Ss.Fix.max(Sa.Role.fix(r)), True{}, run, t, st), Gc.And({s == Sa.Rest.new{} : Sa.Rest}, Sa.Rest.is_at(Sa.Rest.new{}, run, p, rs))),
    Hp.Ex(Ss.Here, h => Gc.And({st == Ss.Here.state(h) : Nt.State}, Gc.And(Old(s), Sa.Main.rests(r, run, t, p, s, rs, h)))))

# a role with the blocks of the program b0
def Of(+z: Rt.Layout, +max: Nat, b0: Fs.Prog, +gs: Cr.Fs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog) -> Sa.Role:
  Sa.Role{Rf.Fix.of(z, Gc.Lim.none{}, max, b0), gs, b, sl, cs, q}

def from.parts(+y: Rt.Layout, +fits: Eh.Fits(y), +fine: Gc.Layout.fine(Sl.Layout.role(y)), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +gs: Cr.Fs(), +b: Nat, +has: Has(y, b, gs), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +old: Old(s), +h: Ss.Here,
  a: Parts(Sl.Layout.role(y), max, st, ps, Sl.Slots.of(y), b, cs, run, t, p, s, rs, h), +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat) ->
  Ew.Got(Sl.Layout.role(y), bs, e => Ms.Main.steps(Sa.Role{Ek.Fix(Sl.Layout.role(y), max, st, ps), gs, b, Sl.Slots.of(y), cs, q}, run, t, p, s, rs, e), 6n+Eh.Enough(max), n, Ew.Alloc(gs, n, bs, Ss.Here.state(h))):
  (+ss, (+knows, kept)) = a
  +z = Sl.Layout.role(y)
  +sl = Sl.Slots.of(y)
  +x = Ek.Fix(z, max, st, ps)
  +r = {Sa.Role{x, gs, b, sl, cs, q} : Sa.Role}
  +tr = Sa.Rest.tree(b, s, rs)
  got.map(e => Kept(x, sl, ss, tr, Here.words(h), e), e => Ms.Main.steps(r, run, t, p, s, rs, e), +e => k => steps.of(r, run, t, p, s, rs, e, old, back(x, gs, b, sl, cs, q, run, t, p, s, rs, ss, h, e, knows, k)), z, bs, 6n+Eh.Enough(max), n, Ew.Alloc(gs, n, bs, Ss.Here.state(h)),
    between(y, fits, fine, max, st, ps, gs, b, has, ss, tr, rest.pure(b, s, rs), h, kept, bs, some, n))

def state.got(+y: Rt.Layout, +fits: Eh.Fits(y), +fine: Gc.Layout.fine(Sl.Layout.role(y)), +max: Nat, b0: Fs.Prog, +gs: Cr.Fs(), +b: Nat, +has: Has(y, b, gs), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +st: Nt.State,
  h: Before(y, Of(Sl.Layout.role(y), max, b0, gs, b, Sl.Slots.of(y), cs, q), run, t, p, s, rs, st), +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat) ->
  Ew.Got(Sl.Layout.role(y), bs, e => Ms.Main.steps(Of(Sl.Layout.role(y), max, b0, gs, b, Sl.Slots.of(y), cs, q), run, t, p, s, rs, e), 6n+Eh.Enough(max), n, Ew.Alloc(gs, n, bs, st)):
  match b0 h:
    case Fs.Prog{+a0, +ps} Inl{Tuple{Tuple{+et, Tuple{+oks, Tuple{+es, Tuple{+le, +most}}}}, Tuple{+en, +at}}}:
      +z = Sl.Layout.role(y)
      +x = Ek.Fix(z, max, a0, ps)
      +r = {Sa.Role{x, gs, b, Sl.Slots.of(y), cs, q} : Sa.Role}
      +k = {6n+Eh.Enough(max) : Nat}
      %Equal.sym(Nt.State, st, Gc.Start.state(y, max, oks), es) : Ew.Got(z, bs, e => Ms.Main.steps(r, run, t, p, s, rs, e), k, n, Ew.Alloc(gs, n, bs, _))
      %Equal.sym(Sa.Rest, s, Sa.Rest.new{}, en) : Ew.Got(z, bs, e => Ms.Main.steps(r, run, t, p, _, rs, e), k, n, Ew.Alloc(gs, n, bs, Gc.Start.state(y, max, oks)))
      got.map(e => New(y, max, a0, ps, e), e => Ms.Main.steps(r, run, t, p, Sa.Rest.new{}, rs, e), +e => kept => new.steps(x, gs, b, Sl.Slots.of(y), cs, q, run, t, p, rs, et, at, e, kept), z, bs, k, n, Ew.Alloc(gs, n, bs, Gc.Start.state(y, max, oks)),
        begins(y, fits, fine, max, a0, ps, gs, b, has, oks, le, most, bs, some, n))
    case Fs.Prog{+a0, +ps} Inr{Tuple{+h1, Tuple{+es, Tuple{+old, rests}}}}:
      +z = Sl.Layout.role(y)
      +sl = Sl.Slots.of(y)
      +x = Ek.Fix(z, max, a0, ps)
      +r = {Sa.Role{x, gs, b, sl, cs, q} : Sa.Role}
      +k = {6n+Eh.Enough(max) : Nat}
      %Equal.sym(Nt.State, st, Ss.Here.state(h1), es) : Ew.Got(z, bs, e => Ms.Main.steps(r, run, t, p, s, rs, e), k, n, Ew.Alloc(gs, n, bs, _))
      from.parts(y, fits, fine, max, a0, ps, gs, b, has, cs, q, run, t, p, s, rs, old, h1, parts(z, fine, max, a0, ps, gs, b, sl, cs, q, run, t, p, s, rs, h1, rests), bs, some, n)

# The law
# -------

def collects(+b: Nat, +y: Rt.Layout, +blocks: Cr.Fs(), +fs: Cr.Fs(), h: Gc.Funs.in(Ma.Role.funs(b, Sl.Layout.role(y), Tu.pays(), Sl.Slots.of(y), Co.Collect.funs(Ma.Code.collect(b), y), blocks), fs)) ->
  {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(Ma.Code.collect(b))}) == Some{Co.Fun.alloc(Ma.Code.collect(b), Sl.Slots.of(y), Sl.Layout.role(y))} : Maybe<&2, Nt.Fun>}:
  +s = Sl.Slots.of(y)
  +z = Sl.Layout.role(y)
  +f4 = List.append(&2, Nt.Fun, blocks, Ma.Funs.offers(Ma.Args.most(), b, List.length(&2, Nt.Fun, blocks), z, Tu.pays()))
  +f3 = List.append(&2, Nt.Fun, Cm2.Commands.funs(Cm2.Ways{Ma.Code.reads(b), Ma.Code.codec(b), Ma.Code.block(b), Ma.Code.slots(b), s}), List.append(&2, Nt.Fun, Cd.Codec.funs(Ma.Code.codec(b)), f4))
  +f2 = List.append(&2, Nt.Fun, Co.Collect.funs(Ma.Code.collect(b), y), f3)
  +f1 = List.append(&2, Nt.Fun, Sl.Slots.funs(Ma.Code.slots(b), s), f2)
  +own = {[Ma.Fun.commands(b, Tu.pays()), Ma.Fun.act(b), Ma.Fun.input(b), Ma.Fun.levels(b), Ma.Fun.join(b, z, s), Ma.Fun.resume(b), Ma.Fun.settle(b, Tu.pays(), s)] : Cr.Fs()}
  Eu.one(Nt.Fn.rt{Co.Code.alloc(Ma.Code.collect(b))}, 1n, Eu.Body(Co.Fun.alloc(Ma.Code.collect(b), s, z)), f3, fs, Eu.right(Sl.Slots.funs(Ma.Code.slots(b), s), f2, fs, Eu.right(own, f1, fs, h)))

def Role.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +q: Fs.Prog, +src: Rup.Source, +max: Nat) -> Sa.Role:
  Rf.Main.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)

# the steps that are enough, for each row
def Steps(r: Sa.Role) -> Nat -> Nat:
  _ => 6n+Eh.Enough(Ss.Fix.max(Sa.Role.fix(r)))

# the same with the parts of the role by their names
def enter.named(+z: Rt.Layout, +max: Nat, b0: Fs.Prog, +gs: Cr.Fs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +ss: List<&2, Ro.Say<T.Bytes()>>, -at: Ss.Here -> Data, +n: Nat, +u: Nt.Turn, h: Sp.Enters(gs, z, ss, at, 6n+Eh.Enough(max), n, u)) ->
  Sp.Enters(Wm.Role.funs(Of(z, max, b0, gs, b, sl, cs, q)), Ms.Role.y(Of(z, max, b0, gs, b, sl, cs, q)), ss, at, Steps(Of(z, max, b0, gs, b, sl, cs, q))(By.len(Ro.Says.bytes(ss))), n, u):
  match b0:
    case Fs.Prog{_, _}:
      h

def role.enter(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: Eh.Fits(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +q: Fs.Prog, +run: Ro.Run, +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>},
  fine: Rf.Role.fine(Role.of(~memory, ~limits, q, src, max)), built: Ms.Main.built(Sp.Main.made(~memory, q), names, Role.of(~memory, ~limits, q, src, max)), +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +st: Nt.State, h: Before(memory, Role.of(~memory, ~limits, q, src, max), run, t, p, s, rs, st),
  +ss: List<&2, Ro.Say<T.Bytes()>>, +n: Nat) ->
  Sp.Enters(Wm.Role.funs(Role.of(~memory, ~limits, q, src, max)), Ms.Role.y(Role.of(~memory, ~limits, q, src, max)), ss, x => Ms.Main.steps(Role.of(~memory, ~limits, q, src, max), run, t, p, s, rs, x), Steps(Role.of(~memory, ~limits, q, src, max))(By.len(Ro.Says.bytes(ss))), n, Nt.Program.turn(n, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st)):
  match built:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, own}}}}:
      +R = Role.of(~memory, ~limits, q, src, max)
      +z = Sl.Layout.role(memory)
      +sl = Sl.Slots.of(memory)
      +gs = Rf.Src.funs(~memory, src)
      +b = Rf.First(~limits, q)
      +cs = Rf.Prog.cuts(q, Cu.End.value{})
      +b0 = Rf.Prog.stubbed(Rf.Flow(~limits, q, Cu.End.value{}))
      +bs = Ro.Says.bytes(ss)
      +asks = {Ar.main(~memory, ~limits, L.fst(Cm.Laid(memory), Gc.And(Gc.Le(4n, Nat.sub(Rt.Layout.nursery(z), Rt.Layout.spare(z))), Gc.Le(40n, Nat.mul(Rt.Layout.pages(memory), Nt.Page.words()))), fits), q, src, e, Gc.Lim.none{}, max, fine) : Chr.Asks(memory, Tu.pays(), b, gs)}
      +more = {L.snd(Cm.Laid(memory), Gc.And(Gc.Layout.fine(z), Gc.Funs.in(Cmn.Funs(b, memory, Tu.pays()), gs)), asks) : Gc.And(Gc.Layout.fine(z), Gc.Funs.in(Cmn.Funs(b, memory, Tu.pays()), gs))}
      +has = {(L.snd(Gc.Layout.fine(z), Gc.Funs.in(Cmn.Funs(b, memory, Tu.pays()), gs), more), collects(b, memory, Bl.Block.funs(Ma.Code.block(b), Nm.Prog.names(q), Bl.No()), gs, own)) : Has(memory, b, gs)}
      enter.named(z, max, b0, gs, b, sl, cs, q, ss, x => Ms.Main.steps(R, run, t, p, s, rs, x), n, Nt.Program.turn(n, Rup.Source.program(~memory, src), bs, st),
        Ew.way(~memory, src, gs, Eh.funs.same(~memory, src), z, ss, x => Ms.Main.steps(R, run, t, p, s, rs, x), 6n+Eh.Enough(max), n, st,
          _ => state.got(memory, fits, L.fst(Gc.Layout.fine(z), Gc.Funs.in(Cmn.Funs(b, memory, Tu.pays()), gs), more), max, b0, gs, b, has, cs, q, run, t, p, s, rs, st, h, bs, Eh.row.some(ss), n)))

def enter(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: Eh.Fits(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, is_of: Sp.Main.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +st: Nt.State, h: Before(memory, r, run, t, p, s, rs, st), +ss: List<&2, Ro.Say<T.Bytes()>>, +n: Nat) ->
  Sp.Enters(Wm.Role.funs(r), Ms.Role.y(r), ss, x => Ms.Main.steps(r, run, t, p, s, rs, x), Steps(r)(By.len(Ro.Says.bytes(ss))), n, Nt.Program.turn(n, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st)):
  match run is_of h:
    case Ro.Run{+q, +y, +i, +us} Tuple{Tuple{_, e}, Tuple{+er, Tuple{+fine, Tuple{+built, _}}}} h:
      +R = Role.of(~memory, ~limits, q, src, max)
      +run1 = {Ro.Run{q, y, i, us} : Ro.Run}
      %Equal.sym(Sa.Role, r, R, er) : Sp.Enters(Wm.Role.funs(_), Ms.Role.y(_), ss, x => Ms.Main.steps(_, run1, t, p, s, rs, x), Steps(_)(By.len(Ro.Says.bytes(ss))), n, Nt.Program.turn(n, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st))
      role.enter(~memory, ~limits, fits, src, max, names, q, run1, e, (%er : Rf.Role.fine(_); fine), (%er : Ms.Main.built(Sp.Main.made(~memory, q), names, _); built), t, p, s, rs, st, (%er : Before(memory, _, run1, t, p, s, rs, st); h), ss, n)

# For the targets
# ---------------

# what Main.enter.law says, with Before
def Law(~memory: Rt.Layout, ~limits: Cfg.Limits) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Sp.Main.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+p: Sa.Place -> @+s: Sa.Rest -> @+rs: List<&2, Sa.Row> -> @+st: Nt.State -> Before(memory, r, run, t, p, s, rs, st) -> @+ss: List<&2, Ro.Say<T.Bytes()>> -> @+n: Nat ->
  Sp.Enters(Wm.Role.funs(r), Ms.Role.y(r), ss, h => Ms.Main.steps(r, run, t, p, s, rs, h), Steps(r)(By.len(Ro.Says.bytes(ss))), n, Nt.Program.turn(n, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st))

def wasm() -> Law(~Tune.layout(), ~Tune.limits()):
  +src => +max => +names => +r => +run => is_of => +t => +p => +s => +rs => +st => h => +ss => +n => enter(~Tune.layout(), ~Tune.limits(), Eh.fits.wasm(), src, max, names, r, run, is_of, t, p, s, rs, st, h, ss, n)

def spirv() -> Law(~Tus.layout(), ~Tus.limits()):
  +src => +max => +names => +r => +run => is_of => +t => +p => +s => +rs => +st => h => +ss => +n => enter(~Tus.layout(), ~Tus.limits(), Eh.fits.spirv(), src, max, names, r, run, is_of, t, p, s, rs, st, h, ss, n)

# roles: what a main does with one row of commands is what role.bend says
# =======================================================================
#
# is_right: Rt.run puts the empty input in its low word and goes over the row (main_row_loop.bend). What the loop needs comes from
# Main.steps and Row.there, and what it gives is Main.acts. The steps: one for Rt.run, one for each command, one for the end of the row
# (Row.goes), and Row.steps are enough for all of them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../../../Pair/role.bend as Ro
import ../names.bend as Nm
import ../codec.bend as Cd
import ../slots.bend as Ss
import ../commands.bend as Cm
import ../pays.bend as Py
import ../cut.bend as Cu
import ./state.bend as Sa
import ../../../Pair/partner.bend as Pa
import ../main.bend as Ma
import ./names_spec.bend as Ns
import ./field_spec.bend as S
import ./row_bytes.bend as Rb
import ./says_row.bend as Sr
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./slots_number.bend as Nu
import ./commands_evict.bend as Ev
import ./read_words.bend as Rw
import ./read_held.bend as Rh
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./commands_held.bend as C
import ./commands_state.bend as V
import ./commands_read.bend as Rd
import ./commands_handle_spec.bend as Hs
import ./commands_handle.bend as Ha
import ./main_row_spec.bend as Ms
import ./main_talk.bend as Mt
import ./main_row_state.bend as St
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Select/proofs/turn_spec.bend as Tt
import ../../../../Compiler/Select/proofs/turn_input.bend as Ti
import ../../../../Compiler/Select/proofs/turn_begin.bend as Be
import ../../../../Compiler/Select/proofs/turn_free.bend as Fr
import ./read_state.bend as Rs
import ./main_row_cmd.bend as Mc
import ./main_row_input.bend as Mi
import ./main_row_begin.bend as Mb
import ../../target.bend as T8
import ./main_row_rows.bend as Mr
import ../../../../Compiler/Runtime/proofs/gc_layout.bend as La
import ./main_row_step.bend as Mx
import ./main_row_say.bend as My
import ./main_row_loop.bend as Mw
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Select/proofs/walk_row.bend as Wk
import ./valid_main.bend as Vm
import ./mark.bend as Mk
import ../../../../Compiler/Select/proofs/sim_spec.bend as Fx
import ../block.bend as Bk
import ../codec.bend as Cz
import ../collect.bend as Cc
import ../slots.bend as Sz

# The state at the start
# ----------------------

# e: the address of the row all
def Env0(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +e: Nat, +all: S.Bytes()) -> V.Env:
  V.Env{y, q, max, r, g, Nil{}, a, c, e, all, Nil{}, Nil{}, Nil{}, Nil{}, 0n}

# what the memory m has when a step starts. a: the slots, c of them; next: the word of Reg.next
def Facts(t: Ro.Talk, +x: Mx.Cx, +rs: Mt.Rows(), +a: Nat, +c: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +next: Nt.Wd) -> Data:
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      +s = Mx.Cx.s(x)
      +n = Mt.Len(Sa.Rows.mines(rs))
      Hp.Ex(H.Seens(), ss => Hp.Ex(T.Slots(), xs => Gc.And(H.Table(ss, xs, m, new, old, a, c), Gc.And(H.Got.seen(got, Nil{}, ss), Gc.And(Mx.Offers(rs, open, ss), Gc.And(Mr.Speaks(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, s, n, None{}, Mx.Cx.pl(x)),
        Gc.And(Mr.Stands(s, Mx.Cx.b(x), Mx.Cx.cuts(x), Mx.Cx.run(x), Mx.Cx.pl(x), rs), Gc.And(Ah.Holds(Sa.Rest.tree(Mx.Cx.b(x), s, rs), m, new, old, next), Mx.Opened(s, None{}, x, n, m, new, old)))))))))

def Talk.work(t: Ro.Talk) -> Ro.Table(Pa.Offer):
  match t:
    case Ro.Talk{_, _, _, _, _, work, _, _}: work

def speaks.of(t: Ro.Talk, +s: Sa.Rest, p: Sa.Place, +rs: Mt.Rows(), +work0: {Talk.work(t) == Nil{} : Ro.Table(Pa.Offer)}, h: Sa.Main.talk(t, s, p, rs)) -> Mr.Speaks(t, s, Mt.Len(Sa.Rows.mines(rs)), None{}, p):
  match t p h:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Sa.Place{+a, +b, +k, +j, +us, +before} Tuple{+e, Tuple{ak, w}}: (ak, (w, (Equal.sym(Mr.Bl(), rest, us, e), work0)))

def opened.all(s: Sa.Rest, acc: Maybe<&2, T8.Bytes()>, +c: Mx.Cx, +n: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), h: Mx.Lows(c, n, m, new, old)) -> Mx.Opened(s, acc, c, n, m, new, old):
  match s acc:
    case Sa.Rest.new{} None{}: Unit{}
    case Sa.Rest.new{} Some{_}: h
    case Sa.Rest.offered{_} _: h
    case Sa.Rest.waits{_} _: h
    case Sa.Rest.asked{_} _: h

# FACT: a main between two steps
def facts.old(+t: Ro.Talk, +x: Mx.Cx, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +qr: Fs.Prog, +rs: Mt.Rows(), +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(),
  +em: {Mx.Cx.m0(x) == m : T.Mem()}, +steer: Mx.Steer(Mx.Cx.s(x), Mc.P.pays(Mx.Cx.p(x)), m, m),
  h: Sa.Main.rests(Sa.Role{Fx.Fix{y, q, max, st, ps}, gs, Mx.Cx.b(x), Sz.Slots{a, c}, Mx.Cx.cuts(x), qr}, Mx.Cx.run(x), t, Mx.Cx.pl(x), Mx.Cx.s(x), rs, Fx.Here{m, r, g, new, old})) ->
  Gc.And(Facts(t, x, rs, a, c, m, new, old, Mk.Regs.next(r)), Gc.And(Sa.Free.at(Fx.Here{m, r, g, new, old}), Gc.And(Fx.Here.live(Fx.Fix{y, q, max, st, ps}, Fx.Here{m, r, g, new, old}), Sa.Spans.at(Fx.Here{m, r, g, new, old})))):
  match t h:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{+tk, Tuple{at, Tuple{Tuple{+fine, +rf}, Tuple{Tuple{free, Tuple{+ss, Tuple{Tuple{+xs, +tab}, Tuple{Tuple{+gsn, Tuple{Tuple{+wk, +few}, Tuple{+tick, Tuple{+seen, +below}}}}, Tuple{+bot, spans}}}}}, Tuple{+num, Tuple{live, +nx}}}}}}:
      +n = Mt.Len(Sa.Rows.mines(rs))
      +lw = {(tick, (num, ((%Equal.sym(T.Mem(), Mx.Cx.m0(x), m, em) : Mx.Steer(Mx.Cx.s(x), Mc.P.pays(Mx.Cx.p(x)), _, m); steer), bot))) : Mx.Lows(x, n, m, new, old)}
      ((ss, (xs, (tab, (gsn, ((seen, (few, below)), (speaks.of(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Mx.Cx.s(x), Mx.Cx.pl(x), rs, wk, tk), ((at, (fine, rf)), (nx, opened.all(Mx.Cx.s(x), None{}, x, n, m, new, old, lw))))))))), (free, (live, spans)))

# FACT: a main before its first step
def facts.new(+t: Ro.Talk, +x: Mx.Cx, +es: {Mx.Cx.s(x) == Sa.Rest.new{} : Sa.Rest}, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +qr: Fs.Prog, +rs: Mt.Rows(), +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(),
  h: Ms.Main.new(Sa.Role{Fx.Fix{y, q, max, st, ps}, gs, Mx.Cx.b(x), Sz.Slots{a, c}, Mx.Cx.cuts(x), qr}, Mx.Cx.run(x), t, Mx.Cx.pl(x), rs, Fx.Here{m, r, g, new, old})) ->
  Gc.And(Facts(t, x, rs, a, c, m, new, old, Mk.Regs.next(r)), Gc.And(Fx.Here.live(Fx.Fix{y, q, max, st, ps}, Fx.Here{m, r, g, new, old}), Sa.Spans.at(Fx.Here{m, r, g, new, old}))):
  match t h:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{+tk, Tuple{+at, Tuple{Tuple{Tuple{+ss, Tuple{+xs, +tab}}, Tuple{+eg, Tuple{+eo, +wk}}}, Tuple{live, Tuple{+nx, spans}}}}}:
      +s = Mx.Cx.s(x)
      +e2 = {Equal.sym(Sa.Rest, s, Sa.Rest.new{}, es) : {Sa.Rest.new{} == s : Sa.Rest}}
      +er = {Equal.sym(Mt.Rows(), rs, Nil{}, Mw.rows.nil(Mx.Cx.pl(x), Mx.Cx.run(x), rs, at)) : {Nil{} == rs : Mt.Rows()}}
      +n = Mt.Len(Sa.Rows.mines(rs))
      +off = {(%er : Mx.Offers(_, open, ss); (%Equal.sym(Mt.Opens(), open, Nil{}, eo) : Mx.Offers(Nil{}, _, ss); (Unit{}, ({==}, Unit{})))) : Mx.Offers(rs, open, ss)}
      ((ss, (xs, (tab, ((%Equal.sym(Ro.Blocks(), got, Nil{}, eg) : H.Got.seen(_, Nil{}, ss); Unit{}), (off, ((%e2 : Mr.Speaks(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, _, n, None{}, Mx.Cx.pl(x)); speaks.of(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Rest.new{}, Mx.Cx.pl(x), rs, wk, tk)),
        ((%e2 : Mr.Stands(_, Mx.Cx.b(x), Mx.Cx.cuts(x), Mx.Cx.run(x), Mx.Cx.pl(x), rs); (at, (Unit{}, (%er : Sa.Rows.fine(Mx.Cx.cuts(x), Mx.Cx.run(x), _); Unit{})))), ((%e2 : Ah.Holds(Sa.Rest.tree(Mx.Cx.b(x), _, rs), m, new, old, Mk.Regs.next(r)); nx), (%e2 : Mx.Opened(_, None{}, x, n, m, new, old); Unit{}))))))))), (live, spans))

# while offers wait the numbers that steer are small
def Frees(s: Sa.Rest, +h: Fx.Here) -> Data:
  match s:
    case Sa.Rest.new{}: Unit
    case Sa.Rest.asked{_}: Unit
    case Sa.Rest.offered{_}: Sa.Free.at(h)
    case Sa.Rest.waits{_}: Sa.Free.at(h)

def All(+t: Ro.Talk, +x: Mx.Cx, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +rs: Mt.Rows(), +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots()) -> Data:
  Gc.And(Facts(t, x, rs, a, c, m, new, old, Mk.Regs.next(r)), Gc.And(Frees(Mx.Cx.s(x), Fx.Here{m, r, g, new, old}), Gc.And(Fx.Here.live(Fx.Fix{y, q, max, st, ps}, Fx.Here{m, r, g, new, old}), Sa.Spans.at(Fx.Here{m, r, g, new, old}))))

def Ctx(+p: Mc.Prog, +v: V.Env, +s: Sa.Rest, +cs: List<&2, Cu.Cut>, +run: Ro.Run, +pl: Sa.Place, +rs: Mt.Rows(), +m: T.Mem(), +i: Maybe<&2, T8.Bytes()>) -> Mx.Cx:
  Mx.Cx{p, v, s, cs, run, pl, rs, m, i}

def all.new(-A: Data, -B: Data, h: Gc.And(A, B)) -> Gc.And(A, Gc.And(Unit, B)):
  match h:
    case Tuple{a, b}: (a, (Unit{}, b))

def all.ask(-A: Data, -F: Data, -B: Data, h: Gc.And(A, Gc.And(F, B))) -> Gc.And(A, Gc.And(Unit, B)):
  match h:
    case Tuple{a, Tuple{_, b}}: (a, (Unit{}, b))

def all.of(s: Sa.Rest, +p: Mc.Prog, +v: V.Env, +cs: List<&2, Cu.Cut>, +run: Ro.Run, +pl: Sa.Place, +i: Maybe<&2, T8.Bytes()>, +t: Ro.Talk, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +qr: Fs.Prog, +rs: Mt.Rows(), +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(),
  h: Ms.Main.steps(Sa.Role{Fx.Fix{y, q, max, st, ps}, Mc.P.fs(p), Mc.P.b(p), Sz.Slots{a, c}, cs, qr}, run, t, pl, s, rs, Fx.Here{m, r, g, new, old})) -> All(t, Ctx(p, v, s, cs, run, pl, rs, m, i), y, q, max, st, ps, rs, a, c, m, r, g, new, old):
  match s h:
    case Sa.Rest.new{} h: all.new(Facts(t, Ctx(p, v, Sa.Rest.new{}, cs, run, pl, rs, m, i), rs, a, c, m, new, old, Mk.Regs.next(r)), Gc.And(Fx.Here.live(Fx.Fix{y, q, max, st, ps}, Fx.Here{m, r, g, new, old}), Sa.Spans.at(Fx.Here{m, r, g, new, old})), facts.new(t, Ctx(p, v, Sa.Rest.new{}, cs, run, pl, rs, m, i), {==}, y, q, max, st, ps, Mc.P.fs(p), qr, rs, a, c, m, r, g, new, old, h))
    case Sa.Rest.offered{+w} h: facts.old(t, Ctx(p, v, Sa.Rest.offered{w}, cs, run, pl, rs, m, i), y, q, max, st, ps, Mc.P.fs(p), qr, rs, a, c, m, r, g, new, old, {==}, ({==}, ({==}, {==})), h)
    case Sa.Rest.waits{+w} h: facts.old(t, Ctx(p, v, Sa.Rest.waits{w}, cs, run, pl, rs, m, i), y, q, max, st, ps, Mc.P.fs(p), qr, rs, a, c, m, r, g, new, old, {==}, ({==}, ({==}, {==})), h)
    case Sa.Rest.asked{+w} h: all.ask(Facts(t, Ctx(p, v, Sa.Rest.asked{w}, cs, run, pl, rs, m, i), rs, a, c, m, new, old, Mk.Regs.next(r)), Sa.Free.at(Fx.Here{m, r, g, new, old}), Gc.And(Fx.Here.live(Fx.Fix{y, q, max, st, ps}, Fx.Here{m, r, g, new, old}), Sa.Spans.at(Fx.Here{m, r, g, new, old})), facts.old(t, Ctx(p, v, Sa.Rest.asked{w}, cs, run, pl, rs, m, i), y, q, max, st, ps, Mc.P.fs(p), qr, rs, a, c, m, r, g, new, old, {==}, ({==}, ({==}, {==})), h))

# What the loop needs
# -------------------

# FACT: the row is in the memory
def There(+y: Rt.Layout, +bs: S.Bytes(), +e: Nat, +m: T.Mem(), +r: Gc.Regs) -> Data:
  Gc.And(By.words(bs, m, e), Gc.And(Gc.And({Nt.Nat.fits(By.len(bs)) == True{} : Bool}, Gc.Le(Rt.Layout.start(y), e)), Gc.And(Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), e), Gc.Regs.hp(r)), Gc.And(Gc.Regs.room(r, Nat.add(By.len(bs), By.len(bs))), Gc.Regs.room(r, 3n)))))

def slots.at(+s: Sz.Slots, +t: Sz.Slots, +e: {s == t : Sz.Slots}) -> {Sz.Slots.states(s) == Sz.Slots.states(t) : Nat}:
  Equal.cong(Sz.Slots, Nat, x => Sz.Slots.states(x), s, t, e)

def slots.most(+s: Sz.Slots, +t: Sz.Slots, +e: {s == t : Sz.Slots}) -> {Sz.Slots.most(s) == Sz.Slots.most(t) : Nat}:
  Equal.cong(Sz.Slots, Nat, x => Sz.Slots.most(x), s, t, e)

# FACT: the table ends where the nursery starts
def top.start(+y: Rt.Layout, +y0: Rt.Layout, +a: Nat, +c: Nat, +ey: {y == Sz.Layout.role(y0) : Rt.Layout}, +es: {Sz.Slots{a, c} == Sz.Slots.of(y0) : Sz.Slots}, +fit: Ms.Slots.fit(y0)) -> {Nat.add(c, Nat.add(a, c)) == Rt.Layout.start(y) : Nat}:
  match fit:
    case Tuple{_, +e}:
      +n = U32.to_nat(Sz.Slots.count())
      %Equal.sym(Rt.Layout, y, Sz.Layout.role(y0), ey) : {Nat.add(c, Nat.add(a, c)) == Rt.Layout.start(_) : Nat}
      %Equal.sym(Nat, a, Rt.Layout.start(y0), slots.at(Sz.Slots{a, c}, Sz.Slots.of(y0), es)) : {Nat.add(c, Nat.add(_, c)) == Rt.Layout.start(Sz.Layout.role(y0)) : Nat}
      %Equal.sym(Nat, c, n, slots.most(Sz.Slots{a, c}, Sz.Slots.of(y0), es)) : {Nat.add(_, Nat.add(Rt.Layout.start(y0), _)) == Rt.Layout.start(Sz.Layout.role(y0)) : Nat}
      Equal.sym(Nat, Rt.Layout.start(Sz.Layout.role(y0)), Nat.add(n, Nat.add(Rt.Layout.start(y0), n)), e)

def low.start(+y0: Rt.Layout, +a: Nat, +c: Nat, +es: {Sz.Slots{a, c} == Sz.Slots.of(y0) : Sz.Slots}, +fit: Ms.Slots.fit(y0)) -> Gc.Le(39n, a):
  match fit:
    case Tuple{+lo, _}:
      %Equal.sym(Nat, a, Rt.Layout.start(y0), slots.at(Sz.Slots{a, c}, Sz.Slots.of(y0), es)) : Gc.Le(39n, _)
      K.le.trans(39n, 40n, Rt.Layout.start(y0), {==}, lo)

# the row is below the end of the memory
def row.below(+w: Nat, +e: Nat, +hp: Nat, +lim: Nat, +sp: Nat, +end: Nat, +a: Gc.Le(Nat.add(w, e), hp), +b: Gc.Le(3n+hp, lim), +c: Gc.Le(Nat.add(sp, lim), end)) -> Gc.And(Gc.Le(Nat.add(w, e), end), Gc.Le(e, end)):
  +fs = {[L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.C{3n}, L.V{2n}}, L.V{3n}}, L.F{L.P{L.V{4n}, L.V{3n}}, L.V{5n}}] : List<&2, L.F>}
  (L.lin([w, e, hp, lim, sp, end], L.P{L.V{0n}, L.V{1n}}, L.V{5n}, fs, (a, (b, (c, Unit{}))), {==}), L.lin([w, e, hp, lim, sp, end], L.V{1n}, L.V{5n}, fs, (a, (b, (c, Unit{}))), {==}))

def room.own(r: Gc.Regs, +k: Nat, h: Gc.Regs.room(r, k)) -> Gc.Le(Nat.add(k, Gc.Regs.hp(r)), Hp.Regs.lim(r)):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h: h

# FACT: all that a run over the row has
def ok.of(+y: Rt.Layout, +y0: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(), +a: Nat, +c: Nat, +e: Nat, +bs: S.Bytes(), +m: T.Mem(), +fine: Gc.Layout.fine(y), +live: Hp.Live(y, q, max, r, g, new, old), +ey: {y == Sz.Layout.role(y0) : Rt.Layout}, +es: {Sz.Slots{a, c} == Sz.Slots.of(y0) : Sz.Slots}, +fit: Ms.Slots.fit(y0), +th: There(y, bs, e, m, r)) ->
  Gc.And(V.Ok(Env0(y, q, max, r, g, a, c, e, bs)), S.Room(bs, e, Gc.Regs.end(r), g)):
  match th:
    case Tuple{_, Tuple{Tuple{_, +se}, Tuple{+hi, Tuple{_, +r3}}}}:
      +end = Gc.Regs.end(r)
      +top = Nat.add(c, Nat.add(a, c))
      +st = Rt.Layout.start(y)
      +et = {top.start(y, y0, a, c, ey, es, fit) : {top == st : Nat}}
      +e2 = {Equal.sym(Nat, top, st, et) : {st == top : Nat}}
      +eb = {Gr.live.pages(y, q, max, r, g, new, old, live) : {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
      +cap = {(%Equal.sym(Nat, end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), eb) : Ft.Cap(Gc.Pages.most(), _); Wk.end.cap(y, q, max, r, g, new, old, live)) : Ft.Cap(Gc.Pages.most(), end)}
      +me = {L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live))) : Gc.Le(Hp.Regs.most(y, r), end)}
      +wb = Nt.Byte.words(By.len(bs))
      +bl = {row.below(wb, e, Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), end, hi, room.own(r, 3n, r3), me) : Gc.And(Gc.Le(Nat.add(wb, e), end), Gc.Le(e, end))}
      +le = {L.snd(Gc.Le(Nat.add(wb, e), end), Gc.Le(e, end), bl) : Gc.Le(e, end)}
      +lo = {low.start(y0, a, c, es, fit) : Gc.Le(39n, a)}
      +te = {(%e2 : Gc.Le(_, e); se) : Gc.Le(top, e)}
      +cc = {Equal.trans(Nat, c, U32.to_nat(Sz.Slots.count()), Nat.mul(2n, Nu.Room()), slots.most(Sz.Slots{a, c}, Sz.Slots.of(y0), es), Nu.count.is()) : {c == Nat.mul(2n, Nu.Room()) : Nat}}
      +ts = {(%et : Gc.Le(top, _); K.le.refl(top)) : Gc.Le(top, st)}
      +l32 = {K.le.trans(32n, 39n, a, {==}, lo) : Gc.Le(32n, a)}
      +at = {L.lin([a, c], L.V{0n}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}) : Gc.Le(a, top)}
      +ae = {K.le.trans(32n, a, e, l32, K.le.trans(a, top, e, at, te)) : Gc.Le(32n, e)}
      (((fine, ((eb, (cap, (l32, K.le.trans(top, e, end, te, le)))), cc)), ((ts, K.le.trans(top, st, Rt.Layout.old(y), ts, K.le.add(st, Rt.Layout.nursery(y)))), (te, (hi, me)))),
        (eb, (cap, (K.le.trans(2n, 32n, e, {==}, ae), L.fst(Gc.Le(Nat.add(wb, e), end), Gc.Le(e, end), bl)))))

def in.two(+xs: R.Funs(), +ys: R.Funs(), +fs: R.Funs(), h: K.P2(Gc.Funs.in(xs, fs), Gc.Funs.in(ys, fs))) -> Gc.And(Gc.Funs.in(xs, fs), Gc.Funs.in(ys, fs)):
  match h:
    case Tuple{a, b}: (a, b)

# FACT: the program has the functions of main
def linked.of(+b: Nat, +y: Rt.Layout, +y0: Rt.Layout, +pays: Py.Pays, +ns: Nm.Names, +us: List<&2, B.Func>, +gs: R.Funs(), +v: V.Env, +fine: Ns.Names.fine(ns), +ec: {V.E.cs(v) == Nil{} : C.Cuts()}, h: Gc.Funs.in(Ma.Role.funs(b, y, pays, Sz.Slots{V.E.a(v), V.E.c(v)}, Cc.Collect.funs(Ma.Code.collect(b), y0), Bk.Block.funs(Ma.Code.block(b), ns, Bk.No())), gs)) ->
  Mc.Linked(Mc.Prog{b, pays, gs, ns, us}, v):
  match h:
    case Tuple{+e1, Tuple{_, Tuple{+e3, Tuple{_, Tuple{_, Tuple{_, Tuple{_, h}}}}}}}:
      +s = {Sz.Slots{V.E.a(v), V.E.c(v)} : Sz.Slots}
      +blocks = {Bk.Block.funs(Ma.Code.block(b), ns, Bk.No()) : R.Funs()}
      +offers = {Ma.Funs.offers(Ma.Args.most(), b, List.length(&2, Nt.Fun, blocks), y, pays) : R.Funs()}
      +d4 = {List.append(&2, Nt.Fun, blocks, offers) : R.Funs()}
      +codec = {Cz.Codec.funs(Ma.Code.codec(b)) : R.Funs()}
      +d3 = {List.append(&2, Nt.Fun, codec, d4) : R.Funs()}
      +cmds = {Cm.Commands.funs(Cm.Ways{Ma.Code.reads(b), Ma.Code.codec(b), Ma.Code.block(b), Ma.Code.slots(b), s}) : R.Funs()}
      +d2 = {List.append(&2, Nt.Fun, cmds, d3) : R.Funs()}
      +col = {Cc.Collect.funs(Ma.Code.collect(b), y0) : R.Funs()}
      +d1 = {List.append(&2, Nt.Fun, col, d2) : R.Funs()}
      +sl = {Sz.Slots.funs(Ma.Code.slots(b), s) : R.Funs()}
      +k1 = {in.two(sl, d1, gs, Vm.in.split(sl, d1, gs, h)) : Gc.And(Gc.Funs.in(sl, gs), Gc.Funs.in(d1, gs))}
      +k2 = {in.two(col, d2, gs, Vm.in.split(col, d2, gs, L.snd(Gc.Funs.in(sl, gs), Gc.Funs.in(d1, gs), k1))) : Gc.And(Gc.Funs.in(col, gs), Gc.Funs.in(d2, gs))}
      +k3 = {in.two(cmds, d3, gs, Vm.in.split(cmds, d3, gs, L.snd(Gc.Funs.in(col, gs), Gc.Funs.in(d2, gs), k2))) : Gc.And(Gc.Funs.in(cmds, gs), Gc.Funs.in(d3, gs))}
      +k4 = {in.two(codec, d4, gs, Vm.in.split(codec, d4, gs, L.snd(Gc.Funs.in(cmds, gs), Gc.Funs.in(d3, gs), k3))) : Gc.And(Gc.Funs.in(codec, gs), Gc.Funs.in(d4, gs))}
      +k5 = {in.two(blocks, offers, gs, Vm.in.split(blocks, offers, gs, L.snd(Gc.Funs.in(codec, gs), Gc.Funs.in(d4, gs), k4))) : Gc.And(Gc.Funs.in(blocks, gs), Gc.Funs.in(offers, gs))}
      ((e1, e3), ((L.fst(Gc.Funs.in(cmds, gs), Gc.Funs.in(d3, gs), k3), (L.fst(Gc.Funs.in(codec, gs), Gc.Funs.in(d4, gs), k4), L.fst(Gc.Funs.in(sl, gs), Gc.Funs.in(d1, gs), k1))), (fine, (ec, L.fst(Gc.Funs.in(blocks, gs), Gc.Funs.in(offers, gs), k5)))))

# From the loop to Main.acts
# --------------------------

def free.keep(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(), +n: T.Mem(), +r2: Gc.Regs, +new2: C.Spots(), +old2: C.Spots(), +ed: {Nt.Mem.get(n, 25n) == Nt.Mem.get(m, 25n) : Nt.Wd}, +ec: {Nt.Mem.get(n, 28n) == Nt.Mem.get(m, 28n) : Nt.Wd}, +el: {Nt.Mem.get(n, 38n) == Nt.Mem.get(m, 38n) : Nt.Wd}, h: Sa.Free.at(Fx.Here{m, r, g, new, old})) -> Sa.Free.at(Fx.Here{n, r2, g, new2, old2}):
  match h:
    case Tuple{+d, Tuple{+c, Tuple{+l, Tuple{Tuple{+a1, Tuple{+a2, +a3}}, small}}}}:
      (d, (c, (l, ((Equal.trans(Nt.Wd, Nt.Mem.get(n, 25n), Nt.Mem.get(m, 25n), Nt.Wd.num{d}, ed, a1), (Equal.trans(Nt.Wd, Nt.Mem.get(n, 28n), Nt.Mem.get(m, 28n), Nt.Wd.num{c}, ec, a2), Equal.trans(Nt.Wd, Nt.Mem.get(n, 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{l}, el, a3))), small))))

def frees.keep(s: Sa.Rest, +c: Mx.Cx, +y: Rt.Layout, +ns: Nm.Names, +k: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(), +n: T.Mem(), +i: Nat, +new2: C.Spots(), +old2: C.Spots(), h: Mx.Steer(s, Mc.P.pays(Mx.Cx.p(c)), m, n), f: Frees(s, Fx.Here{m, r, g, new, old})) ->
  Ms.Steers(s, Ms.Built{y, ns, Mc.P.pays(Mx.Cx.p(c))}, Fx.Here{m, r, g, new, old}, Fx.Here{n, Hp.Regs.at(r, i), g, new2, old2}):
  match s h f:
    case Sa.Rest.new{} h _: h
    case Sa.Rest.asked{_} h _: h
    case Sa.Rest.offered{_} Tuple{+x, Tuple{+y1, +z}} f: ((x, (y1, z)), free.keep(m, r, g, new, old, n, Hp.Regs.at(r, i), new2, old2, x, y1, z, f))
    case Sa.Rest.waits{_} Tuple{+x, Tuple{+y1, +z}} f: ((x, (y1, z)), free.keep(m, r, g, new, old, n, Hp.Regs.at(r, i), new2, old2, x, y1, z, f))

def spans.keep(r: Gc.Regs, +m: T.Mem(), +n: T.Mem(), +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(), +new2: C.Spots(), +old2: C.Spots(), +i: Nat, h: Sa.Spans.at(Fx.Here{m, r, g, new, old})) -> Sa.Spans.at(Fx.Here{n, Hp.Regs.at(r, i), g, new2, old2}):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h: h

def next.keep(r: Gc.Regs, +x: Gc.Tree, +n: T.Mem(), +i: Nat, +new: C.Spots(), +old: C.Spots(), h: Ah.Holds(x, n, new, old, Gc.Regs.next(r))) -> Ah.Holds(x, n, new, old, Mk.Regs.next(Hp.Regs.at(r, i))):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h: h

def next.own(r: Gc.Regs, +x: Gc.Tree, +n: T.Mem(), +new: C.Spots(), +old: C.Spots(), h: Ah.Holds(x, n, new, old, Mk.Regs.next(r))) -> Ah.Holds(x, n, new, old, Gc.Regs.next(r)):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h: h

def room.keep(r: Gc.Regs, +i: Nat, +k: Nat, h: Gc.Le(Nat.add(k, i), Hp.Regs.lim(r))) -> Gc.Regs.room(Hp.Regs.at(r, i), k):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h: h

def input.keep(i: Maybe<&2, T8.Bytes()>, +n: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(), h: Mx.In(i, n, new, old)) -> Ms.Input.at(i, Fx.Here{n, r, g, new, old}):
  match i h:
    case Some{+j} h: h
    case None{} _: Unit{}

# FACT: what the loop leaves is what Fun.act gets
def acts.of(+u: Ro.Talk, +p: Mc.Prog, +s: Sa.Rest, +cs: List<&2, Cu.Cut>, +run: Ro.Run, +pl: Sa.Place, +rs: Mt.Rows(), +qs: Mt.Rows(), +ip: Maybe<&2, T8.Bytes()>, +y0: Rt.Layout, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +qr: Fs.Prog, +a: Nat, +c: Nat, +e: Nat, +all: S.Bytes(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(),
  +i: Nat, +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), +fl: Ah.Flats(m, max), +fr: Frees(s, Fx.Here{m, r, g, new, old}), +sp: Sa.Spans.at(Fx.Here{m, r, g, new, old}),
  h: Mx.Fin(Ctx(p, Env0(y, q, max, r, g, a, c, e, all), s, cs, run, pl, rs, m, ip), u, qs, i, n, new2, old2)) ->
  Gc.And(Ms.Rows.same(rs, qs), Ms.Main.acts(Ms.Built{y0, Mc.P.ns(p), Mc.P.pays(p)}, Sa.Role{Fx.Fix{y, q, max, st, ps}, Mc.P.fs(p), Mc.P.b(p), Sz.Slots{a, c}, cs, qr}, run, u, pl, s, qs, ip, Fx.Here{m, r, g, new, old}, Fx.Here{n, Hp.Regs.at(r, i), g, new2, old2})):
  match u h:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{same, Tuple{tk, Tuple{stands, Tuple{Tuple{+ss, Tuple{+xs, Tuple{Tuple{live, Tuple{_, Tuple{tab, Tuple{gsn, _}}}}, Tuple{Tuple{seen, Tuple{few, below}}, wk}}}}, Tuple{r3, Tuple{+ef, Tuple{nx, Tuple{Tuple{tick, Tuple{num, Tuple{steer, bot}}}, inp}}}}}}}}:
      +x = {Ctx(p, Env0(y, q, max, r, g, a, c, e, all), s, cs, run, pl, rs, m, ip) : Mx.Cx}
      (same, (tk, (stands, (((ss, ((xs, tab), (gsn, ((wk, few), (tick, (seen, below)))))), (frees.keep(s, x, y0, Mc.P.ns(p), 0n, m, r, g, new, old, n, i, new2, old2, steer, fr), (num, input.keep(ip, n, Hp.Regs.at(r, i), g, new2, old2, inp)))),
        ((live, Ah.flats.move(m, n, max, ef, fl)), (room.keep(r, i, 3n, r3), (next.keep(r, Sa.Rest.tree(Mc.P.b(p), s, qs), n, i, new2, old2, nx), (bot, spans.keep(r, m, n, g, new, old, new2, old2, i, sp)))))))))

# The step
# --------

# FACT: Rt.run puts the empty input in its low word, and goes to the first command
def run.first(+p: Mc.Prog, +v: V.Env, +ok: V.Ok(v), +lo: Gc.Le(39n, V.E.a(v)), +h: Nat, +f: Ha.Fits(v, h), +found: {Nt.Fun.find(Mc.P.fs(p), Nt.Fn.rt{Rt.Rt.run()}) == Some{Ma.Fun.run(Mc.P.b(p))} : Maybe<&2, Nt.Fun>}, +u: Nat, +n: Nat, +m: T.Mem()) ->
  {Gc.Fn.run(1n+u, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{V.E.e(v)}, Nt.Wd.num{n}], Hs.At(v, h, m), Mc.P.fs(p)) == Mc.Run(p, v, u, 0n, h, Nt.Wds.set(m, 27n, Nt.Wd.nil{})) : Nt.Res}:
  +w = {Nt.Wd.nil{} : Nt.Wd}
  +o = {Nt.Wds.set(m, 27n, w) : T.Mem()}
  +ls = {[Nt.Wd.adr{V.E.e(v)}, Nt.Wd.num{n}] : T.Mem()}
  Do.fun.run(Ma.Fun.run(Mc.P.b(p)), u, ls, Hs.At(v, h, m), Mc.P.fs(p), Mc.Run(p, v, u, 0n, h, o), found, {==},
    (27n, (w, (Hs.At(v, h, o), ({==}, ({==}, (O.store(m, V.E.at(v, h), V.E.g(v), V.E.end(v), 27n, w, Ha.ok.end(v, ok), K.le.trans(28n, 32n, V.E.end(v), {==}, Ha.ok.low(v, ok, h, f)), {==}), ([Nt.Wd.adr{V.E.e(v)}, Nt.Wd.num{0n}], ({==}, {==})))))))))

# what stays in the memory with the empty input
def mem.first(+c: Mx.Cx, +rs: Mt.Rows(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +o: T.Mem(), mv: St.Moves(m, new, old, o, new, old), +e0: {Mx.Cx.m0(c) == m : T.Mem()}, nx: Mx.Next(c, rs, m, new, old), op: Mx.Opened(Mx.Cx.s(c), None{}, c, Mt.Len(Sa.Rows.mines(rs)), m, new, old)) -> Mx.Mem(c, None{}, rs, o, new, old):
  match mv:
    case Tuple{+ke, +sa}: ((%Equal.sym(T.Mem(), Mx.Cx.m0(c), m, e0) : {Nt.Mem.get(o, 1n) == Nt.Mem.get(_, 1n) : Nt.Wd}; Mx.same.flat(m, o, sa)),
      (Ah.keep(Sa.Rest.tree(Mx.Cx.b(c), Mx.Cx.s(c), rs), m, new, old, o, new, old, ke, Gc.Regs.next(V.E.r(Mx.Cx.v(c))), nx), (Mx.opened.moves(Mx.Cx.s(c), None{}, c, Mt.Len(Sa.Rows.mines(rs)), m, new, old, o, new, old, (ke, sa), op), Unit{})))

# enough steps for the row, after the one of Rt.run
def steps.first(+n: Nat, +c: Nat, +u: Nat, +h: Gc.Le(Ms.Row.steps(n, c), 1n+u)) -> Gc.Le(Nat.add(Mx.W(n), 48n+c), u):
  L.lin([Mx.W(n), Nat.mul(16n, n), c, u], L.P{L.V{0n}, L.P{L.C{48n}, L.V{2n}}}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.P{L.C{64n}, L.V{2n}}}, L.P{L.C{1n}, L.V{3n}}}], (Mx.mul.low(n), (h, Unit{})), {==})

# what the law says, for the row bs in the memory
def Goes(+c: Mx.Cx, +y0: Rt.Layout, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +qr: Fs.Prog, +a: Nat, +k: Nat, +sy: Sr.Says(), +u: Ro.Talk, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(), +d: Nat, +z: Nt.Res) -> Type:
  Ms.Row.goes(Ms.Built{y0, Mc.P.ns(Mx.Cx.p(c)), Mc.P.pays(Mx.Cx.p(c))}, Sa.Role{Fx.Fix{y, q, max, st, ps}, Mc.P.fs(Mx.Cx.p(c)), Mc.P.b(Mx.Cx.p(c)), Sz.Slots{a, k}, Mx.Cx.cuts(c), qr}, Mx.Cx.run(c), u, Mx.Cx.pl(c), Mx.Cx.s(c), Mx.Cx.rs0(c), sy, Fx.Here{m, r, g, new, old}, d, z)

def act.pair(+p: Mc.Prog, +s: Sa.Rest, +cs: List<&2, Cu.Cut>, +run: Ro.Run, +pl: Sa.Place, +rs: Mt.Rows(), +qs: Mt.Rows(), +y0: Rt.Layout, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +qr: Fs.Prog, +a: Nat, +c: Nat, +e: Nat, +sy: Sr.Says(), +u: Ro.Talk, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(), +d: Nat, +y1: Nt.Res, +i: Nat, +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), +f: Nat,
  +eq: {1n+d == 2n+Nat.add(My.Length(sy), f) : Nat}, +er: {y1 == Gc.Fn.run(f, Nt.Fn.rt{Ma.Code.act(Mc.P.b(p))}, Nil{}, Hp.State.of(n, Hp.Regs.at(r, i), g), Mc.P.fs(p)) : Nt.Res}, right: H.Mines.right(run, Sa.Rows.mines(qs)),
  h: Gc.And(Ms.Rows.same(rs, qs), Ms.Main.acts(Ms.Built{y0, Mc.P.ns(p), Mc.P.pays(p)}, Sa.Role{Fx.Fix{y, q, max, st, ps}, Mc.P.fs(p), Mc.P.b(p), Sz.Slots{a, c}, cs, qr}, run, u, pl, s, qs, Ms.Says.input(sy), Fx.Here{m, r, g, new, old}, Fx.Here{n, Hp.Regs.at(r, i), g, new2, old2}))) ->
  Goes(Ctx(p, Env0(y, q, max, r, g, a, c, e, Sr.Says.row(sy)), s, cs, run, pl, rs, m, Ms.Says.input(sy)), y0, y, q, max, st, ps, qr, a, c, sy, u, m, r, g, new, old, 1n+d, y1):
  match h:
    case Tuple{same, acts}: Inr{(qs, (Fx.Here{n, Hp.Regs.at(r, i), g, new2, old2}, (f, (eq, (er, (same, (acts, right)))))))}

def act.goes(+p: Mc.Prog, +s: Sa.Rest, +cs: List<&2, Cu.Cut>, +run: Ro.Run, +pl: Sa.Place, +rs: Mt.Rows(), +qs: Mt.Rows(), +y0: Rt.Layout, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +qr: Fs.Prog, +a: Nat, +c: Nat, +e: Nat, +sy: Sr.Says(), +u: Ro.Talk, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(), +d: Nat, +y1: Nt.Res, +z: Nt.Res, +ez: {y1 == z : Nt.Res},
  +fl: Ah.Flats(m, max), +fr: Frees(s, Fx.Here{m, r, g, new, old}), +sp: Sa.Spans.at(Fx.Here{m, r, g, new, old}), right: H.Mines.right(run, Sa.Rows.mines(qs)),
  h: Mx.Goes.act(Ctx(p, Env0(y, q, max, r, g, a, c, e, Sr.Says.row(sy)), s, cs, run, pl, rs, m, Ms.Says.input(sy)), u, My.Length(sy), d, z, qs)) ->
  Goes(Ctx(p, Env0(y, q, max, r, g, a, c, e, Sr.Says.row(sy)), s, cs, run, pl, rs, m, Ms.Says.input(sy)), y0, y, q, max, st, ps, qr, a, c, sy, u, m, r, g, new, old, 1n+d, y1):
  match h:
    case Tuple{+i, Tuple{+n, Tuple{+new2, Tuple{+old2, Tuple{+f, Tuple{+eq, Tuple{+er, fin}}}}}}}:
      act.pair(p, s, cs, run, pl, rs, qs, y0, y, q, max, st, ps, qr, a, c, e, sy, u, m, r, g, new, old, d, y1, i, n, new2, old2, f, Equal.cong(Nat, Nat, x => 1n+x, d, 1n+Nat.add(My.Length(sy), f), eq),
        Equal.trans(Nt.Res, y1, z, Gc.Fn.run(f, Nt.Fn.rt{Ma.Code.act(Mc.P.b(p))}, Nil{}, Hp.State.of(n, Hp.Regs.at(r, i), g), Mc.P.fs(p)), ez, er), right,
        acts.of(u, p, s, cs, run, pl, rs, qs, Ms.Says.input(sy), y0, y, q, max, st, ps, qr, a, c, e, Sr.Says.row(sy), m, r, g, new, old, i, n, new2, old2, fl, fr, sp, fin))

def ends.goes(+p: Mc.Prog, +s: Sa.Rest, +cs: List<&2, Cu.Cut>, +run: Ro.Run, +pl: Sa.Place, +rs: Mt.Rows(), +y0: Rt.Layout, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +qr: Fs.Prog, +a: Nat, +c: Nat, +e: Nat, +sy: Sr.Says(), +u: Ro.Talk, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(), +d: Nat, +y1: Nt.Res, +z: Nt.Res, +ez: {y1 == z : Nt.Res},
  +fl: Ah.Flats(m, max), +fr: Frees(s, Fx.Here{m, r, g, new, old}), +sp: Sa.Spans.at(Fx.Here{m, r, g, new, old}), h: Mx.Ends(Ctx(p, Env0(y, q, max, r, g, a, c, e, Sr.Says.row(sy)), s, cs, run, pl, rs, m, Ms.Says.input(sy)), u, My.Length(sy), d, z)) ->
  Goes(Ctx(p, Env0(y, q, max, r, g, a, c, e, Sr.Says.row(sy)), s, cs, run, pl, rs, m, Ms.Says.input(sy)), y0, y, q, max, st, ps, qr, a, c, sy, u, m, r, g, new, old, 1n+d, y1):
  match h:
    case Inl{Tuple{t, +er}}: Inl{(t, Equal.trans(Nt.Res, y1, z, Nt.Res.ret{Nt.Status.none(), t}, ez, er))}
    case Inr{Tuple{+qs, Tuple{b, right}}}: act.goes(p, s, cs, run, pl, rs, qs, y0, y, q, max, st, ps, qr, a, c, e, sy, u, m, r, g, new, old, d, y1, z, ez, fl, fr, sp, right, b)

# FACT: the row, when it is in the memory as its fields
def row.fields(+t: Ro.Talk, +p: Mc.Prog, +s: Sa.Rest, +cs: List<&2, Cu.Cut>, +run: Ro.Run, +pl: Sa.Place, +rs: Mt.Rows(), +y0: Rt.Layout, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +qr: Fs.Prog, +a: Nat, +c: Nat, +e: Nat, +sy: Sr.Says(), +u: Ro.Talk, +cl: Mr.Cl(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(), +d: Nat, +n: Nat,
  +fine: Gc.Layout.fine(y), +ey: {y == Sz.Layout.role(y0) : Rt.Layout}, +es: {Sz.Slots{a, c} == Sz.Slots.of(y0) : Sz.Slots}, +fit: Ms.Slots.fit(y0), +found: {Nt.Fun.find(Mc.P.fs(p), Nt.Fn.rt{Rt.Rt.run()}) == Some{Ma.Fun.run(Mc.P.b(p))} : Maybe<&2, Nt.Fun>}, +linked: Mc.Linked(p, Env0(y, q, max, r, g, a, c, e, Sr.Says.row(sy))), +th: There(y, Sr.Says.row(sy), e, m, r), +steps: Gc.Le(Ms.Row.steps(By.len(Sr.Says.row(sy)), c), 1n+d),
  +hear: {Ro.Says.hear(sy, True{}, Ns.Names.of(Mc.P.ns(p), Mc.P.us(p)), t) == Some{Ro.Heard{u, cl}} : Mr.Hr()}, right: H.Mines.right(run, Sa.Rows.mines(rs)), hold: Ro.Claims.hold(run, cl), h: All(t, Ctx(p, Env0(y, q, max, r, g, a, c, e, Sr.Says.row(sy)), s, cs, run, pl, rs, m, Ms.Says.input(sy)), y, q, max, st, ps, rs, a, c, m, r, g, new, old)) ->
  Goes(Ctx(p, Env0(y, q, max, r, g, a, c, e, Sr.Says.row(sy)), s, cs, run, pl, rs, m, Ms.Says.input(sy)), y0, y, q, max, st, ps, qr, a, c, sy, u, m, r, g, new, old, 1n+d, Gc.Fn.run(1n+d, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{e}, Nt.Wd.num{n}], Hp.State.of(m, r, g), Mc.P.fs(p))):
  match t th h:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{+wds, Tuple{+st1, Tuple{+hi, Tuple{+r2, +r3}}}} Tuple{Tuple{+ss, Tuple{+xs, Tuple{+tab, Tuple{+gsn, Tuple{+off, Tuple{+spk, Tuple{+std, Tuple{+nx, +op}}}}}}}}, Tuple{+fr, Tuple{Tuple{+live, +fl}, +sp}}}:
      +all = {Sr.Says.row(sy) : S.Bytes()}
      +v = {Env0(y, q, max, r, g, a, c, e, all) : V.Env}
      +ip = {Ms.Says.input(sy) : Maybe<&2, T8.Bytes()>}
      +x = {Ctx(p, v, s, cs, run, pl, rs, m, ip) : Mx.Cx}
      +hp = Gc.Regs.hp(r)
      +ok = {L.fst(V.Ok(v), S.Room(all, e, Gc.Regs.end(r), g), ok.of(y, y0, q, max, r, g, new, old, a, c, e, all, m, fine, live, ey, es, fit, (wds, (st1, (hi, (r2, r3)))))) : V.Ok(v)}
      +lo = {low.start(y0, a, c, es, fit) : Gc.Le(39n, a)}
      +own = {Equal.sym(Gc.Regs, Hp.Regs.at(r, hp), r, Rs.at.own(r)) : {r == Hp.Regs.at(r, hp) : Gc.Regs}}
      +l3 = {room.own(r, 3n, r3) : Gc.Le(3n+hp, Hp.Regs.lim(r))}
      +f = {(hi, Mx.lim.most(x, hp, K.le.trans(hp, 3n+hp, Hp.Regs.lim(r), L.le.up(3n, hp), l3))) : Ha.Fits(v, hp)}
      +t0 = {((%own : Hp.Live(y, q, max, _, g, new, old); live), (Ah.keeps.refl(m, new, old), (tab, (gsn, (Unit{}, (C.lows.refl(a, m), (wds, K.le.refl(hp)))))))) : St.Core(v, got, hp, m, new, old, ss, xs)}
      +w = {Nt.Wd.nil{} : Nt.Wd}
      +o = {Nt.Wds.set(m, 27n, w) : T.Mem()}
      +ci = {St.core.input(v, ok, got, hp, m, new, old, ss, xs, w, t0) : Gc.And(St.Core(v, got, hp, o, new, old, ss, xs), St.Moves(m, new, old, o, new, old))}
      +z = {Mx.Sx{None{}, got, sent, lent, wait, open, work, rest, asked, rs, Nil{}, hp, o, new, old, ss, xs} : Mx.Sx}
      +run0 = {(%Rs.at.own(r) : {Gc.Fn.run(1n+d, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{e}, Nt.Wd.num{n}], Hp.State.of(m, _, g), Mc.P.fs(p)) == Mx.X.run(x, d, z) : Nt.Res}; run.first(p, v, ok, lo, hp, f, found, d, n, m)) :
        {Gc.Fn.run(1n+d, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{e}, Nt.Wd.num{n}], Hp.State.of(m, r, g), Mc.P.fs(p)) == Mx.X.run(x, d, z) : Nt.Res}}
      ends.goes(p, s, cs, run, pl, rs, y0, y, q, max, st, ps, qr, a, c, e, sy, u, m, r, g, new, old, d, Gc.Fn.run(1n+d, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{e}, Nt.Wd.num{n}], Hp.State.of(m, r, g), Mc.P.fs(p)), Mx.X.run(x, d, z), run0, fl, fr, sp,
        Mw.loop(sy, d, x, (ok, (lo, linked)))(z)(({==}, (L.fst(St.Core(v, got, hp, o, new, old, ss, xs), St.Moves(m, new, old, o, new, old), ci), ((room.own(r, Nat.add(By.len(all), By.len(all)), r2), l3), (steps.first(By.len(all), c, d, steps), (off, (spk, (std, (Mt.same.refl(rs),
          (mem.first(x, rs, m, new, old, o, L.snd(St.Core(v, got, hp, o, new, old, ss, xs), St.Moves(m, new, old, o, new, old), ci), {==}, next.own(r, Sa.Rest.tree(Mc.P.b(p), s, rs), m, new, old, nx), op), {==}))))))))))(right)(u)(cl)(hear)(hold))

# FACT: the row, as Ro.Says.bytes writes it
def row.bytes(+t: Ro.Talk, +p: Mc.Prog, +s: Sa.Rest, +cs: List<&2, Cu.Cut>, +run: Ro.Run, +pl: Sa.Place, +rs: Mt.Rows(), +y0: Rt.Layout, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +qr: Fs.Prog, +a: Nat, +c: Nat, +e: Nat, +sy: Sr.Says(), +u: Ro.Talk, +cl: Mr.Cl(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(), +d: Nat,
  +fine: Gc.Layout.fine(y), +ey: {y == Sz.Layout.role(y0) : Rt.Layout}, +es: {Sz.Slots{a, c} == Sz.Slots.of(y0) : Sz.Slots}, +fit: Ms.Slots.fit(y0), +found: {Nt.Fun.find(Mc.P.fs(p), Nt.Fn.rt{Rt.Rt.run()}) == Some{Ma.Fun.run(Mc.P.b(p))} : Maybe<&2, Nt.Fun>}, +linked: Mc.Linked(p, Env0(y, q, max, r, g, a, c, e, Sr.Says.row(sy))), +th: There(y, Ro.Says.bytes(sy), e, m, r), +steps: Gc.Le(Ms.Row.steps(By.len(Ro.Says.bytes(sy)), c), 1n+d),
  +hear: {Ro.Says.hear(sy, True{}, Ns.Names.of(Mc.P.ns(p), Mc.P.us(p)), t) == Some{Ro.Heard{u, cl}} : Mr.Hr()}, +live: Hp.Live(y, q, max, r, g, new, old), right: H.Mines.right(run, Sa.Rows.mines(rs)), hold: Ro.Claims.hold(run, cl), h: All(t, Ctx(p, Env0(y, q, max, r, g, a, c, e, Sr.Says.row(sy)), s, cs, run, pl, rs, m, Ms.Says.input(sy)), y, q, max, st, ps, rs, a, c, m, r, g, new, old)) ->
  Goes(Ctx(p, Env0(y, q, max, r, g, a, c, e, Sr.Says.row(sy)), s, cs, run, pl, rs, m, Ms.Says.input(sy)), y0, y, q, max, st, ps, qr, a, c, sy, u, m, r, g, new, old, 1n+d, Gc.Fn.run(1n+d, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{e}, Nt.Wd.num{By.len(Ro.Says.bytes(sy))}], Hp.State.of(m, r, g), Mc.P.fs(p))):
  +bs = Ro.Says.bytes(sy)
  +end = Gc.Regs.end(r)
  +eb = {Sr.says.row(sy, e, end, g, L.snd(V.Ok(Env0(y, q, max, r, g, a, c, e, bs)), S.Room(bs, e, end, g), ok.of(y, y0, q, max, r, g, new, old, a, c, e, bs, m, fine, live, ey, es, fit, th))) : {bs == Sr.Says.row(sy) : S.Bytes()}}
  row.fields(t, p, s, cs, run, pl, rs, y0, y, q, max, st, ps, qr, a, c, e, sy, u, cl, m, r, g, new, old, d, By.len(bs), fine, ey, es, fit, found, linked, (%eb : There(y, _, e, m, r); th), (%eb : Gc.Le(Ms.Row.steps(By.len(_), c), 1n+d); steps), hear, right, hold, h)

# The law
# -------

def fuel.none(+n: Nat, +c: Nat, -G: Type, +h: Gc.Le(Ms.Row.steps(n, c), 0n)) -> G:
  K.ff(G, K.le.trans(64n+c, Ms.Row.steps(n, c), 0n, L.le.up(Nat.mul(16n, n), 64n+c), h))

# the same with the place of the row, and what a program has, in one piece
def there.of(y: Rt.Layout, +ss: Sr.Says(), +e: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(), h: Ms.Row.there(y, ss, e, Fx.Here{m, r, g, new, old})) -> There(y, Ro.Says.bytes(ss), e, m, r):
  h

def all.live(+t: Ro.Talk, +x: Mx.Cx, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +rs: Mt.Rows(), +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(), h: All(t, x, y, q, max, st, ps, rs, a, c, m, r, g, new, old)) -> Hp.Live(y, q, max, r, g, new, old):
  (_, (_, ((x1, _), _))) = h
  x1

def row.go(w: Ms.Built, +names: B.Names, r: Sa.Role, h: Fx.Here, qn: Nat, +t: Ro.Talk, +run: Ro.Run, +pl: Sa.Place, +s: Sa.Rest, +rs: Mt.Rows(), +sy: Sr.Says(), +u: Ro.Talk, +cl: Mr.Cl(), +e: Nat, built: Ms.Main.built(w, names, r), steps: Ms.Main.steps(r, run, t, pl, s, rs, h), right: H.Mines.right(run, Sa.Rows.mines(rs)), +hear: {Ro.Says.hear(sy, True{}, names, t) == Some{Ro.Heard{u, cl}} : Mr.Hr()}, hold: Ro.Claims.hold(run, cl),
  there: Ms.Row.there(Ms.Role.y(r), sy, e, h), +le: Gc.Le(Ms.Row.steps(By.len(Ro.Says.bytes(sy)), Ms.Role.slots(r)), qn)) -> Ms.Row.goes(w, r, run, u, pl, s, rs, sy, h, qn, Gc.Fn.run(qn, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{e}, Nt.Wd.num{By.len(Ro.Says.bytes(sy))}], Fx.Here.state(h), Ms.Role.funs(r))):
  match w r h qn built steps there:
    case +w Sa.Role{Fx.Fix{+y, +q, +max, +st, +ps}, +gs, +b, Sz.Slots{+a, +c}, +cs, +qr} +h 0n _ _ _:
      fuel.none(By.len(Ro.Says.bytes(sy)), c, Ms.Row.goes(w, Sa.Role{Fx.Fix{y, q, max, st, ps}, gs, b, Sz.Slots{a, c}, cs, qr}, run, u, pl, s, rs, sy, h, 0n, Gc.Fn.run(0n, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{e}, Nt.Wd.num{By.len(Ro.Says.bytes(sy))}], Fx.Here.state(h), gs)), le)
    case Ms.Built{+y0, +ns, +pays} Sa.Role{Fx.Fix{+y, +q, +max, +st, +ps}, +gs, +b, Sz.Slots{+a, +c}, +cs, +qr} Fx.Here{+m, +r, +g, +new, +old} 1n+(+d) Tuple{Tuple{+ey, Tuple{+es, +fit}}, Tuple{Tuple{_, Tuple{+nf, Tuple{+us, +en}}}, Tuple{Tuple{+fine, _}, Tuple{+found, +funs}}}} +hs +th:
      +p = {Mc.Prog{b, pays, gs, ns, us} : Mc.Prog}
      +v = {Env0(y, q, max, r, g, a, c, e, Sr.Says.row(sy)) : V.Env}
      +x = {Ctx(p, v, s, cs, run, pl, rs, m, Ms.Says.input(sy)) : Mx.Cx}
      +al = {all.of(s, p, v, cs, run, pl, Ms.Says.input(sy), t, y, q, max, st, ps, qr, rs, a, c, m, r, g, new, old, hs) : All(t, x, y, q, max, st, ps, rs, a, c, m, r, g, new, old)}
      row.bytes(t, p, s, cs, run, pl, rs, y0, y, q, max, st, ps, qr, a, c, e, sy, u, cl, m, r, g, new, old, d, fine, ey, es, fit, found, linked.of(b, Sz.Layout.role(y0), y0, pays, ns, us, gs, v, nf, {==}, funs), there.of(y, sy, e, m, r, g, new, old, th), le, (%en : {Ro.Says.hear(sy, True{}, _, t) == Some{Ro.Heard{u, cl}} : Mr.Hr()}; hear),
        all.live(t, x, y, q, max, st, ps, rs, a, c, m, r, g, new, old, al), right, hold, al)

# LAW
def is_right() -> Ms.Row.is_right():
  +w => +names => +r => built => +run => +t => +p => +s => +rs => +h => steps => right => +ss => +u => +cl => +hear => hold => +a => there => +q => +le => row.go(w, names, r, h, q, t, run, p, s, rs, ss, u, cl, a, built, steps, right, hear, hold, there, le)

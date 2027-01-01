# roles: each command of the row of a main
# ========================================
#
# From what holds before a command to what holds after it (Holds in main_row_step.bend). ends.next then counts the step.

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

# Where it goes on
# ----------------

def Run1(+c: Mx.Cx, +u: Nat, +z: Mx.Sx) -> Nt.Res:
  Mx.X.run(c, 1n+u, z)

def Length(+sy: Sr.Says()) -> Nat:
  List.length(&2, Ro.Say<T8.Bytes()>, sy)

# the talk with other cells and offers
def Talk2(+z: Mx.Sx, +got: Ro.Blocks(), +open: Mt.Opens()) -> Ro.Talk:
  Mr.Talk1(got, Mx.X.sent(z), Mx.X.lent(z), Mx.X.wait(z), open, Mx.X.work(z), Mx.X.rest(z), Mx.X.asked(z))

def Hears(+c: Mx.Cx, +sy: Sr.Says(), +t: Ro.Talk, +ut: Ro.Talk, +es: Mr.Cl()) -> Data:
  {Ro.Says.hear(sy, True{}, Mx.Cx.names(c), t) == Some{Ro.Heard{ut, es}} : Mr.Hr()}

def Speaks(+c: Mx.Cx, +t: Ro.Talk, +rs: Mt.Rows(), +acc: Maybe<&2, T8.Bytes()>) -> Data:
  Mr.Speaks(t, Mx.Cx.s(c), Mt.Len(Sa.Rows.mines(rs)), acc, Mx.Cx.pl(c))

def Stands(+c: Mx.Cx, +rs: Mt.Rows()) -> Data:
  Mr.Stands(Mx.Cx.s(c), Mx.Cx.b(c), Mx.Cx.cuts(c), Mx.Cx.run(c), Mx.Cx.pl(c), rs)

def Fits(+c: Mx.Cx, +l: Nat, +top: Nat, +u: Nat) -> Data:
  Gc.And(Gc.Le(1n, l), Gc.And(Gc.Le(2n+Nat.add(Nat.add(l, l), top), Mx.Cx.lim(c)), Gc.Le(Nat.add(Mx.W(l), 48n+V.E.c(Mx.Cx.v(c))), u)))

def room.at(+l: Nat, +i: Nat, +top: Nat, +lim: Nat, +some: Gc.Le(1n, l), +b: Gc.Le(2n+Nat.add(Nat.add(l, l), top), lim), +a: Gc.Le(i, top)) -> Gc.And(Gc.Le(Nat.add(Nat.add(l, l), i), lim), Gc.Le(3n+i, lim)):
  (L.lin([l, i, top, lim], L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.V{3n}, [L.F{L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{0n}}, L.V{2n}}}, L.V{3n}}, L.F{L.V{1n}, L.V{2n}}], (b, (a, Unit{})), {==}),
    L.lin([l, i, top, lim], L.P{L.C{3n}, L.V{1n}}, L.V{3n}, [L.F{L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{0n}}, L.V{2n}}}, L.V{3n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.C{1n}, L.V{0n}}], (b, (a, (some, Unit{}))), {==}))

def room.of(+c: Mx.Cx, +l: Nat, +i: Nat, +top: Nat, +u: Nat, +ft: Fits(c, l, top, u), +a: Gc.Le(i, top)) -> Gc.And(Mx.Room(c, l, i), Gc.Le(Nat.add(Mx.W(l), 48n+V.E.c(Mx.Cx.v(c))), u)):
  match ft:
    case Tuple{+some, Tuple{+b, +s}}: (room.at(l, i, top, Mx.Cx.lim(c), some, b, a), s)

# FACT: after a command without an input
def comes.step(+c: Mx.Cx, +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +got: Ro.Blocks(), +open: Mt.Opens(), +rs: Mt.Rows(), +top: Nat, +ut: Ro.Talk, +es: Mr.Cl(), +ft: Fits(c, Mx.Len(Sr.Says.row(sy)), top, u), +few: Gc.Le(Mt.Len(Sa.Rows.mines(rs)), Ma.Open.most()), +below: H.Opens.below(open, Mt.Len(Sa.Rows.mines(rs))),
  +speaks: Speaks(c, Talk2(z, got, open), rs, Mx.X.acc(z)), +stands: Stands(c, rs), +same: Ms.Rows.same(Mx.Cx.rs0(c), rs), +mem: Mx.Mem(c, Mx.X.acc(z), rs, Mx.X.m(z), Mx.X.new(z), Mx.X.old(z)), +input: {Mx.Join(Mx.X.acc(z), Ms.Says.input(sy)) == Mx.Cx.i(c) : Maybe<&2, T8.Bytes()>}, +hear: Hears(c, sy, Talk2(z, got, open), ut, es),
  rec: Mx.Goal(c, sy, u), hold: Ro.Claims.hold(Mx.Cx.run(c), es), right: H.Mines.right(Mx.Cx.run(c), Sa.Rows.mines(rs)), g: Mc.Comes(Mx.Cx.p(c), Mx.Cx.v(c), u, got, Sa.Rows.mines(rs), open, Sr.Says.row(sy), Mx.X.h(z), top, Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), Run1(c, u, z))) ->
  Mx.Ends(c, ut, 1n+Length(sy), 1n+u, Run1(c, u, z)):
  match g:
    case Tuple{+bs, Tuple{+i, Tuple{+n, Tuple{+new2, Tuple{+old2, Tuple{+ss, Tuple{+xs, Tuple{+run, Tuple{Tuple{Tuple{+lo, +hi}, +cuts}, Tuple{+core, Tuple{+near, +seen}}}}}}}}}}}:
      +acc = Mx.X.acc(z)
      +l = Mx.Len(Sr.Says.row(sy))
      +z2 = {Mx.Sx{acc, got, Mx.X.sent(z), Mx.X.lent(z), Mx.X.wait(z), open, Mx.X.work(z), Mx.X.rest(z), Mx.X.asked(z), rs, bs, i, n, new2, old2, ss, xs} : Mx.Sx}
      +rm = {room.of(c, l, i, top, u, ft, hi) : Gc.And(Mx.Room(c, l, i), Gc.Le(Nat.add(Mx.W(l), 48n+V.E.c(Mx.Cx.v(c))), u))}
      Mx.ends.next(c, ut, Length(sy), u, Run1(c, u, z), Mx.X.run(c, u, z2), run,
        rec(z2)((cuts, (core, (L.fst(Mx.Room(c, l, i), Gc.Le(Nat.add(Mx.W(l), 48n+V.E.c(Mx.Cx.v(c))), u), rm), (L.snd(Mx.Room(c, l, i), Gc.Le(Nat.add(Mx.W(l), 48n+V.E.c(Mx.Cx.v(c))), u), rm), ((seen, (few, below)), (speaks, (stands, (same,
          (Mx.mem.near(c, acc, rs, Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), n, new2, old2, near, mem), input))))))))))(right)(ut)(es)(hear)(hold))

def goes.step(+c: Mx.Cx, +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +got: Ro.Blocks(), +open: Mt.Opens(), +rs: Mt.Rows(), +top: Nat, +ut: Ro.Talk, +es: Mr.Cl(), +ft: Fits(c, Mx.Len(Sr.Says.row(sy)), top, u), +few: Gc.Le(Mt.Len(Sa.Rows.mines(rs)), Ma.Open.most()), +below: H.Opens.below(open, Mt.Len(Sa.Rows.mines(rs))),
  +speaks: Speaks(c, Talk2(z, got, open), rs, Mx.X.acc(z)), +stands: Stands(c, rs), +same: Ms.Rows.same(Mx.Cx.rs0(c), rs), +mem: Mx.Mem(c, Mx.X.acc(z), rs, Mx.X.m(z), Mx.X.new(z), Mx.X.old(z)), +input: {Mx.Join(Mx.X.acc(z), Ms.Says.input(sy)) == Mx.Cx.i(c) : Maybe<&2, T8.Bytes()>}, +hear: Hears(c, sy, Talk2(z, got, open), ut, es),
  rec: Mx.Goal(c, sy, u), hold: Ro.Claims.hold(Mx.Cx.run(c), es), right: H.Mines.right(Mx.Cx.run(c), Sa.Rows.mines(rs)), g: Mc.Goes(Mx.Cx.p(c), Mx.Cx.v(c), u, got, Sa.Rows.mines(rs), open, Sr.Says.row(sy), Mx.X.h(z), top, Mx.X.m(z), Mx.X.new(z), Mx.X.old(z), Run1(c, u, z))) ->
  Mx.Ends(c, ut, 1n+Length(sy), 1n+u, Run1(c, u, z)):
  match g:
    case Inl{Tuple{+t, +e}}: Inl{(t, e)}
    case Inr{g}: comes.step(c, sy, u, z, got, open, rs, top, ut, es, ft, few, below, speaks, stands, same, mem, input, hear, rec, hold, right, g)

# the memory before the input
def Base(+c: Mx.Cx, +rs: Mt.Rows(), +o: T.Mem(), +new: C.Spots(), +old: C.Spots()) -> Data:
  Gc.And({Nt.Mem.get(o, 1n) == Nt.Mem.get(Mx.Cx.m0(c), 1n) : Nt.Wd}, Gc.And(Mx.Next(c, rs, o, new, old), Mx.Lows(c, Mt.Len(Sa.Rows.mines(rs)), o, new, old)))

def mem.brings(+c: Mx.Cx, +j: T8.Bytes(), +rs: Mt.Rows(), +o: T.Mem(), +new: C.Spots(), +old: C.Spots(), +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots(), mv: St.Moves(o, new, old, n, new2, old2), +hw: Ah.Holds(Re.Tree.of(Fs.Bytes.val(j)), n, new2, old2, Nt.Mem.get(n, 27n)), b: Base(c, rs, o, new, old)) -> Mx.Mem(c, Some{j}, rs, n, new2, old2):
  match mv b:
    case Tuple{+ke, +sa} Tuple{+f, Tuple{nx, lw}}:
      +k = Mt.Len(Sa.Rows.mines(rs))
      (Equal.trans(Nt.Wd, Nt.Mem.get(n, 1n), Nt.Mem.get(o, 1n), Nt.Mem.get(Mx.Cx.m0(c), 1n), Mx.same.flat(o, n, sa), f), (Ah.keep(Sa.Rest.tree(Mx.Cx.b(c), Mx.Cx.s(c), rs), o, new, old, n, new2, old2, ke, Gc.Regs.next(V.E.r(Mx.Cx.v(c))), nx),
        (Mx.opened.some(Mx.Cx.s(c), j, c, k, n, new2, old2, Mx.lows.moves(c, k, o, new, old, n, new2, old2, (ke, sa), lw)), hw)))

# FACT: after a command with the input j
def brings.step(+c: Mx.Cx, +sy: Sr.Says(), +u: Nat, +z: Mx.Sx, +j: T8.Bytes(), +more: Mr.Bl(), +top: Nat, +ut: Ro.Talk, +es: Mr.Cl(), +o: T.Mem(), +ft: Fits(c, Mx.Len(Sr.Says.row(sy)), top, u), +few: Gc.Le(Mt.Len(Mx.X.ms(z)), Ma.Open.most()), +below: H.Opens.below(Mx.X.open(z), Mt.Len(Mx.X.ms(z))),
  +speaks: Speaks(c, Mr.Talk1(Mx.X.got(z), Mx.X.sent(z), Mx.X.lent(z), Ro.Wait.none{}, Mx.X.open(z), Mx.X.work(z), more, Mx.X.asked(z)), Mx.X.rs(z), Some{j}), +stands: Stands(c, Mx.X.rs(z)), +same: Ms.Rows.same(Mx.Cx.rs0(c), Mx.X.rs(z)), +mem: Base(c, Mx.X.rs(z), o, Mx.X.new(z), Mx.X.old(z)), +input: {Some{j} == Mx.Cx.i(c) : Maybe<&2, T8.Bytes()>},
  +hear: Hears(c, sy, Mr.Talk1(Mx.X.got(z), Mx.X.sent(z), Mx.X.lent(z), Ro.Wait.none{}, Mx.X.open(z), Mx.X.work(z), more, Mx.X.asked(z)), ut, es),
  rec: Mx.Goal(c, sy, u), hold: Ro.Claims.hold(Mx.Cx.run(c), es), right: H.Mines.right(Mx.Cx.run(c), Mx.X.ms(z)), g: Mi.Brings(Mx.Cx.p(c), Mx.Cx.v(c), u, Mx.X.got(z), Mx.X.ms(z), Mx.X.open(z), j, Sr.Says.row(sy), Mx.X.h(z), top, o, Mx.X.new(z), Mx.X.old(z), Run1(c, u, z))) ->
  Mx.Ends(c, ut, 1n+Length(sy), 1n+u, Run1(c, u, z)):
  match g:
    case Tuple{+bs, Tuple{+i, Tuple{+n, Tuple{+new2, Tuple{+old2, Tuple{+ss, Tuple{+xs, Tuple{+run, Tuple{Tuple{Tuple{+lo, +hi}, +cuts}, Tuple{+core, Tuple{Tuple{+mv, +hw}, +seen}}}}}}}}}}}:
      +l = Mx.Len(Sr.Says.row(sy))
      +rs = Mx.X.rs(z)
      +z2 = {Mx.Sx{Some{j}, Mx.X.got(z), Mx.X.sent(z), Mx.X.lent(z), Ro.Wait.none{}, Mx.X.open(z), Mx.X.work(z), more, Mx.X.asked(z), rs, bs, i, n, new2, old2, ss, xs} : Mx.Sx}
      +rm = {room.of(c, l, i, top, u, ft, hi) : Gc.And(Mx.Room(c, l, i), Gc.Le(Nat.add(Mx.W(l), 48n+V.E.c(Mx.Cx.v(c))), u))}
      Mx.ends.next(c, ut, Length(sy), u, Run1(c, u, z), Mx.X.run(c, u, z2), run,
        rec(z2)((cuts, (core, (L.fst(Mx.Room(c, l, i), Gc.Le(Nat.add(Mx.W(l), 48n+V.E.c(Mx.Cx.v(c))), u), rm), (L.snd(Mx.Room(c, l, i), Gc.Le(Nat.add(Mx.W(l), 48n+V.E.c(Mx.Cx.v(c))), u), rm), ((seen, (few, below)), (speaks, (stands, (same,
          (mem.brings(c, j, rs, o, Mx.X.new(z), Mx.X.old(z), n, new2, old2, mv, hw, mem), input))))))))))(right)(ut)(es)(hear)(hold))

# What each command needs
# -----------------------

def Before(+c: Mx.Cx, +s: Ro.Say<T8.Bytes()>, +sy: Sr.Says(), +u: Nat, +z: Mx.Sx) -> Data:
  Mx.Holds(c, Sr.Say.row(s, Sr.Says.row(sy)), Ms.Say.input(s, Ms.Says.input(sy)), 1n+u, z)

# n: the words that a command takes on the heap
def fits.with(+r: Nat, +l: Nat, +n: Nat, +h: Nat, +lim: Nat, a: Gc.Le(2n+Nat.add(Nat.add(l, l), n), Nat.add(r, r)), b: Gc.Le(Nat.add(Nat.add(r, r), h), lim)) -> Gc.Le(2n+Nat.add(Nat.add(l, l), Nat.add(n, h)), lim):
  L.lin([r, l, n, h, lim], L.P{L.C{2n}, L.P{L.P{L.V{1n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}}, L.V{4n}, [L.F{L.P{L.C{2n}, L.P{L.P{L.V{1n}, L.V{1n}}, L.V{2n}}}, L.P{L.V{0n}, L.V{0n}}}, L.F{L.P{L.P{L.V{0n}, L.V{0n}}, L.V{3n}}, L.V{4n}}], (a, (b, Unit{})), {==})

# r: the bytes of the row, n: the words that the command takes
def fits.take(+c: Mx.Cx, +sy: Sr.Says(), +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, cs, more, 1n+u, z), +n: Nat, +a: Gc.Le(1n+Mx.Len(Sr.Says.row(sy)), Mx.Len(cs)), +b: Gc.Le(2n+Nat.add(Nat.add(Mx.Len(Sr.Says.row(sy)), Mx.Len(Sr.Says.row(sy))), n), Nat.add(Mx.Len(cs), Mx.Len(cs)))) ->
  Fits(c, Mx.Len(Sr.Says.row(sy)), Nat.add(n, Mx.X.h(z)), u):
  +l = Mx.Len(Sr.Says.row(sy))
  +r = Mx.Len(cs)
  +h = Mx.X.h(z)
  (Mx.row.some(sy), (fits.with(r, l, n, h, Mx.Cx.lim(c), b, L.fst(Gc.Le(Nat.add(Nat.add(r, r), h), Mx.Cx.lim(c)), Gc.Le(3n+h, Mx.Cx.lim(c)), Mx.holds.room(c, cs, more, 1n+u, z, t))), Mx.next.steps(r, l, V.E.c(Mx.Cx.v(c)), u, a, Mx.holds.steps(c, cs, more, 1n+u, z, t))))

def twice.up(+r: Nat, +l: Nat, +a: Gc.Le(1n+l, r)) -> Gc.Le(2n+Nat.add(Nat.add(l, l), 0n), Nat.add(r, r)):
  L.lin([r, l], L.P{L.C{2n}, L.P{L.P{L.V{1n}, L.V{1n}}, L.C{0n}}}, L.P{L.V{0n}, L.V{0n}}, [L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}], (a, (a, Unit{})), {==})

# FACT: a command that takes nothing
def fits.none(+c: Mx.Cx, +sy: Sr.Says(), +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, cs, more, 1n+u, z), +a: Gc.Le(1n+Mx.Len(Sr.Says.row(sy)), Mx.Len(cs))) -> Fits(c, Mx.Len(Sr.Says.row(sy)), Mx.X.h(z), u):
  fits.take(c, sy, cs, more, u, z, t, 0n, a, twice.up(Mx.Len(cs), Mx.Len(Sr.Says.row(sy)), a))

# the steps of a command with a loop of n rounds
def steps.of(+c: Mx.Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, cs, more, 1n+u, z), +n: Nat, +a: Gc.Le(n, Mx.Len(cs))) -> Gc.Le(Nat.add(n, 8n+V.E.c(Mx.Cx.v(c))), u):
  Mx.some.steps(Mx.Len(cs), n, V.E.c(Mx.Cx.v(c)), u, a, Mx.holds.steps(c, cs, more, 1n+u, z, t))

def steps.eight(+c: Mx.Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, cs, more, 1n+u, z)) -> Gc.Le(8n+V.E.c(Mx.Cx.v(c)), u):
  steps.of(c, cs, more, u, z, t, 0n, K.le.of_zero(Mx.Len(cs)))

def steps.five(+c: Mx.Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +u: Nat, +z: Mx.Sx, +t: Mx.Holds(c, cs, more, 1n+u, z), +n: Nat, +a: Gc.Le(n, Mx.Len(cs))) -> Gc.Le(5n+n, u):
  +k = V.E.c(Mx.Cx.v(c))
  L.lin([n, k, u], L.P{L.C{5n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{8n}, L.V{1n}}}, L.V{2n}}], (steps.of(c, cs, more, u, z, t, n, a), Unit{}), {==})

def ms.few(+c: Mx.Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +q: Nat, +z: Mx.Sx, +t: Mx.Holds(c, cs, more, q, z)) -> Gc.Le(Mt.Len(Mx.X.ms(z)), Ma.Open.most()):
  L.fst(Gc.Le(Mt.Len(Mx.X.ms(z)), Ma.Open.most()), H.Opens.below(Mx.X.open(z), Mt.Len(Mx.X.ms(z))), L.snd(H.Mines.seen(Mx.X.ms(z), Mx.X.open(z), Mx.X.ss(z)), Gc.And(Gc.Le(Mt.Len(Mx.X.ms(z)), Ma.Open.most()), H.Opens.below(Mx.X.open(z), Mt.Len(Mx.X.ms(z)))), Mx.holds.offers(c, cs, more, q, z, t)))

def ms.below(+c: Mx.Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +q: Nat, +z: Mx.Sx, +t: Mx.Holds(c, cs, more, q, z)) -> H.Opens.below(Mx.X.open(z), Mt.Len(Mx.X.ms(z))):
  L.snd(Gc.Le(Mt.Len(Mx.X.ms(z)), Ma.Open.most()), H.Opens.below(Mx.X.open(z), Mt.Len(Mx.X.ms(z))), L.snd(H.Mines.seen(Mx.X.ms(z), Mx.X.open(z), Mx.X.ss(z)), Gc.And(Gc.Le(Mt.Len(Mx.X.ms(z)), Ma.Open.most()), H.Opens.below(Mx.X.open(z), Mt.Len(Mx.X.ms(z)))), Mx.holds.offers(c, cs, more, q, z, t)))

def ms.seen(+c: Mx.Cx, +cs: S.Bytes(), +more: Maybe<&2, T8.Bytes()>, +q: Nat, +z: Mx.Sx, +t: Mx.Holds(c, cs, more, q, z)) -> H.Mines.seen(Mx.X.ms(z), Mx.X.open(z), Mx.X.ss(z)):
  L.fst(H.Mines.seen(Mx.X.ms(z), Mx.X.open(z), Mx.X.ss(z)), Gc.And(Gc.Le(Mt.Len(Mx.X.ms(z)), Ma.Open.most()), H.Opens.below(Mx.X.open(z), Mt.Len(Mx.X.ms(z)))), Mx.holds.offers(c, cs, more, q, z, t))


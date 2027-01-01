# roles: what a helper has between two commands of a row
# ======================================================
#
# Loop says it, with what stays the same since the step started. A command starts with its tag, which Fun.commands reads (command.run).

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

# The helper
# ----------

# b: the first number of its functions gs. ns, us: the names; cs: the cuts. a, c: the slots; k: how many numbers have one. y, l, max, g: the layout, the limits
# and the engine. all: the row, at the address e. end: where the memory ends
type Sta is Data:
  S{b: Nat, gs: List<&2, Nt.Fun>, ns: Nm.Names, us: List<&2, B.Func>, cs: Cs.Cuts(), a: Nat, c: Nat, k: Nat, y: Rt.Layout, l: Gc.Lim, max: Nat, g: Hp.Eng, e: Nat, end: Nat, all: Fs.Bytes()}

def S.b(s: Sta) -> Nat:
  match s:
    case S{b, _, _, _, _, _, _, _, _, _, _, _, _, _, _}: b

def S.gs(s: Sta) -> List<&2, Nt.Fun>:
  match s:
    case S{_, gs, _, _, _, _, _, _, _, _, _, _, _, _, _}: gs

def S.ns(s: Sta) -> Nm.Names:
  match s:
    case S{_, _, ns, _, _, _, _, _, _, _, _, _, _, _, _}: ns

def S.us(s: Sta) -> List<&2, B.Func>:
  match s:
    case S{_, _, _, us, _, _, _, _, _, _, _, _, _, _, _}: us

def S.cs(s: Sta) -> Cs.Cuts():
  match s:
    case S{_, _, _, _, cs, _, _, _, _, _, _, _, _, _, _}: cs

def S.a(s: Sta) -> Nat:
  match s:
    case S{_, _, _, _, _, a, _, _, _, _, _, _, _, _, _}: a

def S.c(s: Sta) -> Nat:
  match s:
    case S{_, _, _, _, _, _, c, _, _, _, _, _, _, _, _}: c

def S.k(s: Sta) -> Nat:
  match s:
    case S{_, _, _, _, _, _, _, k, _, _, _, _, _, _, _}: k

def S.y(s: Sta) -> Rt.Layout:
  match s:
    case S{_, _, _, _, _, _, _, _, y, _, _, _, _, _, _}: y

def S.l(s: Sta) -> Gc.Lim:
  match s:
    case S{_, _, _, _, _, _, _, _, _, l, _, _, _, _, _}: l

def S.max(s: Sta) -> Nat:
  match s:
    case S{_, _, _, _, _, _, _, _, _, _, max, _, _, _, _}: max

def S.g(s: Sta) -> Hp.Eng:
  match s:
    case S{_, _, _, _, _, _, _, _, _, _, _, g, _, _, _}: g

def S.e(s: Sta) -> Nat:
  match s:
    case S{_, _, _, _, _, _, _, _, _, _, _, _, e, _, _}: e

def S.end(s: Sta) -> Nat:
  match s:
    case S{_, _, _, _, _, _, _, _, _, _, _, _, _, end, _}: end

def S.all(s: Sta) -> Fs.Bytes():
  match s:
    case S{_, _, _, _, _, _, _, _, _, _, _, _, _, _, all}: all

# r: the registers, where h is Reg.hp now
type Dyn is Data:
  D{r: Gc.Regs, h: Nat, m: T.Mem(), new: Cs.Spots(), old: Cs.Spots(), ss: H.Seens(), xs: T.Slots()}

# the row as help_state.bend sees it, from the memory m on
def Env(+s: Sta, +r: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens()) -> Cs.Env:
  +b = S.b(s)
  Cs.Env{S.gs(s), Wk.Code.values(b), Wk.Code.codec(b), Wk.Code.block(b), Wk.Code.slots(b), S.a(s), S.c(s), S.k(s), S.ns(s), S.us(s), Wk.Read.call(b), b, S.cs(s), S.y(s), S.l(s), S.max(s), r, S.g(s), S.e(s), S.end(s), S.all(s), m, new, old, ss}

# what a collection asks of the registers
def Spans(+r: Gc.Regs, +g: Hp.Eng) -> Data:
  Sa.Spans.at(Sm.Here{Nil{}, r, g, Nil{}, Nil{}})

def Fine(+s: Sta, +r: Gc.Regs) -> Data:
  Gc.And(Gc.And(Gc.Le(40n, S.a(s)), Spans(r, S.g(s))), Cs.Env.fine(Env(s, r, Nil{}, Nil{}, Nil{}, Nil{})))

# what of it no command changes
def Still(+s: Sta) -> Cs.Env:
  Env(s, Gc.Regs{0n, 0n, Nt.Wd.nil{}, Nt.Wd.nil{}, 0n, 0n, 0n, Nt.Wd.nil{}}, Nil{}, Nil{}, Nil{}, Nil{})

# all functions that a row uses
def Linked(+s: Sta) -> Data:
  +b = S.b(s)
  Gc.And(Gc.And({Nt.Fun.find(S.gs(s), Nt.Fn.rt{Wk.Code.commands(b)}) == Some{Wk.Fun.commands(b)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Con{Wk.Fun.next(b, Ss.Slots{S.a(s), S.c(s)}), Con{Wk.Fun.submit(b, Ss.Slots{S.a(s), S.c(s)}), Con{Wk.Fun.cancel(b, Ss.Slots{S.a(s), S.c(s)}), Ss.Slots.funs(Wk.Code.slots(b), Ss.Slots{S.a(s), S.c(s)})}}}, S.gs(s))),
    Gc.And(Ev.Found(Wk.Code.values(b), Wk.Code.codec(b), Wk.Code.block(b), Wk.Code.slots(b), S.a(s), S.c(s), S.gs(s)), Hh.Linked(Still(s))))

def linked.commands(+s: Sta, h: Linked(s)) -> {Nt.Fun.find(S.gs(s), Nt.Fn.rt{Wk.Code.commands(S.b(s))}) == Some{Wk.Fun.commands(S.b(s))} : Maybe<&2, Nt.Fun>}: ((x, _), _) = h; x
def linked.queue(+s: Sta, h: Linked(s)) -> Gc.Funs.in(Con{Wk.Fun.next(S.b(s), Ss.Slots{S.a(s), S.c(s)}), Con{Wk.Fun.submit(S.b(s), Ss.Slots{S.a(s), S.c(s)}), Con{Wk.Fun.cancel(S.b(s), Ss.Slots{S.a(s), S.c(s)}), Ss.Slots.funs(Wk.Code.slots(S.b(s)), Ss.Slots{S.a(s), S.c(s)})}}}, S.gs(s)): ((_, x), _) = h; x
def linked.evict(+s: Sta, h: Linked(s)) -> Ev.Found(Wk.Code.values(S.b(s)), Wk.Code.codec(S.b(s)), Wk.Code.block(S.b(s)), Wk.Code.slots(S.b(s)), S.a(s), S.c(s), S.gs(s)): (_, (x, _)) = h; x
def linked.handle(+s: Sta, +r: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), h: Linked(s)) -> Hh.Linked(Env(s, r, m, new, old, ss)): (_, (_, x)) = h; x

# Between two commands
# --------------------

# since the step started. z: the word Made.at. run, c: the call that ran, and where it stopped
type Par is Data:
  P{z: Nt.Wd, run: List<&2, H.Call>, c: Sa.Stop}

# the cells that a helper has besides those of its slots: the bottom frame, and the call that did not come to its end
def Roots(+b: Nat, +c: Sa.Stop, +r: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots()) -> Data:
  Gc.And(Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Tn.Turn.frame()), Ah.Holds(Sa.Stop.tree(b, c), m, new, old, Mk.Regs.next(r)))

def Kept(p: Par, +run: List<&2, H.Call>, +c: Sa.Stop, +m: T.Mem()) -> Data:
  match p:
    case P{+z, +run0, +c0}: Gc.And({Nt.Mem.get(m, Wk.Made.at()) == z : Nt.Wd}, W.Run.stays(run0, c0, run, c))

def Loop(+s: Sta, +p: Par, d: Dyn, +t: Pr.Talk, +run: List<&2, H.Call>, +c: Sa.Stop, +qs: H.Nexts()) -> Data:
  match d:
    case D{+r, +h, +m, +new, +old, +ss, +xs}:
      Gc.And(Gc.And(Fine(s, r), Cs.Inv(Env(s, r, m, new, old, ss), Cs.Now{h, m, new, old, ss, xs})), Gc.And(H.Worker.has(t, S.cs(s), run, Nil{}, qs, ss, m), Gc.And(Gc.And(Sa.Work.talk(t), Kept(p, run, c, m)), Roots(S.b(s), c, r, m, new, old))))

def D.state(+s: Sta, d: Dyn) -> Nt.State:
  match d:
    case D{r, h, m, _, _, _, _}: R.St(m, Hp.Regs.at(r, h), S.g(s))

def D.room(d: Dyn, +left: Nat) -> Data:
  match d:
    case D{+r, +h, _, _, _, _, _}: Gc.Le(Nat.add(left, h), Hp.Regs.lim(r))

def Run(+s: Sta, +q: Nat, +p: Nat, +d: Dyn) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Wk.Code.commands(S.b(s))}, [Nt.Wd.adr{S.e(s)}, Nt.Wd.num{p}], D.state(s, d), S.gs(s))

# The same things later
# ---------------------

def mem.self(+s: Sta, +r: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +m2: T.Mem(), +new2: Cs.Spots(), +old2: Cs.Spots(), +ss2: H.Seens(), +xs2: T.Slots(), ok: Cs.Mem.ok(Env(s, r, m, new, old, ss), m2, new2, old2, ss2, xs2)) -> Cs.Mem.ok(Env(s, r, m2, new2, old2, ss2), m2, new2, old2, ss2, xs2):
  (flats, (table, (row, _))) = ok
  (flats, (table, (row, (Ah.keeps.refl(m2, new2, old2), Hd.lows.refl(S.a(s), m2)))))

def inv.self(+s: Sta, +r: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +h2: Nat, +m2: T.Mem(), +new2: Cs.Spots(), +old2: Cs.Spots(), +ss2: H.Seens(), +xs2: T.Slots(), inv: Cs.Inv(Env(s, r, m, new, old, ss), Cs.Now{h2, m2, new2, old2, ss2, xs2})) ->
  Cs.Inv(Env(s, r, m2, new2, old2, ss2), Cs.Now{h2, m2, new2, old2, ss2, xs2}):
  (heap, (_, ok)) = inv
  (heap, (Hd.evens.refl(S.k(s), ss2), mem.self(s, r, m, new, old, ss, m2, new2, old2, ss2, xs2, ok)))

def ok.keeps(+x: Cs.Env, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), ok: Cs.Mem.ok(x, m, new, old, ss, xs)) -> Ah.Keeps(Cs.E.m0(x), Cs.E.new0(x), Cs.E.old0(x), m, new, old): (_, (_, (_, (k, _)))) = ok; k
def ok.lows(+x: Cs.Env, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), ok: Cs.Mem.ok(x, m, new, old, ss, xs)) -> Hd.Lows(Cs.E.a(x), Cs.E.m0(x), m): (_, (_, (_, (_, k)))) = ok; k

def roots.keep(+b: Nat, +c: Sa.Stop, +r: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +n: T.Mem(), +new2: Cs.Spots(), +old2: Cs.Spots(), +k: Ah.Keeps(m, new, old, n, new2, old2), h: Roots(b, c, r, m, new, old)) -> Roots(b, c, r, n, new2, old2):
  (x, y) = h
  (Ah.keep(Re.Frames.tree(Nil{}), m, new, old, n, new2, old2, k, Tn.Turn.frame(), x), Ah.keep(Sa.Stop.tree(b, c), m, new, old, n, new2, old2, k, Mk.Regs.next(r), y))

def kept.keep(p: Par, +run: List<&2, H.Call>, +c: Sa.Stop, +m: T.Mem(), +n: T.Mem(), +e: {Nt.Mem.get(n, Wk.Made.at()) == Nt.Mem.get(m, Wk.Made.at()) : Nt.Wd}, h: Kept(p, run, c, m)) -> Kept(p, run, c, n):
  match p h:
    case P{+z, +run0, +c0} Tuple{f, k}: (Equal.trans(Nt.Wd, Nt.Mem.get(n, Wk.Made.at()), Nt.Mem.get(m, Wk.Made.at()), z, e, f), k)

def talk.cells(t: Pr.Talk, +got: Pr.Blocks(), h: Sa.Work.talk(t)) -> Sa.Work.talk(Kn.Cells(t, got)):
  match t h:
    case Pr.Talk{_, _, _, _, _, _, _, _} h: h

def fine.low(+s: Sta, +r: Gc.Regs, h: Fine(s, r)) -> Gc.Le(40n, S.a(s)): ((x, _), _) = h; x
def fine.spans(+s: Sta, +r: Gc.Regs, h: Fine(s, r)) -> Spans(r, S.g(s)): ((_, x), _) = h; x
def fine.env(+s: Sta, +r: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), h: Fine(s, r)) -> Cs.Env.fine(Env(s, r, m, new, old, ss)): (_, x) = h; x

def few.two(+x: Cs.Env, +fine: Cs.Env.fine(x), +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +ok: Cs.Mem.ok(x, m, new, old, ss, xs)) -> Gc.Le(Ts.Len(ss), Nat.mul(2n, Cs.E.k(x))):
  +both = Sl2.slots.few(x, m, new, old, ss, xs, ok)
  %L.snd(Gc.Le(T.Len(xs), Cs.E.c(x)), {T.Len(xs) == Ts.Len(ss) : Nat}, both) : Gc.Le(_, Nat.mul(2n, Cs.E.k(x)))
  %Equal.sym(Nat, Cs.E.k(x), Nu.Room(), Cs.fine.numbers(x, fine)) : Gc.Le(T.Len(xs), Nat.mul(2n, _))
  K.le.trans(T.Len(xs), Cs.E.c(x), Nat.mul(2n, Nu.Room()), L.fst(Gc.Le(T.Len(xs), Cs.E.c(x)), {T.Len(xs) == Ts.Len(ss) : Nat}, both), L.le.eq(Cs.E.c(x), Nat.mul(2n, Nu.Room()), Equal.trans(Nat, Cs.E.c(x), U32.to_nat(Ss.Slots.count()), Nat.mul(2n, Nu.Room()), Cs.fine.count(x, fine), Nu.count.is())))

# FACT: after changes of cells the loop goes on, with the cells got
def settle(+s: Sta, +p: Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Sa.Stop, +qs: H.Nexts(), +loop: Loop(s, p, D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +h2: Nat, +m2: T.Mem(), +new2: Cs.Spots(), +old2: Cs.Spots(), +ss2: H.Seens(), +xs2: T.Slots(), +inv: Cs.Inv(Env(s, r, m, new, old, ss), Cs.Now{h2, m2, new2, old2, ss2, xs2}), +got: Pr.Blocks(), +seen: H.Got.seen(got, S.cs(s), ss2)) -> Loop(s, p, D{r, h2, m2, new2, old2, ss2, xs2}, Kn.Cells(t, got), run, c, qs):
  match loop:
    case Tuple{Tuple{+fine, _}, Tuple{+has, Tuple{Tuple{+talk, +kept}, +roots}}}:
      +x = {Env(s, r, m, new, old, ss) : Cs.Env}
      +ef = {fine.env(s, r, m, new, old, ss, fine) : Cs.Env.fine(x)}
      +low = fine.low(s, r, fine)
      +ok = {Sl2.inv.mem(x, h2, m2, new2, old2, ss2, xs2, inv) : Cs.Mem.ok(x, m2, new2, old2, ss2, xs2)}
      +lows = {ok.lows(x, m2, new2, old2, ss2, xs2, ok) : Hd.Lows(S.a(s), m, m2)}
      ((fine, inv.self(s, r, m, new, old, ss, h2, m2, new2, old2, ss2, xs2, inv)), (Kn.known.cells(t, got, S.cs(s), run, qs, ss, ss2, m, m2, S.a(s), low, lows, S.k(s), Cs.fine.numbers(x, ef), Sl2.inv.evens(x, h2, m2, new2, old2, ss2, xs2, inv), few.two(x, ef, m2, new2, old2, ss2, xs2, ok), seen, has),
        ((talk.cells(t, got, talk), kept.keep(p, run, c, m, m2, Kn.low.same(S.a(s), m, m2, 38n, low, {==}, {==}, lows), kept)), roots.keep(S.b(s), c, r, m, new, old, m2, new2, old2, ok.keeps(x, m2, new2, old2, ss2, xs2, ok), roots))))

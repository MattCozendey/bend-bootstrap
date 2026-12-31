# roles: the commands of a row, in a helper
# =========================================
#
# One lemma for each command that a helper gets: Fun.commands comes to the next one, and Loop (help_loop.bend) holds for the new talk. Or the step ends with
# no result.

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
import ../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ../../../Pair/partner.bend as Pa
import ./slots_free.bend as Fe
import ./says_row.bend as Sr
import ./queue_spec.bend as Q
import ./queue_laws.bend as Ql
import ./commands_kids.bend as Kd
import ./help_read.bend as Rd
import ./help_loop.bend as Lo

# The code
# --------

def Next(+b: Nat) -> Nt.Ins:
  Wk.Go.commands(b, Cm.Exp.next())

def Given() -> Nt.Exp:
  Nt.Exp.if{Nt.Test.none{}, Rt.L(7n), Sl.Exp.any(), Rt.W(Nt.Wd.opq{}), Rt.L(7n)}

def Submit(+b: Nat) -> Nt.Ins:
  +c = Wk.Code.codec(b)
  Cd.Field.get(c, Rt.L(0n), Rt.L(3n), Cd.Field.get(c, Rt.L(0n), Cm.Exp.next(), Cd.Field.get(c, Rt.L(0n), Cm.Exp.next(), Nt.Ins.call{Cm.Code.handle(Wk.Code.values(b)), [Rt.L(0n), Cm.Exp.next(), Rt.L(5n), Rt.Op1(Nt.Op.num{}, Rt.L(6n))],
    Nt.Ins.call{Wk.Code.submit(b), [Rt.L(4n), Given()], Wk.Go.sure(8n, b, Cm.Exp.next())}})))

def Cancel(+b: Nat) -> Nt.Ins:
  Cd.Field.get(Wk.Code.codec(b), Rt.L(0n), Rt.L(3n), Nt.Ins.call{Wk.Code.cancel(b), [Rt.L(4n)], Next(b)})

def Evict(+b: Nat) -> Nt.Ins:
  Cd.Field.get(Wk.Code.codec(b), Rt.L(0n), Rt.L(3n), Nt.Ins.call{Cm.Code.evict(Wk.Code.values(b)), [Rt.L(0n), Cm.Exp.next(), Rt.Op1(Nt.Op.num{}, Rt.L(4n))], Wk.Go.commands(b, Rt.L(5n))})

def Tags(+b: Nat) -> Nt.Ins:
  +hint = {Wk.Go.commands(b, Rt.L(3n)) : Nt.Ins}
  Wk.Tag.if(0, Wk.Ins.go(b, 4n), Wk.Tag.if(3, Submit(b), Wk.Tag.if(4, Cancel(b), Wk.Tag.if(9, Evict(b), Wk.Tag.if(11, hint, Wk.Tag.if(12, hint, Sl.Ins.stuck()))))))

def Ls4(+s: Lo.Sta, +pre: Fs.Bytes(), +v: U32) -> T.Mem():
  [Nt.Wd.adr{Lo.S.e(s)}, Nt.Wd.num{By.len(pre)}, Fs.Wd.u32(v), Nt.Wd.num{By.len(Fs.Plus(pre, Fs.Field(v)))}]

# Parts of Loop
# -------------

def loop.fine(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs)) -> Lo.Fine(s, r): ((x, _), _) = l; x
def loop.inv(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs)) -> Cs.Inv(Lo.Env(s, r, m, new, old, ss), Cs.Now{h, m, new, old, ss, xs}): ((_, x), _) = l; x
def loop.has(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs)) -> H.Worker.has(t, Lo.S.cs(s), run, Nil{}, qs, ss, m): (_, (x, _)) = l; x
def loop.talk(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs)) -> Sa.Work.talk(t): (_, (_, ((x, _), _))) = l; x
def loop.kept(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs)) -> Lo.Kept(p, run, c, m): (_, (_, ((_, x), _))) = l; x
def loop.roots(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs)) -> Lo.Roots(Lo.S.b(s), c, r, m, new, old): (_, (_, (_, x))) = l; x

def has.got(t: Pr.Talk, +cs: Cs.Cuts(), +run: List<&2, H.Call>, +qs: H.Nexts(), +ss: H.Seens(), +m: T.Mem(), h: H.Worker.has(t, cs, run, Nil{}, qs, ss, m)) -> H.Got.seen(Pr.Talk.got(t), cs, ss):
  match t h:
    case Pr.Talk{_, _, _, _, _, _, _, _} Tuple{x, _}: x

def cells.same(t: Pr.Talk) -> {Kn.Cells(t, Pr.Talk.got(t)) == t : Pr.Talk}:
  match t:
    case Pr.Talk{_, _, _, _, _, _, _, _}: {==}

# FACT: a field is read
def loop.read(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs), +v: U32, +bs: Fs.Bytes()) ->
  Lo.Loop(s, p, Lo.D{r, h, Ev.Read.mem(v, bs, m), new, old, ss, xs}, t, run, c, qs):
  +x = {Lo.Env(s, r, m, new, old, ss) : Cs.Env}
  +inv = loop.inv(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)
  +fine = {Lo.fine.env(s, r, m, new, old, ss, loop.fine(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)) : Cs.Env.fine(x)}
  +up = Sl2.inv.up(x, h, m, new, old, ss, xs, inv)
  +live = Sl2.inv.live(x, h, m, new, old, ss, xs, inv)
  %cells.same(t) : Lo.Loop(s, p, Lo.D{r, h, Ev.Read.mem(v, bs, m), new, old, ss, xs}, _, run, c, qs)
  Lo.settle(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, h, Ev.Read.mem(v, bs, m), new, old, ss, xs, ((up, live), (Sl2.inv.evens(x, h, m, new, old, ss, xs, inv), Hh.mem.at(x, fine, h, up, m, new, old, ss, xs, live, v, bs, Sl2.inv.mem(x, h, m, new, old, ss, xs, inv)))), Pr.Talk.got(t), has.got(t, Lo.S.cs(s), run, qs, ss, m, loop.has(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)))

# What a command comes to
# -----------------------

# e: the run at a command, with one step more than q. Then the row goes on at the place p, with left bytes, and u is what both sides know
def Step(+s: Lo.Sta, +p: Lo.Par, +u: Pr.Talk, +at: Nat, +left: Nat, +q: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Hp.Ex(Nt.State, st => {e == Nt.Res.ret{Nt.Status.none(), st} : Nt.Res}),
    Hp.Ex(Lo.Dyn, d => Hp.Ex(List<&2, H.Call>, run => Hp.Ex(Maybe<&2, Sm.Call>, c => Hp.Ex(H.Nexts(), qs => Gc.And(Lo.Loop(s, p, d, u, run, c, qs), Gc.And(Lo.D.room(d, left), {e == Lo.Run(s, q, at, d) : Nt.Res})))))))

# the row is pre, the field of v and ys
def At(+s: Lo.Sta, +pre: Fs.Bytes(), +v: U32, +ys: Fs.Bytes()) -> Data:
  {Lo.S.all(s) == Fs.Plus(pre, Rb.Name(v, ys)) : Fs.Bytes()}

# enough steps for any command
def Fuel(+s: Lo.Sta, +q: Nat) -> Data:
  Gc.Le(Nat.add(Nat.mul(4n, By.len(Lo.S.all(s))), Nat.add(60n, Nat.mul(4n, Lo.S.c(s)))), q)

def fuel.five(+s: Lo.Sta, +q: Nat, +f: Fuel(s, q)) -> Gc.Le(5n, q):
  L.lin([Nat.mul(4n, By.len(Lo.S.all(s))), Nat.mul(4n, Lo.S.c(s)), q], L.C{5n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{60n}, L.V{1n}}}, L.V{2n}}], (f, Unit{}), {==})

def rows.loop(+s: Lo.Sta, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +inv: Cs.Inv(Lo.Env(s, r, m, new, old, ss), Cs.Now{h, m, new, old, ss, xs})) -> By.words(Lo.S.all(s), m, Lo.S.e(s)):
  Bk.rows.of(Lo.Env(s, r, m, new, old, ss), m, new, old, ss, xs, Sl2.inv.mem(Lo.Env(s, r, m, new, old, ss), h, m, new, old, ss, xs, inv))

# the code reads the next field, at the place that the expression e gives
def field(+s: Lo.Sta, +lk: Lo.Linked(s), +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +pre: Fs.Bytes(), +v: U32, +ys: Fs.Bytes(), +at: At(s, pre, v, ys), +d: Nt.Ins, +e: Nt.Exp, +q: Nat, +f: Fuel(s, q), +ls: T.Mem(), +e0: {Nt.State.exp(Lo.D.state(s, Lo.D{r, h, m, new, old, ss, xs}), Rt.L(0n), ls) == Some{Nt.Wd.adr{Lo.S.e(s)}} : Maybe<&2, Nt.Wd>},
  +e1: {Nt.State.exp(Lo.D.state(s, Lo.D{r, h, m, new, old, ss, xs}), e, ls) == Some{Nt.Wd.num{By.len(pre)}} : Maybe<&2, Nt.Wd>}, +z: Nt.Res, k: Do.Does(d, q, Nt.Wds.snoc(ls, Fs.Wd.u32(v)), Lo.D.state(s, Lo.D{r, h, Ev.Read.mem(v, pre, m), new, old, ss, xs}), Lo.S.gs(s), z)) ->
  Do.Does(Cd.Field.get(Wk.Code.codec(Lo.S.b(s)), Rt.L(0n), e, d), q, ls, Lo.D.state(s, Lo.D{r, h, m, new, old, ss, xs}), Lo.S.gs(s), z):
  +x = {Lo.Env(s, r, m, new, old, ss) : Cs.Env}
  Hh.get.does(x, Lo.fine.env(s, r, m, new, old, ss, loop.fine(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)), Hh.linked.field(x, Lo.linked.handle(s, r, m, new, old, ss, lk)), h, m, rows.loop(s, r, h, m, new, old, ss, xs, loop.inv(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)), pre, v, ys, at, d, e, q, fuel.five(s, q, f), ls, e0, e1, z, k)

def next.at(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs), +w: Nt.Wd, +ls: T.Mem(), +e: {Nt.Mem.get(m, 24n) == w : Nt.Wd}) ->
  {Nt.State.exp(Lo.D.state(s, Lo.D{r, h, m, new, old, ss, xs}), Cm.Exp.next(), ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  Hh.next.does(Lo.Env(s, r, m, new, old, ss), Lo.fine.env(s, r, m, new, old, ss, loop.fine(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)), h, m, w, ls, e)

# FACT: a command starts with its tag
def command.run(+s: Lo.Sta, +lk: Lo.Linked(s), +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +pre: Fs.Bytes(), +v: U32, +ys: Fs.Bytes(), +at: At(s, pre, v, ys), +q: Nat, +f: Fuel(s, q), +z: Nt.Res, k: Do.Does(Tags(Lo.S.b(s)), q, Ls4(s, pre, v), Lo.D.state(s, Lo.D{r, h, Ev.Read.mem(v, pre, m), new, old, ss, xs}), Lo.S.gs(s), z)) -> {Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs}) == z : Nt.Res}:
  +w = {Nt.Wd.num{By.len(Fs.Plus(pre, Fs.Field(v)))} : Nt.Wd}
  +ls = {[Nt.Wd.adr{Lo.S.e(s)}, Nt.Wd.num{By.len(pre)}] : T.Mem()}
  Do.fun.run(Wk.Fun.commands(Lo.S.b(s)), q, ls, Lo.D.state(s, Lo.D{r, h, m, new, old, ss, xs}), Lo.S.gs(s), z, Lo.linked.commands(s, lk), {==},
    field(s, lk, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, v, ys, at, Nt.Ins.let{Cm.Exp.next(), Tags(Lo.S.b(s))}, Rt.L(1n), q, f, ls, {==}, {==}, z,
      (w, (next.at(s, p, r, h, Ev.Read.mem(v, pre, m), new, old, ss, xs, t, run, c, qs, loop.read(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, v, pre), w, Nt.Wds.snoc(ls, Fs.Wd.u32(v)), Me.get.same(m, 24n, w)), k))))

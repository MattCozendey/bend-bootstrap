# roles: a hint and an evict of a row, in a helper
# ================================================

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
import ./help_commands.bend as Co

# after the field of v the row has fewer bytes left
def room.next(+r: Gc.Regs, +h: Nat, +v: U32, +zs: Fs.Bytes(), +room: Gc.Le(Nat.add(By.len(Rb.Name(v, zs)), h), Hp.Regs.lim(r))) -> Gc.Le(Nat.add(By.len(zs), h), Hp.Regs.lim(r)):
  L.lin([By.len(zs), By.len(Rb.Name(v, zs)), h, Hp.Regs.lim(r)], L.P{L.V{0n}, L.V{2n}}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (Sr.put.le(U32.to_nat(v), zs), (room, Unit{})), {==})

def at.next(+s: Lo.Sta, +pre: Fs.Bytes(), +v: U32, +ys: Fs.Bytes(), h: Co.At(s, pre, v, ys)) -> {Lo.S.all(s) == Fs.Plus(Fs.Plus(pre, Fs.Field(v)), ys) : Fs.Bytes()}:
  Equal.trans(Fs.Bytes(), Lo.S.all(s), Fs.Plus(pre, Rb.Name(v, ys)), Fs.Plus(Fs.Plus(pre, Fs.Field(v)), ys), h, Kd.bytes.next(v, pre, ys))

# Hint
# ----

def hinted(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +pre: Fs.Bytes(), +v: U32, +zs: Fs.Bytes(), +room: Gc.Le(Nat.add(By.len(Rb.Name(v, zs)), h), Hp.Regs.lim(r)), +q: Nat, +e: {Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs}) == Lo.Run(s, q, By.len(Fs.Plus(pre, Fs.Field(v))), Lo.D{r, h, Ev.Read.mem(v, pre, m), new, old, ss, xs}) : Nt.Res}) ->
  Co.Step(s, p, t, By.len(Fs.Plus(pre, Fs.Field(v))), By.len(zs), q, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs})):
  Inr{(Lo.D{r, h, Ev.Read.mem(v, pre, m), new, old, ss, xs}, (run, (c, (qs, (Co.loop.read(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, v, pre), (room.next(r, h, v, zs, room), e))))))}

# FACT: a hint changes nothing
def hint.step(yes: Bool, +s: Lo.Sta, +lk: Lo.Linked(s), +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +pre: Fs.Bytes(), +zs: Fs.Bytes(), +at: Co.At(s, pre, Bool.pick(U32, yes, 11, 12), zs), +room: Gc.Le(Nat.add(By.len(Rb.Name(Bool.pick(U32, yes, 11, 12), zs)), h), Hp.Regs.lim(r)), +q: Nat, +f: Co.Fuel(s, q)) ->
  Co.Step(s, p, t, By.len(Fs.Plus(pre, Fs.Field(Bool.pick(U32, yes, 11, 12)))), By.len(zs), q, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs})):
  match yes at room:
    case True{} +at +room: hinted(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, 11, zs, room, q, Co.command.run(s, lk, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, 11, zs, at, q, f, Lo.Run(s, q, By.len(Fs.Plus(pre, Fs.Field(11))), Lo.D{r, h, Ev.Read.mem(11, pre, m), new, old, ss, xs}),
      Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, ([Nt.Wd.adr{Lo.S.e(s)}, Nt.Wd.num{By.len(Fs.Plus(pre, Fs.Field(11)))}], ({==}, {==})))})})})})}))
    case False{} +at +room: hinted(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, 12, zs, room, q, Co.command.run(s, lk, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, 12, zs, at, q, f, Lo.Run(s, q, By.len(Fs.Plus(pre, Fs.Field(12))), Lo.D{r, h, Ev.Read.mem(12, pre, m), new, old, ss, xs}),
      Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==}, ([Nt.Wd.adr{Lo.S.e(s)}, Nt.Wd.num{By.len(Fs.Plus(pre, Fs.Field(12)))}], ({==}, {==})))})})})})})}))

# Evict
# -----

# what the slots stand for after it, as Ev.Evict.slots
def Seens(ns: List<&2, U32>, +ss: H.Seens(), +xs: T.Slots()) -> H.Seens():
  match ns:
    case Nil{}: ss
    case Con{+v, rest}:
      +b = Nat.is_lt(Nu.Cell(v), T.Len(xs))
      Seens(rest, Ts.Free(b, ss, Nu.Cell(v)), Fe.Free(b, xs, Nu.Cell(v)))

def evict.inv(ns: List<&2, U32>, +x: Cs.Env, +fine: Cs.Env.fine(x), +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +inv: Cs.Inv(x, Cs.Now{h, m, new, old, ss, xs}), +got: Pr.Blocks(), +seen: H.Got.seen(got, Cs.E.cs(x), ss), +bs: Fs.Bytes()) ->
  Gc.And(Cs.Inv(x, Cs.Now{h, Ev.Evict.mem(ns, bs, xs, m, Cs.E.a(x), Cs.E.c(x)), new, old, Seens(ns, ss, xs), Ev.Evict.slots(ns, xs)}), H.Got.seen(got, Cs.E.cs(x), Seens(ns, ss, xs))):
  match ns:
    case Nil{}: (inv, seen)
    case Con{+v, +rest}:
      +j = Nu.Cell(v)
      +b = Nat.is_lt(j, T.Len(xs))
      +up = Sl2.inv.up(x, h, m, new, old, ss, xs, inv)
      +live = Sl2.inv.live(x, h, m, new, old, ss, xs, inv)
      +ok = Sl2.inv.mem(x, h, m, new, old, ss, xs, inv)
      +len = {L.snd(Gc.Le(T.Len(xs), Cs.E.c(x)), {T.Len(xs) == Ts.Len(ss) : Nat}, Sl2.slots.few(x, m, new, old, ss, xs, ok)) : {T.Len(xs) == Ts.Len(ss) : Nat}}
      +lt = {(%len : {Nat.is_lt(j, _) == b : Bool}; {==}) : {Nat.is_lt(j, Ts.Len(ss)) == b : Bool}}
      +ok1 = {Hh.mem.at(x, fine, h, up, m, new, old, ss, xs, live, v, bs, ok) : Cs.Mem.ok(x, Ev.Read.mem(v, bs, m), new, old, ss, xs)}
      evict.inv(rest, x, fine, h, Ev.Step.mem(v, bs, xs, m, Cs.E.a(x), Cs.E.c(x)), new, old, Ts.Free(b, ss, j), Fe.Free(b, xs, j),
        ((up, live), (Hd.evens.free(Cs.E.k(x), Cs.E.ss0(x), ss, b, v, lt, Sl2.inv.evens(x, h, m, new, old, ss, xs, inv)), Cs.mem.free(x, fine, h, Ev.Read.mem(v, bs, m), new, old, ss, xs, live, b, j, {==}, ok1))),
        got, Ts.got.free(got, Cs.E.cs(x), b, ss, j, lt, seen), Fs.Plus(bs, Fs.Field(v)))

def evict.args(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +a: Nt.Wd, +b: Nt.Wd, +n: Nat, +e0: {Nt.State.exp(R.St(m, r, g), Rt.L(0n), ls) == Some{a} : Maybe<&2, Nt.Wd>}, +e1: {Nt.State.exp(R.St(m, r, g), Cm.Exp.next(), ls) == Some{b} : Maybe<&2, Nt.Wd>}, +e2: R.Num(m, r, g, ls, Rt.Op1(Nt.Op.num{}, Rt.L(4n)), n)) ->
  {Nt.State.exps(R.St(m, r, g), [Rt.L(0n), Cm.Exp.next(), Rt.Op1(Nt.Op.num{}, Rt.L(4n))], ls) == Some{[a, b, Nt.Wd.num{n}]} : Maybe<&2, T.Mem()>}:
  +z = {Some{[a, b, Nt.Wd.num{n}]} : Maybe<&2, T.Mem()>}
  +x1 = {Nt.State.exp(R.St(m, r, g), Cm.Exp.next(), ls) : Maybe<&2, Nt.Wd>}
  +x2 = {Nt.State.exp(R.St(m, r, g), Rt.Op1(Nt.Op.num{}, Rt.L(4n)), ls) : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Rt.L(0n), ls), Some{a}, e0) : {Nt.Wds.cons(_, Nt.Wds.cons(x1, Nt.Wds.cons(x2, Some{Nil{}}))) == z : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, x1, Some{b}, e1) : {Nt.Wds.cons(Some{a}, Nt.Wds.cons(_, Nt.Wds.cons(x2, Some{Nil{}}))) == z : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, x2, Some{Nt.Wd.num{n}}, e2) : {Nt.Wds.cons(Some{a}, Nt.Wds.cons(Some{b}, Nt.Wds.cons(_, Some{Nil{}}))) == z : Maybe<&2, T.Mem()>}
  {==}

# a row of n names has n bytes and more
def names.room(+ns: List<&2, U32>, +zs: Fs.Bytes(), +h: Nat, +lim: Nat, +room: Gc.Le(Nat.add(By.len(Rb.Names(ns, zs)), h), lim)) -> Gc.And(Gc.Le(Nat.add(Ev.len(ns), h), lim), Gc.Le(Nat.add(By.len(zs), h), lim)):
  +hs = {(Sr.names.le(ns, zs), (room, Unit{})) : Gc.And(Gc.Le(Nat.add(Ev.len(ns), By.len(zs)), By.len(Rb.Names(ns, zs))), Gc.And(Gc.Le(Nat.add(By.len(Rb.Names(ns, zs)), h), lim), Unit))}
  (L.lin([Ev.len(ns), By.len(zs), By.len(Rb.Names(ns, zs)), h, lim], L.P{L.V{0n}, L.V{3n}}, L.V{4n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}], hs, {==}), L.lin([Ev.len(ns), By.len(zs), By.len(Rb.Names(ns, zs)), h, lim], L.P{L.V{1n}, L.V{3n}}, L.V{4n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}], hs, {==}))

def evict.steps(+s: Lo.Sta, +n: Nat, +le: Gc.Le(n, By.len(Lo.S.all(s))), +q: Nat, +f: Co.Fuel(s, q)) -> Gc.Le(Nat.add(n, 8n+Lo.S.c(s)), q):
  L.lin([n, By.len(Lo.S.all(s)), Lo.S.c(s), q], L.P{L.V{0n}, L.P{L.C{8n}, L.V{2n}}}, L.V{3n},
    [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}, L.P{L.C{60n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}}}}}, L.V{3n}}], (le, (f, Unit{})), {==})

# FACT: the cells ns have no value any more
def evict.step(+s: Lo.Sta, +lk: Lo.Linked(s), +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +pre: Fs.Bytes(), +ns: List<&2, U32>, +zs: Fs.Bytes(), +at: Co.At(s, pre, 9, Sr.List.row(ns, zs)), +room: Gc.Le(Nat.add(By.len(Rb.Name(9, Sr.List.row(ns, zs))), h), Hp.Regs.lim(r)), +q: Nat, +f: Co.Fuel(s, q)) ->
  Co.Step(s, p, Kn.Cells(t, Pr.Table.cut(~B.Item, ns, Pr.Talk.got(t))), By.len(Rb.End(ns, Fs.Plus(Fs.Plus(pre, Fs.Field(9)), Fs.Field(Sr.Count(Ev.len(ns)))))), By.len(zs), q, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs})):
  +n = Ev.len(ns)
  +v = Sr.Count(n)
  +pre1 = Fs.Plus(pre, Fs.Field(9))
  +pre2 = Fs.Plus(pre1, Fs.Field(v))
  +m1 = {Ev.Read.mem(9, pre, m) : T.Mem()}
  +m2 = {Ev.Read.mem(v, pre1, m1) : T.Mem()}
  +a = Lo.S.a(s)
  +k = Lo.S.c(s)
  +got = Pr.Table.cut(~B.Item, ns, Pr.Talk.got(t))
  +l1 = {Co.loop.read(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, 9, pre) : Lo.Loop(s, p, Lo.D{r, h, m1, new, old, ss, xs}, t, run, c, qs)}
  +l2 = {Co.loop.read(s, p, r, h, m1, new, old, ss, xs, t, run, c, qs, l1, v, pre1) : Lo.Loop(s, p, Lo.D{r, h, m2, new, old, ss, xs}, t, run, c, qs)}
  +x = {Lo.Env(s, r, m2, new, old, ss) : Cs.Env}
  +fine = {Lo.fine.env(s, r, m2, new, old, ss, Co.loop.fine(s, p, r, h, m2, new, old, ss, xs, t, run, c, qs, l2)) : Cs.Env.fine(x)}
  +inv = {Co.loop.inv(s, p, r, h, m2, new, old, ss, xs, t, run, c, qs, l2) : Cs.Inv(x, Cs.Now{h, m2, new, old, ss, xs})}
  +at1 = {at.next(s, pre, 9, Sr.List.row(ns, zs), at) : Co.At(s, pre1, v, Rb.Names(ns, zs))}
  +at2 = {at.next(s, pre1, v, Rb.Names(ns, zs), at1) : {Lo.S.all(s) == Fs.Plus(pre2, Rb.Names(ns, zs)) : Fs.Bytes()}}
  +room2 = {room.next(r, h, v, Rb.Names(ns, zs), room.next(r, h, 9, Sr.List.row(ns, zs), room)) : Gc.Le(Nat.add(By.len(Rb.Names(ns, zs)), h), Hp.Regs.lim(r))}
  +rooms = {names.room(ns, zs, h, Hp.Regs.lim(r), room2) : Gc.And(Gc.Le(Nat.add(n, h), Hp.Regs.lim(r)), Gc.Le(Nat.add(By.len(zs), h), Hp.Regs.lim(r)))}
  +le = {K.le.trans(n, By.len(Rb.Names(ns, zs)), By.len(Lo.S.all(s)), K.le.trans(n, Nat.add(n, By.len(zs)), By.len(Rb.Names(ns, zs)), K.le.add(n, By.len(zs)), Sr.names.le(ns, zs)), Hh.rest.le(x, pre2, Rb.Names(ns, zs), at2)) : Gc.Le(n, By.len(Lo.S.all(s)))}
  +fits = {K.le.trans(1n+n, 1n+Nat.add(n, h), Lo.S.end(s), K.le.add(n, h), Hh.past.end(x, fine, h, new, old, Sl2.inv.live(x, h, m2, new, old, ss, xs, inv), Nat.add(n, h), L.fst(Gc.Le(Nat.add(n, h), Hp.Regs.lim(r)), Gc.Le(Nat.add(By.len(zs), h), Hp.Regs.lim(r)), rooms))) : Gc.Le(1n+n, Lo.S.end(s))}
  +m3 = {Ev.Evict.mem(ns, pre2, xs, m2, a, k) : T.Mem()}
  +d3 = {Lo.D{r, h, m3, new, old, Seens(ns, ss, xs), Ev.Evict.slots(ns, xs)} : Lo.Dyn}
  +w = {Nt.Wd.num{By.len(Rb.End(ns, pre2))} : Nt.Wd}
  +w2 = {Nt.Wd.num{By.len(pre2)} : Nt.Wd}
  +z = {Lo.Run(s, q, By.len(Rb.End(ns, pre2)), d3) : Nt.Res}
  +ls = {Nt.Wds.snoc(Co.Ls4(s, pre, 9), Fs.Wd.u32(v)) : T.Mem()}
  +rh = {Hp.Regs.at(r, h) : Gc.Regs}
  +g = Lo.S.g(s)
  +b = Lo.S.b(s)
  +after = {evict.inv(ns, x, fine, h, m2, new, old, ss, xs, inv, got, Ts.got.cut(ns, Pr.Talk.got(t), Lo.S.cs(s), ss, Co.has.got(t, Lo.S.cs(s), run, qs, ss, m2, Co.loop.has(s, p, r, h, m2, new, old, ss, xs, t, run, c, qs, l2))), pre2) :
    Gc.And(Cs.Inv(x, Cs.Now{h, m3, new, old, Seens(ns, ss, xs), Ev.Evict.slots(ns, xs)}), H.Got.seen(got, Lo.S.cs(s), Seens(ns, ss, xs)))}
  Inr{(d3, (run, (c, (qs, (Lo.settle(s, p, r, h, m2, new, old, ss, xs, t, run, c, qs, l2, h, m3, new, old, Seens(ns, ss, xs), Ev.Evict.slots(ns, xs), L.fst(Cs.Inv(x, Cs.Now{h, m3, new, old, Seens(ns, ss, xs), Ev.Evict.slots(ns, xs)}), H.Got.seen(got, Lo.S.cs(s), Seens(ns, ss, xs)), after), got,
      L.snd(Cs.Inv(x, Cs.Now{h, m3, new, old, Seens(ns, ss, xs), Ev.Evict.slots(ns, xs)}), H.Got.seen(got, Lo.S.cs(s), Seens(ns, ss, xs)), after)), (L.snd(Gc.Le(Nat.add(n, h), Hp.Regs.lim(r)), Gc.Le(Nat.add(By.len(zs), h), Hp.Regs.lim(r)), rooms),
    Co.command.run(s, lk, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, 9, Sr.List.row(ns, zs), at, q, f, z, Inr{({==}, Inr{({==}, Inr{({==}, Inl{({==},
      Co.field(s, lk, p, r, h, m1, new, old, ss, xs, t, run, c, qs, l1, pre1, v, Rb.Names(ns, zs), at1, Nt.Ins.call{Cm.Code.evict(Wk.Code.values(b)), [Rt.L(0n), Cm.Exp.next(), Rt.Op1(Nt.Op.num{}, Rt.L(4n))], Wk.Go.commands(b, Rt.L(5n))}, Rt.L(3n), q, f, Co.Ls4(s, pre, 9), {==}, {==}, z,
        (Ev.Evict.args(Lo.S.e(s), pre2, n), (w, (R.St(m3, rh, g), (evict.args(m2, rh, g, ls, Nt.Wd.adr{Lo.S.e(s)}, w2, n, {==}, Co.next.at(s, p, r, h, m2, new, old, ss, xs, t, run, c, qs, l2, w2, ls, Me.get.same(m1, 24n, w2)), Bk.count.exp(m2, rh, g, ls, Rt.L(4n), v, n, Hh.count.is(x, fine, n, le), {==})),
          (Ev.evict.run(ns, q, pre2, zs, xs, m2, rh, g, Lo.S.e(s), a, k, Lo.S.end(s), Cs.fine.place(x, fine), Wk.Code.values(b), Wk.Code.codec(b), Wk.Code.block(b), Wk.Code.slots(b), Lo.S.gs(s), Lo.linked.evict(s, lk), Hh.row.of(x, fine, m2, Fs.Plus(pre2, Rb.Names(ns, zs)), at2, Co.rows.loop(s, r, h, m2, new, old, ss, xs, inv)),
              Sl2.slots.used(x, m2, new, old, ss, xs, Sl2.inv.mem(x, h, m2, new, old, ss, xs, inv)), fits, evict.steps(s, n, le, q, f)),
            ([Nt.Wd.adr{Lo.S.e(s)}, w], ({==}, {==})))))))))})})})})))))))}

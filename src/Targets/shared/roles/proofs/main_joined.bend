# roles: Fun.join, for the relation
# =================================
#
# The value v of the program came to the frame fr, over which the frame of a join stands. When its offer has an answer, the frame goes on
# (main_settled.bend). When it has none, the step ends: the role waits with v (Main.rests), or there is no memory for the message.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_begin.bend as Sb
import ../../../../Compiler/Select/proofs/sim_env.bend as Sv
import ../../../Pair/role.bend as Ro
import ../slots.bend as Sl2
import ../main.bend as Ma
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./talk_held.bend as Th
import ./talk_slots.bend as Ts
import ./mark.bend as Mk
import ./state.bend as St
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm
import ./main_cell.bend as Mc
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./main_offerless.bend as Mt
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as Gst
import ./main_settled.bend as Sd
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../Pair/partner.bend as Pa
import ../pays.bend as Py
import ../cut.bend as Cu
import ./field_spec.bend as S
import ./message_fields.bend as Mf
import ./main_settle.bend as Se
import ./main_told.bend as To
import ./main_wait.bend as Wa
import ./main_join.bend as Jo

# the talk after the message: it waits for one of these tickets
def Talk.waits(t: Ro.Talk, +w: Ro.Wait) -> Ro.Talk:
  match t:
    case Ro.Talk{got, sent, lent, _, open, work, rest, asked}: Ro.Talk{got, sent, lent, w, open, work, rest, asked}

def Fix.lim(x: Ss.Fix) -> Gc.Lim:
  match x:
    case Ss.Fix{_, q, _, _, _}: q

def Fix.max(x: Ss.Fix) -> Nat:
  match x:
    case Ss.Fix{_, _, max, _, _}: max

# HOW THE STEP ENDS. k: the ticket of the offer. The pair reads the bytes as a message that waits for it (Tell.bytes), and the role
# rests with the value v. Without memory the heap has no limits, or fewer than 8 words more than its cells
def Told(r: St.Role, +run: Ro.Run, +p: St.Place, +v: Fl.Val, +rs: List<&2, St.Row>, +t: Ro.Talk, +k: U32, +z: Nt.Res) -> Data:
  match r:
    case St.Role{+x, +gs, +b, +s, +cs, +q}:
      Hp.Ex(Ss.Here, h => Gc.Alt(Gc.And({z == Nt.Res.ret{Nt.Status.memory(), Ss.Here.state(h)} : Nt.Res}, Jo.Want(Fix.lim(x))),
        Gc.And({z == Nt.Res.ret{Nt.Status.more(), Ss.Here.state(h)} : Nt.Res}, Gc.And({Nt.State.read(Ss.Here.state(h)) == Some{Ro.Tell.bytes(Ro.Tell{Nil{}, Nil{}, Ro.Last.wait{[k]}})} : Maybe<&2, S.Bytes()>},
          Gc.And(St.Main.rests(St.Role{x, gs, b, s, cs, q}, run, Talk.waits(t, Ro.Wait.any{[k]}), p, St.Rest.waits{v}, rs, h), Mm.Loose(Mr.Here.mem(h)))))))

# The state after the message
# ---------------------------

def loose.by(+m: T.Mem(), +n: T.Mem(), +e1: {Nt.Mem.get(n, 25n) == Nt.Mem.get(m, 25n) : Nt.Wd}, +e2: {Nt.Mem.get(n, 28n) == Nt.Mem.get(m, 28n) : Nt.Wd}, +e3: {Nt.Mem.get(n, 38n) == Nt.Mem.get(m, 38n) : Nt.Wd}, l: Mm.Loose(m)) -> Mm.Loose(n):
  match l:
    case Tuple{+d, Tuple{+cc, Tuple{+k, Tuple{Tuple{f1, h1}, Tuple{Tuple{f2, h2}, Tuple{f3, h3}}}}}}:
      (d, (cc, (k, ((Equal.trans(Nt.Wd, Nt.Mem.get(n, 25n), Nt.Mem.get(m, 25n), Nt.Wd.num{d}, e1, f1), h1), ((Equal.trans(Nt.Wd, Nt.Mem.get(n, 28n), Nt.Mem.get(m, 28n), Nt.Wd.num{cc}, e2, f2), h2), (Equal.trans(Nt.Wd, Nt.Mem.get(n, 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{k}, e3, f3), h3))))))

def has.waits(t: Ro.Talk, +w: Ro.Wait, +ms: List<&2, Th.Mine>, +ss: Th.Seens(), +m: T.Mem(), h: Th.Main.has(t, ms, ss, m)) -> Th.Main.has(Talk.waits(t, w), ms, ss, m):
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}: h

def talk.waits(t: Ro.Talk, p: St.Place, +v: Fl.Val, +rs: List<&2, St.Row>, h: St.Main.talks(t, p)) -> St.Main.talk(Talk.waits(t, Ro.Wait.any{[U32.from_nat(List.length(&2, Th.Mine, St.Rows.mines(rs)))]}), St.Rest.waits{v}, p, rs):
  match t p h:
    case Ro.Talk{_, _, _, _, _, _, _, _} St.Place{_, _, _, _, _, _} Tuple{a, Tuple{b, _}}: (a, (b, {==}))

# the heap at the end
def End.here(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +p: Nat, +n: Nat) -> Ss.Here:
  Ss.Here{Wa.Mem.end(m, p, U32.from_nat(n)), r, g, new, old}

def next.word(+z: Gc.Tree, +m: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots(), r: Gc.Regs, +w: Nt.Wd, +e: {Mk.Regs.next(r) == w : Nt.Wd}, h: Ah.Holds(z, m, new, old, w)) -> Ah.Holds(z, m, new, old, Mk.Regs.next(r)):
  %Equal.sym(Nt.Wd, Mk.Regs.next(r), w, e) : Ah.Holds(z, m, new, old, _)
  h

# m: the memory before Fun.join, m2: the one with the cell that waits
def told.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Gc.Layout.fine(y), +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +m2: T.Mem(), +new2: Ke.Spots(), +old2: Ke.Spots(), +w: Nt.Wd,
  +s25: {Nt.Mem.get(m2, 25n) == Nt.Mem.get(m, 25n) : Nt.Wd}, +s26: {Nt.Mem.get(m2, 26n) == Nt.Mem.get(m, 26n) : Nt.Wd}, +s28: {Nt.Mem.get(m2, 28n) == Nt.Mem.get(m, 28n) : Nt.Wd}, +s38: {Nt.Mem.get(m2, 38n) == Nt.Mem.get(m, 38n) : Nt.Wd}, +e30: {Nt.Mem.get(m2, 30n) == Nt.Wd.num{2n} : Nt.Wd},
  +run: Ro.Run, +p: St.Place, +v: Fl.Val, +rs: List<&2, St.Row>, +t: Ro.Talk, +said: St.Main.talks(t, p), +at: St.Rest.is_at(St.Rest.waits{v}, run, p, rs), +rf: St.Rows.fine(cs, run, rs), +off: St.Rows.are_offered(rs), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, St.Rows.role(b, rs)))), +has: Th.Main.has(t, St.Rows.mines(rs), ss, m), +loose: Mm.Loose(m), +z: Nt.Res,
  ws: Jo.Waits(max, a, c, ss, xs, m2, new2, old2, w, St.Rest.tree(b, St.Rest.waits{v}, rs)), h: Jo.Outcome(y, q, max, a, c, ss, xs, m2, w, List.length(&2, Th.Mine, St.Rows.mines(rs)), new2, old2, z)) ->
  Told(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, rs, t, U32.from_nat(List.length(&2, Th.Mine, St.Rows.mines(rs))), z):
  match ws h:
    case Tuple{+fl, Tuple{+tb, +hw}} Tuple{+r, Tuple{+g, Tuple{Tuple{+live, +fo}, Tuple{+nx, Inl{Tuple{e, want}}}}}}: (Ss.Here{m2, r, g, new2, old2}, Inl{(e, want)})
    case Tuple{+fl, Tuple{+tb, +hw}} Tuple{+r, Tuple{+g, Tuple{Tuple{+live, +fo}, Tuple{+nx, Inr{Tuple{+pl, Tuple{+past, Tuple{e, +read}}}}}}}}:
      +n = {List.length(&2, Th.Mine, St.Rows.mines(rs)) : Nat}
      +k = {U32.from_nat(n) : U32}
      +m4 = {Wa.Mem.end(m2, pl, k) : T.Mem()}
      +tr = {St.Rest.tree(b, St.Rest.waits{v}, rs) : Gc.Tree}
      +both = {Wa.end.stand(y, fine, q, max, a, c, ss, xs, m2, r, g, new2, old2, in, (live, (fl, (tb, fo))), pl, past, k) : Gc.And(Ah.Keeps(m2, new2, old2, m4, new2, old2), Ke.Stand(y, q, max, a, c, ss, xs, m4, r, g, new2, old2))}
      +keep = {L.fst(Ah.Keeps(m2, new2, old2, m4, new2, old2), Ke.Stand(y, q, max, a, c, ss, xs, m4, r, g, new2, old2), both) : Ah.Keeps(m2, new2, old2, m4, new2, old2)}
      +s4 = {L.snd(Ah.Keeps(m2, new2, old2, m4, new2, old2), Ke.Stand(y, q, max, a, c, ss, xs, m4, r, g, new2, old2), both) : Ke.Stand(y, q, max, a, c, ss, xs, m4, r, g, new2, old2)}
      +l25 = {({==}, ({==}, {==})) : Ke.Is.low(25n)}
      +l28 = {({==}, ({==}, {==})) : Ke.Is.low(28n)}
      +l38 = {({==}, ({==}, {==})) : Ke.Is.low(38n)}
      +e25 = {Equal.trans(Nt.Wd, Nt.Mem.get(m4, 25n), Nt.Mem.get(m2, 25n), Nt.Mem.get(m, 25n), Wa.end.low(y, fine, q, max, a, c, m2, r, g, new2, old2, in, live, pl, past, k, 25n, l25, {==}), s25) : {Nt.Mem.get(m4, 25n) == Nt.Mem.get(m, 25n) : Nt.Wd}}
      +e28 = {Equal.trans(Nt.Wd, Nt.Mem.get(m4, 28n), Nt.Mem.get(m2, 28n), Nt.Mem.get(m, 28n), Wa.end.low(y, fine, q, max, a, c, m2, r, g, new2, old2, in, live, pl, past, k, 28n, l28, {==}), s28) : {Nt.Mem.get(m4, 28n) == Nt.Mem.get(m, 28n) : Nt.Wd}}
      +e38 = {Equal.trans(Nt.Wd, Nt.Mem.get(m4, 38n), Nt.Mem.get(m2, 38n), Nt.Mem.get(m, 38n), Wa.end.low(y, fine, q, max, a, c, m2, r, g, new2, old2, in, live, pl, past, k, 38n, l38, {==}), s38) : {Nt.Mem.get(m4, 38n) == Nt.Mem.get(m, 38n) : Nt.Wd}}
      +e26 = {Equal.trans(Nt.Wd, Nt.Mem.get(m4, 26n), Nt.Mem.get(m2, 26n), Nt.Mem.get(m, 26n), Wa.end.low(y, fine, q, max, a, c, m2, r, g, new2, old2, in, live, pl, past, k, 26n, Mg.low.ticket(), {==}), s26) : {Nt.Mem.get(m4, 26n) == Nt.Mem.get(m, 26n) : Nt.Wd}}
      +lo = {loose.by(m, m4, e25, e28, e38, loose) : Mm.Loose(m4)}
      +t2 = {Talk.waits(t, Ro.Wait.any{[k]}) : Ro.Talk}
      (Ss.Here{m4, r, g, new2, old2}, Inr{(e, ((%Wa.bytes.tell(k) : {Nt.State.read(R.St(m4, r, g)) == Some{_} : Maybe<&2, S.Bytes()>}; read), ((talk.waits(t, p, v, rs, said), (at, (((off, good), rf),
        (Mr.keeps.of(Ss.Fix{y, q, max, ds, ps}, gs, b, cs, pg, a, c, ss, xs, m4, r, g, new2, old2, rs, t2, lo, Ke.st.table(y, q, max, a, c, ss, xs, m4, r, g, new2, old2, s4), has.waits(t, Ro.Wait.any{[k]}, St.Rows.mines(rs), ss, m4, Mr.has.same(t, St.Rows.mines(rs), ss, m, m4, e26, has)), Ke.st.floor(y, q, max, a, c, ss, xs, m4, r, g, new2, old2, s4)),
          (Equal.trans(Nt.Wd, Nt.Mem.get(m4, 30n), Nt.Mem.get(m2, 30n), Nt.Wd.num{2n}, Wa.end.low(y, fine, q, max, a, c, m2, r, g, new2, old2, in, live, pl, past, k, 30n, Mg.low.rest(), {==}), e30),
            (Mg.here.live(y, q, max, ds, ps, a, c, ss, xs, m4, r, g, new2, old2, s4), next.word(tr, m4, new2, old2, r, w, nx, Ah.keep(tr, m2, new2, old2, m4, new2, old2, keep, w, hw)))))))), lo)))})

# Fun.join
# --------

# with n steps for Fun.join, or one more function: two of them are gone when the frame goes on
def After(now: Th.Now, +r: St.Role, +run: Ro.Run, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +g: Nt.Fn, +rest: List<&2, St.Row>, +t: Ro.Talk, n: Nat, +z: Nt.Res) -> Data:
  match now n:
    case _ 0n: {z == Nt.Res.more{} : Nt.Res}
    case _ 1n: {z == Nt.Res.more{} : Nt.Res}
    case +now 2n+(+u): Sd.Over(now, r, run, p, v, fr, g, rest, t, u, z)

def after.of(n: Nat, +now: Th.Now, +r: St.Role, +run: Ro.Run, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +g: Nt.Fn, +rest: List<&2, St.Row>, +t: Ro.Talk, -f: Nat -> Nt.Res, h: @+u: Nat -> Gc.And(Gc.And({f(0n) == Nt.Res.more{} : Nt.Res}, {f(1n) == Nt.Res.more{} : Nt.Res}), Sd.Over(now, r, run, p, v, fr, g, rest, t, u, f(2n+u)))) ->
  After(now, r, run, p, v, fr, g, rest, t, n, f(n)):
  match n:
    case 0n: L.fst({f(0n) == Nt.Res.more{} : Nt.Res}, {f(1n) == Nt.Res.more{} : Nt.Res}, L.fst(Gc.And({f(0n) == Nt.Res.more{} : Nt.Res}, {f(1n) == Nt.Res.more{} : Nt.Res}), Sd.Over(now, r, run, p, v, fr, g, rest, t, 0n, f(2n)), h(0n)))
    case 1n: L.snd({f(0n) == Nt.Res.more{} : Nt.Res}, {f(1n) == Nt.Res.more{} : Nt.Res}, L.fst(Gc.And({f(0n) == Nt.Res.more{} : Nt.Res}, {f(1n) == Nt.Res.more{} : Nt.Res}), Sd.Over(now, r, run, p, v, fr, g, rest, t, 0n, f(2n)), h(0n)))
    case 2n+(+u): L.snd(Gc.And({f(0n) == Nt.Res.more{} : Nt.Res}, {f(1n) == Nt.Res.more{} : Nt.Res}), Sd.Over(now, r, run, p, v, fr, g, rest, t, u, f(2n+u)), h(u))

# what comes out with n steps: with an open offer the step ends, or there were too few; else the frame goes on (Over)
def Joined(now: Th.Now, r: St.Role, +run: Ro.Run, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +g: Nt.Fn, +rows: List<&2, St.Row>, +rest: List<&2, St.Row>, +t: Ro.Talk, +n: Nat, +z: Nt.Res) -> Data:
  match now r:
    case Th.Now.open{} St.Role{+x, +gs, +b, +s, +cs, +q}: Gc.Alt(Gc.And({z == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, 8n+Fix.max(x))), Told(St.Role{x, gs, b, s, cs, q}, run, p, v, rows, t, U32.from_nat(List.length(&2, Th.Mine, St.Rows.mines(rows))), z))
    case Th.Now.local{} r: After(Th.Now.local{}, r, run, p, v, fr, g, rest, t, n, z)
    case Th.Now.value{y} r: After(Th.Now.value{y}, r, run, p, v, fr, g, rest, t, n, z)

def told.full(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +p: St.Place, +v: Fl.Val, +rs: List<&2, St.Row>, +t: Ro.Talk, +k: U32, +n: Nat, +big: Nat, +f: Nt.Fn, +ws: T.Mem(), +st: Nt.State, +h: Ss.Here, +w: Jo.Want(Fix.lim(x)), l: Gst.Later(n, big, Gc.Fn.run(n, f, ws, st, gs), Nt.Res.ret{Nt.Status.memory(), Ss.Here.state(h)})) ->
  Gc.Alt(Gc.And({Gc.Fn.run(n, f, ws, st, gs) == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, big)), Told(St.Role{x, gs, b, s, cs, q}, run, p, v, rs, t, k, Gc.Fn.run(n, f, ws, st, gs))):
  match l:
    case Inl{e}: Inr{(h, Inl{(e, w)})}
    case Inr{w}: Inl{w}

def told.said(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +p: St.Place, +v: Fl.Val, +rs: List<&2, St.Row>, +t: Ro.Talk, +k: U32, +n: Nat, +big: Nat, +f: Nt.Fn, +ws: T.Mem(), +st: Nt.State, +h: Ss.Here, +w: Gc.And({Nt.State.read(Ss.Here.state(h)) == Some{Ro.Tell.bytes(Ro.Tell{Nil{}, Nil{}, Ro.Last.wait{[k]}})} : Maybe<&2, S.Bytes()>}, Gc.And(St.Main.rests(St.Role{x, gs, b, s, cs, q}, run, Talk.waits(t, Ro.Wait.any{[k]}), p, St.Rest.waits{v}, rs, h), Mm.Loose(Mr.Here.mem(h)))), l: Gst.Later(n, big, Gc.Fn.run(n, f, ws, st, gs), Nt.Res.ret{Nt.Status.more(), Ss.Here.state(h)})) ->
  Gc.Alt(Gc.And({Gc.Fn.run(n, f, ws, st, gs) == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, big)), Told(St.Role{x, gs, b, s, cs, q}, run, p, v, rs, t, k, Gc.Fn.run(n, f, ws, st, gs))):
  match l:
    case Inl{e}: Inr{(h, Inr{(e, w)})}
    case Inr{w}: Inl{w}

# FACT: a message comes with fewer steps too, or there were too few
def told.any(x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +p: St.Place, +v: Fl.Val, +rs: List<&2, St.Row>, +t: Ro.Talk, +k: U32, +n: Nat, +big: Nat, +f: Nt.Fn, +ws: T.Mem(), +st: Nt.State, h: Told(St.Role{x, gs, b, s, cs, q}, run, p, v, rs, t, k, Gc.Fn.run(big, f, ws, st, gs))) ->
  Gc.Alt(Gc.And({Gc.Fn.run(n, f, ws, st, gs) == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, big)), Told(St.Role{x, gs, b, s, cs, q}, run, p, v, rs, t, k, Gc.Fn.run(n, f, ws, st, gs))):
  match h:
    case Tuple{+h1, Inl{Tuple{+e, +w}}}: told.full(x, gs, b, s, cs, q, run, p, v, rs, t, k, n, big, f, ws, st, h1, w, Gst.later(n, big, f, ws, st, gs, Nt.Status.memory(), Ss.Here.state(h1), e))
    case Tuple{+h1, Inr{Tuple{+e, +w}}}: told.said(x, gs, b, s, cs, q, run, p, v, rs, t, k, n, big, f, ws, st, h1, w, Gst.later(n, big, f, ws, st, gs, Nt.Status.more(), Ss.Here.state(h1), e))

# the functions that Fun.join calls
def Fun.linked(x: Ss.Fix, +b: Nat, +pays: Py.Pays, sl: Sl2.Slots, +gs: R.Funs()) -> Data:
  match x sl:
    case Ss.Fix{+y, _, _, _, _} Sl2.Slots{+a, +c}:
      Gc.And(Mg.Name(gs, Ma.Fun.join(b, y, Sl2.Slots{a, c})), Gc.And(Sd.Linked(b, pays, a, c, gs), Gc.And(Mg.Name(gs, Rt.Fun.ensure(y)), Mf.Writes(Ma.Code.codec(b), gs))))

def two.of(ws: T.Mem(), +x1: Gc.Tree, +x2: Gc.Tree, +m: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots(), h: Ah.Holds.all(Re.Pair.trees(x1, x2), m, new, old, ws)) ->
  Hp.Ex(Nt.Wd, a => Hp.Ex(Nt.Wd, b => Gc.And({ws == [a, b] : T.Mem()}, Gc.And(Ah.Holds(x1, m, new, old, a), Ah.Holds(x2, m, new, old, b))))):
  match ws h:
    case Con{+a, Con{+b, Nil{}}} Tuple{ha, Tuple{hb, _}}: (a, (b, ({==}, (ha, hb))))
    case Con{+a, Con{+b, Con{+c, +d}}} Tuple{_, Tuple{_, k}}: Empty.absurd(Hp.Ex(Nt.Wd, a1 => Hp.Ex(Nt.Wd, b1 => Gc.And({Con{a, Con{b, Con{c, d}}} == [a1, b1] : T.Mem()}, Gc.And(Ah.Holds(x1, m, new, old, a1), Ah.Holds(x2, m, new, old, b1))))), k)
    case Con{+a, Nil{}} Tuple{_, k}: Empty.absurd(Hp.Ex(Nt.Wd, a1 => Hp.Ex(Nt.Wd, b1 => Gc.And({[a] == [a1, b1] : T.Mem()}, Gc.And(Ah.Holds(x1, m, new, old, a1), Ah.Holds(x2, m, new, old, b1))))), k)
    case Nil{} k: Empty.absurd(Hp.Ex(Nt.Wd, a1 => Hp.Ex(Nt.Wd, b1 => Gc.And({Nil{} == [a1, b1] : T.Mem()}, Gc.And(Ah.Holds(x1, m, new, old, a1), Ah.Holds(x2, m, new, old, b1))))), k)

def wait.at(run: Ro.Run, +p: St.Place, +v: Fl.Val, +rs: List<&2, St.Row>, +pg: Fs.Prog, same: Mr.Same(run, pg), at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(v, St.Rows.real(rs))))) -> St.Rest.is_at(St.Rest.waits{v}, run, p, rs):
  match run same at:
    case Ro.Run{+q, +y, +i, +us} +e at:
      %Equal.sym(Fs.Prog, q, pg, e) : St.Run.at(Ro.Run{q, y, i, us}, p, Ss.Call.step(Fs.Prog.blocks(_), Ss.Give.call(v, St.Rows.real(rs))))
      at

# with an open offer. w0: the word in its slot
def open.with(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +found: Mg.Name(gs, Ma.Fun.join(b, y, Sl2.Slots{a, c})), +fe: Mg.Name(gs, Rt.Fun.ensure(y)), +fw: Mf.Writes(Ma.Code.codec(b), gs), +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)),
  +run: Ro.Run, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +kk: Nat, +real: Pa.Offer, +o: Pa.Offer, +rest: List<&2, St.Row>, +t: Ro.Talk, +said: St.Main.talks(t, p), +vw: Nt.Wd, +jw: Nt.Wd, +has: Th.Main.has(t, Con{Th.Mine{o, Th.Now.open{}}, St.Rows.mines(rest)}, ss, m),
  +at: St.Rest.is_at(St.Rest.waits{v}, run, p, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, Th.Now.open{}}}}}, rest}), +rf: St.Rows.fine(cs, run, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, Th.Now.open{}}}}}, rest}), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{St.Join.frame(b, cut), Con{fr, St.Rows.role(b, rest)}}))),
  +hv: Ah.Holds(Re.Tree.of(v), m, new, old, vw), +hj: Ah.Holds(Re.Frames.tree(Con{St.Join.frame(b, cut), Con{fr, St.Rows.role(b, rest)}}), m, new, old, jw), +loose: Mm.Loose(m), +few: Gc.Le(1n+Mt.len(St.Rows.mines(rest)), Ma.Open.most()), +e26: {Nt.Mem.get(m, 26n) == Nt.Wd.num{2n+Mt.len(St.Rows.mines(rest))} : Nt.Wd}, +u: Nat, +five: Gc.Le(5n, u), +steps: Gc.Le(2n+max, u),
  full: Se.Full(T.At(xs, Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest)))), 0n, Fl.Val.nil{}, m, new, old)) ->
  Told(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, Th.Now.open{}}}}}, rest}, t, U32.from_nat(1n+Mt.len(St.Rows.mines(rest))), Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs)):
  match full:
    case Tuple{+w0, Tuple{+es, _}}:
      +layout = {Mg.fix.layout(y, q, max, ds, ps, fine) : Gc.Layout.fine(y)}
      +n = {1n+Mt.len(St.Rows.mines(rest)) : Nat}
      +rows = {Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, Th.Now.open{}}}}}, rest} : List<&2, St.Row>}
      +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
      +m2 = {Jo.Made.mem(m, r, b, jw, vw) : T.Mem()}
      +new2 = {Jo.Next.new(y, r, new, b, jw, vw) : Ke.Spots()}
      +old2 = {Jo.Next.old(y, r, old, b, jw, vw) : Ke.Spots()}
      +jt = {Re.Frames.tree(Con{St.Join.frame(b, cut), Con{fr, St.Rows.role(b, rest)}}) : Gc.Tree}
      +z = {Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs) : Nt.Res}
      +jo = {Jo.join.open(y, layout, q, max, a, c, ss, xs, m, r, g, new, old, in, h, b, gs, found, fe, fw, room, n, few, e26, w0, es, vw, jw, Re.Tree.of(v), jt, hv, hj, u, five, steps) :
        Gc.And(Jo.Outcome(y, q, max, a, c, ss, xs, m2, Jo.Cell.at(r), n, new2, old2, z), Jo.Waits(max, a, c, ss, xs, m2, new2, old2, Jo.Cell.at(r), Jo.Cell.tree(b, jt, Re.Tree.of(v))))}
      told.of(y, q, max, ds, ps, layout, gs, b, a, c, in, cs, pg, ss, xs, m, m2, new2, old2, Jo.Cell.at(r),
        Jo.made.low(y, q, max, a, c, m, r, g, new, old, in, live, b, jw, vw, 25n, ({==}, ({==}, {==})), {==}), Jo.made.low(y, q, max, a, c, m, r, g, new, old, in, live, b, jw, vw, 26n, Mg.low.ticket(), {==}),
        Jo.made.low(y, q, max, a, c, m, r, g, new, old, in, live, b, jw, vw, 28n, ({==}, ({==}, {==})), {==}), Jo.made.low(y, q, max, a, c, m, r, g, new, old, in, live, b, jw, vw, 38n, ({==}, ({==}, {==})), {==}),
        Me.get.same(Nt.Mem.put(Mg.Join.words(b, jw, vw), m, Gc.Regs.hp(r)), 30n, Nt.Wd.num{2n}), run, p, v, rows, t, said, at, rf, {==}, good, has, loose, z,
        L.snd(Jo.Outcome(y, q, max, a, c, ss, xs, m2, Jo.Cell.at(r), n, new2, old2, z), Jo.Waits(max, a, c, ss, xs, m2, new2, old2, Jo.Cell.at(r), Jo.Cell.tree(b, jt, Re.Tree.of(v))), jo),
        L.fst(Jo.Outcome(y, q, max, a, c, ss, xs, m2, Jo.Cell.at(r), n, new2, old2, z), Jo.Waits(max, a, c, ss, xs, m2, new2, old2, Jo.Cell.at(r), Jo.Cell.tree(b, jt, Re.Tree.of(v))), jo))

def open.top(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +found: Mg.Name(gs, Ma.Fun.join(b, y, Sl2.Slots{a, c})), +fe: Mg.Name(gs, Rt.Fun.ensure(y)), +fw: Mf.Writes(Ma.Code.codec(b), gs), +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)),
  +run: Ro.Run, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +kk: Nat, +real: Pa.Offer, +o: Pa.Offer, +rest: List<&2, St.Row>, +t: Ro.Talk, +said: St.Main.talks(t, p), +vw: Nt.Wd, +jw: Nt.Wd, +has: Th.Main.has(t, Con{Th.Mine{o, Th.Now.open{}}, St.Rows.mines(rest)}, ss, m),
  +at: St.Rest.is_at(St.Rest.waits{v}, run, p, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, Th.Now.open{}}}}}, rest}), +rf: St.Rows.fine(cs, run, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, Th.Now.open{}}}}}, rest}), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{St.Join.frame(b, cut), Con{fr, St.Rows.role(b, rest)}}))),
  +hv: Ah.Holds(Re.Tree.of(v), m, new, old, vw), +hj: Ah.Holds(Re.Frames.tree(Con{St.Join.frame(b, cut), Con{fr, St.Rows.role(b, rest)}}), m, new, old, jw), +loose: Mm.Loose(m), +u: Nat, +five: Gc.Le(5n, u), +steps: Gc.Le(2n+max, u),
  +top: Sd.Top.is(o, Th.Now.open{}, St.Rows.mines(rest), ss, m)) ->
  Told(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, Th.Now.open{}}}}}, rest}, t, U32.from_nat(1n+Mt.len(St.Rows.mines(rest))), Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs)):
  open.with(y, q, max, ds, ps, fine, gs, b, a, c, in, cs, pg, ss, xs, m, r, g, new, old, h, found, fe, fw, room, run, p, v, fr, cut, path, kk, real, o, rest, t, said, vw, jw, has, at, rf, good, hv, hj, loose,
    L.fst(Gc.Le(1n+Mt.len(St.Rows.mines(rest)), Ma.Open.most()), Gc.And({Nt.Mem.get(m, 26n) == Nt.Wd.num{2n+Mt.len(St.Rows.mines(rest))} : Nt.Wd}, {Th.Seens.at(ss, Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest)))) == Some{Th.Now.seen(Th.Now.open{})} : Maybe<&2, Th.Seen>}), top),
    L.fst({Nt.Mem.get(m, 26n) == Nt.Wd.num{2n+Mt.len(St.Rows.mines(rest))} : Nt.Wd}, {Th.Seens.at(ss, Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest)))) == Some{Th.Now.seen(Th.Now.open{})} : Maybe<&2, Th.Seen>}, L.snd(Gc.Le(1n+Mt.len(St.Rows.mines(rest)), Ma.Open.most()), Gc.And({Nt.Mem.get(m, 26n) == Nt.Wd.num{2n+Mt.len(St.Rows.mines(rest))} : Nt.Wd}, {Th.Seens.at(ss, Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest)))) == Some{Th.Now.seen(Th.Now.open{})} : Maybe<&2, Th.Seen>}), top)), u, five, steps,
    Se.slot.full(ss, xs, m, new, old, a, c, Ke.st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h), Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest))), 0n, Fl.Val.nil{}, Sd.top.slot(o, Th.Now.open{}, St.Rows.mines(rest), ss, m, top)))

# with a settled one: one step to settle
def done.with(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +found: Mg.Name(gs, Ma.Fun.join(b, y, Sl2.Slots{a, c})), +linked: Sd.Linked(b, pays, a, c, gs), +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)),
  +run: Ro.Run, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +o: Pa.Offer, +now: Th.Now, +done: {Mt.Now.is_done(now) == True{} : Bool}, +rest: List<&2, St.Row>, +t: Ro.Talk, +vw: Nt.Wd, +jw: Nt.Wd, +has: Th.Main.has(t, Con{Th.Mine{o, now}, St.Rows.mines(rest)}, ss, m),
  +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(v, Con{fr, St.Rows.real(rest)}))), +rf: St.Rows.fine(cs, run, rest), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{St.Join.frame(b, cut), Con{fr, St.Rows.role(b, rest)}}))),
  +hv: Ah.Holds(Re.Tree.of(v), m, new, old, vw), +hj: Ah.Holds(Se.Join.tree(b, cut, Re.Frames.tree(Con{fr, St.Rows.role(b, rest)})), m, new, old, jw), +loose: Mm.Loose(m), +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{0n} : Nt.Wd}, +tk: St.Main.talks(t, p), +few: Gc.Le(1n+Mt.len(St.Rows.mines(rest)), Ma.Open.most()), +e26: {Nt.Mem.get(m, 26n) == Nt.Wd.num{2n+Mt.len(St.Rows.mines(rest))} : Nt.Wd}, +u: Nat,
  +s: Nat, +y1: Fl.Val, full: Se.Full(T.At(xs, Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest)))), 1n+s, y1, m, new, old)) ->
  Gc.And(Gc.And({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, {Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}), Sd.Over(now, St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, fr, cut, rest, t, u, Gc.Fn.run(2n+u, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs))):
  match full:
    case Tuple{+w0, Tuple{+es, _}}:
      +ro = {St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg} : St.Role}
      +se = {Sd.settled(now, fr, y, q, max, ds, ps, fine, gs, b, pays, hp, a, c, in, cs, pg, ss, xs, m, r, g, new, old, h, run, p, rest, t, u, v, cut, vw, jw, o, done, has, at, rf, Sd.give.good(b, v, fr, cut, St.Rows.role(b, rest), good), hv, hj,
        K.le.trans(Gc.Regs.hp(r), 3n+Gc.Regs.hp(r), Hp.Regs.lim(r), L.le.up(3n, Gc.Regs.hp(r)), room), linked, loose, e30, tk) : Gc.And({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, Sd.Over(now, ro, run, p, v, fr, cut, rest, t, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs)))}
      ((Jo.join.none(y, q, max, a, c, in, ss, xs, m, r, g, new, old, h, b, gs, found, room, 1n+Mt.len(St.Rows.mines(rest)), few, e26, s, w0, es, vw, jw), Equal.trans(Nt.Res, Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs), Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs), Nt.Res.more{}, Jo.join.settle(y, q, max, a, c, in, ss, xs, m, r, g, new, old, h, b, gs, found, room, 1n+Mt.len(St.Rows.mines(rest)), few, e26, s, w0, es, vw, jw, 0n), L.fst({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, Sd.Over(now, ro, run, p, v, fr, cut, rest, t, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs)), se))),
        (%Equal.sym(Nt.Res, Gc.Fn.run(2n+u, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs), Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs), Jo.join.settle(y, q, max, a, c, in, ss, xs, m, r, g, new, old, h, b, gs, found, room, 1n+Mt.len(St.Rows.mines(rest)), few, e26, s, w0, es, vw, jw, 1n+u)) : Sd.Over(now, ro, run, p, v, fr, cut, rest, t, u, _); L.snd({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, Sd.Over(now, ro, run, p, v, fr, cut, rest, t, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs)), se)))

def done.top(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +found: Mg.Name(gs, Ma.Fun.join(b, y, Sl2.Slots{a, c})), +linked: Sd.Linked(b, pays, a, c, gs), +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)),
  +run: Ro.Run, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +o: Pa.Offer, +now: Th.Now, +done: {Mt.Now.is_done(now) == True{} : Bool}, +rest: List<&2, St.Row>, +t: Ro.Talk, +vw: Nt.Wd, +jw: Nt.Wd, +has: Th.Main.has(t, Con{Th.Mine{o, now}, St.Rows.mines(rest)}, ss, m),
  +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(v, Con{fr, St.Rows.real(rest)}))), +rf: St.Rows.fine(cs, run, rest), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{St.Join.frame(b, cut), Con{fr, St.Rows.role(b, rest)}}))),
  +hv: Ah.Holds(Re.Tree.of(v), m, new, old, vw), +hj: Ah.Holds(Se.Join.tree(b, cut, Re.Frames.tree(Con{fr, St.Rows.role(b, rest)})), m, new, old, jw), +loose: Mm.Loose(m), +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{0n} : Nt.Wd}, +tk: St.Main.talks(t, p), +u: Nat,
  +s: Nat, +y1: Fl.Val, +es: {Th.Now.seen(now) == Th.Seen{1n+s, y1} : Th.Seen}, +top: Sd.Top.is(o, now, St.Rows.mines(rest), ss, m)) ->
  Gc.And(Gc.And({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, {Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}), Sd.Over(now, St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, fr, cut, rest, t, u, Gc.Fn.run(2n+u, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs))):
  done.with(y, q, max, ds, ps, fine, gs, b, pays, hp, a, c, in, cs, pg, ss, xs, m, r, g, new, old, h, found, linked, room, run, p, v, fr, cut, o, now, done, rest, t, vw, jw, has, at, rf, good, hv, hj, loose, e30, tk,
    L.fst(Gc.Le(1n+Mt.len(St.Rows.mines(rest)), Ma.Open.most()), Gc.And({Nt.Mem.get(m, 26n) == Nt.Wd.num{2n+Mt.len(St.Rows.mines(rest))} : Nt.Wd}, {Th.Seens.at(ss, Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest)))) == Some{Th.Now.seen(now)} : Maybe<&2, Th.Seen>}), top),
    L.fst({Nt.Mem.get(m, 26n) == Nt.Wd.num{2n+Mt.len(St.Rows.mines(rest))} : Nt.Wd}, {Th.Seens.at(ss, Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest)))) == Some{Th.Now.seen(now)} : Maybe<&2, Th.Seen>}, L.snd(Gc.Le(1n+Mt.len(St.Rows.mines(rest)), Ma.Open.most()), Gc.And({Nt.Mem.get(m, 26n) == Nt.Wd.num{2n+Mt.len(St.Rows.mines(rest))} : Nt.Wd}, {Th.Seens.at(ss, Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest)))) == Some{Th.Now.seen(now)} : Maybe<&2, Th.Seen>}), top)), u, s, y1,
    Se.slot.full(ss, xs, m, new, old, a, c, Ke.st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h), Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest))), 1n+s, y1, (%es : {Th.Seens.at(ss, Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest)))) == Some{_} : Maybe<&2, Th.Seen>}; Sd.top.slot(o, now, St.Rows.mines(rest), ss, m, top))))

# the words are known
def join.words(now: Th.Now, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +found: Mg.Name(gs, Ma.Fun.join(b, y, Sl2.Slots{a, c})), +linked: Sd.Linked(b, pays, a, c, gs), +fe: Mg.Name(gs, Rt.Fun.ensure(y)), +fw: Mf.Writes(Ma.Code.codec(b), gs), +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)),
  +run: Ro.Run, +same: Mr.Same(run, pg), +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +kk: Nat, +real: Pa.Offer, +o: Pa.Offer, +rest: List<&2, St.Row>, +t: Ro.Talk, +said: St.Main.talks(t, p), +vw: Nt.Wd, +jw: Nt.Wd, has: Th.Main.has(t, Con{Th.Mine{o, now}, St.Rows.mines(rest)}, ss, m),
  +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(v, Con{fr, St.Rows.real(rest)}))), rf: St.Rows.fine(cs, run, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, now}}}}, rest}), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{St.Join.frame(b, cut), Con{fr, St.Rows.role(b, rest)}}))),
  +hv: Ah.Holds(Re.Tree.of(v), m, new, old, vw), +hj: Ah.Holds(Re.Frames.tree(Con{St.Join.frame(b, cut), Con{fr, St.Rows.role(b, rest)}}), m, new, old, jw), +loose: Mm.Loose(m), +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{0n} : Nt.Wd}, +n: Nat) ->
  Joined(now, St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, fr, cut, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, now}}}}, rest}, rest, t, n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs)):
  match now has rf:
    case Th.Now.open{} +has +rf:
      +top = {Sd.has.top(t, o, Th.Now.open{}, St.Rows.mines(rest), ss, m, has) : Sd.Top.is(o, Th.Now.open{}, St.Rows.mines(rest), ss, m)}
      told.any(Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg, run, p, v, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, Th.Now.open{}}}}}, rest}, t, U32.from_nat(1n+Mt.len(St.Rows.mines(rest))), n, 8n+max, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), open.top(y, q, max, ds, ps, fine, gs, b, a, c, in, cs, pg, ss, xs, m, r, g, new, old, h, found, fe, fw, room, run, p, v, fr, cut, path, kk, real, o, rest, t, said, vw, jw, has,
        wait.at(run, p, v, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, Th.Now.open{}}}}}, rest}, pg, same, at), rf, good, hv, hj, loose, 7n+max, {==}, L.lin([max], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{7n}, L.V{0n}}, Nil{}, Unit{}, {==}), top))
    case Th.Now.local{} +has Tuple{_, +rf}:
      +top = {Sd.has.top(t, o, Th.Now.local{}, St.Rows.mines(rest), ss, m, has) : Sd.Top.is(o, Th.Now.local{}, St.Rows.mines(rest), ss, m)}
      after.of(n, Th.Now.local{}, St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, fr, cut, rest, t, k => Gc.Fn.run(k, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs), +u => done.top(y, q, max, ds, ps, fine, gs, b, pays, hp, a, c, in, cs, pg, ss, xs, m, r, g, new, old, h, found, linked, room, run, p, v, fr, cut, o, Th.Now.local{}, {==}, rest, t, vw, jw, has, at, rf, good, hv, hj, loose, e30, said, u, 0n, Fl.Val.nil{}, {==}, top))
    case Th.Now.value{+y1} +has Tuple{_, +rf}:
      +top = {Sd.has.top(t, o, Th.Now.value{y1}, St.Rows.mines(rest), ss, m, has) : Sd.Top.is(o, Th.Now.value{y1}, St.Rows.mines(rest), ss, m)}
      after.of(n, Th.Now.value{y1}, St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, fr, cut, rest, t, k => Gc.Fn.run(k, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs), +u => done.top(y, q, max, ds, ps, fine, gs, b, pays, hp, a, c, in, cs, pg, ss, xs, m, r, g, new, old, h, found, linked, room, run, p, v, fr, cut, o, Th.Now.value{y1}, {==}, rest, t, vw, jw, has, at, rf, good, hv, hj, loose, e30, said, u, 1n, y1, {==}, top))

def join.at(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +found: Mg.Name(gs, Ma.Fun.join(b, y, Sl2.Slots{a, c})), +linked: Sd.Linked(b, pays, a, c, gs), +fe: Mg.Name(gs, Rt.Fun.ensure(y)), +fw: Mf.Writes(Ma.Code.codec(b), gs), +room: Gc.Le(3n+Gc.Regs.hp(r), Hp.Regs.lim(r)),
  +run: Ro.Run, +same: Mr.Same(run, pg), +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +kk: Nat, +real: Pa.Offer, +o: Pa.Offer, +now: Th.Now, +rest: List<&2, St.Row>, +t: Ro.Talk, +said: St.Main.talks(t, p), +go: Ss.Go, +names: {Ss.Go.fn(go) == Some{Nt.Fn.rt{Ma.Code.join(b)}} : Maybe<&2, Nt.Fn>}, +has: Th.Main.has(t, Con{Th.Mine{o, now}, St.Rows.mines(rest)}, ss, m),
  +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(v, Con{fr, St.Rows.real(rest)}))), +rf: St.Rows.fine(cs, run, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, now}}}}, rest}), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{St.Join.frame(b, cut), Con{fr, St.Rows.role(b, rest)}}))),
  +loose: Mm.Loose(m), +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{0n} : Nt.Wd}, +n: Nat, +ws: T.Mem(),
  k: Hp.Ex(Nt.Wd, a1 => Hp.Ex(Nt.Wd, b1 => Gc.And({ws == [a1, b1] : T.Mem()}, Gc.And(Ah.Holds(Re.Tree.of(v), m, new, old, a1), Ah.Holds(Re.Frames.tree(Con{St.Join.frame(b, cut), Con{fr, St.Rows.role(b, rest)}}), m, new, old, b1)))))) ->
  Joined(now, St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, fr, cut, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, now}}}}, rest}, rest, t, n, Ss.Go.run(n, go, ws, R.St(m, r, g), gs)):
  match k:
    case Tuple{+vw, Tuple{+jw, Tuple{e, Tuple{+hv, +hj}}}}:
      %Equal.sym(T.Mem(), ws, [vw, jw], e) : Joined(now, St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, fr, cut, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, now}}}}, rest}, rest, t, n, Ss.Go.run(n, go, _, R.St(m, r, g), gs))
      %Equal.sym(Nt.Res, Ss.Go.run(n, go, [vw, jw], R.St(m, r, g), gs), Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.join(b)}, [vw, jw], R.St(m, r, g), gs), Sb.go.run.of(go, n, Nt.Fn.rt{Ma.Code.join(b)}, names, 2n, Do.Fun.body(Ma.Fun.join(b, y, Sl2.Slots{a, c})), [vw, jw], R.St(m, r, g), gs, found, {==})) : Joined(now, St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, fr, cut, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, now}}}}, rest}, rest, t, n, _)
      join.words(now, y, q, max, ds, ps, fine, gs, b, pays, hp, a, c, in, cs, pg, ss, xs, m, r, g, new, old, h, found, linked, fe, fw, room, run, same, p, v, fr, cut, path, kk, real, o, rest, t, said, vw, jw, has, at, rf, good, hv, hj, loose, e30, n)

# FACT e: Fun.join with room for 3 words. The value v came to the frame fr, whose offer has the state now. n: the steps.
# said: the talk has the turns of the place p
def join(x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +kk: Nat, +real: Pa.Offer, +o: Pa.Offer, +now: Th.Now, +rest: List<&2, St.Row>, +go: Ss.Go, +ws: T.Mem(), h: Ss.Here,
  linked: Fun.linked(x, b, pays, sl, gs), fine: Ss.Fix.fine(x), in: Mr.Slots.fine(x, sl), +same: Mr.Same(run, pg), runs: St.Main.runs(St.Role{x, gs, b, sl, cs, pg}, run, p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, now}}}}, rest}, t, go, ws, h),
  room: Ss.Here.room(h, 3n), loose: Mm.Loose(Mr.Here.mem(h)), +n: Nat) ->
  Joined(now, St.Role{x, gs, b, sl, cs, pg}, run, p, v, fr, cut, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, now}}}}, rest}, rest, t, n, Ss.Go.run(n, go, ws, Ss.Here.state(h), gs)):
  match x sl h linked fine in runs room loose:
    case Ss.Fix{+y, +q, +max, +ds, +ps} Sl2.Slots{+a, +c} Ss.Here{+m, +r, +g, +new, +old} Tuple{+found, Tuple{+fl, Tuple{+fe, +fw}}} +fine +in Tuple{+at, Tuple{+rf, Tuple{Tuple{_, Tuple{+ss, Tuple{Tuple{+xs, +tb}, Tuple{+has, +fo}}}}, Tuple{Tuple{_, +e30}, Tuple{Tuple{Tuple{+names, _}, Tuple{Tuple{+live, _}, Tuple{+all, +good}}}, +said}}}}} +room +loose:
      join.at(y, q, max, ds, ps, fine, gs, b, pays, hp, a, c, in, cs, pg, ss, xs, m, r, g, new, old, Mr.stand.of(y, q, max, ds, ps, a, c, ss, xs, m, r, g, new, old, live, tb, fo), found, fl, fe, fw, En.room.to(r, 3n, room), run, same, p, v, fr, cut, path, kk, real, o, now, rest, t, said, go, names, has, at, rf, good, loose, e30, n, ws,
        two.of(ws, Re.Tree.of(v), Re.Frames.tree(Con{St.Join.frame(b, cut), Con{fr, St.Rows.role(b, rest)}}), m, new, old, all))

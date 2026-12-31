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
import ./main_talk.bend as Mt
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

# the turns of the talk are those of the place
def Said(t: Ro.Talk, p: St.Place) -> Data:
  match t p:
    case Ro.Talk{_, _, _, _, _, _, +rest, +asked2} St.Place{_, _, _, +us, +asked}: Gc.And({rest == us : List<&2, S.Bytes()>}, {asked2 == asked : List<&2, S.Bytes()>})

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

def talk.waits(t: Ro.Talk, p: St.Place, +v: Fl.Val, +rs: List<&2, St.Row>, h: Said(t, p)) -> St.Main.talk(Talk.waits(t, Ro.Wait.any{[U32.from_nat(List.length(&2, Th.Mine, St.Rows.mines(rs)))]}), St.Rest.waits{v}, p, rs):
  match t p h:
    case Ro.Talk{_, _, _, _, _, _, _, _} St.Place{_, _, _, _, _} Tuple{a, b}: (a, (b, {==}))

# the heap at the end
def End.here(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +p: Nat, +n: Nat) -> Ss.Here:
  Ss.Here{Wa.Mem.end(m, p, U32.from_nat(n)), r, g, new, old}

def next.word(+z: Gc.Tree, +m: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots(), r: Gc.Regs, +w: Nt.Wd, +e: {Mk.Regs.next(r) == w : Nt.Wd}, h: Ah.Holds(z, m, new, old, w)) -> Ah.Holds(z, m, new, old, Mk.Regs.next(r)):
  %Equal.sym(Nt.Wd, Mk.Regs.next(r), w, e) : Ah.Holds(z, m, new, old, _)
  h

# m: the memory before Fun.join, m2: the one with the cell that waits
def told.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Gc.Layout.fine(y), +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +m2: T.Mem(), +new2: Ke.Spots(), +old2: Ke.Spots(), +w: Nt.Wd,
  +s25: {Nt.Mem.get(m2, 25n) == Nt.Mem.get(m, 25n) : Nt.Wd}, +s26: {Nt.Mem.get(m2, 26n) == Nt.Mem.get(m, 26n) : Nt.Wd}, +s28: {Nt.Mem.get(m2, 28n) == Nt.Mem.get(m, 28n) : Nt.Wd}, +s38: {Nt.Mem.get(m2, 38n) == Nt.Mem.get(m, 38n) : Nt.Wd}, +e30: {Nt.Mem.get(m2, 30n) == Nt.Wd.num{2n} : Nt.Wd},
  +run: Ro.Run, +p: St.Place, +v: Fl.Val, +rs: List<&2, St.Row>, +t: Ro.Talk, +said: Said(t, p), +at: St.Rest.is_at(St.Rest.waits{v}, run, p, rs), +rf: St.Rows.fine(cs, run, rs), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, St.Rows.role(b, rs)))), +has: Th.Main.has(t, St.Rows.mines(rs), ss, m), +loose: Mm.Loose(m), +z: Nt.Res,
  ws: Jo.Waits(max, a, c, ss, xs, m2, new2, old2, w, St.Rest.tree(b, St.Rest.waits{v}, rs)), h: Jo.Outcome(y, q, max, a, c, ss, xs, m2, w, List.length(&2, Th.Mine, St.Rows.mines(rs)), new2, old2, z)) ->
  Told(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, rs, t, U32.from_nat(List.length(&2, Th.Mine, St.Rows.mines(rs))), z):
  match ws h:
    case Tuple{+fl, Tuple{+tb, +hw}} Tuple{+r, Tuple{+g, Tuple{+live, Tuple{+nx, Inl{Tuple{e, want}}}}}}: (Ss.Here{m2, r, g, new2, old2}, Inl{(e, want)})
    case Tuple{+fl, Tuple{+tb, +hw}} Tuple{+r, Tuple{+g, Tuple{+live, Tuple{+nx, Inr{Tuple{+pl, Tuple{+past, Tuple{e, +read}}}}}}}}:
      +n = {List.length(&2, Th.Mine, St.Rows.mines(rs)) : Nat}
      +k = {U32.from_nat(n) : U32}
      +m4 = {Wa.Mem.end(m2, pl, k) : T.Mem()}
      +tr = {St.Rest.tree(b, St.Rest.waits{v}, rs) : Gc.Tree}
      +both = {Wa.end.stand(y, fine, q, max, a, c, ss, xs, m2, r, g, new2, old2, in, (live, (fl, tb)), pl, past, k) : Gc.And(Ah.Keeps(m2, new2, old2, m4, new2, old2), Ke.Stand(y, q, max, a, c, ss, xs, m4, r, g, new2, old2))}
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
      (Ss.Here{m4, r, g, new2, old2}, Inr{(e, ((%Wa.bytes.tell(k) : {Nt.State.read(R.St(m4, r, g)) == Some{_} : Maybe<&2, S.Bytes()>}; read), ((talk.waits(t, p, v, rs, said), (at, ((good, rf),
        (Mr.keeps.of(Ss.Fix{y, q, max, ds, ps}, gs, b, cs, pg, a, c, ss, xs, m4, r, g, new2, old2, rs, t2, lo, Ke.st.table(y, q, max, a, c, ss, xs, m4, r, g, new2, old2, s4), has.waits(t, Ro.Wait.any{[k]}, St.Rows.mines(rs), ss, m4, Mr.has.same(t, St.Rows.mines(rs), ss, m, m4, e26, has))),
          (Equal.trans(Nt.Wd, Nt.Mem.get(m4, 30n), Nt.Mem.get(m2, 30n), Nt.Wd.num{2n}, Wa.end.low(y, fine, q, max, a, c, m2, r, g, new2, old2, in, live, pl, past, k, 30n, Mg.low.rest(), {==}), e30),
            (Mg.here.live(y, q, max, ds, ps, a, c, ss, xs, m4, r, g, new2, old2, s4), next.word(tr, m4, new2, old2, r, w, nx, Ah.keep(tr, m2, new2, old2, m4, new2, old2, keep, w, hw)))))))), lo)))})

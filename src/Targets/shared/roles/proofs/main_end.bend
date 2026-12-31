# Rt.done of a main
# =================
#
# LEMMA done: when the program of a main has its last value, the step ends as Flow ends the turn: with the bytes of the result, with a
# request (the message that the pair reads, whose bytes are in the memory, and the function for the answer in Reg.next), or with no result. The
# cells and the words l stay in a step that ends with a request.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Fr
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as Gb
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/done_later.bend as Dl
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../Compiler/Select/proofs/done_put.bend as P
import ../../../../Compiler/Select/proofs/done_grow.bend as Dg
import ../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../Pair/role.bend as Ro
import ../codec.bend as Cd
import ../message.bend as Me
import ../main.bend as Ma
import ./field_spec.bend as S
import ./row_bytes.bend as Rb
import ./message_fields.bend as Mf
import ./message_put.bend as Mp
import ./closed.bend as Cl
import ./main_run.bend as Mr
import ./main_look.bend as Ml
import ../../../../Compiler/Select/proofs/sim_rstart.bend as Rs
import ./main_tell.bend as Mt
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/rt_fields.bend as Rf
import ../../../../Compiler/Select/proofs/done_goal.bend as Dn
import ../../../../Compiler/Select/proofs/done_loop.bend as Do
import ../../../../Compiler/Select/proofs/done_ends.bend as De
import ../collect.bend as Co
import ../slots.bend as Sl2
import ../pays.bend as Py
import ./main_loop.bend as Do2
import ./main_ends.bend as De2
import ./main_done.bend as Dn2

# The end of a step
# -----------------

# the code at the end of the list
def Last(+b: Nat) -> Nt.Ins:
  Rt.Eq(Rt.L(3n), Rt.W(Nt.Status.more()), Mt.Ask(b), Dz.Nil.code())

# these are the functions of a main
def output.is(+b: Nat, +y: Rt.Layout, +pays: Py.Pays) -> {Ma.Fun.role(Rt.Fun.output(), b, y, pays) == Nt.Fun{Nt.Fn.rt{Rt.Rt.output()}, 4n, Do2.Out(Last(b))} : Nt.Fun}:
  {==}

def done.is(+b: Nat, +y: Rt.Layout, +pays: Py.Pays) -> {Ma.Fun.role(Rt.Fun.done(y), b, y, pays) == Nt.Fun{Nt.Fn.rt{Sl.Rt.done()}, 2n, Ma.Mark.off(De.Done.code(y))} : Nt.Fun}:
  {==}

# what a main has. b: the number of its first function
def Funs(+gs: Cl.Funs(), +x: Ss.Fix, +b: Nat) -> Data:
  Gc.And(Mr.Same.funs(gs, x), Gc.And(Do2.Found(gs, Last(b)), Gc.And({Nt.Fun.find(gs, Nt.Fn.rt{Sl.Rt.done()}) == Some{Nt.Fun{Nt.Fn.rt{Sl.Rt.done()}, 2n, Ma.Mark.off(De.Done.code(De.Layout.of(x)))}} : Maybe<&2, Nt.Fun>}, Mf.Writes(Ma.Code.codec(b), gs))))

# the run r ends the step as Flow ends the turn, with o
def Ends(+x: Ss.Fix, +h: Ss.Here, +l: Mr.Lw, o: Fs.Turn, +r: Nt.Res) -> Data:
  match o:
    case Fs.Turn.halt{+out}:
      Hp.Ex(Nt.State, s => Gc.And({r == Nt.Res.ret{Nt.Status.ok(), s} : Nt.Res}, {Nt.State.read(s) == Some{out} : Maybe<&2, S.Bytes()>}))
    case Fs.Turn.ask{+req, +k}:
      Gc.And(Ss.T(Fl.Val.is_term(k) && Re.Val.is_good(k, Re.Place.value{})), Dn2.Asked(x, h, l, Re.Tree.of(k), req, r))
    case Fs.Turn.none{}:
      Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})
    case _:
      Empty

def asked.kept(+x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, +l: Mr.Lw, +z: Gc.Tree, +ds: S.Bytes(), +r: Nt.Res, kept: Mr.Kept(h, i, l), a: Dn2.Asked(x, i, l, z, ds, r)) -> Dn2.Asked(x, h, l, z, ds, r):
  match a:
    case Tuple{+k, Tuple{+c, Tuple{er, Tuple{read, Tuple{look, Tuple{live, Tuple{next, two}}}}}}}:
      (k, (c, (er, (read, (look, (live, (next, Mr.kept.trans(h, i, k, l, kept, two))))))))

# A result
# --------

def last.no(+gs: Cl.Funs(), +b: Nat, +p: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +w4: Nt.Wd, +k: Ss.Here) -> {Mr.Runs(gs, p, Last(b), Dz.Args(w, a, n, Nt.Status.ok(), w4), k) == Mr.Runs(gs, p, Dz.Nil.code(), Dz.Args(w, a, n, Nt.Status.ok(), w4), k) : Nt.Res}:
  +ls = Dz.Args(w, a, n, Nt.Status.ok(), w4)
  Sr.run.if(p, False{}, Nt.Test.eq{}, Rt.L(3n), Rt.W(Nt.Status.more()), Mt.Ask(b), Dz.Nil.code(), ls, Ss.Here.state(k), gs,
    Rk.test.two(k, Nt.Test.eq{}, Rt.L(3n), Rt.W(Nt.Status.more()), ls, Nt.Status.ok(), Nt.Status.more(), Some{False{}}, Rk.exp.loc(k, 3n, ls, Nt.Status.ok(), {==}), Rk.exp.imm(k, Nt.Status.more(), ls), {==}))

def last.yes(+gs: Cl.Funs(), +b: Nat, +p: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +w4: Nt.Wd, +k: Ss.Here) -> {Mr.Runs(gs, p, Last(b), Dz.Args(w, a, n, Nt.Status.more(), w4), k) == Mr.Runs(gs, p, Mt.Ask(b), Dz.Args(w, a, n, Nt.Status.more(), w4), k) : Nt.Res}:
  +ls = Dz.Args(w, a, n, Nt.Status.more(), w4)
  Sr.run.if(p, True{}, Nt.Test.eq{}, Rt.L(3n), Rt.W(Nt.Status.more()), Mt.Ask(b), Dz.Nil.code(), ls, Ss.Here.state(k), gs,
    Rk.test.two(k, Nt.Test.eq{}, Rt.L(3n), Rt.W(Nt.Status.more()), ls, Nt.Status.more(), Nt.Status.more(), Some{True{}}, Rk.exp.loc(k, 3n, ls, Nt.Status.more(), {==}), Rk.exp.imm(k, Nt.Status.more(), ls), {==}))

def halt.read(+x: Ss.Fix, +out: S.Bytes(), +r: Nt.Res, +r2: Nt.Res, +e: {r == r2 : Nt.Res}, s: Hp.Ex(Ss.Here, k => Gc.And({r2 == Nt.Res.ret{Nt.Status.ok(), Ss.Here.state(k)} : Nt.Res}, Gc.And({Nt.State.read(Ss.Here.state(k)) == Some{out} : Maybe<&2, S.Bytes()>}, Gc.And(Ss.Here.live(x, k), Dl.Here.next(k, None{})))))) ->
  Hp.Ex(Nt.State, s => Gc.And({r == Nt.Res.ret{Nt.Status.ok(), s} : Nt.Res}, {Nt.State.read(s) == Some{out} : Maybe<&2, S.Bytes()>})):
  match s:
    case Tuple{+k, Tuple{e2, Tuple{read, _}}}:
      (Ss.Here.state(k), (Equal.trans(Nt.Res, r, r2, Nt.Res.ret{Nt.Status.ok(), Ss.Here.state(k)}, e, e2), read))

def halt.end(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +ag: Mr.Same.funs(gs, x), +b: Nat, +h: Ss.Here, +l: Mr.Lw, +a: Nat, +out: S.Bytes(), +s: Nat, +t: Nat, +n: Nat, +r: Nt.Res, e: De2.Reached(gs, x, h, l, a, None{}, Nt.Status.ok(), Last(b), out, s, t, n, r)) ->
  Hp.Ex(Nt.State, s => Gc.And({r == Nt.Res.ret{Nt.Status.ok(), s} : Nt.Res}, {Nt.State.read(s) == Some{out} : Maybe<&2, S.Bytes()>})):
  match e:
    case Tuple{+k, Tuple{+w, Tuple{+w4, Tuple{+p, Tuple{+er, Tuple{_, Tuple{+ready, _}}}}}}}:
      +ls = Dz.Args(w, a, By.len(out), Nt.Status.ok(), w4)
      +r1 = Mr.Runs(gs, p, Last(b), ls, k)
      +r2 = Mr.Runs(gs, p, Dz.Nil.code(), ls, k)
      +r3 = Rf.Runs(x, p, Dz.Nil.code(), ls, k)
      halt.read(x, out, r, r3, Equal.trans(Nt.Res, r, r1, r3, er, Equal.trans(Nt.Res, r1, r2, r3, last.no(gs, b, p, w, a, By.len(out), w4, k),
        Equal.sym(Nt.Res, r3, r2, Cl.goes(p, Dz.Nil.code(), Mr.Hs(), Ss.Fix.fs(x), gs, ag, ls, Ss.Here.state(k), {==})))), Do.nil.here(p, x, k, a, None{}, out, fine, ready, w, Nt.Status.ok(), w4))

# A request
# ---------

def ask.here(+b: Nat, +gs: Cl.Funs(), +p: Nat, +fw: Mf.Writes(Ma.Code.codec(b), gs), x: Ss.Fix, k: Ss.Here, +a: Nat, +ds: S.Bytes(), +z: Gc.Tree, fine: Ss.Fix.fine(x), +ag: Mr.Same.funs(gs, x), +steps: Gc.Le(Nat.add(5n, Gc.Steps(Ss.Fix.max(x))), p), ready: Dn.Ready(x, k, a, Some{z}, ds), +need: Dg.Need(Ss.Fix.q(x), Nat.add(9n, By.len(ds))), +l: Mr.Lw, +lo: Gc.Le(1n, Mr.Lw.at(l)), +un: Mr.Under(l, a), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd) ->
  Gc.Alt(Ds.Ends.full(x, Mr.Runs(gs, 1n+p, Mt.Ask(b), Dz.Args(w, a, By.len(ds), st1, w4), k)), Dn2.Asked(x, k, l, z, ds, Mr.Runs(gs, 1n+p, Mt.Ask(b), Dz.Args(w, a, By.len(ds), st1, w4), k))):
  match x k fine ready:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+layout, _} Tuple{+live, Tuple{Tuple{_, Tuple{_, Tuple{+free, +next}}}, Tuple{+ws, +bound}}}:
      Dn2.ask.goes(b, gs, fw, p, y, layout, q, max, st, ps, ag, steps, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live), a, free, ds, ws, bound, need, l, lo, un, z, next, w, st1, w4)

def few.no(+n: Nat, +s: Nat, +t: Nat, h: Gc.Le(Nat.add(s, Nat.add(256n, t)), n), g: Gc.Le(n, Nat.add(1n+s, 0n))) -> Empty:
  K.ff(Empty, L.lin([n, s, t], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{1n}, L.P{L.C{256n}, L.V{2n}}}, L.V{0n}}, L.F{L.V{0n}, L.P{L.P{L.C{1n}, L.V{1n}}, L.C{0n}}}], (h, (g, Unit{})), {==}))

def steps.of(+n: Nat, +s: Nat, +t: Nat, +p: Nat, h: Gc.Le(Nat.add(s, Nat.add(256n, t)), n), g: Gc.Le(n, Nat.add(1n+s, 1n+p))) -> Gc.Le(Nat.add(5n, t), p):
  L.lin([n, s, t, p], L.P{L.C{5n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.V{1n}, L.P{L.C{256n}, L.V{2n}}}, L.V{0n}}, L.F{L.V{0n}, L.P{L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.V{3n}}}}], (h, (g, Unit{})), {==})

def low.one(h: Ss.Here, l: Mr.Lw, bl: Mr.Below(h, l)) -> Gc.Le(1n, Mr.Lw.at(l)):
  match h l bl:
    case Ss.Here{_, _, _, _, _} Mr.Lw{+a, _} Tuple{lo, _}:
      K.le.trans(1n, 24n, a, {==}, lo)

def ask.up(+x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +l: Mr.Lw, +z: Gc.Tree, +ds: S.Bytes(), +r: Nt.Res, kept: Mr.Kept(h, k, l), e: Gc.Alt(Ds.Ends.full(x, r), Dn2.Asked(x, k, l, z, ds, r))) -> Gc.Alt(Ds.Ends.full(x, r), Dn2.Asked(x, h, l, z, ds, r)):
  match e:
    case Inl{full}:
      Inl{full}
    case Inr{a}:
      Inr{asked.kept(x, h, k, l, z, ds, r, kept, a)}

# r0: the run, which gets to the code at the end with p steps
def ask.some(p: Nat, +gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +ag: Mr.Same.funs(gs, x), +b: Nat, +fw: Mf.Writes(Ma.Code.codec(b), gs), +h: Ss.Here, +l: Mr.Lw, +lo: Gc.Le(1n, Mr.Lw.at(l)), +a: Nat, +un: Mr.Under(l, a), +z: Gc.Tree, +ds: S.Bytes(), +s: Nat, +n: Nat, +r0: Nt.Res, +enough: Gc.Le(Nat.add(s, Nat.add(256n, Gc.Steps(Ss.Fix.max(x)))), n), +need: Dg.Need(Ss.Fix.q(x), Nat.add(9n, By.len(ds))),
  +k: Ss.Here, +w: Nt.Wd, +w4: Nt.Wd, +er: {r0 == Mr.Runs(gs, p, Last(b), Dz.Args(w, a, By.len(ds), Nt.Status.more(), w4), k) : Nt.Res}, +steps: Gc.Le(n, Nat.add(1n+s, p)), +ready: Dn.Ready(x, k, a, Some{z}, ds), +kept: Mr.Kept(h, k, l)) -> Gc.Alt(Ds.Ends.full(x, r0), Dn2.Asked(x, h, l, z, ds, r0)):
  match p:
    case 0n:
      Empty.absurd(Gc.Alt(Ds.Ends.full(x, r0), Dn2.Asked(x, h, l, z, ds, r0)), few.no(n, s, Gc.Steps(Ss.Fix.max(x)), enough, steps))
    case 1n+(+j):
      +ls = Dz.Args(w, a, By.len(ds), Nt.Status.more(), w4)
      +r2 = Mr.Runs(gs, 1n+j, Mt.Ask(b), ls, k)
      %Equal.sym(Nt.Res, r0, r2, Equal.trans(Nt.Res, r0, Mr.Runs(gs, 1n+j, Last(b), ls, k), r2, er, last.yes(gs, b, 1n+j, w, a, By.len(ds), w4, k))) : Gc.Alt(Ds.Ends.full(x, _), Dn2.Asked(x, h, l, z, ds, _))
      ask.up(x, h, k, l, z, ds, r2, kept, ask.here(b, gs, j, fw, x, k, a, ds, z, fine, ag, steps.of(n, s, Gc.Steps(Ss.Fix.max(x)), j, enough, steps), ready, need, l, lo, un, w, Nt.Status.more(), w4))

def need.nine(q: Gc.Lim, +n: Nat, +t: Nat, le: Gc.Le(n, t), need: Dg.Need(q, Nat.add(9n, t))) -> Dg.Need(q, Nat.add(9n, n)):
  match q:
    case Gc.Lim.none{}:
      Unit{}
    case Gc.Lim.most{+k, _}:
      K.le.trans(Nat.add(9n, n), Nat.add(9n, t), k, K.le.mono(9n, n, t, le), need)

def ask.end(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +ag: Mr.Same.funs(gs, x), +b: Nat, +fw: Mf.Writes(Ma.Code.codec(b), gs), +h: Ss.Here, +l: Mr.Lw, +lo: Gc.Le(1n, Mr.Lw.at(l)), +a: Nat, +un: Mr.Under(l, a), +z: Gc.Tree, +ds: S.Bytes(), +s: Nat, +t: Nat, +n: Nat, +r: Nt.Res, +enough: Gc.Le(Nat.add(s, Nat.add(256n, Gc.Steps(Ss.Fix.max(x)))), n), +need: Dg.Need(Ss.Fix.q(x), Nat.add(9n, t)),
  e: De2.Reached(gs, x, h, l, a, Some{z}, Nt.Status.more(), Last(b), ds, 1n+s, t, n, r)) -> Gc.Alt(Ds.Ends.full(x, r), Dn2.Asked(x, h, l, z, ds, r)):
  match e:
    case Tuple{+k, Tuple{+w, Tuple{+w4, Tuple{+p, Tuple{+er, Tuple{Tuple{_, Tuple{+steps, le}}, Tuple{+ready, +kept}}}}}}}:
      ask.some(p, gs, x, fine, ag, b, fw, h, l, lo, a, un, z, ds, s, n, r, enough, need.nine(Ss.Fix.q(x), By.len(ds), t, le, need), k, w, w4, er, steps, ready, kept)

# Each turn
# ---------

def ask.good(+x: Ss.Fix, +h: Ss.Here, +l: Mr.Lw, +k: Fl.Val, +req: S.Bytes(), +r: Nt.Res, +good: Ss.T(Fl.Val.is_term(k) && Re.Val.is_good(k, Re.Place.value{})), e: Gc.Alt(Ds.Ends.full(x, r), Dn2.Asked(x, h, l, Re.Tree.of(k), req, r))) -> Gc.Alt(Ds.Ends.full(x, r), Ends(x, h, l, Fs.Turn.ask{req, k}, r)):
  match e:
    case Inl{full}:
      Inl{full}
    case Inr{a}:
      Inr{(good, a)}

def ends.of(o: Fs.Turn, +gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +ag: Mr.Same.funs(gs, x), +b: Nat, +fw: Mf.Writes(Ma.Code.codec(b), gs), +h: Ss.Here, +l: Mr.Lw, +lo: Gc.Le(1n, Mr.Lw.at(l)), +a: Nat, +un: Mr.Under(l, a), +s: Nat, +t: Nat, +n: Nat, +r: Nt.Res, +enough: Gc.Le(Nat.add(s, Nat.add(256n, Gc.Steps(Ss.Fix.max(x)))), n), +need: Dg.Need(Ss.Fix.q(x), Nat.add(9n, t)),
  e: De2.Ended(gs, x, h, l, a, Last(b), o, 1n+s, t, n, r)) -> Gc.Alt(Ds.Ends.full(x, r), Ends(x, h, l, o, r)):
  match o e:
    case Fs.Turn.halt{+out} e0:
      Inr{halt.end(gs, x, fine, ag, b, h, l, a, out, 1n+s, t, n, r, e0)}
    case Fs.Turn.ask{+req, +k} Tuple{+good, e0}:
      ask.good(x, h, l, k, req, r, good, ask.end(gs, x, fine, ag, b, fw, h, l, lo, a, un, Re.Tree.of(k), req, s, t, n, r, enough, need, e0))
    case Fs.Turn.none{} e0:
      Inr{e0}
    case Fs.Turn.wrong{} e0:
      Inr{e0}
    case Fs.Turn.more{} e0:
      Inr{e0}

def ends.kept(o: Fs.Turn, +x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, +l: Mr.Lw, +r: Nt.Res, +kept: Mr.Kept(h, i, l), e: Ends(x, i, l, o, r)) -> Ends(x, h, l, o, r):
  match o e:
    case Fs.Turn.halt{_} e0:
      e0
    case Fs.Turn.ask{+req, +k} Tuple{good, e0}:
      (good, asked.kept(x, h, i, l, Re.Tree.of(k), req, r, kept, e0))
    case Fs.Turn.none{} e0:
      e0
    case Fs.Turn.wrong{} e0:
      e0
    case Fs.Turn.more{} e0:
      e0

def more.no(+n: Nat, +s: Nat, a: Gc.Le(s, n), b: Gc.Lt(n, s)) -> Empty:
  K.ff(Empty, L.lin([n, s], L.C{1n}, L.C{0n}, [L.F{L.V{1n}, L.V{0n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (a, (K.lt.le(n, s, b), Unit{})), {==}))

# Rt.done
# -------

# the heap without a mark
def Off(+h: Ss.Here) -> Ss.Here:
  De.Here.keep(h, Nt.Wd.nil{})

def off.tight(x: Ss.Fix, h: Ss.Here, t: Ss.Here.tight(x, h)) -> Ss.Here.tight(x, Off(h)):
  match x h t:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, Gc.Regs{+r1, +r2, +r3, +r4, +r5, +r6, +r7, +r8}, +g, +new, +old} Tuple{+live, room}:
      (De.keep.live(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, Gc.Regs{r1, r2, r3, r4, r5, r6, r7, r8}, g, new, old}, Nt.Wd.nil{}, live), room)

def done.run(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +h: Ss.Here, +w: Nt.Wd, +v0: Nt.Wd, +found: {Nt.Fun.find(gs, Nt.Fn.rt{Sl.Rt.done()}) == Some{Nt.Fun{Nt.Fn.rt{Sl.Rt.done()}, 2n, Ma.Mark.off(De.Done.code(De.Layout.of(x)))}} : Maybe<&2, Nt.Fun>}) ->
  {Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.done()}, [w, v0], Ss.Here.state(h), gs) == Mr.Runs(gs, n, De.Done.code(De.Layout.of(x)), [w, v0], Off(h)) : Nt.Res}:
  +c = De.Done.code(De.Layout.of(x))
  %De.keep.state(h, Nt.Wd.nil{}) : {Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.done()}, [w, v0], Ss.Here.state(h), gs) == Nt.Ins.run(n, c, [w, v0], _, gs) : Nt.Res}
  Equal.trans(Nt.Res, Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.done()}, [w, v0], Ss.Here.state(h), gs), Nt.Ins.run(n, Ma.Mark.off(c), [w, v0], Ss.Here.state(h), gs), Nt.Ins.run(n, c, [w, v0], Nt.State.set(Ss.Here.state(h), Nt.Reg.next(), Nt.Wd.nil{}), gs),
    Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.done()}, 2n, Ma.Mark.off(c), [w, v0], Ss.Here.state(h), gs, found, {==}), Rk.run.set(n, Nt.Reg.next(), Rt.W(Nt.Wd.nil{}), c, [w, v0], Ss.Here.state(h), gs, Nt.Wd.nil{}, Rk.exp.imm(h, Nt.Wd.nil{}, [w, v0])))

def up.ends(+o: Fs.Turn, +x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, +l: Mr.Lw, +r: Nt.Res, +kept: Mr.Kept(h, i, l), e: Gc.Alt(Ds.Ends.full(x, r), Ends(x, i, l, o, r))) -> Gc.Alt(Ds.Ends.full(x, r), Ends(x, h, l, o, r)):
  match e:
    case Inl{full}:
      Inl{full}
    case Inr{a}:
      Inr{ends.kept(o, x, h, i, l, r, kept, a)}

def goal.ends(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +ag: Mr.Same.funs(gs, x), +b: Nat, +fw: Mf.Writes(Ma.Code.codec(b), gs), +h: Ss.Here, +i: Ss.Here, +l: Mr.Lw, +lo: Gc.Le(1n, Mr.Lw.at(l)), +a: Nat, +un: Mr.Under(l, a), +v: Fl.Val, +n: Nat, +r: Nt.Res, +kept: Mr.Kept(h, i, l), +enough: Gc.Le(Ds.Done.steps(Ss.Fix.max(x), v), n), +need: Dg.Need(Ss.Fix.q(x), Nat.add(9n, Gc.Tree.words(Re.Tree.of(v)))),
  g: De2.Goal(gs, x, i, l, a, Last(b), v, n, r)) -> Gc.Alt(Ds.Ends.full(x, r), Ends(x, h, l, Fs.Val.turn(v), r)):
  match g:
    case Inl{Tuple{_, lt}}:
      Empty.absurd(Gc.Alt(Ds.Ends.full(x, r), Ends(x, h, l, Fs.Val.turn(v), r)), more.no(n, Ds.Done.steps(Ss.Fix.max(x), v), enough, lt))
    case Inr{Inl{full}}:
      Inl{full}
    case Inr{Inr{e}}:
      up.ends(Fs.Val.turn(v), x, h, i, l, r, kept, ends.of(Fs.Val.turn(v), gs, x, fine, ag, b, fw, i, l, lo, a, un, Ds.Val.size(v), Gc.Tree.words(Re.Tree.of(v)), n, r, enough, need, e))

# LEMMA. v: the last value; w: its word; l: the low words and slots; n: at least Done.steps steps. It takes Val.size(v) + 1 calls of Rt.output, and
# a request at most 5 steps more than Rt.ensure
def done(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +b: Nat, +funs: Funs(gs, x, b), +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +tight: Ss.Here.tight(x, h), +w: Nt.Wd, +v0: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +l: Mr.Lw, +bl: Mr.Below(h, l), +need: Dg.Need(Ss.Fix.q(x), Nat.add(9n, Gc.Tree.words(Re.Tree.of(v)))), +n: Nat, +enough: Gc.Le(Ds.Done.steps(Ss.Fix.max(x), v), n)) ->
  Gc.Alt(Ds.Ends.full(x, Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.done()}, [w, v0], Ss.Here.state(h), gs)), Ends(x, h, l, Fs.Val.turn(v), Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.done()}, [w, v0], Ss.Here.state(h), gs))):
  (+ag, (+fo, (+fd, +fw))) = funs
  +i = Off(h)
  +r = Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.done()}, [w, v0], Ss.Here.state(h), gs)
  +r2 = Mr.Runs(gs, n, De.Done.code(De.Layout.of(x)), [w, v0], i)
  +a = De.Free.at(x, i)
  +tt = off.tight(x, h, tight)
  +frame = De.frame(x, fine, i, tt)
  +bi = De2.keep.below(h, Nt.Wd.nil{}, l, bl)
  %Equal.sym(Nt.Res, r, r2, done.run(gs, x, n, h, w, v0, fd)) : Gc.Alt(Ds.Ends.full(x, _), Ends(x, h, l, Fs.Val.turn(v), _))
  goal.ends(gs, x, fine, ag, b, fw, h, i, l, low.one(h, l, bl), a, Mr.below.under(i, l, a, Dl.frame.past(x, i, a, None{}, frame), bi), v, n, r2, De2.keep.kept(h, Nt.Wd.nil{}, l), enough, need,
    De2.done.goal(gs, x, fine, Last(b), l, ag, fo, n, v, good, i, Sh.tight.live(x, i, tt), bi, a, frame, Do.need.less(Ss.Fix.q(x), Nat.add(9n, Gc.Tree.words(Re.Tree.of(v))), Gc.Tree.words(Re.Tree.of(v)), L.le.up(9n, Gc.Tree.words(Re.Tree.of(v))), need), w, v0, De.keep.holds(h, Nt.Wd.nil{}, Re.Tree.of(v), w, holds)))

# The functions of a real main
# ----------------------------

def Real(+memory: Rt.Layout, +b: Nat, +pays: Py.Pays, +rest: Cl.Funs()) -> Cl.Funs():
  List.append(&2, Nt.Fun, Ma.Runtime.role(Co.Runtime.funs(~(n => 0n), ~(c => Ma.Mark.off(c)), ~(u => n => a => Ma.Collect.on(u, n, a)), Ma.Code.collect(b), memory), b, Sl2.Layout.role(memory), pays), rest)

# FACT: its runtime has what this file asks for, but for the codec, which comes later in the list
def real(memory: Rt.Layout, +b: Nat, +pays: Py.Pays, +rest: Cl.Funs(), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, fw: Mf.Writes(Ma.Code.codec(b), Real(memory, b, pays, rest))) -> Funs(Real(memory, b, pays, rest), Ss.Fix{Sl2.Layout.role(memory), q, max, st, ps}, b):
  match memory fw:
    case Rt.Layout{+s1, +s2, +s3, +s4, +s5, +s6, +s7, +s8} w:
      ((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))))))))))))))))))))))))))))), ({==}, ({==}, w)))

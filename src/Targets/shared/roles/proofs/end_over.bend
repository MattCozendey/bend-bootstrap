# The end of a turn of a main, for any value
# ==========================================
#
# Both ends of the list: the bytes of a result, which the host reads, and the message with a request (end_ask.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Hk
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/rt_fields.bend as Rf
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/strict_fields.bend as Sf
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../Compiler/Select/proofs/done_later.bend as Dl
import ../../../../Compiler/Select/proofs/done_put.bend as P
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../../../../Compiler/Select/proofs/done_goal.bend as Dn
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../codec.bend as Cd
import ../main.bend as Ma
import ./field_spec.bend as S
import ./message_fields.bend as Mf
import ./closed.bend as Cl
import ./main_end_spec.bend as Es
import ./end_funs.bend as Fd
import ./end_loop.bend as El
import ./end_low.bend as Ew
import ./low_kept.bend as Lo
import ./end_done.bend as Ed
import ./end_ask.bend as Ea

# A result
# --------

# done_slot.bend, in the list gs
def nil.run(+gs: Cl.Funs(), +x: Ss.Fix, +p0: Nat, +ls: List<&2, Nt.Wd>, h: Ss.Here, k: Ss.Here, +v: Nt.Wd, +st1: Nt.Wd, he: {Nt.State.exp(Ss.Here.state(h), Dz.Slot.exp(), ls) == Some{v} : Maybe<&2, Nt.Wd>}, hs: {Nt.State.store(Ss.Here.state(h), 0n, v) == Some{Ss.Here.state(k)} : Maybe<&2, Nt.State>},
  l3: {Nt.Wds.get(ls, 3n) == Some{st1} : Maybe<&2, Nt.Wd>}) -> {Fd.Runs(gs, x, p0, Dz.Nil.code(), ls, h) == Nt.Res.ret{st1, Ss.Here.state(k)} : Nt.Res}:
  match h k:
    case Ss.Here{+m, +r, +g, _, _} Ss.Here{+m2, +r2, +g2, +new2, +old2}:
      Equal.trans(Nt.Res, Nt.Ins.run(p0, Dz.Nil.code(), ls, Hp.State.of(m, r, g), gs), Nt.Ins.run(p0, Nt.Ins.ret{Rt.L(3n)}, ls, Hp.State.of(m2, r2, g2), gs), Nt.Res.ret{st1, Hp.State.of(m2, r2, g2)},
        Rk.run.store(p0, Rt.A(0n), 0n, Dz.Slot.exp(), Nt.Ins.ret{Rt.L(3n)}, ls, Hp.State.of(m, r, g), gs, 0n, v, Hp.State.of(m2, r2, g2), {==}, he, hs),
        Sr.run.ret(p0, Rt.L(3n), ls, Hp.State.of(m2, r2, g2), gs, st1, Rk.exp.loc(Ss.Here{m2, r2, g2, new2, old2}, 3n, ls, st1, l3)))

def nil.goes(+gs: Cl.Funs(), +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +bound: Dl.Bound(bs, a, Gc.Regs.end(r)), +z: Maybe<&2, Gc.Tree>, +next: Dl.Here.next(Ss.Here{m, r, g, new, old}, z), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd) ->
  Hp.Ex(Ss.Here, k => Gc.And({Fd.Runs(gs, Ss.Fix{y, q, max, st, ps}, n, Dz.Nil.code(), Dz.Args(w, a, By.len(bs), st1, w4), Ss.Here{m, r, g, new, old}) == Nt.Res.ret{st1, Ss.Here.state(k)} : Nt.Res}, Gc.And({Nt.State.read(Ss.Here.state(k)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}, Gc.And(Ss.Here.live(Ss.Fix{y, q, max, st, ps}, k), Dl.Here.next(k, z))))):
  +fit = Wr.live.fit(y, q, max, r, g, new, old, live)
  +end = Gc.Regs.end(r)
  +sw = {Nt.Wd.slot{Dz.At(bs, a), By.len(bs)} : Nt.Wd}
  +m2 = Nt.Wds.set(m, 0n, sw)
  +low = {L.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)), Hp.apart.free(y, fine, r, new, old, fit, a, 1n, (%Equal.sym(Nat, Hp.Regs.free(y, r), a, free) : Gc.Le(_, a); K.le.refl(a)))) : Gc.Le(4n, a)}
  +one = K.le.trans(1n, 4n, a, {==}, low)
  +f8 = Dz.at.fits(bs, y, q, max, r, g, new, old, live, a, bound)
  +ee = L.fst(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, fine, r, new, old, fit))
  +k = {Ss.Here{m2, r, g, new, old} : Ss.Here}
  (k, (nil.run(gs, Ss.Fix{y, q, max, st, ps}, n, Dz.Args(w, a, By.len(bs), st1, w4), Ss.Here{m, r, g, new, old}, k, sw, st1, Dz.slot.run(bs, Ss.Here{m, r, g, new, old}, w, a, st1, w4, f8, Dz.len.fits(bs, y, q, max, r, g, new, old, live, a, one, bound), Dz.at.exp(bs, m, r, g, w, a, st1, w4)),
      Hp.store(y, q, max, m, r, g, new, old, live, 0n, sw, M.lt.of(0n, end, K.le.trans(1n, 4n, end, {==}, ee)), {==}), {==}),
    (Db.read.all(m2, Hp.Eng.pages(g), end, Dz.At(bs, a), bs, Gr.live.pages(y, q, max, r, g, new, old, live), M.get.same(m, 0n, sw), f8, Dz.at.bound(bs, a, end, bound), Dz.at.words(bs, m, sw, a, one, ws)),
      (Sh.live.in(y, q, max, st, ps, m2, r, g, new, old, live, Ah.flats.move(m, m2, max, Dz.two.same(m, sw), flats)), Dz.next.zero(z, m, r, g, new, old, m2, Dz.zero.keeps(y, fine, r, new, old, fit, m, sw), next)))))

def Halted(+out: S.Bytes(), +r0: Nt.Res) -> Data:
  Hp.Ex(Nt.State, s => Gc.And({r0 == Nt.Res.ret{Nt.Status.ok(), s} : Nt.Res}, {Nt.State.read(s) == Some{out} : Maybe<&2, S.Bytes()>}))

def halt.of(+gs: Cl.Funs(), +n: Nat, +x: Ss.Fix, +h: Ss.Here, +a: Nat, +bs: S.Bytes(), +z: Maybe<&2, Gc.Tree>, +w: Nt.Wd, +w4: Nt.Wd,
  g: Hp.Ex(Ss.Here, k => Gc.And({Fd.Runs(gs, x, n, Dz.Nil.code(), Dz.Args(w, a, By.len(bs), Nt.Status.ok(), w4), h) == Nt.Res.ret{Nt.Status.ok(), Ss.Here.state(k)} : Nt.Res}, Gc.And({Nt.State.read(Ss.Here.state(k)) == Some{bs} : Maybe<&2, S.Bytes()>}, Gc.And(Ss.Here.live(x, k), Dl.Here.next(k, z)))))) -> Halted(bs, Fd.Runs(gs, x, n, Dz.Nil.code(), Dz.Args(w, a, By.len(bs), Nt.Status.ok(), w4), h)):
  (+k, (e, (rd, _))) = g
  (Ss.Here.state(k), (e, rd))

def halt.eq(+bs: S.Bytes(), +r0: Nt.Res, +r1: Nt.Res, e: {r0 == r1 : Nt.Res}, h: Halted(bs, r1)) -> Halted(bs, r0):
  %Equal.sym(Nt.Res, r0, r1, e) : Halted(bs, _)
  h

def env.write(+gs: Cl.Funs(), +x: Ss.Fix, +b: Nat, env: Ed.Env(gs, x, b)) -> Mf.Writes(Ma.Code.codec(b), gs):
  (_, (_, (_, e))) = env
  e

def halt.here(+gs: Cl.Funs(), +n: Nat, x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, +a: Nat, +bs: S.Bytes(), +z: Maybe<&2, Gc.Tree>, ready: Dn.Ready(x, h, a, z, bs), +w: Nt.Wd, +w4: Nt.Wd) -> Halted(bs, Fd.Runs(gs, x, n, Dz.Nil.code(), Dz.Args(w, a, By.len(bs), Nt.Status.ok(), w4), h)):
  match x fine h ready:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+live, Tuple{Tuple{_, Tuple{_, Tuple{+free, +next}}}, Tuple{+ws, +bound}}}:
      halt.of(gs, n, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, z, w, w4, nil.goes(gs, n, y, layout, q, max, st, ps, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live), a, free, bs, ws, bound, z, next, w, Nt.Status.ok(), w4))

# the status says which end it is
def end.halt(+gs: Cl.Funs(), +b: Nat, +x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +get: {Nt.Wds.get(ls, 3n) == Some{Nt.Status.ok()} : Maybe<&2, Nt.Wd>}) -> {Fd.Runs(gs, x, n, Ed.End.code(b), ls, h) == Fd.Runs(gs, x, n, Dz.Nil.code(), ls, h) : Nt.Res}:
  Sr.run.if(n, False{}, Nt.Test.eq{}, Rt.L(3n), Rt.W(Nt.Status.more()), Ed.Ask.code(b), Dz.Nil.code(), ls, Ss.Here.state(h), gs,
    Rk.test.two(h, Nt.Test.eq{}, Rt.L(3n), Rt.W(Nt.Status.more()), ls, Nt.Status.ok(), Nt.Status.more(), Some{False{}}, Rk.exp.loc(h, 3n, ls, Nt.Status.ok(), get), Rk.exp.imm(h, Nt.Status.more(), ls), {==}))

def end.ask(+gs: Cl.Funs(), +b: Nat, +x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +get: {Nt.Wds.get(ls, 3n) == Some{Nt.Status.more()} : Maybe<&2, Nt.Wd>}) -> {Fd.Runs(gs, x, n, Ed.End.code(b), ls, h) == Fd.Runs(gs, x, n, Ea.Ask.code(b), ls, h) : Nt.Res}:
  Sr.run.if(n, True{}, Nt.Test.eq{}, Rt.L(3n), Rt.W(Nt.Status.more()), Ed.Ask.code(b), Dz.Nil.code(), ls, Ss.Here.state(h), gs,
    Rk.test.two(h, Nt.Test.eq{}, Rt.L(3n), Rt.W(Nt.Status.more()), ls, Nt.Status.more(), Nt.Status.more(), Some{True{}}, Rk.exp.loc(h, 3n, ls, Nt.Status.more(), get), Rk.exp.imm(h, Nt.Status.more(), ls), {==}))

# Both ends
# ---------

def Over(+x: Ss.Fix, +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, t: Fs.Turn, +r0: Nt.Res) -> Data:
  match t:
    case Fs.Turn.halt{+out}:
      Halted(out, r0)
    case Fs.Turn.ask{+req, +k}:
      Gc.And(Ea.Told(x, hz, Some{Re.Tree.of(k)}, req, r0), Gc.And(Lo.P(lo, m0, r0), Ss.T(Fl.Val.is_term(k) && Re.Val.is_good(k, Re.Place.value{}))))
    case Fs.Turn.none{}:
      Hp.Ex(Nt.State, s => {r0 == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})
    case _:
      Empty

def Goal(+x: Ss.Fix, +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +t: Fs.Turn, +v: Fl.Val, +n: Nat, +r0: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Es.End.steps(Ss.Fix.max(x), v), n, r0), Gc.Alt(Ds.Ends.full(x, r0), Over(x, lo, m0, hz, t, r0)))

def steps.done(+n: Nat, +k: Nat, +s: Nat, lt: Gc.Lt(n, Nat.add(k, Nat.add(256n, s)))) -> Gc.Lt(n, Nat.add(16n, Nat.add(Nat.add(k, Nat.add(256n, s)), s))):
  M.lt.of(n, Nat.add(16n, Nat.add(Nat.add(k, Nat.add(256n, s)), s)), K.le.trans(1n+n, Nat.add(k, Nat.add(256n, s)), Nat.add(16n, Nat.add(Nat.add(k, Nat.add(256n, s)), s)), K.lt.le(n, Nat.add(k, Nat.add(256n, s)), lt),
    L.lin([Nat.add(k, Nat.add(256n, s)), s], L.V{0n}, L.P{L.C{16n}, L.P{L.V{0n}, L.V{1n}}}, Nil{}, Unit{}, {==})))

def steps.ask(+n: Nat, +q: Nat, +k: Nat, +s: Nat, le: Gc.Le(n, Nat.add(1n+q, k)), lt: Gc.Lt(q, Nat.add(9n, s))) -> Gc.Lt(n, Nat.add(16n, Nat.add(Nat.add(k, Nat.add(256n, s)), s))):
  +c = {256n : Nat}
  M.lt.of(n, Nat.add(16n, Nat.add(Nat.add(k, Nat.add(c, s)), s)),
    L.lin([n, q, k, s, c], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{16n}, L.P{L.P{L.V{2n}, L.P{L.V{4n}, L.V{3n}}}, L.V{3n}}}, [L.F{L.V{0n}, L.P{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.P{L.C{9n}, L.V{3n}}}], (le, (K.lt.le(q, Nat.add(9n, s), lt), Unit{})), {==}))

def halt.over(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +v: Fl.Val, +n: Nat, +r0: Nt.Res, +out: S.Bytes(), g: Ed.Arrive(gs, hz, b, x, None{}, Nt.Status.ok(), v, n, r0, out)) -> Goal(x, lo, m0, hz, Fs.Turn.halt{out}, v, n, r0):
  match g:
    case Tuple{+a, Tuple{+k, Tuple{+w, Tuple{+w4, Tuple{+q, Tuple{Tuple{e, Tuple{ready, _}}, _}}}}}}:
      +ls = Dz.Args(w, a, By.len(out), Nt.Status.ok(), w4)
      Inr{Inr{halt.eq(out, r0, Fd.Runs(gs, x, q, Dz.Nil.code(), ls, k), Equal.trans(Nt.Res, r0, Fd.Runs(gs, x, q, Ed.End.code(b), ls, k), Fd.Runs(gs, x, q, Dz.Nil.code(), ls, k), e, end.halt(gs, b, x, q, ls, k, {==})), halt.here(gs, q, x, fine, k, a, out, None{}, ready, w, w4))}}

def ask.up(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +x: Ss.Fix, +v: Fl.Val, +n: Nat, +q: Nat, +r0: Nt.Res, +r1: Nt.Res, +e: {r0 == r1 : Nt.Res}, +le: Gc.Le(n, Nat.add(1n+q, Ds.Val.size(v))), +req: S.Bytes(), +c: Fl.Val, +low: Lo.P(lo, m0, r0), +good: Ss.T(Fl.Val.is_term(c) && Re.Val.is_good(c, Re.Place.value{})), g: Ea.Goal(x, hz, Some{Re.Tree.of(c)}, req, q, r1)) -> Goal(x, lo, m0, hz, Fs.Turn.ask{req, c}, v, n, r0):
  match g:
    case Inl{Tuple{m, +lt}}:
      Inl{(Equal.trans(Nt.Res, r0, r1, Nt.Res.more{}, e, m), steps.ask(n, q, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), le, lt))}
    case Inr{Inl{Tuple{Tuple{+s, f}, none}}}:
      Inr{Inl{((s, Equal.trans(Nt.Res, r0, r1, Nt.Res.ret{Nt.Status.memory(), s}, e, f)), none)}}
    case Inr{Inr{t}}:
      Inr{Inr{((%Equal.sym(Nt.Res, r0, r1, e) : Ea.Told(x, hz, Some{Re.Tree.of(c)}, req, _); t), (low, good))}}

def ask.over(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +x: Ss.Fix, +ag: Ed.Env(gs, x, b), +fine: Ss.Fix.fine(x), +none: {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}, +v: Fl.Val, +n: Nat, +r0: Nt.Res, +req: S.Bytes(), +c: Fl.Val, +low: Lo.P(lo, m0, r0), +good: Ss.T(Fl.Val.is_term(c) && Re.Val.is_good(c, Re.Place.value{})),
  g: Ed.Arrive(gs, hz, b, x, Some{Re.Tree.of(c)}, Nt.Status.more(), v, n, r0, req)) -> Goal(x, lo, m0, hz, Fs.Turn.ask{req, c}, v, n, r0):
  match g:
    case Tuple{+a, Tuple{+k, Tuple{+w, Tuple{+w4, Tuple{+q, Tuple{Tuple{+e, Tuple{ready, +still}}, +le}}}}}}:
      +ls = Dz.Args(w, a, By.len(req), Nt.Status.more(), w4)
      +r1 = Fd.Runs(gs, x, q, Ea.Ask.code(b), ls, k)
      ask.up(gs, lo, m0, hz, x, v, n, q, r0, r1, Equal.trans(Nt.Res, r0, Fd.Runs(gs, x, q, Ed.End.code(b), ls, k), r1, e, end.ask(gs, b, x, q, ls, k, {==})), le, req, c, low, good,
        Ea.goal.later(x, hz, k, Some{Re.Tree.of(c)}, req, q, r1, still, Ea.ask.goal(q, gs, b, env.write(gs, x, b, ag), x, Ed.env.same(gs, x, b, ag), fine, none, k, a, req, Some{Re.Tree.of(c)}, ready, w, Nt.Status.more(), w4)))

def ended.over(t: Fs.Turn, +gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +x: Ss.Fix, +ag: Ed.Env(gs, x, b), +fine: Ss.Fix.fine(x), +none: {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}, +v: Fl.Val, +n: Nat, +r0: Nt.Res, g: Ed.Ended(gs, lo, m0, hz, b, x, t, v, n, r0)) -> Goal(x, lo, m0, hz, t, v, n, r0):
  match t g:
    case Fs.Turn.halt{+out} Tuple{g, _}:
      halt.over(gs, lo, m0, hz, b, x, fine, v, n, r0, out, g)
    case Fs.Turn.ask{+req, +c} Tuple{g, Tuple{+low, +good}}:
      ask.over(gs, lo, m0, hz, b, x, ag, fine, none, v, n, r0, req, c, low, good, g)
    case Fs.Turn.none{} g:
      Inr{Inr{g}}
    case Fs.Turn.wrong{} g:
      Empty.absurd(Goal(x, lo, m0, hz, Fs.Turn.wrong{}, v, n, r0), g)
    case Fs.Turn.more{} g:
      Empty.absurd(Goal(x, lo, m0, hz, Fs.Turn.more{}, v, n, r0), g)

# LEMMA: what Rt.done of a main comes to
def over(+gs: Cl.Funs(), +lo: Nat, +m0: Lo.Ws(), +hz: Ss.Here, +b: Nat, +x: Ss.Fix, +ag: Ed.Env(gs, x, b), +fine: Ss.Fix.fine(x), +none: {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}, +v: Fl.Val, +n: Nat, +r0: Nt.Res, g: Ed.Goal(gs, lo, m0, hz, b, x, v, n, r0)) -> Goal(x, lo, m0, hz, Fs.Val.turn(v), v, n, r0):
  match g:
    case Inl{Tuple{e, +lt}}:
      Inl{(e, steps.done(n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt))}
    case Inr{Inl{e}}:
      Inr{Inl{e}}
    case Inr{Inr{e}}:
      ended.over(Fs.Val.turn(v), gs, lo, m0, hz, b, x, ag, fine, none, v, n, r0, e)

# roles: the hook of a helper, with room or not
# =============================================
#
# Reply.law and Refuse.law of steps.bend for any heap. With room for its cell the hook runs (work_next.bend). Without, it asks for it first, and
# Asks of work_asks.bend says what comes then: this is the premise ck. The hook that goes on has room, so it asks one time only.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as En
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_begin.bend as Sbg
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../pays.bend as Py
import ../worker.bend as Wo
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./state.bend as St
import ./steps.bend as Sb
import ./main_end_spec.bend as Me
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./main_wait.bend as Wa
import ./main_joined.bend as Jd
import ./work_reply.bend as Wp
import ./work_resume.bend as Wr
import ./work_next.bend as Wn
import ./work_asks.bend as Wa2

# More steps before
# -----------------

def fuel.then(+b0: Nat, +b1: Nat, +big: Nat, +le: Gc.Le(Nat.add(b0, b1), big), +n: Nat, +m: Nat, +k: Nat, f0: Sb.Fuel(b0, n, m), f1: Sb.Fuel(b1, m, k)) -> Sb.Fuel(big, n, k):
  match f0 f1:
    case Tuple{+a, +b} Tuple{+c, +d}:
      (K.lt.le.lt(k, m, n, c, K.lt.weak(m, n, a)),
        L.lin([b0, b1, big, n, m, k], L.V{3n}, L.P{L.V{2n}, L.V{5n}}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.V{3n}, L.P{L.V{0n}, L.V{4n}}}, L.F{L.V{4n}, L.P{L.V{1n}, L.V{5n}}}], (le, (b, (d, Unit{}))), {==}))

def few.then(+b0: Nat, +b1: Nat, +big: Nat, +le: Gc.Le(Nat.add(b0, b1), big), +n: Nat, +m: Nat, f0: Sb.Fuel(b0, n, m), +lt: Gc.Lt(m, b1)) -> Gc.Lt(n, big):
  (_, +b) = f0
  +c = {K.lt.le(m, b1, lt) : Gc.Le(1n+m, b1)}
  K.le.lt(n, big, L.lin([b0, b1, big, n, m], L.P{L.C{1n}, L.V{3n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.V{3n}, L.P{L.V{0n}, L.V{4n}}}, L.F{L.P{L.C{1n}, L.V{4n}}, L.V{1n}}], (le, (b, (c, Unit{}))), {==}))

# one step before
def fuel.more(+b: Nat, +u: Nat, +m: Nat, h: Sb.Fuel(b, u, m)) -> Sb.Fuel(1n+b, 1n+u, m):
  match h:
    case Tuple{+a, +c}: (K.lt.succ(m, u, a), c)

# LEMMA: the same end with other numbers of steps
def moved(+r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Sb.Near, +b1: Nat, +big: Nat, +n: Nat, +m: Nat, +e: Nt.Res, few: Gc.Lt(m, b1) -> Gc.Lt(n, big), fuel: @+k: Nat -> Sb.Fuel(b1, m, k) -> Sb.Fuel(big, n, k), h: Sb.Work.next(r, t, us, a, b1, m, e)) -> Sb.Work.next(r, t, us, a, big, n, e):
  match h:
    case Inl{w}: Inl{w}
    case Inr{Inl{Tuple{w, +lt}}}: Inr{Inl{(w, few(lt))}}
    case Inr{Inr{Inl{w}}}: Inr{Inr{Inl{w}}}
    case Inr{Inr{Inr{Inl{Tuple{+k, Tuple{+o, Tuple{+i, Tuple{+c, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+g, Tuple{+ws, Tuple{+h1, Tuple{+m1, Tuple{ee, Tuple{+f1, w}}}}}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inl{(k, (o, (i, (c, (ds, (vs, (qs, (g, (ws, (h1, (m1, (ee, (fuel(m1, f1), w)))))))))))))}}}}
    case Inr{Inr{Inr{Inr{Inl{Tuple{+k, Tuple{+o, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+g, Tuple{+ws, Tuple{+h1, Tuple{+m1, Tuple{ee, Tuple{+f1, w}}}}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inr{Inl{(k, (o, (ds, (vs, (qs, (g, (ws, (h1, (m1, (ee, (fuel(m1, f1), w)))))))))))}}}}}
    case Inr{Inr{Inr{Inr{Inr{Inl{Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+h1, Tuple{+m1, Tuple{ee, Tuple{+f1, w}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inr{Inr{Inl{(ds, (vs, (qs, (h1, (m1, (ee, (fuel(m1, f1), w)))))))}}}}}}
    case Inr{Inr{Inr{Inr{Inr{Inr{Tuple{+run, Tuple{+c, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+wd, Tuple{+h1, Tuple{+m1, Tuple{ee, Tuple{+f1, w}}}}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inr{Inr{Inr{(run, (c, (ds, (vs, (qs, (wd, (h1, (m1, (ee, (fuel(m1, f1), w))))))))))}}}}}}

# LEMMA: what e comes to with m steps, it comes to with n, where n - m went before
def later(+r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Sb.Near, +b0: Nat, +b1: Nat, +big: Nat, +le: Gc.Le(Nat.add(b0, b1), big), +n: Nat, +m: Nat, +e: Nt.Res, +f0: Sb.Fuel(b0, n, m), h: Sb.Work.next(r, t, us, a, b1, m, e)) -> Sb.Work.next(r, t, us, a, big, n, e):
  moved(r, t, us, a, b1, big, n, m, e, lt => few.then(b0, b1, big, le, n, m, f0, lt), +k => f1 => fuel.then(b0, b1, big, le, n, m, k, f0, f1), h)

def fuel.wide(+b: Nat, +big: Nat, +le: Gc.Le(b, big), +n: Nat, +k: Nat, h: Sb.Fuel(b, n, k)) -> Sb.Fuel(big, n, k):
  match h:
    case Tuple{a, +c}: (a, L.lin([b, big, n, k], L.V{2n}, L.P{L.V{1n}, L.V{3n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{2n}, L.P{L.V{0n}, L.V{3n}}}], (le, (c, Unit{})), {==}))

# and with a larger bound
def wide(+r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Sb.Near, +b: Nat, +big: Nat, +le: Gc.Le(b, big), +n: Nat, +e: Nt.Res, h: Sb.Work.next(r, t, us, a, b, n, e)) -> Sb.Work.next(r, t, us, a, big, n, e):
  moved(r, t, us, a, b, big, n, n, e, lt => K.lt.le.lt(n, b, big, lt, le), +k => f => fuel.wide(b, big, le, n, k, f), h)

# FACT: and with one step more
def stepped(+r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Sb.Near, +b: Nat, +u: Nat, +e: Nt.Res, h: Sb.Work.next(r, t, us, a, b, u, e)) -> Sb.Work.next(r, t, us, a, 1n+b, 1n+u, e):
  moved(r, t, us, a, b, 1n+b, 1n+u, u, e, lt => lt, +k => f => fuel.more(b, u, k, f), h)

# The premise
# -----------

# a function of the helper r that has no room asks for it. big: enough steps for this
def Collects(+r: St.Role, +big: Nat) -> Type:
  @+t: Ro.Talk -> @+us: Ro.Table(Pa.Offer) -> @+run: List<&2, Th.Call> -> @+ds: List<&2, Th.Call> -> @+vs: List<&2, Maybe<&2, Fl.Val>> -> @+qs: Th.Nexts() -> @+f: Nt.Fn -> @+zs: Gc.Tree -> Wr.Listed(zs) -> Gc.Le(Gc.Tree.count(zs), 40n) ->
  @+a: Nat -> Mm.Small(Nat.add(42n, a)) -> @+ws: List<&2, Nt.Wd> -> @+h: Ss.Here -> Wa2.Held(r, t, us, run, ds, vs, qs, h) -> Ss.Here.all(h, zs, ws) -> @+n: Nat ->
  Wa2.Asks(r, t, us, run, ds, vs, qs, f, zs, a, big, n, Wa2.Asks.run(r, f, zs, a, ws, h, n))

# The hook without room
# ---------------------

def Hook.short(h: Ss.Here) -> Bool:
  match h:
    case Ss.Here{_, +r, _, _, _}: Nat.is_lt(Hp.Regs.lim(r), 5n+Gc.Regs.hp(r))

def hook.room(h: Ss.Here, e: {Hook.short(h) == False{} : Bool}) -> Ss.Here.room(h, 5n):
  match h e:
    case Ss.Here{_, +r, _, _, _} e: En.room.of(r, 5n, K.lt.not(Hp.Regs.lim(r), 5n+Gc.Regs.hp(r), e))

def Hook.zs(+x1: Gc.Tree, +x2: Gc.Tree) -> Gc.Tree:
  Re.Pair.trees(x1, x2)

def two.len(ws: T.Mem(), +x1: Gc.Tree, +x2: Gc.Tree, h: Ss.Here, a: Ss.Here.all(h, Hook.zs(x1, x2), ws)) -> {Nv.Wds.length(ws) == 2n : Nat}:
  match ws h a:
    case Con{_, Con{_, Nil{}}} _ _: {==}
    case Nil{} Ss.Here{_, _, _, _, _} no: Empty.absurd({0n == 2n : Nat}, no)
    case Con{_, Nil{}} Ss.Here{_, _, _, _, _} Tuple{_, no}: Empty.absurd({1n == 2n : Nat}, no)
    case Con{_, Con{_, Con{_, +more}}} Ss.Here{_, _, _, _, _} Tuple{_, Tuple{_, no}}: Empty.absurd({3n+Nv.Wds.length(more) == 2n : Nat}, no)

# FACT: it asks for 5 words, in one step
def hook.asks(x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, h: Ss.Here, tight: Ss.Here.tight(x, h), e: {Hook.short(h) == True{} : Bool}, +ws: T.Mem(), +len: {Nv.Wds.length(ws) == 2n : Nat}, +x1: Gc.Tree, +x2: Gc.Tree, +g: Ss.Go, +names: {Ss.Go.fn(g) == Some{Cu.Hook.fn()} : Maybe<&2, Nt.Fn>}, +u: Nat) ->
  {Ss.Go.run(1n+u, g, ws, Ss.Here.state(h), gs) == Wa2.Asks.run(St.Role{x, gs, b, s, cs, pg}, Cu.Hook.fn(), Hook.zs(x1, x2), 5n, ws, h, u) : Nt.Res}:
  match x h tight e:
    case Ss.Fix{+y, +q, +max, +bl, +ps} Ss.Here{+m, +r, +i, +new, +old} Tuple{+live, _} +e:
      +l0 = {Sh.live.out(y, q, max, bl, ps, m, r, i, new, old, live) : Hp.Live(y, q, max, r, i, new, old)}
      Equal.trans(Nt.Res, Ss.Go.run(1n+u, g, ws, R.St(m, r, i), gs), Gc.Fn.run(1n+u, Cu.Hook.fn(), ws, R.St(m, r, i), gs), Gc.Fn.run(u, Nt.Fn.rt{Sl.Rt.collect(2n)}, List.append(&2, Nt.Wd, ws, [Nt.Wd.num{5n}, Nt.Wd.hdr{0n, Cu.Hook.fn()}]), R.St(m, r, i), gs),
        Sbg.go.run.of(g, 1n+u, Cu.Hook.fn(), names, 2n, Do.Fun.body(Wo.Fun.reply(b, pays)), ws, R.St(m, r, i), gs, found, len),
        En.fun.ask(u, 4n, Cu.Hook.fn(), 2n, Wp.Reply.code(b, pays), ws, len, m, r, i, gs, found, Mm.sum.fits(y, q, max, r, i, new, old, l0, 5n, Wa.small.of(5n, 5, {==}, {==})), K.lt.le(Hp.Regs.lim(r), 5n+Gc.Regs.hp(r), e)))

def hook.none(x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), h: Ss.Here, tight: Ss.Here.tight(x, h), e: {Hook.short(h) == True{} : Bool}, +ws: T.Mem(), +len: {Nv.Wds.length(ws) == 2n : Nat}, +g: Ss.Go, +names: {Ss.Go.fn(g) == Some{Cu.Hook.fn()} : Maybe<&2, Nt.Fn>}) ->
  {Ss.Go.run(0n, g, ws, Ss.Here.state(h), gs) == Nt.Res.more{} : Nt.Res}:
  match x h tight e:
    case Ss.Fix{+y, +q, +max, +bl, +ps} Ss.Here{+m, +r, +i, +new, +old} Tuple{+live, _} +e:
      +l0 = {Sh.live.out(y, q, max, bl, ps, m, r, i, new, old, live) : Hp.Live(y, q, max, r, i, new, old)}
      Equal.trans(Nt.Res, Ss.Go.run(0n, g, ws, R.St(m, r, i), gs), Gc.Fn.run(0n, Cu.Hook.fn(), ws, R.St(m, r, i), gs), Nt.Res.more{},
        Sbg.go.run.of(g, 0n, Cu.Hook.fn(), names, 2n, Do.Fun.body(Wo.Fun.reply(b, pays)), ws, R.St(m, r, i), gs, found, len),
        En.body.ask(0n, 4n, Cu.Hook.fn(), 2n, Wp.Reply.code(b, pays), ws, len, m, r, i, gs, found, Mm.sum.fits(y, q, max, r, i, new, old, l0, 5n, Wa.small.of(5n, 5, {==}, {==})), K.lt.le(Hp.Regs.lim(r), 5n+Gc.Regs.hp(r), e)))

# a step that ends before the hook
# --------------------------------

def lasts.of(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: St.Stop, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +f: Nt.Fn, +zs: Gc.Tree, +w: Nt.Wd, +h: Ss.Here,
  +fine: St.Stop.fine(run, c, cs, Ss.Fix.bs(x), us), +tr: {St.Stop.tree(b, c) == St.Stop.cell(b, f, zs) : Gc.Tree}, l: Wa2.Lasts(St.Role{x, gs, b, s, cs, pg}, t, us, run, ds, vs, qs, f, zs, w, h)) -> Sb.Work.last(St.Role{x, gs, b, s, cs, pg}, t, us, run, c, ds, vs, qs, w, h):
  match l:
    case Tuple{a, Tuple{d, Tuple{n, Tuple{Tuple{ti, ho}, rest}}}}: ((a, fine), (d, (n, ((ti, (%Equal.sym(Gc.Tree, St.Stop.tree(b, c), St.Stop.cell(b, f, zs), tr) : Ss.Here.holds(h, _, w); ho)), rest))))

def stops.of(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: St.Stop, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +i: Nat, +f: Nt.Fn, +zs: Gc.Tree, +b0: Nat, +n: Nat, +e: Nt.Res,
  +fine: St.Stop.fine(run, c, cs, Ss.Fix.bs(x), us), +tr: {St.Stop.tree(b, c) == St.Stop.cell(b, f, zs) : Gc.Tree}, l: Wa2.Stops(St.Role{x, gs, b, s, cs, pg}, t, us, run, ds, vs, qs, f, zs, b0, n, e)) -> Sb.Work.next(St.Role{x, gs, b, s, cs, pg}, t, us, Sb.Runs.near(qs, i), b0, n, e):
  match l:
    case Tuple{+w, Tuple{+h, Tuple{+m, Tuple{ee, Tuple{fu, la}}}}}:
      Inr{Inr{Inr{Inr{Inr{Inr{(run, (c, (ds, (vs, (qs, (w, (h, (m, (ee, (fu, (Inr{({==}, Inl{{==}})}, lasts.of(x, gs, b, s, cs, pg, t, us, run, c, ds, vs, qs, f, zs, w, h, fine, tr, la))))))))))))}}}}}}

# Refuse
# ------

def refuses.held(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here, w: St.Work.refuses(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, ds, vs, qs, g, ws, h)) ->
  Wa2.Held(St.Role{x, gs, b, s, cs, pg}, t, us, [Th.Call{k, o}], ds, vs, qs, h):
  match w:
    case Tuple{a, Tuple{f, Tuple{n, Tuple{Tuple{_, Tuple{tight, _}}, Tuple{Tuple{d, Tuple{tu, ba}}, tk}}}}}: (a, (f, (n, (tight, (((d, tu), ba), tk)))))

def refuses.of(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +ws: T.Mem(), +h: Ss.Here, w: Wa2.Held(St.Role{x, gs, b, s, cs, pg}, t, us, [Th.Call{k, o}], ds, vs, qs, h), all: Ss.Here.all(h, St.Refused.trees(), ws)) ->
  St.Work.refuses(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, ds, vs, qs, Wa2.Back(Cu.Hook.fn()), ws, h):
  match w:
    case Tuple{a, Tuple{f, Tuple{n, Tuple{tight, Tuple{Tuple{Tuple{d, tu}, ba}, tk}}}}}: (a, (f, (n, (({==}, (tight, all)), ((d, (tu, ba)), tk)))))

def refuses.fn(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here, w: St.Work.refuses(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, ds, vs, qs, g, ws, h)) ->
  Gc.And({Ss.Go.fn(g) == Some{Cu.Hook.fn()} : Maybe<&2, Nt.Fn>}, Gc.And(Ss.Here.tight(x, h), Ss.Here.all(h, St.Refused.trees(), ws))):
  (_, (_, (_, (a, _)))) = w
  a

# what the room comes to. b0: the steps for the collection
def refused.then(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +b0: Nat, +n: Nat, +e: Nt.Res,
  a: Wa2.Asks(St.Role{x, gs, b, sl, cs, pg}, t, us, [Th.Call{k, o}], ds, vs, qs, Cu.Hook.fn(), St.Refused.trees(), 5n, b0, n, e)) -> Sb.Work.next(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, 0n), 1n+b0, n, e):
  match a:
    case Inl{Tuple{w, +lt}}: Inr{Inl{(w, K.lt.succ(n, b0, lt))}}
    case Inr{Inl{w}}: Inr{Inr{Inl{Inl{w}}}}
    case Inr{Inr{Inl{Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+ee, Tuple{+fu, Tuple{+room, Tuple{+held, +all}}}}}}}}}}:
      later(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, 0n), b0, 1n, 1n+b0, L.lin([b0], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{1n}, L.V{0n}}, Nil{}, Unit{}, {==}), n, m, e, fu,
        (%Equal.sym(Nt.Res, e, Ss.Go.run(m, Wa2.Back(Cu.Hook.fn()), ws, Ss.Here.state(h), gs), ee) : Sb.Work.next(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, 0n), 1n, m, _);
          Wn.refused(x, gs, b, pays, found, sl, cs, pg, t, us, k, o, ds, vs, qs, Wa2.Back(Cu.Hook.fn()), ws, h, fine, in, room, refuses.of(x, gs, b, sl, cs, pg, t, us, k, o, ds, vs, qs, ws, h, held, all), 1n, {==}, m)))
    case Inr{Inr{Inr{w}}}:
      wide(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, 0n), b0, 1n+b0, L.le.up(1n, b0), n, e, stops.of(x, gs, b, sl, cs, pg, t, us, [Th.Call{k, o}], St.Stop.refused{}, ds, vs, qs, 0n, Cu.Hook.fn(), St.Refused.trees(), b0, n, e, Unit{}, {==}, w))

def refused.asks(p: Nat, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here, +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +b0: Nat, ck: Collects(St.Role{x, gs, b, sl, cs, pg}, b0),
  +e: {Hook.short(h) == True{} : Bool}, +held: Wa2.Held(St.Role{x, gs, b, sl, cs, pg}, t, us, [Th.Call{k, o}], ds, vs, qs, h), w: Gc.And({Ss.Go.fn(g) == Some{Cu.Hook.fn()} : Maybe<&2, Nt.Fn>}, Gc.And(Ss.Here.tight(x, h), Ss.Here.all(h, St.Refused.trees(), ws)))) ->
  Sb.Work.next(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, 0n), 2n+b0, p, Ss.Go.run(p, g, ws, Ss.Here.state(h), gs)):
  match p w:
    case 0n Tuple{+names, Tuple{+ti, +all}}:
      Inr{Inl{(hook.none(x, gs, b, pays, found, h, ti, e, ws, two.len(ws, St.Done.tree(None{}), Gc.Tree.leaf{Nt.Wd.nil{}}, h, all), g, names), {==})}}
    case 1n+(+u) Tuple{+names, Tuple{+ti, +all}}:
      +x1 = {St.Done.tree(None{}) : Gc.Tree}
      +x2 = {Gc.Tree.leaf{Nt.Wd.nil{}} : Gc.Tree}
      +r = {St.Role{x, gs, b, sl, cs, pg} : St.Role}
      +z = {Wa2.Asks.run(r, Cu.Hook.fn(), St.Refused.trees(), 5n, ws, h, u) : Nt.Res}
      %Equal.sym(Nt.Res, Ss.Go.run(1n+u, g, ws, Ss.Here.state(h), gs), z, hook.asks(x, gs, b, pays, found, sl, cs, pg, h, ti, e, ws, two.len(ws, x1, x2, h, all), x1, x2, g, names, u)) : Sb.Work.next(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, 0n), 2n+b0, 1n+u, _)
      stepped(r, t, us, Sb.Runs.near(qs, 0n), 1n+b0, u, z, refused.then(x, gs, b, pays, found, sl, cs, pg, t, us, k, o, ds, vs, qs, fine, in, b0, u, z,
        ck(t, us, [Th.Call{k, o}], ds, vs, qs, Cu.Hook.fn(), St.Refused.trees(), ({==}, ({==}, Unit{})), {==}, 5n, Wa.small.of(47n, 47, {==}, {==}), ws, h, held, all, u)))

def refused.if(d: Bool, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here, +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +b0: Nat, ck: Collects(St.Role{x, gs, b, sl, cs, pg}, b0),
  +w: St.Work.refuses(St.Role{x, gs, b, sl, cs, pg}, t, us, k, o, ds, vs, qs, g, ws, h), +p: Nat, +e: {Hook.short(h) == d : Bool}) ->
  Sb.Work.next(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, 0n), 2n+b0, p, Ss.Go.run(p, g, ws, Ss.Here.state(h), gs)):
  match d:
    case False{}: Wn.refused(x, gs, b, pays, found, sl, cs, pg, t, us, k, o, ds, vs, qs, g, ws, h, fine, in, hook.room(h, e), w, 2n+b0, {==}, p)
    case True{}: refused.asks(p, x, gs, b, pays, found, sl, cs, pg, t, us, k, o, ds, vs, qs, g, ws, h, fine, in, b0, ck, e, refuses.held(x, gs, b, sl, cs, pg, t, us, k, o, ds, vs, qs, g, ws, h, w), refuses.fn(x, gs, b, sl, cs, pg, t, us, k, o, ds, vs, qs, g, ws, h, w))

# LEMMA: Refuse.law
def refused(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here, +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +b0: Nat, ck: Collects(St.Role{x, gs, b, sl, cs, pg}, b0),
  +w: St.Work.refuses(St.Role{x, gs, b, sl, cs, pg}, t, us, k, o, ds, vs, qs, g, ws, h), +p: Nat) ->
  Sb.Work.next(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, 0n), 2n+b0, p, Ss.Go.run(p, g, ws, Ss.Here.state(h), gs)):
  refused.if(Hook.short(h), x, gs, b, pays, found, sl, cs, pg, t, us, k, o, ds, vs, qs, g, ws, h, fine, in, b0, ck, w, p, {==})

# Reply
# -----

def Reply.trees(+v: Fl.Val) -> Gc.Tree:
  Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree([St.Hook.frame()]))

def runs.held(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here, w: St.Work.runs(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, i, c, ds, vs, qs, g, ws, h)) ->
  Wa2.Held(St.Role{x, gs, b, s, cs, pg}, t, us, [Th.Call{k, o}], ds, vs, qs, h):
  match w:
    case Tuple{a, Tuple{Tuple{_, f}, Tuple{n, Tuple{Tuple{_, Tuple{tight, _}}, Tuple{Tuple{d, Tuple{tu, ba}}, tk}}}}}: (a, (f, (n, (tight, (((d, tu), ba), tk)))))

def runs.of(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +v: Fl.Val, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +ws: T.Mem(), +h: Ss.Here, +job: St.Jobs.at(cs, Ss.Fix.bs(x), us, k, i, Ss.Give.call(v, [St.Hook.frame()])), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, [St.Hook.frame()]))),
  w: Wa2.Held(St.Role{x, gs, b, s, cs, pg}, t, us, [Th.Call{k, o}], ds, vs, qs, h), all: Ss.Here.all(h, Reply.trees(v), ws)) -> St.Work.runs(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, i, Ss.Give.call(v, [St.Hook.frame()]), ds, vs, qs, Wa2.Back(Cu.Hook.fn()), ws, h):
  match w:
    case Tuple{a, Tuple{f, Tuple{n, Tuple{tight, Tuple{Tuple{Tuple{d, tu}, ba}, tk}}}}}: (a, ((job, f), (n, ((({==}, {==}), (tight, (all, good))), ((d, (tu, ba)), tk)))))

def runs.fn(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +v: Fl.Val, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here, w: St.Work.runs(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, i, Ss.Give.call(v, [St.Hook.frame()]), ds, vs, qs, g, ws, h)) ->
  Gc.And({Ss.Go.fn(g) == Some{Cu.Hook.fn()} : Maybe<&2, Nt.Fn>}, Gc.And(Ss.Here.tight(x, h), Ss.Here.all(h, Reply.trees(v), ws))):
  match w:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{n, _}, Tuple{ti, Tuple{all, _}}}, _}}}}: (n, (ti, all))

def job.good(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Ro.Table(Pa.Offer), +k: U32, +i: Nat, +c: Ss.Call, h: St.Jobs.at(cs, bs, us, k, i, c)) -> Ss.T(Ss.Call.is_good(c)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{g, _}}}}: g

# what the room comes to. b0: the steps for the collection
def replied.then(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +v: Fl.Val, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +b0: Nat, +n: Nat, +e: Nt.Res, +job: St.Jobs.at(cs, Ss.Fix.bs(x), us, k, i, Ss.Give.call(v, [St.Hook.frame()])),
  a: Wa2.Asks(St.Role{x, gs, b, sl, cs, pg}, t, us, [Th.Call{k, o}], ds, vs, qs, Cu.Hook.fn(), Reply.trees(v), 5n, b0, n, e)) -> Sb.Work.next(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, i), 1n+b0, n, e):
  match a:
    case Inl{Tuple{w, +lt}}: Inr{Inl{(w, K.lt.succ(n, b0, lt))}}
    case Inr{Inl{w}}: Inr{Inr{Inl{Inl{w}}}}
    case Inr{Inr{Inl{Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+ee, Tuple{+fu, Tuple{+room, Tuple{+held, +all}}}}}}}}}}:
      later(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, i), b0, 1n, 1n+b0, L.lin([b0], L.P{L.V{0n}, L.C{1n}}, L.P{L.C{1n}, L.V{0n}}, Nil{}, Unit{}, {==}), n, m, e, fu,
        (%Equal.sym(Nt.Res, e, Ss.Go.run(m, Wa2.Back(Cu.Hook.fn()), ws, Ss.Here.state(h), gs), ee) : Sb.Work.next(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, i), 1n, m, _);
          Wn.replied(x, gs, b, pays, found, sl, cs, pg, t, us, k, o, i, v, ds, vs, qs, Wa2.Back(Cu.Hook.fn()), ws, h, fine, in, room, runs.of(x, gs, b, sl, cs, pg, t, us, k, o, i, v, ds, vs, qs, ws, h, job, job.good(cs, Ss.Fix.bs(x), us, k, i, Ss.Give.call(v, [St.Hook.frame()]), job), held, all), 1n, {==}, m)))
    case Inr{Inr{Inr{w}}}:
      wide(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, i), b0, 1n+b0, L.le.up(1n, b0), n, e, stops.of(x, gs, b, sl, cs, pg, t, us, [Th.Call{k, o}], St.Stop.at{Ss.Give.call(v, [St.Hook.frame()])}, ds, vs, qs, i, Cu.Hook.fn(), Reply.trees(v), b0, n, e, ((i, job), {==}), {==}, w))

def replied.asks(p: Nat, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +v: Fl.Val, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here, +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +b0: Nat, ck: Collects(St.Role{x, gs, b, sl, cs, pg}, b0), +job: St.Jobs.at(cs, Ss.Fix.bs(x), us, k, i, Ss.Give.call(v, [St.Hook.frame()])),
  +e: {Hook.short(h) == True{} : Bool}, +held: Wa2.Held(St.Role{x, gs, b, sl, cs, pg}, t, us, [Th.Call{k, o}], ds, vs, qs, h), w: Gc.And({Ss.Go.fn(g) == Some{Cu.Hook.fn()} : Maybe<&2, Nt.Fn>}, Gc.And(Ss.Here.tight(x, h), Ss.Here.all(h, Reply.trees(v), ws)))) ->
  Sb.Work.next(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, i), 2n+b0, p, Ss.Go.run(p, g, ws, Ss.Here.state(h), gs)):
  match p w:
    case 0n Tuple{+names, Tuple{+ti, +all}}:
      Inr{Inl{(hook.none(x, gs, b, pays, found, h, ti, e, ws, two.len(ws, Re.Tree.of(v), Re.Frames.tree([St.Hook.frame()]), h, all), g, names), {==})}}
    case 1n+(+u) Tuple{+names, Tuple{+ti, +all}}:
      +x1 = {Re.Tree.of(v) : Gc.Tree}
      +x2 = {Re.Frames.tree([St.Hook.frame()]) : Gc.Tree}
      +r = {St.Role{x, gs, b, sl, cs, pg} : St.Role}
      +z = {Wa2.Asks.run(r, Cu.Hook.fn(), Reply.trees(v), 5n, ws, h, u) : Nt.Res}
      %Equal.sym(Nt.Res, Ss.Go.run(1n+u, g, ws, Ss.Here.state(h), gs), z, hook.asks(x, gs, b, pays, found, sl, cs, pg, h, ti, e, ws, two.len(ws, x1, x2, h, all), x1, x2, g, names, u)) : Sb.Work.next(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, i), 2n+b0, 1n+u, _)
      stepped(r, t, us, Sb.Runs.near(qs, i), 1n+b0, u, z, replied.then(x, gs, b, pays, found, sl, cs, pg, t, us, k, o, i, v, ds, vs, qs, fine, in, b0, u, z, job,
        ck(t, us, [Th.Call{k, o}], ds, vs, qs, Cu.Hook.fn(), Reply.trees(v), Wr.listed.two(v, [St.Hook.frame()]), {==}, 5n, Wa.small.of(47n, 47, {==}, {==}), ws, h, held, all, u)))

def replied.if(d: Bool, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +v: Fl.Val, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here, +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +b0: Nat, ck: Collects(St.Role{x, gs, b, sl, cs, pg}, b0),
  +w: St.Work.runs(St.Role{x, gs, b, sl, cs, pg}, t, us, k, o, i, Ss.Give.call(v, [St.Hook.frame()]), ds, vs, qs, g, ws, h), +p: Nat, +e: {Hook.short(h) == d : Bool}) ->
  Sb.Work.next(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, i), 2n+b0, p, Ss.Go.run(p, g, ws, Ss.Here.state(h), gs)):
  match d:
    case False{}: Wn.replied(x, gs, b, pays, found, sl, cs, pg, t, us, k, o, i, v, ds, vs, qs, g, ws, h, fine, in, hook.room(h, e), w, 2n+b0, {==}, p)
    case True{}: replied.asks(p, x, gs, b, pays, found, sl, cs, pg, t, us, k, o, i, v, ds, vs, qs, g, ws, h, fine, in, b0, ck, Wn.runs.job(x, gs, b, sl, cs, pg, t, us, k, o, i, Ss.Give.call(v, [St.Hook.frame()]), ds, vs, qs, g, ws, h, w), e, runs.held(x, gs, b, sl, cs, pg, t, us, k, o, i, Ss.Give.call(v, [St.Hook.frame()]), ds, vs, qs, g, ws, h, w), runs.fn(x, gs, b, sl, cs, pg, t, us, k, o, i, v, ds, vs, qs, g, ws, h, w))

# LEMMA: Reply.law. A value that is no term makes a call of us wrong
def replied(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +found: Mg.Name(gs, Wo.Fun.reply(b, pays)), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +v: Fl.Val, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: T.Mem(), +h: Ss.Here, +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +b0: Nat, ck: Collects(St.Role{x, gs, b, sl, cs, pg}, b0),
  +w: St.Work.runs(St.Role{x, gs, b, sl, cs, pg}, t, us, k, o, i, Ss.Give.call(v, [St.Hook.frame()]), ds, vs, qs, g, ws, h), +p: Nat) ->
  Sb.Work.next(St.Role{x, gs, b, sl, cs, pg}, t, us, Sb.Runs.near(qs, i), 2n+b0, p, Ss.Go.run(p, g, ws, Ss.Here.state(h), gs)):
  replied.if(Hook.short(h), x, gs, b, pays, found, sl, cs, pg, t, us, k, o, i, v, ds, vs, qs, g, ws, h, fine, in, b0, ck, w, p, {==})

# A call of the program in a helper runs the code of its function
# ===============================================================
#
# The function of the call c asks for m0 words and then runs the code c0 (Sl.Fun.of). FACT enter: the helper is at c0 with this room, at once or after a
# collection, or this is an end of a stretch (Work.next of steps.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as En
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/sim_begin.bend as Sb
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ./collect_pure.bend as Cp
import ./collect_role.bend as Cl
import ./main_end_spec.bend as Me
import ./state.bend as Sa
import ./steps.bend as St
import ./talk_held.bend as Th
import ./work_block_room.bend as Br
import ./work_room.bend as Wr
import ./work_round.bend as Wd

def Ws() -> Data:
  List<&2, Nt.Wd>

def Funs() -> Data:
  List<&2, Nt.Fun>

# The function with its room
# --------------------------

# the code c0 of the function f runs in each heap with the room
def code.at(m0: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())),
  +gs: Funs(), +f: Nt.Fn, +n0: Nat, +c0: Nt.Ins, +found: {Nt.Fun.find(gs, f) == Some{Sl.Fun.of(m0, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +ws: Ws(), +len: {Nv.Wds.length(ws) == n0 : Nat}, +n: Nat, +room: Gc.Regs.room(r, m0)) -> {Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), gs) == Nt.Ins.run(n, c0, ws, Hp.State.of(m, r, g), gs) : Nt.Res}:
  match m0:
    case 0n:
      Sb.fn.run(n, f, n0, c0, ws, Hp.State.of(m, r, g), gs, Sb.found.none(gs, f, n0, c0, found), len)
    case 1n+(+a):
      En.fun.room(n, a, f, n0, c0, ws, len, m, r, g, gs, found, En.ask.fits(y, fine, q, max, r, g, new, old, live, a, small), En.room.to(r, 1n+a, room))

def Funs.has(+r: Sa.Role, +c: Ss.Call, +m0: Nat, +c0: Nt.Ins) -> Data:
  {Nt.Fun.find(Me.Role.funs(r), Ss.Call.fn(c)) == Some{Sl.Fun.of(m0, Ss.Call.fn(c), Gc.Tree.count(Ss.Call.trees(c)), c0)} : Maybe<&2, Nt.Fun>}

def Fine(r: Sa.Role) -> Data:
  match r:
    case Sa.Role{+x, _, _, _, _, _}:
      Ss.Fix.fine(x)

def layout.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, h: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps})) -> Gc.Layout.fine(y):
  (a, _) = h
  a

def run.at(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Funs(), +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +c: Ss.Call, +m0: Nat, +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins,
  +found: {Nt.Fun.find(gs, Ss.Call.fn(c)) == Some{Sl.Fun.of(m0, Ss.Call.fn(c), Gc.Tree.count(Ss.Call.trees(c)), c0)} : Maybe<&2, Nt.Fun>}, +o: Ss.Go, +ws: Ws(), h: Ss.Here, +n: Nat, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>},
  +live: Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h), +all: Ss.Here.all(h, Ss.Call.trees(c), ws), +room: Ss.Here.room(h, m0)) -> {Ss.Go.run(n, o, ws, Ss.Here.state(h), gs) == Nt.Ins.run(n, c0, ws, Ss.Here.state(h), gs) : Nt.Res}:
  match h live all room:
    case Ss.Here{+m, +r, +g, +new, +old} +live +all +room:
      +f = Ss.Call.fn(c)
      +n0 = Gc.Tree.count(Ss.Call.trees(c))
      +len = Cp.all.count(Ss.Call.trees(c), m, new, old, ws, all)
      Equal.trans(Nt.Res, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), gs), Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), gs), Nt.Ins.run(n, c0, ws, Hp.State.of(m, r, g), gs), Sb.go.run(m0, o, n, f, names, n0, c0, ws, Hp.State.of(m, r, g), gs, found, len),
        code.at(m0, y, layout.of(y, q, max, st, ps, fine), q, max, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), small, gs, f, n0, c0, found, ws, len, n, room))

# FACT: a call with room runs the code of its function
def runs.code(r: Sa.Role, +fine: Fine(r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Ws(), +h: Ss.Here, w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h),
  +m0: Nat, +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +found: Funs.has(r, c, m0, c0), +n: Nat, +room: Ss.Here.room(h, m0)) -> {Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)) == Nt.Ins.run(n, c0, ws, Ss.Here.state(h), Me.Role.funs(r)) : Nt.Res}:
  match r:
    case Sa.Role{Ss.Fix{+y, +q, +max, +st, +ps}, +gs, _, _, _, _}:
      (_, (_, (_, (((names, _), ((live, _), (all, _))), _)))) = w
      run.at(y, q, max, st, ps, gs, fine, c, m0, small, c0, found, g, ws, h, n, names, live, all, room)

# The gate
# --------

# as many steps as before, or some less
def Left(+b: Nat, +n: Nat, +m: Nat) -> Data:
  Gc.Alt({n == m : Nat}, St.Fuel(b, n, m))

# the helper is at the code c0 of c, with the room
def Entered(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +m0: Nat, +c0: Nt.Ins, +b: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, g => Hp.Ex(Ws(), ws => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m => Gc.And({e == Nt.Ins.run(m, c0, ws, Ss.Here.state(h), Me.Role.funs(r)) : Nt.Res},
    Gc.And(Left(b, n, m), Gc.And(Ss.Here.room(h, m0), Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h))))))))

def Enters(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +m0: Nat, +c0: Nt.Ins, +b: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Either<&2, &2, Br.Short(r, t, us, St.Runs.near(qs, i), b, n, e), Entered(r, t, us, k, o, i, c, ds, vs, qs, m0, c0, b, n, e)>

def one.less(+p: Nat) -> St.Fuel(1n, 1n+p, p):
  (K.lt.next(p), K.le.refl(1n+p))

# after a collection
def asked(+r: Sa.Role, +fine: Fine(r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +m0: Nat, +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +found: Funs.has(r, c, m0, c0),
  +b: Nat, +p: Nat, +e: Nt.Res, h: Br.Asked(r, t, us, k, o, i, c, ds, vs, qs, m0, b, p, e)) -> Enters(r, t, us, k, o, i, c, ds, vs, qs, m0, c0, 1n+b, 1n+p, e):
  match h:
    case Inl{w}:
      Inl{Br.short.later(r, t, us, St.Runs.near(qs, i), 1n, b, 1n+p, p, e, one.less(p), w)}
    case Inr{Tuple{+ws, Tuple{+h2, Tuple{+m, Tuple{+q, Tuple{+fu, Tuple{+ro, +w}}}}}}}:
      Inr{(Br.Named(c), (ws, (h2, (m, (Equal.trans(Nt.Res, e, Ss.Go.run(m, Br.Named(c), ws, Ss.Here.state(h2), Me.Role.funs(r)), Nt.Ins.run(m, c0, ws, Ss.Here.state(h2), Me.Role.funs(r)), q, runs.code(r, fine, t, us, k, o, i, c, ds, vs, qs, Br.Named(c), ws, h2, w, m0, small, c0, found, m, ro)),
        (Inr{Wd.fuel.on(1n, b, 1n+p, p, m, one.less(p), fu)}, (ro, w)))))))}

# what the run e of n steps is when the function f asks for a words
def Asks(n: Nat, +e: Nt.Res, +n0: Nat, +a: Nat, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +gs: Funs()) -> Data:
  match n:
    case 0n:
      {e == Nt.Res.more{} : Nt.Res}
    case 1n+(+p):
      {e == Gc.Fn.run(p, Nt.Fn.rt{Sl.Rt.collect(n0)}, Cl.Ls(ws, a, f), s, gs) : Nt.Res}

def gate(z: Bool, +a: Nat, +r: Gc.Regs, +n: Nat, +e: Nt.Res, +n0: Nat, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +gs: Funs(), +q: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == z : Bool},
  k: @+lt: Gc.Le(1n+Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) -> Asks(n, e, n0, 1n+a, f, ws, s, gs)) -> Either<&2, &2, Gc.Regs.room(r, 1n+a), Asks(n, e, n0, 1n+a, f, ws, s, gs)>:
  match z:
    case True{}:
      Inr{k(K.lt.le(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r)), q))}
    case False{}:
      Inl{En.room.of(r, 1n+a, K.lt.not(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r)), q))}

# the function asks: there is no room, and 1 + p steps
def ask.at(+a: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())),
  +gs: Funs(), +f: Nt.Fn, +n0: Nat, +c0: Nt.Ins, +found: {Nt.Fun.find(gs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +ws: Ws(), +len: {Nv.Wds.length(ws) == n0 : Nat}, n: Nat, +lt: Gc.Le(1n+Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r)))) ->
  Asks(n, Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), gs), n0, 1n+a, f, ws, Hp.State.of(m, r, g), gs):
  match n:
    case 0n:
      En.body.ask(0n, a, f, n0, c0, ws, len, m, r, g, gs, found, En.ask.fits(y, fine, q, max, r, g, new, old, live, a, small), lt)
    case 1n+(+p):
      En.fun.ask(p, a, f, n0, c0, ws, len, m, r, g, gs, found, En.ask.fits(y, fine, q, max, r, g, new, old, live, a, small), lt)

def asks.at(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Funs(), +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +c: Ss.Call, +a: Nat, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins,
  +found: {Nt.Fun.find(gs, Ss.Call.fn(c)) == Some{Sl.Fun.of(1n+a, Ss.Call.fn(c), Gc.Tree.count(Ss.Call.trees(c)), c0)} : Maybe<&2, Nt.Fun>}, +o: Ss.Go, +ws: Ws(), h: Ss.Here, +n: Nat, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>},
  +live: Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h), +all: Ss.Here.all(h, Ss.Call.trees(c), ws)) -> Either<&2, &2, Ss.Here.room(h, 1n+a), Asks(n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs), Gc.Tree.count(Ss.Call.trees(c)), 1n+a, Ss.Call.fn(c), ws, Ss.Here.state(h), gs)>:
  match h live all:
    case Ss.Here{+m, +r, +g, +new, +old} +live +all:
      +f = Ss.Call.fn(c)
      +n0 = Gc.Tree.count(Ss.Call.trees(c))
      +len = Cp.all.count(Ss.Call.trees(c), m, new, old, ws, all)
      +s = Hp.State.of(m, r, g)
      gate(Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))), a, r, n, Ss.Go.run(n, o, ws, s, gs), n0, f, ws, s, gs, {==}, +lt =>
        (%Equal.sym(Nt.Res, Ss.Go.run(n, o, ws, s, gs), Gc.Fn.run(n, f, ws, s, gs), Sb.go.run(1n+a, o, n, f, names, n0, c0, ws, s, gs, found, len)) : Asks(n, _, n0, 1n+a, f, ws, s, gs);
          ask.at(a, y, layout.of(y, q, max, st, ps, fine), q, max, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), small, gs, f, n0, c0, found, ws, len, n, lt)))

def tight.of(r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Ws(), +h: Ss.Here, w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h)) -> Ss.Here.room(h, 0n):
  match r:
    case Sa.Role{_, _, _, _, _, _}:
      (_, (_, (_, ((_, ((_, b), _)), _)))) = w
      b

# at once
def now(+r: Sa.Role, +fine: Fine(r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Ws(), +h: Ss.Here, +w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h),
  +m0: Nat, +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +found: Funs.has(r, c, m0, c0), +b: Nat, +n: Nat, +room: Ss.Here.room(h, m0)) -> Enters(r, t, us, k, o, i, c, ds, vs, qs, m0, c0, b, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))):
  Inr{(g, (ws, (h, (n, (runs.code(r, fine, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w, m0, small, c0, found, n, room), (Inl{{==}}, (room, w)))))))}

def Or.asks(+r: Sa.Role, +c: Ss.Call, +g: Ss.Go, +ws: Ws(), +h: Ss.Here, +a: Nat, +n: Nat) -> Data:
  Either<&2, &2, Ss.Here.room(h, 1n+a), Asks(n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)), Gc.Tree.count(Ss.Call.trees(c)), 1n+a, Ss.Call.fn(c), ws, Ss.Here.state(h), Me.Role.funs(r))>

def role.asks(r: Sa.Role, +fine: Fine(r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Ws(), +h: Ss.Here, w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h),
  +a: Nat, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +found: Funs.has(r, c, 1n+a, c0), +n: Nat) -> Or.asks(r, c, g, ws, h, a, n):
  match r:
    case Sa.Role{Ss.Fix{+y, +q, +max, +st, +ps}, +gs, _, _, _, _}:
      (_, (_, (_, (((names, _), ((live, _), (all, _))), _)))) = w
      asks.at(y, q, max, st, ps, gs, fine, c, a, small, c0, found, g, ws, h, n, names, live, all)

def funs.same(r: Sa.Role) -> {Wr.Role.funs(r) == Me.Role.funs(r) : Funs()}:
  match r:
    case Sa.Role{_, _, _, _, _, _}:
      {==}

def collects(+y0: Rt.Layout, +r: Sa.Role, +ra: Wr.Role.asks(y0, r), +fine: Fine(r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Ws(), +h: Ss.Here,
  +few: Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), 40n), +w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h), +a: Nat, +la: Gc.Le(Nat.add(42n, 1n+a), U32.to_nat(Gc.Ask.most())), +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +found: Funs.has(r, c, 1n+a, c0),
  n: Nat, +e: Nt.Res, q: Asks(n, e, Gc.Tree.count(Ss.Call.trees(c)), 1n+a, Ss.Call.fn(c), ws, Ss.Here.state(h), Me.Role.funs(r))) -> Enters(r, t, us, k, o, i, c, ds, vs, qs, 1n+a, c0, 1n+Wr.Steps(r), n, e):
  match n q:
    case 0n q:
      Inl{Inr{Inl{(q, {==})}}}
    case 1n+(+p) q:
      %Equal.sym(Nt.Res, e, Gc.Fn.run(p, Nt.Fn.rt{Sl.Rt.collect(Gc.Tree.count(Ss.Call.trees(c)))}, Cl.Ls(ws, 1n+a, Ss.Call.fn(c)), Ss.Here.state(h), Me.Role.funs(r)), q) : Enters(r, t, us, k, o, i, c, ds, vs, qs, 1n+a, c0, 1n+Wr.Steps(r), 1n+p, _)
      %funs.same(r) : Enters(r, t, us, k, o, i, c, ds, vs, qs, 1n+a, c0, 1n+Wr.Steps(r), 1n+p, Gc.Fn.run(p, Nt.Fn.rt{Sl.Rt.collect(Gc.Tree.count(Ss.Call.trees(c)))}, Cl.Ls(ws, 1n+a, Ss.Call.fn(c)), Ss.Here.state(h), _))
      asked(r, fine, t, us, k, o, i, c, ds, vs, qs, 1n+a, small, c0, found, Wr.Steps(r), p, Gc.Fn.run(p, Nt.Fn.rt{Sl.Rt.collect(Gc.Tree.count(Ss.Call.trees(c)))}, Cl.Ls(ws, 1n+a, Ss.Call.fn(c)), Ss.Here.state(h), Wr.Role.funs(r)),
        Br.asks(y0, r, ra, t, us, k, o, i, c, ds, vs, qs, g, ws, h, few, w, 1n+a, la, p))

def gated(+y0: Rt.Layout, +r: Sa.Role, +ra: Wr.Role.asks(y0, r), +fine: Fine(r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Ws(), +h: Ss.Here,
  +few: Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), 40n), +w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h), +a: Nat, +la: Gc.Le(Nat.add(42n, 1n+a), U32.to_nat(Gc.Ask.most())), +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +found: Funs.has(r, c, 1n+a, c0),
  +n: Nat, z: Or.asks(r, c, g, ws, h, a, n)) -> Enters(r, t, us, k, o, i, c, ds, vs, qs, 1n+a, c0, 1n+Wr.Steps(r), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match z:
    case Inl{+room}:
      now(r, fine, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w, 1n+a, small, c0, found, 1n+Wr.Steps(r), n, room)
    case Inr{q}:
      collects(y0, r, ra, fine, t, us, k, o, i, c, ds, vs, qs, g, ws, h, few, w, a, la, small, c0, found, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)), q)

# FACT: the function of c runs its code with the room, or the stretch ends
def enter(+y0: Rt.Layout, +r: Sa.Role, +ra: Wr.Role.asks(y0, r), +fine: Fine(r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Ws(), +h: Ss.Here,
  +few: Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), 40n), +w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h), m0: Nat, +la: Gc.Le(Nat.add(42n, m0), U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +found: Funs.has(r, c, m0, c0), +n: Nat) ->
  Enters(r, t, us, k, o, i, c, ds, vs, qs, m0, c0, 1n+Wr.Steps(r), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match m0:
    case 0n:
      now(r, fine, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w, 0n, {==}, c0, found, 1n+Wr.Steps(r), n, tight.of(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w))
    case 1n+(+a):
      +small = K.le.trans(1n+a, Nat.add(42n, 1n+a), U32.to_nat(Gc.Ask.most()), K.le.right(42n, 1n+a), la)
      gated(y0, r, ra, fine, t, us, k, o, i, c, ds, vs, qs, g, ws, h, few, w, a, la, small, c0, found, n, role.asks(r, fine, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w, a, small, c0, found, n))

# roles: a new turn after the row, for the laws
# =============================================
#
# Act.law of steps.bend where nothing waits: nothing ran yet (Rest.new), or a request was asked (Rest.asked). Fun.act gives the input to
# Rt.turn, and Rt.turn comes to the first call of the turn (turn_open.bend), one step later.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../target.bend as Tt
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../pays.bend as Py
import ../slots.bend as Sl2
import ../main.bend as Ma
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./state.bend as St
import ./steps.bend as Sb
import ./now_placed.bend as Np
import ./main_row_spec.bend as Ms
import ./main_end_spec.bend as Me
import ./main_mark.bend as Mm
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./main_act.bend as Mac
import ./main_ways.bend as Ml
import ./main_go.bend as Go
import ./turn_open.bend as To

def Role.base(r: St.Role) -> Nat:
  match r:
    case St.Role{_, _, b, _, _, _}: b

def Role.slots(r: St.Role) -> Sl2.Slots:
  match r:
    case St.Role{_, _, _, s, _, _}: s

def Place.asked(p: St.Place) -> List<&2, Tt.Bytes()>:
  match p:
    case St.Place{_, _, _, _, _, a}: a

def Place.turn(p: St.Place) -> Nat:
  match p:
    case St.Place{t, _, _, _, _, _}: t

# the numbers that steer main are small at the start of a turn too
def Steer(+k: Ss.Here) -> Data:
  Hp.Ex(Nat, d => Hp.Ex(Nat, o => Gc.And(Gc.And(St.Low.at(k, Ma.Dist.at(), d), St.Low.at(k, Ma.Most.at(), o)), Gc.And(St.Small(d), Gc.Le(o, Ma.Offer.words())))))

def steer.free(k: Ss.Here, f: St.Free.at(k)) -> Steer(k):
  match k f:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{+d, Tuple{+c, Tuple{+o, Tuple{Tuple{a, Tuple{_, b}}, Tuple{sd, Tuple{_, so}}}}}}: (d, (o, ((a, b), (sd, so))))

# the end of Rt.turn
def ends(r: St.Role, +names: B.Names, +run: Ro.Run, +t: Ro.Talk, +tt: Nat, +k1: Maybe<&2, Fl.Val>, +j: Tt.Bytes(), +us: List<&2, Tt.Bytes()>, +asked: List<&2, Tt.Bytes()>, +u: Nat, +big: Nat, +n: Nat, +fu: Sb.Fuel(big, n, u), +e: Nt.Res, g: Me.Turn.goes(r, run, t, St.Place{tt, 1n, k1, j, us, asked}, u, e)) ->
  Sb.Main.next(names, r, run, t, Sb.Far{tt, 0n, 0n}, big, n, e):
  match r g:
    case St.Role{+x, +gs, +b, +s, +cs, +q} Inl{+w}: Inl{Inr{Inl{Inr{Inl{w}}}}}
    case St.Role{+x, +gs, +b, +s, +cs, +q} Inr{Tuple{+c, Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{+ee, +runs}}}}}}:
      Inr{Inl{(St.Place{tt, 1n, k1, j, us, asked}, (St.Now.call{c}, (Nil{}, (o, (ws, (h, (u, (ee, (fu, (Inr{({==}, Inl{{==}})}, (runs, (Np.placed.nil(c), Unit{}))))))))))))}}

# from Fun.act to Rt.turn
def turns(x: Ss.Fix, +gs: R.Funs(), +b: Nat, sl: Sl2.Slots, h: Ss.Here, +fa: Mg.Name(gs, Ma.Fun.act(b)), in: Mr.Slots.fine(x, sl), live: Ss.Here.live(x, h), e30: St.Low.at(h, Ma.Rest.at(), 0n), +u: Nat) ->
  Gc.And({Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(h), gs) == Gc.Fn.run(u, Nt.Fn.rt{Rt.Rt.turn()}, [Nt.Mem.get(Mr.Here.mem(h), 27n)], Ss.Here.state(h), gs) : Nt.Res}, {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(h), gs) == Nt.Res.more{} : Nt.Res}):
  match x sl h in live e30:
    case Ss.Fix{+y, +q, +max, +ds, +ps} Sl2.Slots{+a, +c} Ss.Here{+m, +r, +g, +new, +old} +in +live +e30:
      Mac.act.turn(y, q, max, a, c, m, r, g, new, old, in, Sh.live.out(y, q, max, ds, ps, m, r, g, new, old, live), b, gs, fa, e30, u)

def Runs(+gs: R.Funs(), +b: Nat, +k: Ss.Here, +n: Nat) -> Nt.Res:
  Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)

def two.fuel(+big: Nat, +some: Gc.Le(2n, big)) -> Sb.Fuel(big, 1n, 0n):
  ({==}, L.lin([big], L.C{1n}, L.P{L.V{0n}, L.C{0n}}, [L.F{L.C{2n}, L.V{0n}}], (some, Unit{}), {==}))

def one(+gs: R.Funs(), +b: Nat, +names: B.Names, +r: St.Role, +run: Ro.Run, +t: Ro.Talk, +tt: Nat, +k1: Maybe<&2, Fl.Val>, +j: Tt.Bytes(), +us: List<&2, Tt.Bytes()>, +asked: List<&2, Tt.Bytes()>, +k: Ss.Here, +big: Nat, +some: Gc.Le(2n, big),
  g: Me.Turn.goes(r, run, t, St.Place{tt, 1n, k1, j, us, asked}, 0n, Runs(gs, b, k, 2n)), e: Gc.Alt({Runs(gs, b, k, 1n) == Nt.Res.more{} : Nt.Res}, {Runs(gs, b, k, 2n) == Runs(gs, b, k, 1n) : Nt.Res})) ->
  Sb.Main.next(names, r, run, t, Sb.Far{tt, 0n, 0n}, big, 1n, Runs(gs, b, k, 1n)):
  match e:
    case Inl{+w}: Ml.few(names, r, run, t, Sb.Far{tt, 0n, 0n}, big, 1n, Runs(gs, b, k, 1n), w, K.le.lt(1n, big, some))
    case Inr{+w}: ends(r, names, run, t, tt, k1, j, us, asked, 0n, big, 1n, two.fuel(big, some), Runs(gs, b, k, 1n), (%w : Me.Turn.goes(r, run, t, St.Place{tt, 1n, k1, j, us, asked}, 0n, _); g))

def steps(n: Nat, +gs: R.Funs(), +b: Nat, +names: B.Names, +r: St.Role, +run: Ro.Run, +t: Ro.Talk, +tt: Nat, +k1: Maybe<&2, Fl.Val>, +j: Tt.Bytes(), +us: List<&2, Tt.Bytes()>, +asked: List<&2, Tt.Bytes()>, +k: Ss.Here, +big: Nat, +some: Gc.Le(2n, big),
  +zero: {Runs(gs, b, k, 0n) == Nt.Res.more{} : Nt.Res}, g: (@+u: Nat -> Me.Turn.goes(r, run, t, St.Place{tt, 1n, k1, j, us, asked}, u, Runs(gs, b, k, 2n+u)))) ->
  Sb.Main.next(names, r, run, t, Sb.Far{tt, 0n, 0n}, big, n, Runs(gs, b, k, n)):
  match n:
    case 0n: Ml.few(names, r, run, t, Sb.Far{tt, 0n, 0n}, big, 0n, Runs(gs, b, k, 0n), zero, K.le.lt(0n, big, K.le.trans(1n, 2n, big, {==}, some)))
    case 1n: one(gs, b, names, r, run, t, tt, k1, j, us, asked, k, big, some, g(0n), Go.again(Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs))
    case 2n+(+u): ends(r, names, run, t, tt, k1, j, us, asked, u, big, 2n+u, Ml.fuel.two(big, some, u), Runs(gs, b, k, 2n+u), g(u))

# What Rt.turn gets
# -----------------

def opens(r: St.Role, +t: Ro.Talk, +s: St.Rest, +j: Tt.Bytes(), k: Ss.Here, sf: St.Rest.fine(Role.base(r), s, Nil{}), next: St.Next.holds(k, St.Rest.tree(Role.base(r), s, Nil{})), live: Ss.Here.live(St.Role.fix(r), k), room: Ss.Here.room(k, 0n),
  i: Ms.Input.at(Some{j}, k), st: Steer(k), sl: Ms.Main.slots(r, Nil{}, t, k), e30: St.Low.at(k, Ma.Rest.at(), 0n), fl: St.Floor.at(k)) -> Me.Main.opens(r, t, s, j, Nt.Mem.get(Mr.Here.mem(k), 27n), k):
  match r k sf next live room i st sl e30 fl:
    case St.Role{+x, +gs, +b, +s1, +cs, +q} Ss.Here{+m, +g, +e, +new, +old} sf next live room i st sl e30 Tuple{bo, sp}:
      (sf, (next, (((live, room), (i, (bo, Unit{}))), ((st, sl), (e30, sp)))))

# the talk of the new turn
def talk.new(t: Ro.Talk, +tt: Nat, +k1: Maybe<&2, Fl.Val>, +j: Tt.Bytes(), +us: List<&2, Tt.Bytes()>, +ap: List<&2, Tt.Bytes()>, +p: St.Place, ov: Ms.Talk.over(t, p), +e: {us == Ms.Talk.rest(t) : List<&2, Tt.Bytes()>}, a: {Place.asked(p) == ap : List<&2, Tt.Bytes()>}) -> St.Main.talks(t, St.Place{tt, 1n, k1, j, us, ap}):
  match t p ov e a:
    case Ro.Talk{_, _, _, +wait, _, _, +rest, +asked} St.Place{_, _, _, _, _, +before} Tuple{+w, +q} +e +a: (Equal.sym(List<&2, Tt.Bytes()>, us, rest, e), (Equal.trans(List<&2, Tt.Bytes()>, asked, before, ap, q, a), w))

# A new turn, for each number of steps
# ------------------------------------

# what both ways have. w: the pays of the main
def turn.all(r: St.Role, +names: B.Names, +run: Ro.Run, +pays: Py.Pays, +fits: Me.Main.fits(r, run, pays), +t: Ro.Talk, +s: St.Rest, +p: St.Place, +tt: Nat, +k1: Maybe<&2, Fl.Val>, +j: Tt.Bytes(), +us: List<&2, Tt.Bytes()>, +asked: List<&2, Tt.Bytes()>, +k: Ss.Here, +big: Nat, +some: Gc.Le(2n, big), +n: Nat,
  +o: Me.Rest.opens(s, run, p, j, St.Place{tt, 1n, k1, j, us, asked}), +talks: St.Main.talks(t, St.Place{tt, 1n, k1, j, us, asked}), +m: Me.Main.opens(r, t, s, j, Nt.Mem.get(Mr.Here.mem(k), 27n), k), +fa: Mg.Name(Me.Role.funs(r), Ma.Fun.act(Role.base(r))), +in: Mr.Slots.fine(St.Role.fix(r), Role.slots(r)), +live: Ss.Here.live(St.Role.fix(r), k), +e30: St.Low.at(k, Ma.Rest.at(), 0n)) ->
  Sb.Main.next(names, r, run, t, Sb.Far{tt, 0n, 0n}, big, n, Runs(Me.Role.funs(r), Role.base(r), k, n)):
  match r fits o m fa in live:
    case St.Role{+x, +gs, +b, +s1, +cs, +q} +fits +o +m +fa +in +live:
      +r1 = {St.Role{x, gs, b, s1, cs, q} : St.Role}
      +w = Nt.Mem.get(Mr.Here.mem(k), 27n)
      steps(n, gs, b, names, r1, run, t, tt, k1, j, us, asked, k, big, some,
        L.snd({Runs(gs, b, k, 1n) == Gc.Fn.run(0n, Nt.Fn.rt{Rt.Rt.turn()}, [w], Ss.Here.state(k), gs) : Nt.Res}, {Runs(gs, b, k, 0n) == Nt.Res.more{} : Nt.Res}, turns(x, gs, b, s1, k, fa, in, live, e30, 0n)),
        +u => (%Equal.sym(Nt.Res, Runs(gs, b, k, 2n+u), Gc.Fn.run(1n+u, Nt.Fn.rt{Rt.Rt.turn()}, [w], Ss.Here.state(k), gs), L.fst({Runs(gs, b, k, 2n+u) == Gc.Fn.run(1n+u, Nt.Fn.rt{Rt.Rt.turn()}, [w], Ss.Here.state(k), gs) : Nt.Res}, {Runs(gs, b, k, 0n) == Nt.Res.more{} : Nt.Res}, turns(x, gs, b, s1, k, fa, in, live, e30, 1n+u))) : Me.Turn.goes(r1, run, t, St.Place{tt, 1n, k1, j, us, asked}, u, _);
          To.turn.goes(s, r1, run, pays, fits, t, p, St.Place{tt, 1n, k1, j, us, asked}, j, o, talks, w, k, m, u)))

# what Main.acts gives for a new turn, with no rows
def Got(r: St.Role, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +s: St.Rest, +j: Tt.Bytes(), +k: Ss.Here) -> Data:
  Gc.And(Me.Main.opens(r, t, s, j, Nt.Mem.get(Mr.Here.mem(k), 27n), k), Gc.And(St.Rest.is_at(s, run, p, Nil{}), Gc.And(Ms.Talk.over(t, p), Gc.And(Ss.Here.live(St.Role.fix(r), k), St.Low.at(k, Ma.Rest.at(), 0n)))))

def got.of(r: St.Role, +w: Ms.Built, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +s: St.Rest, +i: Maybe<&2, Tt.Bytes()>, +j: Tt.Bytes(), +ei: {i == Some{j} : Maybe<&2, Tt.Bytes()>}, +zero: {St.Rest.number(s) == 0n : Nat}, +h: Ss.Here, +k: Ss.Here, st: Steer(k), a: Ms.Main.acts(w, r, run, t, p, s, Nil{}, i, h, k)) -> Got(r, run, t, p, s, j, k):
  match r a:
    case St.Role{+x, +gs, +b, +s1, +cs, +q} Tuple{Tuple{+ov, _}, Tuple{Tuple{+at, Tuple{+rf, _}}, Tuple{Tuple{+sl, Tuple{_, Tuple{+e30, +iw}}}, Tuple{+live, Tuple{+room, Tuple{+next, +fo}}}}}}:
      +e0 = {(%zero : St.Low.at(k, Ma.Rest.at(), _); e30) : St.Low.at(k, Ma.Rest.at(), 0n)}
      (opens(St.Role{x, gs, b, s1, cs, q}, t, s, j, k, rf, next, live, Go.room.less(k, room), (%ei : Ms.Input.at(_, k); iw), st, sl, e0, fo), (at, (ov, (live, e0))))


def turn.got(+r: St.Role, +names: B.Names, +run: Ro.Run, +pays: Py.Pays, +fits: Me.Main.fits(r, run, pays), +t: Ro.Talk, +s: St.Rest, +p: St.Place, +tt: Nat, +k1: Maybe<&2, Fl.Val>, +j: Tt.Bytes(), +us: List<&2, Tt.Bytes()>, +asked: List<&2, Tt.Bytes()>, +k: Ss.Here, +big: Nat, +some: Gc.Le(2n, big), +n: Nat,
  +fa: Mg.Name(Me.Role.funs(r), Ma.Fun.act(Role.base(r))), +in: Mr.Slots.fine(St.Role.fix(r), Role.slots(r)), o: St.Rest.is_at(s, run, p, Nil{}) -> Me.Rest.opens(s, run, p, j, St.Place{tt, 1n, k1, j, us, asked}), talks: Ms.Talk.over(t, p) -> St.Main.talks(t, St.Place{tt, 1n, k1, j, us, asked}), g: Got(r, run, t, p, s, j, k)) ->
  Sb.Main.next(names, r, run, t, Sb.Far{tt, 0n, 0n}, big, n, Runs(Me.Role.funs(r), Role.base(r), k, n)):
  match g:
    case Tuple{+op, Tuple{+ia, Tuple{+ov, Tuple{+live, +e30}}}}: turn.all(r, names, run, pays, fits, t, s, p, tt, k1, j, us, asked, k, big, some, n, o(ia), talks(ov), op, fa, in, live, e30)

def Act(+names: B.Names, +r: St.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sb.Far, +big: Nat, +n: Nat, +k: Ss.Here) -> Type:
  Sb.Main.next(names, r, run, t, a, big, n, Runs(Me.Role.funs(r), Role.base(r), k, n))

# LEMMA: Act.law where nothing ran yet
def new(p: St.Place, run: Ro.Run, +rs: List<&2, St.Row>, +r: St.Role, +names: B.Names, +pays: Py.Pays, +w: Ms.Built, +fits: Me.Main.fits(r, run, pays), +t: Ro.Talk, +i: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, +k: Ss.Here, +big: Nat, +some: Gc.Le(2n, big), +n: Nat, st: Steer(k),
  +fa: Mg.Name(Me.Role.funs(r), Ma.Fun.act(Role.base(r))), +in: Mr.Slots.fine(St.Role.fix(r), Role.slots(r)), at: St.Rest.is_at(St.Rest.new{}, run, p, rs), tk: Ms.Rest.takes(St.Rest.new{}, i, p, Ms.Talk.rest(t)), +a: Ms.Main.acts(w, r, run, t, p, St.Rest.new{}, rs, i, h, k)) ->
  Act(names, r, run, t, Sb.Rests.far(p, St.Rest.new{}), big, n, k):
  match p run fits at tk a:
    case St.Place{+tp, +mp, +kp, +jp, +vp, +ap} Ro.Run{+q, +y, +i0, +us0} +fits Tuple{+er, +ep} Tuple{+ei, +ev} +a:
      +run1 = {Ro.Run{q, y, i0, us0} : Ro.Run}
      +pl = {St.Place{tp, mp, kp, jp, vp, ap} : St.Place}
      +p0 = {St.Place{0n, 0n, None{}, i0, us0, Nil{}} : St.Place}
      +e0 = {Equal.cong(St.Place, Nat, z => Place.turn(z), pl, p0, ep) : {tp == 0n : Nat}}
      +ea = {Equal.cong(St.Place, List<&2, Tt.Bytes()>, z => Place.asked(z), pl, p0, ep) : {ap == Nil{} : List<&2, Tt.Bytes()>}}
      %Equal.sym(Nat, tp, 0n, e0) : Act(names, r, run1, t, Sb.Far{_, 0n, 0n}, big, n, k)
      turn.got(r, names, run1, pays, fits, t, St.Rest.new{}, pl, 0n, None{}, jp, vp, Nil{}, k, big, some, n, fa, in, ia => (ia, ({==}, {==})), ov => talk.new(t, 0n, None{}, jp, vp, Nil{}, pl, ov, ev, ea), got.of(r, w, run1, t, pl, St.Rest.new{}, i, jp, ei, {==}, h, k, st, (%er : Ms.Main.acts(w, r, run1, t, pl, St.Rest.new{}, _, i, h, k); a)))

def nil.of(+q: Ro.Run, +p: St.Place, +f: Fl.Val, +rs: List<&2, St.Row>, at: St.Rest.is_at(St.Rest.asked{f}, q, p, rs)) -> {rs == Nil{} : List<&2, St.Row>}:
  match q p at:
    case Ro.Run{_, _, _, _} St.Place{_, _, _, _, _, _} Tuple{e, _}: e

# LEMMA: Act.law after a request, whose function is f
def asked(p: St.Place, +run: Ro.Run, +rs: List<&2, St.Row>, +f: Fl.Val, +r: St.Role, +names: B.Names, +pays: Py.Pays, +w: Ms.Built, +fits: Me.Main.fits(r, run, pays), +t: Ro.Talk, +i: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, +k: Ss.Here, +big: Nat, +some: Gc.Le(2n, big), +n: Nat, st: Steer(k),
  +fa: Mg.Name(Me.Role.funs(r), Ma.Fun.act(Role.base(r))), +in: Mr.Slots.fine(St.Role.fix(r), Role.slots(r)), +er: {rs == Nil{} : List<&2, St.Row>}, tk: Ms.Rest.takes(St.Rest.asked{f}, i, p, Ms.Talk.rest(t)), +a: Ms.Main.acts(w, r, run, t, p, St.Rest.asked{f}, rs, i, h, k)) ->
  Act(names, r, run, t, Sb.Rests.far(p, St.Rest.asked{f}), big, n, k):
  match p tk a:
    case St.Place{+tp, +mp, +kp, +jp, +vp, +ap} Tuple{+j, Tuple{+ei, +ev}} +a:
      +pl = {St.Place{tp, mp, kp, jp, vp, ap} : St.Place}
      +us = {Ms.Talk.rest(t) : List<&2, Tt.Bytes()>}
      turn.got(r, names, run, pays, fits, t, St.Rest.asked{f}, pl, 1n+tp, Some{f}, j, us, ap, k, big, some, n, fa, in, ia => (ia, (us, (ev, {==}))), ov => talk.new(t, 1n+tp, Some{f}, j, us, ap, pl, ov, {==}, {==}), got.of(r, w, run, t, pl, St.Rest.asked{f}, i, j, ei, {==}, h, k, st, (%er : Ms.Main.acts(w, r, run, t, pl, St.Rest.asked{f}, _, i, h, k); a)))

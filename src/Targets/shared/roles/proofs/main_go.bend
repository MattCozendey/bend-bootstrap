# roles: a main goes on after the row, for the laws
# =================================================
#
# Act.law of steps.bend, for each number of steps n: from Main.acts of main_row_spec.bend. A frame that waited for its value gets it
# (Rest.waits), or the call that waited for its offer goes on (Rest.offered). The third way is a new turn: Rt.turn gets the input.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_more.bend as Mo
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as En
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../target.bend as Tt
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../pays.bend as Py
import ../slots.bend as Sl2
import ../main.bend as Ma
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./state.bend as St
import ./steps.bend as Sb
import ./now_placed.bend as Np
import ./main_row_spec.bend as Ms
import ./main_mark.bend as Mm
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./main_offerless.bend as Mt
import ./main_settled.bend as Sd
import ./main_act.bend as Mac
import ./main_joined.bend as Jd
import ./main_ways.bend as Ml

# One step more
# -------------

# FACT: a run with one step is the run with two, or it had too few
def code.again(m: Maybe<&2, Nt.Ins>, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) ->
  Gc.Alt({Nt.Res.code(m, c => Nt.Ins.run(1n, c, ws, s, fs)) == Nt.Res.more{} : Nt.Res}, {Nt.Res.code(m, c => Nt.Ins.run(2n, c, ws, s, fs)) == Nt.Res.code(m, c => Nt.Ins.run(1n, c, ws, s, fs)) : Nt.Res}):
  match m:
    case Some{+c}: Hp.more(1n, 1n, c, ws, s, fs)
    case None{}: Inr{{==}}

def again(+f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Gc.Alt({Gc.Fn.run(1n, f, ws, s, fs) == Nt.Res.more{} : Nt.Res}, {Gc.Fn.run(2n, f, ws, s, fs) == Gc.Fn.run(1n, f, ws, s, fs) : Nt.Res}):
  code.again(Nt.Fun.code(Nt.Fun.find(fs, f), Nv.Wds.length(ws)), ws, s, fs)

# What the row leaves
# -------------------

# the numbers that steer main, where a turn has started
def Steady(s: St.Rest, +k: Ss.Here) -> Data:
  match s:
    case St.Rest.new{}: Unit
    case St.Rest.asked{_}: St.Free.at(k)
    case St.Rest.offered{_}: St.Free.at(k)
    case St.Rest.waits{_}: St.Free.at(k)

def talks.of(u: Ro.Talk, +t1: Nat, +m1: Nat, +k1: Maybe<&2, Fl.Val>, +j1: Tt.Bytes(), +us: List<&2, Tt.Bytes()>, +before: List<&2, Tt.Bytes()>, o: Ms.Talk.over(u, St.Place{t1, m1, k1, j1, us, before}), e: {us == Ms.Talk.rest(u) : List<&2, Tt.Bytes()>}) -> St.Main.talks(u, St.Place{t1, m1, k1, j1, us, before}):
  match u o e:
    case Ro.Talk{_, _, _, +wait, _, _, +rest, +asked} Tuple{w, a} e: (Equal.sym(List<&2, Tt.Bytes()>, us, rest, e), (a, w))

# the talk has the responses that the program has left
def talks.offered(p: St.Place, u: Ro.Talk, +i: Maybe<&2, Tt.Bytes()>, +c: Ss.Call, o: Ms.Talk.over(u, p), t: Ms.Rest.takes(St.Rest.offered{c}, i, p, Ms.Talk.rest(u))) -> St.Main.talks(u, p):
  match p u o t:
    case St.Place{+t1, +m1, +k1, +j1, +us, +before} u o Tuple{_, e}: talks.of(u, t1, m1, k1, j1, us, before, o, e)

def talks.waits(p: St.Place, u: Ro.Talk, +i: Maybe<&2, Tt.Bytes()>, +v: Fl.Val, o: Ms.Talk.over(u, p), t: Ms.Rest.takes(St.Rest.waits{v}, i, p, Ms.Talk.rest(u))) -> St.Main.talks(u, p):
  match p u o t:
    case St.Place{+t1, +m1, +k1, +j1, +us, +before} u o Tuple{_, e}: talks.of(u, t1, m1, k1, j1, us, before, o, e)

# what Fun.act has
def Has(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +p: St.Place, +s: St.Rest, +rs: List<&2, St.Row>, +i: Maybe<&2, Tt.Bytes()>, +k: Ss.Here) -> Data:
  Gc.And(Mr.Main.still(St.Role{x, gs, b, sl, cs, q}, run, u, p, s, rs, k), Gc.And(Gc.And(Ms.Talk.over(u, p), Ms.Rest.takes(s, i, p, Ms.Talk.rest(u))), Gc.And(Ms.Rest.ended(s, rs), Ss.Here.room(k, 3n))))

def has.of(+w: Ms.Built, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +p: St.Place, +s: St.Rest, +rs: List<&2, St.Row>, +i: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, k: Ss.Here, fr: St.Free.at(k), a: Ms.Main.acts(w, St.Role{x, gs, b, sl, cs, q}, run, u, p, s, rs, i, h, k)) ->
  Has(x, gs, b, sl, cs, q, run, u, p, s, rs, i, k):
  match k fr a:
    case Ss.Here{+m, +r, +g, +new, +old} fr Tuple{Tuple{ov, Tuple{tk, en}}, Tuple{Tuple{at, Tuple{rf, ro}}, Tuple{Tuple{Tuple{+ss, Tuple{tb, has}}, Tuple{_, Tuple{e30, _}}}, Tuple{live, Tuple{room, Tuple{next, fo}}}}}}:
      ((at, ((rf, ro), ((fr, (ss, (tb, (has, fo)))), (e30, (live, next))))), ((ov, tk), (en, room)))

def room.less(h: Ss.Here, a: Ss.Here.room(h, 3n)) -> Ss.Here.room(h, 0n):
  match h a:
    case Ss.Here{_, +r, _, _, _} a: En.room.of(r, 0n, K.le.trans(Gc.Regs.hp(r), 3n+Gc.Regs.hp(r), Hp.Regs.lim(r), L.le.up(3n, Gc.Regs.hp(r)), En.room.to(r, 3n, a)))

def now.done(n: Th.Now, h: Ms.Now.ended(n)) -> {Mt.Now.is_done(n) == True{} : Bool}:
  match n h:
    case Th.Now.open{} no: Empty.absurd({Mt.Now.is_done(Th.Now.open{}) == True{} : Bool}, no)
    case Th.Now.local{} _: {==}
    case Th.Now.value{_} _: {==}

# The frame that waited
# ---------------------

# the offer of the frame that waited
def still.held(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +j: St.Held, +rest: List<&2, St.Row>, +k: Ss.Here, h: Mr.Main.still(St.Role{x, gs, b, sl, cs, q}, run, u, p, St.Rest.waits{v}, Con{St.Row{fr, Some{j}}, rest}, k)) -> St.Held.fine(cs, run, fr, j):
  match h:
    case Tuple{_, Tuple{Tuple{_, Tuple{a, _}}, _}}: a

def waits.top(+names: B.Names, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +kk: Nat, +real: Pa.Offer, +o: Pa.Offer, +now: Th.Now, +rest: List<&2, St.Row>, +i: Maybe<&2, Tt.Bytes()>, +k: Ss.Here, +linked: Mac.Slots.both(b, pays, sl, gs), +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +same: Mr.Same(run, q), +free: St.Free.at(k), +n: Nat, +big: Nat, +l4: Gc.Le(4n+Sl2.Slots.most(sl), big),
  a: Has(x, gs, b, sl, cs, q, run, u, p, St.Rest.waits{v}, Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, now}}}}, rest}, i, k), mr: Th.Mines.right(run, St.Rows.mines(Con{St.Row{fr, Some{St.Held{cut, path, kk, real, Th.Mine{o, now}}}}, rest}))) ->
  Sb.Main.next(names, St.Role{x, gs, b, sl, cs, q}, run, u, Ml.At.far(p, 4n), big, n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)):
  match a:
    case Tuple{+still, Tuple{Tuple{+ov, +tk}, Tuple{+en, +room}}}:
      +done = {now.done(now, en) : {Mt.Now.is_done(now) == True{} : Bool}}
      Ml.after.next(now, n, names, St.Role{x, gs, b, sl, cs, q}, run, p, v, fr, cut, path, kk, real, o, rest, u, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), 4n, {==}, big, l4, K.le.trans(2n, 4n+Sl2.Slots.most(sl), big, {==}, l4), done,
        still.held(x, gs, b, sl, cs, q, run, u, p, v, fr, St.Held{cut, path, kk, real, Th.Mine{o, now}}, rest, k, still),
        Jd.after.of(n, now, St.Role{x, gs, b, sl, cs, q}, run, p, v, fr, cut, rest, u, j => Gc.Fn.run(j, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), +j => Mac.waits(x, gs, b, pays, hp, sl, cs, q, run, u, p, v, fr, cut, path, kk, real, o, now, rest, k, linked, fine, in, same, still, talks.waits(p, u, i, v, ov, tk), done, room.less(k, room), Ml.loose.of(k, free), j)), mr)

# LEMMA: Act.law for a frame that waited
def waits(rs: List<&2, St.Row>, +names: B.Names, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +p: St.Place, +v: Fl.Val, +i: Maybe<&2, Tt.Bytes()>, +k: Ss.Here, +linked: Mac.Slots.both(b, pays, sl, gs), +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +same: Mr.Same(run, q), +free: St.Free.at(k), +n: Nat, +big: Nat, +l4: Gc.Le(4n+Sl2.Slots.most(sl), big),
  en: Ms.Rest.ended(St.Rest.waits{v}, rs), a: Has(x, gs, b, sl, cs, q, run, u, p, St.Rest.waits{v}, rs, i, k), mr: Th.Mines.right(run, St.Rows.mines(rs))) ->
  Sb.Main.next(names, St.Role{x, gs, b, sl, cs, q}, run, u, Ml.At.far(p, 4n), big, n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)):
  match rs en a mr:
    case Con{St.Row{+fr, Some{St.Held{+cut, +path, +kk, +real, Th.Mine{+o, +now}}}}, +rest} _ a mr:
      waits.top(names, x, gs, b, pays, hp, sl, cs, q, run, u, p, v, fr, cut, path, kk, real, o, now, rest, i, k, linked, fine, in, same, free, n, big, l4, a, mr)
    case Con{St.Row{+fr, None{}}, +rest} no _ _: Empty.absurd(Sb.Main.next(names, St.Role{x, gs, b, sl, cs, q}, run, u, Ml.At.far(p, 4n), big, n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)), no)
    case Nil{} no _ _: Empty.absurd(Sb.Main.next(names, St.Role{x, gs, b, sl, cs, q}, run, u, Ml.At.far(p, 4n), big, n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)), no)

# The call that waited
# --------------------

def still.placed(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +p: St.Place, +c: Ss.Call, +rs: List<&2, St.Row>, +k: Ss.Here, h: Mr.Main.still(St.Role{x, gs, b, sl, cs, q}, run, u, p, St.Rest.offered{c}, rs, k)) -> Sb.Now.is_placed(St.Now.call{c}, rs):
  match h:
    case Tuple{_, Tuple{Tuple{Tuple{Tuple{_, +ends}, _}, _}, _}}: Np.placed.ends(c, rs, ends)

def offered.one(+names: B.Names, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +p: St.Place, +c: Ss.Call, +rs: List<&2, St.Row>, +k: Ss.Here, +big: Nat, +some: Gc.Le(2n, big), e: Gc.Alt({Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) == Nt.Res.more{} : Nt.Res}, {Gc.Fn.run(2n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) == Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) : Nt.Res}),
  g: Mr.Main.goes(St.Role{x, gs, b, sl, cs, q}, run, p, St.Now.call{c}, rs, u, 0n, Gc.Fn.run(2n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)), +pl: Sb.Now.is_placed(St.Now.call{c}, rs), mr: Th.Mines.right(run, St.Rows.mines(rs))) -> Sb.Main.next(names, St.Role{x, gs, b, sl, cs, q}, run, u, Ml.At.far(p, 1n), big, 1n, Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)):
  match e:
    case Inl{+w}: Ml.few(names, St.Role{x, gs, b, sl, cs, q}, run, u, Ml.At.far(p, 1n), big, 1n, Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), w, K.le.lt(1n, big, some))
    case Inr{+w}:
      Inr{Inl{Ml.goes.call(St.Role{x, gs, b, sl, cs, q}, run, p, c, rs, u, 0n, Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), 1n, {==}, big, 1n, ({==}, L.lin([big], L.C{1n}, L.P{L.V{0n}, L.C{0n}}, [L.F{L.C{2n}, L.V{0n}}], (some, Unit{}), {==})),
        (%w : Mr.Main.goes(St.Role{x, gs, b, sl, cs, q}, run, p, St.Now.call{c}, rs, u, 0n, _); g), pl, mr)}}

# LEMMA: Act.law for a call that waited for its offer
def offered(n: Nat, +names: B.Names, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +p: St.Place, +c: Ss.Call, +rs: List<&2, St.Row>, +i: Maybe<&2, Tt.Bytes()>, +k: Ss.Here, +linked: Mr.Linked(b, gs), +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +same: Mr.Same(run, q), +free: St.Free.at(k), +big: Nat, +some: Gc.Le(2n, big),
  +still: Mr.Main.still(St.Role{x, gs, b, sl, cs, q}, run, u, p, St.Rest.offered{c}, rs, k), +tk: St.Main.talks(u, p), +room: Ss.Here.room(k, 3n), mr: Th.Mines.right(run, St.Rows.mines(rs))) ->
  Sb.Main.next(names, St.Role{x, gs, b, sl, cs, q}, run, u, Ml.At.far(p, 1n), big, n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)):
  match n:
    case 0n:
      Ml.few(names, St.Role{x, gs, b, sl, cs, q}, run, u, Ml.At.far(p, 1n), big, 0n, Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), L.fst({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) == Nt.Res.more{} : Nt.Res}, Mr.Main.goes(St.Role{x, gs, b, sl, cs, q}, run, p, St.Now.call{c}, rs, u, 0n, Gc.Fn.run(2n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)), Mr.offered(x, gs, b, sl, cs, q, run, u, p, c, rs, k, linked, fine, in, same, still, tk, room, Ml.loose.of(k, free), 0n)), K.le.lt(0n, big, K.le.trans(1n, 2n, big, {==}, some)))
    case 1n:
      offered.one(names, x, gs, b, sl, cs, q, run, u, p, c, rs, k, big, some, again(Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), L.snd({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) == Nt.Res.more{} : Nt.Res}, Mr.Main.goes(St.Role{x, gs, b, sl, cs, q}, run, p, St.Now.call{c}, rs, u, 0n, Gc.Fn.run(2n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)), Mr.offered(x, gs, b, sl, cs, q, run, u, p, c, rs, k, linked, fine, in, same, still, tk, room, Ml.loose.of(k, free), 0n)), still.placed(x, gs, b, sl, cs, q, run, u, p, c, rs, k, still), mr)
    case 2n+(+j):
      Inr{Inl{Ml.goes.call(St.Role{x, gs, b, sl, cs, q}, run, p, c, rs, u, j, Gc.Fn.run(2n+j, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), 1n, {==}, big, 2n+j, Ml.fuel.two(big, some, j), L.snd({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) == Nt.Res.more{} : Nt.Res}, Mr.Main.goes(St.Role{x, gs, b, sl, cs, q}, run, p, St.Now.call{c}, rs, u, j, Gc.Fn.run(2n+j, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)), Mr.offered(x, gs, b, sl, cs, q, run, u, p, c, rs, k, linked, fine, in, same, still, tk, room, Ml.loose.of(k, free), j)), still.placed(x, gs, b, sl, cs, q, run, u, p, c, rs, k, still), mr)}}

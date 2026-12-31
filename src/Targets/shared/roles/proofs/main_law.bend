# roles: a main after the row, and at the end of a call, for the laws
# ===================================================================
#
# The lemmas of main_act.bend and main_joined.bend in the form of Main.next of steps.bend, for each number of steps n. big: enough steps. Two of
# them are gone when the program goes on.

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
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../pays.bend as Py
import ../slots.bend as Sl2
import ../main.bend as Ma
import ../worker.bend as Wo
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./state.bend as St
import ./steps.bend as Sb
import ./main_end_spec.bend as Me
import ./main_mark.bend as Mm
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./main_settle.bend as Se
import ./main_offerless.bend as Mt
import ./main_settled.bend as Sd
import ./main_act.bend as Mac
import ./main_joined.bend as Jd

# How far, and with how many steps
# --------------------------------

def At.far(p: St.Place, +k: Nat) -> Sb.Far:
  match p:
    case St.Place{t, m, _, _, _, _}: Sb.Far{t, m, k}

def far.same(+t: Nat, +m: Nat, +i: Nat, +j: Nat, +lt: Gc.Lt(i, j)) -> Sb.Far.less(Sb.Far{t, m, i}, Sb.Far{t, m, j}):
  Inr{({==}, Inr{({==}, lt)})}

def fuel.two(+big: Nat, +some: Gc.Le(2n, big), +u: Nat) -> Sb.Fuel(big, 2n+u, u):
  (K.lt.le.lt(u, 1n+u, 2n+u, K.lt.next(u), L.le.up(1n, 1n+u)), L.lin([big, u], L.P{L.C{2n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{2n}, L.V{0n}}], (some, Unit{}), {==}))

def short.two(+c: Nat, +big: Nat, +le: Gc.Le(4n+c, big), +u: Nat, +lt: Gc.Lt(u, 2n+c)) -> Gc.Lt(2n+u, big):
  K.le.lt(2n+u, big, L.lin([c, big, u], L.P{L.C{3n}, L.V{2n}}, L.V{1n}, [L.F{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.P{L.C{2n}, L.V{0n}}}], (le, (K.lt.le(u, 2n+c, lt), Unit{})), {==}))

# The program goes on
# -------------------

# the frame fr has the value v. i: the place before (Far)
def goes.give(r: St.Role, +run: Ro.Run, p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +rest: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +z: Nt.Res, +i: Nat, +lt: Gc.Lt(i, 5n), +big: Nat, +n: Nat, +fu: Sb.Fuel(big, n, u), g: Mr.Main.goes(r, run, p, St.Now.give{v}, Con{St.Row{fr, None{}}, rest}, t, u, z), mr: Th.Mines.right(run, St.Rows.mines(rest))) ->
  Sb.Main.goes(r, run, t, At.far(p, i), big, n, z):
  match r p g mr:
    case St.Role{+x, +gs, +b, +s, +cs, +q} St.Place{+t1, +m1, +k1, +j1, +us, +asked} Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{+e, Tuple{+runs, _}}}}} mr:
      (St.Place{t1, m1, k1, j1, us, asked}, (St.Now.give{v}, (Con{St.Row{fr, None{}}, rest}, (o, (ws, (h, (u, (e, (fu, (far.same(t1, m1, i, 5n, lt), (runs, (Unit{}, mr))))))))))))

# the call c goes on
def goes.call(r: St.Role, +run: Ro.Run, p: St.Place, +c: Ss.Call, +rs: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +z: Nt.Res, +i: Nat, +lt: Gc.Lt(i, 2n), +big: Nat, +n: Nat, +fu: Sb.Fuel(big, n, u), g: Mr.Main.goes(r, run, p, St.Now.call{c}, rs, t, u, z), +pl: Sb.Now.is_placed(St.Now.call{c}, rs), mr: Th.Mines.right(run, St.Rows.mines(rs))) ->
  Sb.Main.goes(r, run, t, At.far(p, i), big, n, z):
  match r p g mr:
    case St.Role{+x, +gs, +b, +s, +cs, +q} St.Place{+t1, +m1, +k1, +j1, +us, +asked} Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{+e, Tuple{+runs, _}}}}} mr:
      (St.Place{t1, m1, k1, j1, us, asked}, (St.Now.call{c}, (rs, (o, (ws, (h, (u, (e, (fu, (far.same(t1, m1, i, 2n, lt), (runs, (pl, mr))))))))))))

# the cut of fr goes on, with the value y of its offer
def goes.cut(r: St.Role, +run: Ro.Run, p: St.Place, +v: Fl.Val, +y: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +k: Nat, +real: Pa.Offer, +o: Pa.Offer, +rest: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +z: Nt.Res, +i: Nat, +lt: Gc.Lt(i, 5n), +big: Nat, +n: Nat, +fu: Sb.Fuel(big, n, u),
  hf: St.Held.fine(St.Role.cuts(r), run, fr, St.Held{cut, path, k, real, Th.Mine{o, Th.Now.value{y}}}), g: Sd.Cut.goes(r, run, p, v, y, fr, cut, rest, t, u, z), mr: Th.Mines.right(run, St.Rows.mines(Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, Th.Now.value{y}}}}}, rest}))) ->
  Sb.Main.cut(r, run, t, At.far(p, i), big, n, z):
  match r p hf g mr:
    case St.Role{+x, +gs, +b, +s, +cs, +q} St.Place{+t1, +m1, +k1, +j1, +us, +asked} +hf Tuple{+go, Tuple{+ws, Tuple{+h, Tuple{+e, Tuple{Tuple{+at, Tuple{+rf, +more}}, _}}}}} mr:
      (St.Place{t1, m1, k1, j1, us, asked}, (v, (y, (fr, (St.Held{cut, path, k, real, Th.Mine{o, Th.Now.value{y}}}, (rest, (go, (ws, (h, (u, (e, (fu, (far.same(t1, m1, i, 5n, lt), ((at, ((hf, rf), more)), mr))))))))))))))

# an offer waits for its frame, whatever its answer is
def held.any(run: Ro.Run, +cs: List<&2, Cu.Cut>, fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +k: Nat, +real: Pa.Offer, +o: Pa.Offer, +a: Th.Now, +b: Th.Now, h: St.Held.fine(cs, run, fr, St.Held{cut, path, k, real, Th.Mine{o, a}})) -> St.Held.fine(cs, run, fr, St.Held{cut, path, k, real, Th.Mine{o, b}}):
  match run fr h:
    case Ro.Run{_, _, _, _} Fl.Frame{_, _} h: h

# The frame of an offer that is over
# ----------------------------------

def few(+names: B.Names, +r: St.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sb.Far, +big: Nat, +n: Nat, +z: Nt.Res, +e: {z == Nt.Res.more{} : Nt.Res}, +lt: Gc.Lt(n, big)) -> Sb.Main.next(names, r, run, t, a, big, n, z):
  Inl{Inl{Inr{(e, lt)}}}

def after.next(now: Th.Now, n: Nat, +names: B.Names, +r: St.Role, +run: Ro.Run, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +k: Nat, +real: Pa.Offer, +o: Pa.Offer, +rest: List<&2, St.Row>, +t: Ro.Talk, +z: Nt.Res, +i: Nat, +lt: Gc.Lt(i, 5n), +big: Nat, +le: Gc.Le(4n+Sd.Role.most(r), big), +some: Gc.Le(2n, big),
  +done: {Mt.Now.is_done(now) == True{} : Bool}, hf: St.Held.fine(St.Role.cuts(r), run, fr, St.Held{cut, path, k, real, Th.Mine{o, now}}), a: Jd.After(now, r, run, p, v, fr, cut, rest, t, n, z), mr: Th.Mines.right(run, St.Rows.mines(Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}))) ->
  Sb.Main.next(names, r, run, t, At.far(p, i), big, n, z):
  match now n done hf a mr:
    case Th.Now.open{} n done _ _ _: K.ff(Sb.Main.next(names, r, run, t, At.far(p, i), big, n, z), done)
    case Th.Now.local{} 0n _ _ e _: few(names, r, run, t, At.far(p, i), big, 0n, z, e, K.le.lt(0n, big, K.le.trans(1n, 2n, big, {==}, some)))
    case Th.Now.local{} 1n _ _ e _: few(names, r, run, t, At.far(p, i), big, 1n, z, e, K.le.lt(1n, big, some))
    case Th.Now.local{} 2n+(+u) _ _ Inl{Tuple{e, +sh}} _: few(names, r, run, t, At.far(p, i), big, 2n+u, z, e, short.two(Sd.Role.most(r), big, le, u, sh))
    case Th.Now.local{} 2n+(+u) _ _ Inr{+g} mr: Inr{Inl{goes.give(r, run, p, v, fr, rest, t, u, z, i, lt, big, 2n+u, fuel.two(big, some, u), g, mr)}}
    case Th.Now.value{+y} 0n _ _ e _: few(names, r, run, t, At.far(p, i), big, 0n, z, e, K.le.lt(0n, big, K.le.trans(1n, 2n, big, {==}, some)))
    case Th.Now.value{+y} 1n _ _ e _: few(names, r, run, t, At.far(p, i), big, 1n, z, e, K.le.lt(1n, big, some))
    case Th.Now.value{+y} 2n+(+u) _ +hf +g mr: Inr{Inr{goes.cut(r, run, p, v, y, fr, cut, path, k, real, o, rest, t, u, z, i, lt, big, 2n+u, fuel.two(big, some, u), hf, g, mr)}}

# Join.law
# --------

def Talk.open(t: Ro.Talk) -> Ro.Table(Ro.Open):
  match t:
    case Ro.Talk{_, _, _, _, open, _, _, _}: open

# the ticket of an open offer on top is one that the talk has
def top.open(t: Ro.Talk, +o: Pa.Offer, +ms: List<&2, Th.Mine>, +ss: Th.Seens(), +m: T.Mem(), h: Th.Main.has(t, Con{Th.Mine{o, Th.Now.open{}}, ms}, ss, m)) -> {Ro.Opens.have(Talk.open(t), U32.from_nat(1n+List.length(&2, Th.Mine, ms))) == True{} : Bool}:
  match t h:
    case Ro.Talk{_, _, _, _, +open, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{+e, _}}, _}}}}:
      %Equal.sym(Maybe<&2, Ro.Open>, Ro.Table.get(~Ro.Open, open, U32.from_nat(1n+List.length(&2, Th.Mine, ms))), Some{Ro.Open{None{}, o}}, e) : {Maybe.is_some(&2, Ro.Open, _) == True{} : Bool}
      {==}

# the message is right: it waits for the ticket j, which is open
def wait.right(t: Ro.Talk, +names: B.Names, +r: St.Role, +run: Ro.Run, p: St.Place, +v: Fl.Val, +rows: List<&2, St.Row>, +j: U32, +h: Ss.Here, +g: Nt.Program, +op: {Ro.Opens.have(Talk.open(t), j) == True{} : Bool}, rests: St.Main.rests(r, run, Jd.Talk.waits(t, Ro.Wait.any{[j]}), p, St.Rest.waits{v}, rows, h), mr: Th.Mines.right(run, St.Rows.mines(rows))) ->
  Ro.Tell.is_right(~St.Cell, ~St.Cell.read, Ro.Tell{Nil{}, Nil{}, Ro.Last.wait{[j]}}, run, True{}, names, St.Cell.at(Ss.Here.state(h), g), t, Sb.Main.left(r, run, At.far(p, 3n), h)):
  match t p rests mr:
    case Ro.Talk{+got, +sent, +lent, +w0, +open, +work, +us, +asked} St.Place{+t1, +m1, +k1, +j1, +vs, +before} +rests mr:
      (Ro.Sent{sent, lent}, ({==}, (K.and.i(Ro.Opens.have(open, j), True{}, op, {==}), (St.Place{t1, m1, k1, j1, vs, before}, (St.Rest.waits{v}, (rows, (far.same(t1, m1, 3n, 4n, {==}), (({==}, rests), mr))))))))

# LEMMA: what Fun.join comes to
def joined.next(now: Th.Now, +names: B.Names, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +k: Nat, +real: Pa.Offer, +o: Pa.Offer, +rest: List<&2, St.Row>, +t: Ro.Talk, +n: Nat, +z: Nt.Res, +big: Nat, +l4: Gc.Le(4n+Sl2.Slots.most(s), big), +l8: Gc.Le(8n+Jd.Fix.max(x), big),
  +hf: St.Held.fine(cs, run, fr, St.Held{cut, path, k, real, Th.Mine{o, now}}), +ss: Th.Seens(), +m: T.Mem(), +has: Th.Main.has(t, Con{Th.Mine{o, now}, St.Rows.mines(rest)}, ss, m), j: Jd.Joined(now, St.Role{x, gs, b, s, cs, q}, run, p, v, fr, cut, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}, rest, t, n, z), mr: Th.Mines.right(run, St.Rows.mines(Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}))) ->
  Sb.Main.next(names, St.Role{x, gs, b, s, cs, q}, run, t, At.far(p, 3n), big, n, z):
  match now hf has j mr:
    case Th.Now.open{} _ _ Inl{Tuple{e, +lt}} _: few(names, St.Role{x, gs, b, s, cs, q}, run, t, At.far(p, 3n), big, n, z, e, K.lt.le.lt(n, 8n+Jd.Fix.max(x), big, lt, l8))
    case Th.Now.open{} _ _ Inr{Tuple{+h, Inl{Tuple{+e, _}}}} _: Inl{Inr{Inl{Inl{(Ss.Here.state(h), e)}}}}
    case Th.Now.open{} _ +has Inr{Tuple{+h, Inr{Tuple{+e, Tuple{+rd, Tuple{+rests, _}}}}}} mr:
      +j1 = {U32.from_nat(1n+List.length(&2, Th.Mine, St.Rows.mines(rest))) : U32}
      Inl{Inr{Inr{Inr{(Ro.Tell{Nil{}, Nil{}, Ro.Last.wait{[j1]}}, (h, ((e, (rd, {==})), +g => wait.right(t, names, St.Role{x, gs, b, s, cs, q}, run, p, v, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, Th.Now.open{}}}}}, rest}, j1, h, g, top.open(t, o, St.Rows.mines(rest), ss, m, has), rests, mr))))}}}}
    case Th.Now.local{} +hf _ +a mr:
      after.next(Th.Now.local{}, n, names, St.Role{x, gs, b, s, cs, q}, run, p, v, fr, cut, path, k, real, o, rest, t, z, 3n, {==}, big, l4, K.le.trans(2n, 4n+Sl2.Slots.most(s), big, {==}, l4), {==}, hf, a, mr)
    case Th.Now.value{+y} +hf _ +a mr:
      after.next(Th.Now.value{y}, n, names, St.Role{x, gs, b, s, cs, q}, run, p, v, fr, cut, path, k, real, o, rest, t, z, 3n, {==}, big, l4, K.le.trans(2n, 4n+Sl2.Slots.most(s), big, {==}, l4), {==}, hf, a, mr)

# the numbers that steer main, as main_mark.bend has them
def loose.of(h: Ss.Here, f: St.Free.at(h)) -> Mm.Loose(Mr.Here.mem(h)):
  match h f:
    case Ss.Here{+m, _, _, _, _} Tuple{+d, Tuple{+c, Tuple{+k, Tuple{Tuple{e1, Tuple{e2, e3}}, Tuple{h1, Tuple{h2, h3}}}}}}: (d, (c, (k, ((e1, h1), ((e2, h2), (e3, h3))))))

def join.at(h: Ss.Here, +now: Th.Now, +names: B.Names, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +k: Nat, +real: Pa.Offer, +o: Pa.Offer, +rest: List<&2, St.Row>, +go: Ss.Go, +ws: T.Mem(),
  +linked: Jd.Fun.linked(x, b, pays, s, gs), +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, s), +same: Mr.Same(run, q), +room: Ss.Here.room(h, 3n), +n: Nat, +big: Nat, +l4: Gc.Le(4n+Sl2.Slots.most(s), big), +l8: Gc.Le(8n+Jd.Fix.max(x), big),
  runs: St.Main.runs(St.Role{x, gs, b, s, cs, q}, run, p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}, t, go, ws, h), mr: Th.Mines.right(run, St.Rows.mines(Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}))) ->
  Sb.Main.next(names, St.Role{x, gs, b, s, cs, q}, run, t, At.far(p, 3n), big, n, Ss.Go.run(n, go, ws, Ss.Here.state(h), gs)):
  match h runs:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{+at, Tuple{Tuple{+hf, +rf}, Tuple{Tuple{+fa, Tuple{+ss, Tuple{+tb, Tuple{+has, +fo}}}}, +more}}}:
      +hh = {Ss.Here{m, r, g, new, old} : Ss.Here}
      joined.next(now, names, x, gs, b, s, cs, q, run, p, v, fr, cut, path, k, real, o, rest, t, n, Ss.Go.run(n, go, ws, Ss.Here.state(hh), gs), big, l4, l8, hf, ss, m, has,
        Jd.join(x, gs, b, pays, hp, s, cs, q, run, t, p, v, fr, cut, path, k, real, o, now, rest, go, ws, hh, linked, fine, in, same, (at, ((hf, rf), ((fa, (ss, (tb, (has, fo)))), more))), room, loose.of(hh, fa), n), mr)

# LEMMA: Join.law of steps.bend with room for 3 words
def join(p: St.Place, h1: St.Held, +names: B.Names, +x: Ss.Fix, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +v: Fl.Val, +fr: Fl.Frame, +rest: List<&2, St.Row>, +go: Ss.Go, +ws: T.Mem(), +h: Ss.Here,
  +linked: Jd.Fun.linked(x, b, pays, s, gs), +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, s), +same: Mr.Same(run, q), +room: Ss.Here.room(h, 3n), +n: Nat, +big: Nat, +l4: Gc.Le(4n+Sl2.Slots.most(s), big), +l8: Gc.Le(8n+Jd.Fix.max(x), big),
  runs: St.Main.runs(St.Role{x, gs, b, s, cs, q}, run, p, St.Now.give{v}, Con{St.Row{fr, Some{h1}}, rest}, t, go, ws, h), mr: Th.Mines.right(run, St.Rows.mines(Con{St.Row{fr, Some{h1}}, rest}))) ->
  Sb.Main.next(names, St.Role{x, gs, b, s, cs, q}, run, t, Sb.Runs.far(p, St.Now.give{v}, Con{St.Row{fr, Some{h1}}, rest}), big, n, Ss.Go.run(n, go, ws, Ss.Here.state(h), gs)):
  match p h1 runs mr:
    case St.Place{+t1, +m1, +k1, +j1, +us, +asked} St.Held{+cut, +path, +k, +real, Th.Mine{+o, +now}} runs mr:
      join.at(h, now, names, x, gs, b, pays, hp, s, cs, q, run, t, St.Place{t1, m1, k1, j1, us, asked}, v, fr, cut, path, k, real, o, rest, go, ws, linked, fine, in, same, room, n, big, l4, l8, runs, mr)

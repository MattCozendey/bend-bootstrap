# roles: a main after its row, and a value for a frame with an offer: the laws of steps.bend
# =======================================================================================
#
# LAWS 13: Join.law, and Act.law but for one fact. The premises of main_go.bend, main_anew.bend and main_room.bend follow from Main.is_of.
# The one fact: after a request (Rest.asked) Main.acts does not say that the numbers that steer main are small. Held is this premise.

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
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./state.bend as St
import ./steps.bend as Sb
import ./main_row_spec.bend as Ms
import ./main_end_spec.bend as Me
import ./main_mark.bend as Mm
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./main_act.bend as Mac
import ./main_law.bend as Ml
import ./main_go.bend as Go
import ./turn_open.bend as To
import ../../../../Compiler/shared.bend as Cfg
import ../../../Pair/tuning.bend as Tu
import ../../../Spirv/tuning.bend as Stu
import ../../../Wasm/tuning.bend as Tune
import ../block.bend as Bl
import ../collect.bend as Co
import ../names.bend as Nm
import ../../../../Compiler/Runtime/program.bend as Rup
import ./main_anew.bend as An
import ./main_joined.bend as Jd
import ./main_kept.bend as Ke
import ./main_settle.bend as Se
import ./main_settled.bend as Sd
import ./main_room.bend as Mo
import ./main_found.bend as Mf
import ./main_pays.bend as Mp
import ./message_fields.bend as Me2
import ./asks_role.bend as Ak
import ./collect_here.bend as Ch
import ./collect_main.bend as Cm
import ./collect_room.bend as Rm
import ./collect_laid.bend as La
import ./role_fine.bend as Rf

# The functions of a main
# -----------------------

# the lists of Ma.Role.funs, one by one
def Own(+b: Nat, +y0: Rt.Layout, +pays: Py.Pays, +gs: R.Funs()) -> Data:
  Gc.And(Mg.Name(gs, Ma.Fun.act(b)), Gc.And(Mg.Name(gs, Ma.Fun.resume(b)), Gc.And(Mg.Name(gs, Ma.Fun.join(b, Sl2.Layout.role(y0), Sl2.Slots.of(y0))), Gc.And(Mg.Name(gs, Ma.Fun.settle(b, pays, Sl2.Slots.of(y0))),
    Se.Slots.linked(b, Rt.Layout.start(y0), U32.to_nat(Sl2.Slots.count()), gs)))))

def own(+b: Nat, +y0: Rt.Layout, +ns: Nm.Names, +pays: Py.Pays, +gs: R.Funs(), h: Gc.Funs.in(Ma.Role.funs(b, Sl2.Layout.role(y0), pays, Sl2.Slots.of(y0), Co.Collect.funs(Ma.Code.collect(b), y0), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No())), gs)) -> Own(b, y0, pays, gs):
  match h:
    case Tuple{_, Tuple{act, Tuple{_, Tuple{_, Tuple{jo, Tuple{re, Tuple{se, Tuple{_, Tuple{fr, Tuple{tr, _}}}}}}}}}}: (act, (re, (jo, (se, (fr, tr)))))

def writes(+b: Nat, +y0: Rt.Layout, +ns: Nm.Names, +pays: Py.Pays, +gs: R.Funs(), h: Gc.Funs.in(Ma.Role.funs(b, Sl2.Layout.role(y0), pays, Sl2.Slots.of(y0), Co.Collect.funs(Ma.Code.collect(b), y0), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No())), gs)) -> Me2.Writes(Ma.Code.codec(b), gs):
  +a = Rt.Layout.start(y0)
  +c = U32.to_nat(Sl2.Slots.count())
  +bl = Bl.Block.funs(Ma.Code.block(b), ns, Bl.No())
  +n = List.length(&2, Nt.Fun, bl)
  Mf.found.write(b, n, Sl2.Layout.role(y0), pays, a, c, bl, gs, Mf.found(b, Sl2.Layout.role(y0), pays, a, c, y0, ns, n, {==}, gs, h))

# What the laws have of a main
# ----------------------------

def Has(+names: B.Names, +y0: Rt.Layout, +pays: Py.Pays, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run) -> Data:
  Gc.And(Gc.And(Ss.Fix.fine(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}), Gc.And(Mr.Slots.fine(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, Sl2.Slots.of(y0)), Mr.Same(run, q))), Gc.And(Gc.And(Mr.Linked(b, gs), Gc.And(Mac.Slots.both(b, pays, Sl2.Slots.of(y0), gs), Jd.Fun.linked(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, b, pays, Sl2.Slots.of(y0), gs))), Ch.Asks(y0, pays, b, gs)))

def slots.in(+y0: Rt.Layout, h: Rm.Laid(y0)) -> Ke.Slots.in(Sl2.Layout.role(y0), Rt.Layout.start(y0), U32.to_nat(Sl2.Slots.count())):
  (+lo, (+e, _)) = h
  +c = U32.to_nat(Sl2.Slots.count())
  +z = Sl2.Layout.role(y0)
  +le = {L.eq.le(Nat.add(c, Nat.add(Rt.Layout.start(y0), c)), Rt.Layout.start(z), e) : Gc.Le(Nat.add(c, Nat.add(Rt.Layout.start(y0), c)), Rt.Layout.start(z))}
  (lo, (le, K.le.trans(Nat.add(c, Nat.add(Rt.Layout.start(y0), c)), Rt.Layout.start(z), Rt.Layout.old(z), le, K.le.add(Rt.Layout.start(z), Rt.Layout.nursery(z)))))

def Same2(+q: Fs.Prog, run: Ro.Run) -> Data:
  match run:
    case Ro.Run{q2, _, _, _}: {q == q2 : Fs.Prog}

def same.of(run: Ro.Run, +q: Fs.Prog, e: Same2(q, run)) -> Mr.Same(run, q):
  match run e:
    case Ro.Run{+q2, _, _, _} e: Equal.sym(Fs.Prog, q, q2, e)

def has.join(+names: B.Names, +y0: Rt.Layout, +pays: Py.Pays, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run,
  fine: Ss.Fix.fine(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}), same: Mr.Same(run, q), +asks: Ch.Asks(y0, pays, b, gs), o: Own(b, y0, pays, gs), wr: Me2.Writes(Ma.Code.codec(b), gs)) -> Has(names, y0, pays, max, st, ps, gs, b, cs, q, run):
  match asks o:
    case Tuple{+laid, Tuple{+lay, +core}} Tuple{+act, Tuple{+re, Tuple{+jo, Tuple{+se, +sl}}}}:
      ((fine, (slots.in(y0, laid), same)), (((act, re), ((act, (se, sl)), (jo, ((se, sl), (Cm.core.ensure(b, y0, pays, gs, core), wr))))), (laid, (lay, core))))

def has.of(+names: B.Names, +y0: Rt.Layout, +ns: Nm.Names, +pays: Py.Pays, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run,
  same: Mr.Same(run, q), +asks: Ch.Asks(y0, pays, b, gs), h: Ms.Main.built(Ms.Built{y0, ns, pays}, names, Ch.Of(y0, max, st, ps, gs, b, cs, q))) -> Has(names, y0, pays, max, st, ps, gs, b, cs, q, run):
  match h:
    case Tuple{_, Tuple{_, Tuple{+fine, Tuple{_, +funs}}}}: has.join(names, y0, pays, max, st, ps, gs, b, cs, q, run, fine, same, asks, own(b, y0, ns, pays, gs, funs), writes(b, y0, ns, pays, gs, funs))

# Join.law
# --------

def Role.max(r: St.Role) -> Nat:
  match r:
    case St.Role{Ss.Fix{_, _, max, _, _}, _, _, _, _, _}: max

def Join.few(+c: Nat, +max: Nat) -> Nat:
  Nat.add(4n+c, 8n+max)

# the steps to the next call of the program, or to the end of the step: a collection, the slots and the message
def Join.steps(r: St.Role) -> Nat:
  match r:
    case St.Role{Ss.Fix{_, _, +max, _, _}, _, _, s, _, _}: Nat.add(Gc.Steps(max), 2n+Join.few(Sl2.Slots.most(s), max))

def far.join(p: St.Place, +v: Fl.Val, +f: Fl.Frame, +j: St.Held, +rs: List<&2, St.Row>) -> {Sb.Runs.far(p, St.Now.give{v}, Con{St.Row{f, Some{j}}, rs}) == Sb.Offers.far(p) : Sb.Far}:
  match p:
    case St.Place{_, _, _, _, _, _}: {==}

def join.of(+names: B.Names, +y0: Rt.Layout, +pays: Py.Pays, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +hp: Mm.Pays.fine(pays), +h0: Has(names, y0, pays, max, st, ps, gs, b, cs, q, run), +t: Ro.Talk, +p: St.Place, +v: Fl.Val, +f: Fl.Frame, +j: St.Held, +rs: List<&2, St.Row>, +o: Ss.Go, +ws: T.Mem(), +h: Ss.Here,
  runs: St.Main.runs(Ch.Of(y0, max, st, ps, gs, b, cs, q), run, p, St.Now.give{v}, Con{St.Row{f, Some{j}}, rs}, t, o, ws, h), mr: Th.Mines.right(run, St.Rows.mines(Con{St.Row{f, Some{j}}, rs})), +n: Nat) ->
  Sb.Main.next(names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, Sb.Offers.far(p), Join.steps(Ch.Of(y0, max, st, ps, gs, b, cs, q)), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs)):
  match h0:
    case Tuple{Tuple{+fine, Tuple{+in, +same}}, Tuple{Tuple{_, Tuple{_, +linked}}, +asks}}:
      +c = Sl2.Slots.most(Sl2.Slots.of(y0))
      %far.join(p, v, f, j, rs) : Sb.Main.next(names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, _, Join.steps(Ch.Of(y0, max, st, ps, gs, b, cs, q)), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs))
      Mo.join(names, y0, max, st, ps, gs, b, pays, hp, cs, q, run, t, p, v, f, j, rs, asks, linked, fine, in, same, Join.few(c, max), K.le.add(4n+c, 8n+max), L.le.up(4n+c, 8n+max), o, ws, h, n, runs, mr)

# Act.law
# -------

# after a request the numbers that steer main are small
def Held(s: St.Rest, +k: Ss.Here) -> Data:
  match s:
    case St.Rest.asked{_}: St.Free.at(k)
    case St.Rest.new{}: Unit
    case St.Rest.offered{_}: Unit
    case St.Rest.waits{_}: Unit

def Act.steps(r: St.Role) -> Nat:
  match r:
    case St.Role{_, _, _, s, _, _}: 4n+Sl2.Slots.most(s)

# what the row says of the parts that a case needs
def Parts(r: St.Role, +w: Ms.Built, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +s: St.Rest, +rs: List<&2, St.Row>, +i: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, +k: Ss.Here) -> Data:
  Gc.And(Gc.And(Ms.Talk.over(t, p), Gc.And(Ms.Rest.takes(s, i, p, Ms.Talk.rest(t)), Ms.Rest.ended(s, rs))), Gc.And(St.Rest.is_at(s, run, p, rs), Ms.Steers(s, w, h, k)))

def parts(r: St.Role, +w: Ms.Built, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +s: St.Rest, +rs: List<&2, St.Row>, +i: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, +k: Ss.Here, a: Ms.Main.acts(w, r, run, t, p, s, rs, i, h, k)) -> Parts(r, w, run, t, p, s, rs, i, h, k):
  match r a:
    case St.Role{_, _, _, _, _, _} Tuple{x, Tuple{Tuple{at, _}, Tuple{Tuple{_, Tuple{z, _}}, _}}}: (x, (at, z))

def far.act(p: St.Place, +c: Ss.Call) -> {Ml.At.far(p, 1n) == Sb.Rests.far(p, St.Rest.offered{c}) : Sb.Far}:
  match p:
    case St.Place{_, _, _, _, _, _}: {==}

def far.waits(p: St.Place, +v: Fl.Val) -> {Ml.At.far(p, 1n) == Sb.Rests.far(p, St.Rest.waits{v}) : Sb.Far}:
  match p:
    case St.Place{_, _, _, _, _, _}: {==}

def Built.pays(w: Ms.Built) -> Py.Pays:
  match w:
    case Ms.Built{_, _, p}: p

def steer.in(w: Ms.Built, +hp: Mm.Pays.fine(Built.pays(w)), +h: Ss.Here, +k: Ss.Here, a: Ms.Steers(St.Rest.new{}, w, h, k)) -> An.Steer(k):
  match w hp a:
    case Ms.Built{_, _, +pays} Tuple{_, Tuple{+wo, Tuple{_, +le}}} a: (Py.Pays.work(pays), (Py.Pays.least(pays), (a, (wo, le))))

def two.le(+c: Nat) -> Gc.Le(2n, 4n+c):
  K.le.trans(2n, 4n, 4n+c, {==}, K.le.add(4n, c))

def offered.go(+n: Nat, +names: B.Names, +y0: Rt.Layout, +pays: Py.Pays, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +hp: Mm.Pays.fine(pays), +t: Ro.Talk, +p: St.Place, +c: Ss.Call, +rs: List<&2, St.Row>, +i: Maybe<&2, Tt.Bytes()>, +k: Ss.Here, +linked: Mr.Linked(b, gs), +fine: Ss.Fix.fine(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}), +in: Mr.Slots.fine(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, Sl2.Slots.of(y0)), +same: Mr.Same(run, q), +free: St.Free.at(k),
  a: Go.Has(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl2.Slots.of(y0), cs, q, run, t, p, St.Rest.offered{c}, rs, i, k), mr: Th.Mines.right(run, St.Rows.mines(rs))) ->
  Sb.Main.next(names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, Ml.At.far(p, 1n), Act.steps(Ch.Of(y0, max, st, ps, gs, b, cs, q)), n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)):
  match a:
    case Tuple{+still, Tuple{Tuple{+ov, +tk}, Tuple{_, +room}}}:
      Go.offered(n, names, Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, pays, hp, Sl2.Slots.of(y0), cs, q, run, t, p, c, rs, i, k, linked, fine, in, same, free, Act.steps(Ch.Of(y0, max, st, ps, gs, b, cs, q)), two.le(Sl2.Slots.most(Sl2.Slots.of(y0))), still, Go.talks.offered(p, t, i, c, ov, tk), room, mr)

# w has the numbers pays
def act.of(s: St.Rest, +names: B.Names, +y0: Rt.Layout, +pays: Py.Pays, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +ns: Nm.Names, +hp: Mm.Pays.fine(pays), h0: Has(names, y0, pays, max, st, ps, gs, b, cs, q, run), +fits: Me.Main.fits(Ch.Of(y0, max, st, ps, gs, b, cs, q), run, pays), +t: Ro.Talk, +p: St.Place, +rs: List<&2, St.Row>, +i: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, +k: Ss.Here,
  a: Ms.Main.acts(Ms.Built{y0, ns, pays}, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, p, s, rs, i, h, k), pa: Parts(Ch.Of(y0, max, st, ps, gs, b, cs, q), Ms.Built{y0, ns, pays}, run, t, p, s, rs, i, h, k), held: Held(s, k), mr: Th.Mines.right(run, St.Rows.mines(rs)), +n: Nat) ->
  Sb.Main.next(names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, Sb.Rests.far(p, s), Act.steps(Ch.Of(y0, max, st, ps, gs, b, cs, q)), n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)):
  match s h0 a pa held mr:
    case St.Rest.new{} Tuple{Tuple{+fine, Tuple{+in, +same}}, Tuple{Tuple{_, Tuple{Tuple{+fa, _}, _}}, _}} +a Tuple{Tuple{_, Tuple{tk, _}}, Tuple{at, z}} _ _:
      An.new(p, run, rs, Ch.Of(y0, max, st, ps, gs, b, cs, q), names, pays, Ms.Built{y0, ns, pays}, fits, t, i, h, k, Act.steps(Ch.Of(y0, max, st, ps, gs, b, cs, q)), two.le(Sl2.Slots.most(Sl2.Slots.of(y0))), n, steer.in(Ms.Built{y0, ns, pays}, hp, h, k, z), fa, in, at, tk, a)
    case St.Rest.asked{+f} Tuple{Tuple{+fine, Tuple{+in, +same}}, Tuple{Tuple{_, Tuple{Tuple{+fa, _}, _}}, _}} +a Tuple{Tuple{_, Tuple{tk, _}}, Tuple{at, _}} held _:
      An.asked(p, run, rs, f, Ch.Of(y0, max, st, ps, gs, b, cs, q), names, pays, Ms.Built{y0, ns, pays}, fits, t, i, h, k, Act.steps(Ch.Of(y0, max, st, ps, gs, b, cs, q)), two.le(Sl2.Slots.most(Sl2.Slots.of(y0))), n, An.steer.free(k, held), fa, in, An.nil.of(run, p, f, rs, at), tk, a)
    case St.Rest.offered{+c} Tuple{Tuple{+fine, Tuple{+in, +same}}, Tuple{Tuple{+lr, _}, _}} +a Tuple{_, Tuple{_, Tuple{_, +free}}} _ mr:
      %far.act(p, c) : Sb.Main.next(names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, _, Act.steps(Ch.Of(y0, max, st, ps, gs, b, cs, q)), n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs))
      offered.go(n, names, y0, pays, max, st, ps, gs, b, cs, q, run, hp, t, p, c, rs, i, k, lr, fine, in, same, free, Go.has.of(Ms.Built{y0, ns, pays}, Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl2.Slots.of(y0), cs, q, run, t, p, St.Rest.offered{c}, rs, i, h, k, free, a), mr)
    case St.Rest.waits{+v} Tuple{Tuple{+fine, Tuple{+in, +same}}, Tuple{Tuple{_, Tuple{+li, _}}, _}} +a Tuple{Tuple{_, Tuple{_, +en}}, Tuple{_, Tuple{_, +free}}} _ mr:
      %far.waits(p, v) : Sb.Main.next(names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, _, Act.steps(Ch.Of(y0, max, st, ps, gs, b, cs, q)), n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs))
      Go.waits(rs, names, Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, pays, hp, Sl2.Slots.of(y0), cs, q, run, t, p, v, i, k, li, fine, in, same, free, n, Act.steps(Ch.Of(y0, max, st, ps, gs, b, cs, q)), K.le.refl(Act.steps(Ch.Of(y0, max, st, ps, gs, b, cs, q))), en, Go.has.of(Ms.Built{y0, ns, pays}, Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl2.Slots.of(y0), cs, q, run, t, p, St.Rest.waits{v}, rs, i, h, k, free, a), mr)

# From Main.is_of
# ---------------

def Role.slots(r: St.Role) -> Sl2.Slots:
  match r:
    case St.Role{_, _, _, s, _, _}: s

# LEMMA: a main with the layout and the slots of y0, whose memory has no other bound, is Of
def norm(-go: St.Role -> Type, r: St.Role, +y0: Rt.Layout, ey: {Ms.Role.y(r) == Sl2.Layout.role(y0) : Rt.Layout}, es: {Role.slots(r) == Sl2.Slots.of(y0) : Sl2.Slots}, el: {Hp.Lim.is_none(Ss.Fix.q(St.Role.fix(r))) == True{} : Bool},
  h: (@+max: Nat -> @+st: List<&2, Fl.Block> -> @+ps: List<&2, Fs.Part> -> @+gs: R.Funs() -> @+b: Nat -> @+cs: List<&2, Cu.Cut> -> @+q: Fs.Prog -> go(Ch.Of(y0, max, st, ps, gs, b, cs, q)))) -> go(r):
  match r ey es el:
    case St.Role{Ss.Fix{+y, Gc.Lim.none{}, +max, +st, +ps}, +gs, +b, +sl, +cs, +q} +ey +es _:
      %Equal.sym(Rt.Layout, y, Sl2.Layout.role(y0), ey) : go(St.Role{Ss.Fix{_, Gc.Lim.none{}, max, st, ps}, gs, b, sl, cs, q})
      %Equal.sym(Sl2.Slots, sl, Sl2.Slots.of(y0), es) : go(St.Role{Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, _, cs, q})
      h(max, st, ps, gs, b, cs, q)
    case St.Role{Ss.Fix{+y, Gc.Lim.most{+l1, +l2}, +max, +st, +ps}, +gs, +b, +sl, +cs, +q} _ _ no:
      K.ff(go(St.Role{Ss.Fix{y, Gc.Lim.most{l1, l2}, max, st, ps}, gs, b, sl, cs, q}), no)

def Asks.of(+y0: Rt.Layout, r: St.Role) -> Data:
  match r:
    case St.Role{_, +gs, +b, _, _, _}: Ch.Asks(y0, Tu.pays(), b, gs)

# what Main.is_of has, for a main of the layout y0
def Is(+y0: Rt.Layout, +ns: Nm.Names, +names: B.Names, r: St.Role, +run: Ro.Run) -> Data:
  Gc.And(Asks.of(y0, r), Gc.And(Ms.Main.built(Ms.Built{y0, ns, Tu.pays()}, names, r), Me.Main.fits(r, run, Tu.pays())))

def is.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Rm.Laid(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: St.Role, run: Ro.Run, h: Sb.Main.is_of(~memory, ~limits, src, max, names, r, run)) -> Is(memory, Nm.Prog.names(Sb.Run.prog(run)), names, r, run):
  match run h:
    case Ro.Run{+q, +p, +i, +rs} Tuple{Tuple{_, +e}, Tuple{+er, Tuple{+fine, Tuple{+bu, +fits}}}}:
      +r0 = {Rf.Main.role(~memory, ~limits, q, src, Gc.Lim.none{}, max) : St.Role}
      ((%Equal.sym(St.Role, r, r0, er) : Asks.of(memory, _); Ak.main(~memory, ~limits, laid, q, src, e, Gc.Lim.none{}, max, (%er : Rf.Role.fine(_); fine))), (bu, fits))

# the parts of Is that norm needs
def Forms(+y0: Rt.Layout, +r: St.Role) -> Data:
  Gc.And({Ms.Role.y(r) == Sl2.Layout.role(y0) : Rt.Layout}, Gc.And({Role.slots(r) == Sl2.Slots.of(y0) : Sl2.Slots}, {Hp.Lim.is_none(Ss.Fix.q(St.Role.fix(r))) == True{} : Bool}))

def forms(+y0: Rt.Layout, +ns: Nm.Names, +names: B.Names, r: St.Role, run: Ro.Run, h: Is(y0, ns, names, r, run)) -> Forms(y0, r):
  match r run h:
    case St.Role{_, _, _, _, _, _} Ro.Run{_, _, _, _} Tuple{_, Tuple{Tuple{Tuple{ey, Tuple{es, _}}, _}, Tuple{Tuple{_, el}, _}}}: (ey, (es, el))

def by.forms(-go: St.Role -> Type, +r: St.Role, +y0: Rt.Layout, f: Forms(y0, r), h: (@+max: Nat -> @+st: List<&2, Fl.Block> -> @+ps: List<&2, Fs.Part> -> @+gs: R.Funs() -> @+b: Nat -> @+cs: List<&2, Cu.Cut> -> @+q: Fs.Prog -> go(Ch.Of(y0, max, st, ps, gs, b, cs, q)))) -> go(r):
  match f:
    case Tuple{ey, Tuple{es, el}}: norm(go, r, y0, ey, es, el, h)

def fits.same(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, run: Ro.Run, +pays: Py.Pays, h: Me.Main.fits(St.Role{x, gs, b, s, cs, q}, run, pays)) -> Mr.Same(run, q):
  match run h:
    case Ro.Run{+q2, _, _, _} Tuple{_, Tuple{_, Tuple{_, e}}}: Equal.sym(Fs.Prog, q, q2, e)

def is.has(+names: B.Names, +y0: Rt.Layout, +ns: Nm.Names, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, h: Is(y0, ns, names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run)) -> Gc.And(Has(names, y0, Tu.pays(), max, st, ps, gs, b, cs, q, run), Me.Main.fits(Ch.Of(y0, max, st, ps, gs, b, cs, q), run, Tu.pays())):
  match h:
    case Tuple{+asks, Tuple{+bu, +fits}}: (has.of(names, y0, ns, Tu.pays(), max, st, ps, gs, b, cs, q, run, fits.same(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl2.Slots.of(y0), cs, q, run, Tu.pays(), fits), asks, bu), fits)

# Join.law

def Joins(+y0: Rt.Layout, +ns: Nm.Names, +names: B.Names, +run: Ro.Run, +r: St.Role) -> Type:
  Is(y0, ns, names, r, run) -> @+t: Ro.Talk -> @+p: St.Place -> @+v: Fl.Val -> @+f: Fl.Frame -> @+j: St.Held -> @+rs: List<&2, St.Row> -> @+o: Ss.Go -> @+ws: List<&2, Nt.Wd> -> @+h: Ss.Here ->
    St.Main.runs(r, run, p, St.Now.give{v}, Con{St.Row{f, Some{j}}, rs}, t, o, ws, h) -> Th.Mines.right(run, St.Rows.mines(Con{St.Row{f, Some{j}}, rs})) ->
    @+n: Nat -> Sb.Main.next(names, r, run, t, Sb.Offers.far(p), Join.steps(r), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r)))

def join.role(+y0: Rt.Layout, +ns: Nm.Names, +names: B.Names, +run: Ro.Run, +r: St.Role, +hi: Is(y0, ns, names, r, run)) -> Joins(y0, ns, names, run, r):
  by.forms(z => Joins(y0, ns, names, run, z), r, y0, forms(y0, ns, names, r, run, hi), +max => +st => +ps => +gs => +b => +cs => +q => +g => +t => +p => +v => +f => +j => +rs => +o => +ws => +h => runs => mr => +n =>
    join.of(names, y0, Tu.pays(), max, st, ps, gs, b, cs, q, run, Mp.pays.fine(), L.fst(Has(names, y0, Tu.pays(), max, st, ps, gs, b, cs, q, run), Me.Main.fits(Ch.Of(y0, max, st, ps, gs, b, cs, q), run, Tu.pays()), is.has(names, y0, ns, max, st, ps, gs, b, cs, q, run, g)), t, p, v, f, j, rs, o, ws, h, runs, mr, n))

# LEMMA: the law, for both targets below
def join.law(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Rm.Laid(memory)) -> Sb.Join.law(~memory, ~limits, ~Join.steps):
  +src => +max => +names => +r => +run => +hi =>
    +i0 = is.of(~memory, ~limits, laid, src, max, names, r, run, hi)
    join.role(memory, Nm.Prog.names(Sb.Run.prog(run)), names, run, r, i0)(i0)

def join.wasm() -> Sb.Join.law(~Tune.layout(), ~Tune.limits(), ~Join.steps):
  join.law(~Tune.layout(), ~Tune.limits(), La.wasm())

def join.spirv() -> Sb.Join.law(~Stu.layout(), ~Stu.limits(), ~Join.steps):
  join.law(~Stu.layout(), ~Stu.limits(), La.spirv())

# Act.law

def Acts(+y0: Rt.Layout, +ns: Nm.Names, +names: B.Names, +run: Ro.Run, +r: St.Role) -> Type:
  Is(y0, ns, names, r, run) -> @+t: Ro.Talk -> @+p: St.Place -> @+s: St.Rest -> @+rs: List<&2, St.Row> -> @+i: Maybe<&2, Tt.Bytes()> -> @+h: Ss.Here -> @+k: Ss.Here ->
    Ms.Main.acts(Ms.Built{y0, ns, Tu.pays()}, r, run, t, p, s, rs, i, h, k) -> Held(s, k) -> Th.Mines.right(run, St.Rows.mines(rs)) ->
    @+n: Nat -> Sb.Main.next(names, r, run, t, Sb.Rests.far(p, s), Act.steps(r), n, Sb.Role.call(r, b => Ma.Code.act(b), n, Nil{}, k))

def act.role(+y0: Rt.Layout, +ns: Nm.Names, +names: B.Names, +run: Ro.Run, +r: St.Role, +hi: Is(y0, ns, names, r, run)) -> Acts(y0, ns, names, run, r):
  by.forms(z => Acts(y0, ns, names, run, z), r, y0, forms(y0, ns, names, r, run, hi), +max => +st => +ps => +gs => +b => +cs => +q => +g => +t => +p => +s => +rs => +i => +h => +k => +a => held => mr => +n =>
    act.of(s, names, y0, Tu.pays(), max, st, ps, gs, b, cs, q, run, ns, Mp.pays.fine(), L.fst(Has(names, y0, Tu.pays(), max, st, ps, gs, b, cs, q, run), Me.Main.fits(Ch.Of(y0, max, st, ps, gs, b, cs, q), run, Tu.pays()), is.has(names, y0, ns, max, st, ps, gs, b, cs, q, run, g)),
      L.snd(Has(names, y0, Tu.pays(), max, st, ps, gs, b, cs, q, run), Me.Main.fits(Ch.Of(y0, max, st, ps, gs, b, cs, q), run, Tu.pays()), is.has(names, y0, ns, max, st, ps, gs, b, cs, q, run, g)), t, p, rs, i, h, k, a, parts(Ch.Of(y0, max, st, ps, gs, b, cs, q), Ms.Built{y0, ns, Tu.pays()}, run, t, p, s, rs, i, h, k, a), held, mr, n))

# Act.law of steps.bend with the premise Held
def Act.held(~memory: Rt.Layout, ~limits: Cfg.Limits) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: St.Role -> @+run: Ro.Run -> Sb.Main.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+p: St.Place -> @+s: St.Rest -> @+rs: List<&2, St.Row> -> @+i: Maybe<&2, Tt.Bytes()> -> @+h: Ss.Here -> @+k: Ss.Here ->
  Ms.Main.acts(Sb.Main.made(~memory, Sb.Run.prog(run)), r, run, t, p, s, rs, i, h, k) -> Held(s, k) -> Th.Mines.right(run, St.Rows.mines(rs)) ->
  @+n: Nat -> Sb.Main.next(names, r, run, t, Sb.Rests.far(p, s), Act.steps(r), n, Sb.Role.call(r, b => Ma.Code.act(b), n, Nil{}, k))

def act.held(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Rm.Laid(memory)) -> Act.held(~memory, ~limits):
  +src => +max => +names => +r => +run => +hi =>
    +i0 = is.of(~memory, ~limits, laid, src, max, names, r, run, hi)
    act.role(memory, Nm.Prog.names(Sb.Run.prog(run)), names, run, r, i0)(i0)

def act.wasm() -> Act.held(~Tune.layout(), ~Tune.limits()):
  act.held(~Tune.layout(), ~Tune.limits(), La.wasm())

def act.spirv() -> Act.held(~Stu.layout(), ~Stu.limits()):
  act.held(~Stu.layout(), ~Stu.limits(), La.spirv())

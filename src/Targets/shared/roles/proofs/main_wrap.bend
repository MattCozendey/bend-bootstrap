# roles: the premises of Join.law and Act.law, from Main.is_of
# =============================================================
#
# main_room.bend and main_go.bend have the runs of Fun.join and Fun.act for a main by its parts. Here they get what they ask for from the program.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../names.bend as Nm
import ../pays.bend as Py
import ../slots.bend as Sl
import ../main.bend as Ma
import ./closed.bend as Cl
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./talk_held.bend as Th
import ./state.bend as Sa
import ./steps.bend as St
import ../block.bend as Bl
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ../collect.bend as Co
import ./collect_here.bend as Ch
import ./collect_room.bend as Cr
import ./collect_laid.bend as La
import ./asks_role.bend as Ar
import ./role_fine.bend as Rf
import ./main_row_spec.bend as Ms
import ../../target.bend as Tt
import ./message_fields.bend as Mf
import ./main_mark.bend as Mm
import ./main_kept.bend as Ke
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./main_settled.bend as Sd
import ./main_act.bend as Mac
import ./main_law.bend as Ml
import ./main_go.bend as Go
import ./main_anew.bend as An
import ./main_room.bend as Jr
import ./main_end_spec.bend as Es
import ./offer_right.bend as Or
import ./powers.bend as Pw

# The functions of a main
# -----------------------

def Own(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +gs: Cl.Funs()) -> Data:
  Gc.Funs.in(Ma.Role.funs(b, Sl.Layout.role(y), Tu.pays(), Sl.Slots.of(y), Co.Collect.funs(Ma.Code.collect(b), y), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No())), gs)

def pays.work(-u: Unit) -> Mm.Small(Py.Pays.work(Tu.pays())):
  Pw.number.le(Py.Pays.work(Tu.pays()), Nat.add(2n, 12n), 16384, Gc.Ask.most(), Equal.trans(Nat, Pw.Pow(Nat.add(2n, 12n)), 16384n, Py.Pays.work(Tu.pays()), Pw.product(2n, 12n, 4n, 4096n, {==}, {==}), {==}), {==}, {==}, {==})

def pays.most(-u: Unit) -> Mm.Small(Nat.add(Py.Pays.most(Tu.pays()), Py.Pays.most(Tu.pays()))):
  Pw.double.le(Py.Pays.most(Tu.pays()), Nat.add(12n, 12n), 33554432, Gc.Ask.most(), Equal.trans(Nat, Pw.Pow(Nat.add(12n, 12n)), 16777216n, Py.Pays.most(Tu.pays()), Pw.product(12n, 12n, 4096n, 4096n, {==}, {==}), {==}), {==}, {==}, {==})

# u: the kernel evaluates all numbers of a type that stands alone
def pays.of(-u: Unit) -> Mm.Pays.fine(Tu.pays()):
  (K.le.of_zero(U32.to_nat(Gc.Ask.most())), (pays.work(Unit{}), (pays.most(Unit{}), {==})))

def pays.fine() -> Mm.Pays.fine(Tu.pays()):
  pays.of(Unit{})

# what Fun.join and Fun.act need
def Links(+b: Nat, +y: Rt.Layout, +gs: Cl.Funs()) -> Data:
  Gc.And(Mg.Name(gs, Ma.Fun.act(b)), Gc.And(Mg.Name(gs, Ma.Fun.join(b, Sl.Layout.role(y), Sl.Slots{Rt.Layout.start(y), U32.to_nat(Sl.Slots.count())})), Gc.And(Mg.Name(gs, Ma.Fun.resume(b)),
    Gc.And(Sd.Linked(b, Tu.pays(), Rt.Layout.start(y), U32.to_nat(Sl.Slots.count()), gs), Mf.Writes(Ma.Code.codec(b), gs)))))

def links(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +gs: Cl.Funs(), h: Own(b, y, ns, gs)) -> Links(b, y, gs):
  match h:
    case Tuple{_, Tuple{act, Tuple{_, Tuple{_, Tuple{join, Tuple{res, Tuple{set, Tuple{_, Tuple{free, Tuple{trim, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{fw, _}}}}}}}}}}}}}}}}:
      (act, (join, (res, ((set, (free, trim)), fw))))

# the slots are below the cells
def slots.in(+y: Rt.Layout, h: Cr.Laid(y)) -> Ke.Slots.in(Sl.Layout.role(y), Rt.Layout.start(y), U32.to_nat(Sl.Slots.count())):
  (+lo, (+e, (_, _))) = h
  +c = U32.to_nat(Sl.Slots.count())
  +top = Nat.add(c, Nat.add(Rt.Layout.start(y), c))
  +le = {(%Equal.sym(Nat, Rt.Layout.start(Sl.Layout.role(y)), top, e) : Gc.Le(top, _); K.le.refl(top)) : Gc.Le(top, Rt.Layout.start(Sl.Layout.role(y)))}
  (lo, (le, K.le.trans(top, Rt.Layout.start(Sl.Layout.role(y)), Rt.Layout.old(Sl.Layout.role(y)), le, K.le.add(Rt.Layout.start(Sl.Layout.role(y)), Rt.Layout.nursery(Sl.Layout.role(y))))))

# Join
# ----

# steps that are enough for the message or the slot, and with a collection before it
def Base(+max: Nat) -> Nat:
  8n+Nat.add(U32.to_nat(Sl.Slots.count()), max)

def Join.count(r: Sa.Role) -> Nat:
  match r:
    case Sa.Role{Ss.Fix{_, _, +max, _, _}, _, _, _, _, _}: Nat.add(Gc.Steps(max), 2n+Base(max))

def base.slots(+max: Nat) -> Gc.Le(4n+U32.to_nat(Sl.Slots.count()), Base(max)):
  +c = U32.to_nat(Sl.Slots.count())
  L.lin([c, max], L.P{L.C{4n}, L.V{0n}}, L.P{L.C{8n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==})

def base.max(+max: Nat) -> Gc.Le(8n+max, Base(max)):
  +c = U32.to_nat(Sl.Slots.count())
  L.lin([c, max], L.P{L.C{8n}, L.V{1n}}, L.P{L.C{8n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==})

def joined(+b: Nat, +y: Rt.Layout, +gs: Cl.Funs(), +en: Mg.Name(gs, Rt.Fun.ensure(Sl.Layout.role(y))), h: Links(b, y, gs)) -> Gc.And(Mg.Name(gs, Ma.Fun.join(b, Sl.Layout.role(y), Sl.Slots{Rt.Layout.start(y), U32.to_nat(Sl.Slots.count())})), Gc.And(Sd.Linked(b, Tu.pays(), Rt.Layout.start(y), U32.to_nat(Sl.Slots.count()), gs), Gc.And(Mg.Name(gs, Rt.Fun.ensure(Sl.Layout.role(y))), Mf.Writes(Ma.Code.codec(b), gs)))):
  (_, (join, (_, (set, fw)))) = h
  (join, (set, (en, fw)))

# LEMMA: with the program and the role by their parts
def join.at(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +p: S.Bytes(), +i: S.Bytes(), +us: List<&2, S.Bytes()>, +asks: Ch.Asks(memory, Tu.pays(), Rf.First(~limits, Fs.Prog{st, ps}), Rf.Src.funs(~memory, src)), fine: Rf.Role.fine(Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max)), built: Ms.Main.built(St.Main.made(~memory, Fs.Prog{st, ps}), names, Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max)),
  +t: Ro.Talk, +pl: Sa.Place, +v: Fl.Val, +f: Fl.Frame, +j: Sa.Held, +rs: List<&2, Sa.Row>, +o: Ss.Go, +ws: T.Mem(), +h: Ss.Here, runs: Sa.Main.runs(Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max), Ro.Run{Fs.Prog{st, ps}, p, i, us}, pl, Sa.Now.give{v}, Con{Sa.Row{f, Some{j}}, rs}, t, o, ws, h), right: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, p, i, us}, Sa.Rows.mines(Con{Sa.Row{f, Some{j}}, rs})), +n: Nat) ->
  St.Main.next(names, Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max), Ro.Run{Fs.Prog{st, ps}, p, i, us}, t, St.Runs.far(pl, Sa.Now.give{v}, Con{Sa.Row{f, Some{j}}, rs}), Join.count(Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max)), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Es.Role.funs(Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max)))):
  match fine built:
    case Tuple{+fix, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, +own}}}}:
      +q = {Fs.Prog{st, ps} : Fs.Prog}
      +b = Rf.First(~limits, q)
      +gs = Rf.Src.funs(~memory, src)
      +l = {links(b, memory, Nm.Prog.names(q), gs, own) : Links(b, memory, gs)}
      Jr.join(names, memory, max, Or.Starts(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{}), gs, b, Tu.pays(), pays.fine(), Rf.Prog.cuts(q, Cu.End.value{}), q, Ro.Run{Fs.Prog{st, ps}, p, i, us}, t, pl, v, f, j, rs, asks, joined(b, memory, gs, Or.asks.ensure(memory, Tu.pays(), b, gs, asks), l), fix, slots.in(memory, laid), {==},
        Base(max), base.slots(max), base.max(max), o, ws, h, n, runs, right)

# r is the role of the program
def join.eq(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, q: Fs.Prog, +p: S.Bytes(), +i: S.Bytes(), +us: List<&2, S.Bytes()>, main: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}, er: {r == Or.Role(~memory, ~limits, q, src, max) : Sa.Role}, fine: Rf.Role.fine(r), built: Ms.Main.built(St.Main.made(~memory, q), names, r),
  +t: Ro.Talk, +pl: Sa.Place, +v: Fl.Val, +f: Fl.Frame, +j: Sa.Held, +rs: List<&2, Sa.Row>, +o: Ss.Go, +ws: T.Mem(), +h: Ss.Here, runs: Sa.Main.runs(r, Ro.Run{q, p, i, us}, pl, Sa.Now.give{v}, Con{Sa.Row{f, Some{j}}, rs}, t, o, ws, h), right: Th.Mines.right(Ro.Run{q, p, i, us}, Sa.Rows.mines(Con{Sa.Row{f, Some{j}}, rs})), +n: Nat) ->
  St.Main.next(names, r, Ro.Run{q, p, i, us}, t, St.Runs.far(pl, Sa.Now.give{v}, Con{Sa.Row{f, Some{j}}, rs}), Join.count(r), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Es.Role.funs(r))):
  match q main er fine built runs right:
    case Fs.Prog{+st, +ps} +main +er +fine +built +runs right:
      +fine2 = {(%er : Rf.Role.fine(_); fine) : Rf.Role.fine(Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max))}
      +built2 = {(%er : Ms.Main.built(St.Main.made(~memory, Fs.Prog{st, ps}), names, _); built) : Ms.Main.built(St.Main.made(~memory, Fs.Prog{st, ps}), names, Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max))}
      +runs2 = {(%er : Sa.Main.runs(_, Ro.Run{Fs.Prog{st, ps}, p, i, us}, pl, Sa.Now.give{v}, Con{Sa.Row{f, Some{j}}, rs}, t, o, ws, h); runs) : Sa.Main.runs(Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max), Ro.Run{Fs.Prog{st, ps}, p, i, us}, pl, Sa.Now.give{v}, Con{Sa.Row{f, Some{j}}, rs}, t, o, ws, h)}
      %Equal.sym(Sa.Role, r, Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max), er) : St.Main.next(names, _, Ro.Run{Fs.Prog{st, ps}, p, i, us}, t, St.Runs.far(pl, Sa.Now.give{v}, Con{Sa.Row{f, Some{j}}, rs}), Join.count(_), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Es.Role.funs(_)))
      join.at(~memory, ~limits, laid, src, max, names, st, ps, p, i, us, Ar.main(~memory, ~limits, laid, Fs.Prog{st, ps}, src, main, Gc.Lim.none{}, max, fine2), fine2, built2, t, pl, v, f, j, rs, o, ws, h, runs2, right, n)

# FACT: Join.law of steps.bend
def join(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, of: St.Main.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +pl: Sa.Place, +v: Fl.Val, +f: Fl.Frame, +j: Sa.Held, +rs: List<&2, Sa.Row>, +o: Ss.Go, +ws: T.Mem(), +h: Ss.Here,
  runs: Sa.Main.runs(r, run, pl, Sa.Now.give{v}, Con{Sa.Row{f, Some{j}}, rs}, t, o, ws, h), right: Th.Mines.right(run, Sa.Rows.mines(Con{Sa.Row{f, Some{j}}, rs})), +n: Nat) -> St.Main.next(names, r, run, t, St.Runs.far(pl, Sa.Now.give{v}, Con{Sa.Row{f, Some{j}}, rs}), Join.count(r), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Es.Role.funs(r))):
  match run of runs right:
    case Ro.Run{+q, +p, +i, +us} Tuple{Tuple{_, +main}, Tuple{+er, Tuple{+fine, Tuple{+built, _}}}} +runs right:
      join.eq(~memory, ~limits, laid, src, max, names, r, q, p, i, us, main, er, fine, built, t, pl, v, f, j, rs, o, ws, h, runs, right, n)

def join.wasm() -> St.Join.law(~Tune.layout(), ~Tune.limits(), ~(r => Join.count(r))):
  +src => +max => +names => +r => +run => of => +t => +p => +v => +f => +j => +rs => +o => +ws => +h => runs => right => +n => join(~Tune.layout(), ~Tune.limits(), La.wasm(), src, max, names, r, run, of, t, p, v, f, j, rs, o, ws, h, runs, right, n)

def join.spirv() -> St.Join.law(~Stu.layout(), ~Stu.limits(), ~(r => Join.count(r))):
  +src => +max => +names => +r => +run => of => +t => +p => +v => +f => +j => +rs => +o => +ws => +h => runs => right => +n => join(~Stu.layout(), ~Stu.limits(), La.spirv(), src, max, names, r, run, of, t, p, v, f, j, rs, o, ws, h, runs, right, n)

# Act
# ---

def Act.count(r: Sa.Role) -> Nat:
  match r:
    case Sa.Role{_, _, _, sl, _, _}: 4n+Sl.Slots.most(sl)

def Act.big(+sl: Sl.Slots) -> Nat:
  4n+Sl.Slots.most(sl)

def rests.one(pl: Sa.Place, +c: Ss.Call) -> {Ml.At.far(pl, 1n) == St.Rests.far(pl, Sa.Rest.offered{c}) : St.Far}:
  match pl:
    case Sa.Place{_, _, _, _, _, _}: {==}

def rests.two(pl: Sa.Place, +v: Fl.Val) -> {Ml.At.far(pl, 4n) == St.Rests.far(pl, Sa.Rest.waits{v}) : St.Far}:
  match pl:
    case Sa.Place{_, _, _, _, _, _}: {==}

def stay.two(+k: Ss.Here, +h: Ss.Here, z: Gc.And(Ms.Steers.stay(h, k), Sa.Free.at(k))) -> Sa.Free.at(k):
  (_, f) = z
  f

def free.of(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +pl: Sa.Place, +s: Sa.Rest, +w: Ms.Built, +rs: List<&2, Sa.Row>, +i: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, +k: Ss.Here, a: Ms.Main.acts(w, Sa.Role{x, gs, b, sl, cs, q}, run, u, pl, s, rs, i, h, k), f: Ms.Steers(s, w, h, k) -> Sa.Free.at(k)) -> Sa.Free.at(k):
  (_, (_, ((_, (st, _)), _))) = a
  f(st)

def ended.of(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +pl: Sa.Place, +s: Sa.Rest, +w: Ms.Built, +rs: List<&2, Sa.Row>, +i: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, +k: Ss.Here, a: Ms.Main.acts(w, Sa.Role{x, gs, b, sl, cs, q}, run, u, pl, s, rs, i, h, k)) -> Ms.Rest.ended(s, rs):
  ((_, (_, e)), _) = a
  e

def offer.has(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +pl: Sa.Place, +n: Nat, +c: Ss.Call, +rs: List<&2, Sa.Row>, +i: Maybe<&2, Tt.Bytes()>, +k: Ss.Here, +links: Mr.Linked(b, gs), +fix: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +same: Mr.Same(run, q), +free: Sa.Free.at(k), has: Go.Has(x, gs, b, sl, cs, q, run, u, pl, Sa.Rest.offered{c}, rs, i, k), right: Th.Mines.right(run, Sa.Rows.mines(rs))) ->
  St.Main.next(names, Sa.Role{x, gs, b, sl, cs, q}, run, u, Ml.At.far(pl, 1n), Act.big(sl), n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)):
  match has:
    case Tuple{+still, Tuple{Tuple{+ov, +tk}, Tuple{_, +room}}}: Go.offered(n, names, x, gs, b, Tu.pays(), pays.fine(), sl, cs, q, run, u, pl, c, rs, i, k, links, fix, in, same, free, Act.big(sl), {==}, still, Go.talks.offered(pl, u, i, c, ov, tk), room, right)

def steers.at(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +pl: Sa.Place, +s: Sa.Rest, +w: Ms.Built, +rs: List<&2, Sa.Row>, +i: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, +k: Ss.Here, a: Ms.Main.acts(w, Sa.Role{x, gs, b, sl, cs, q}, run, u, pl, s, rs, i, h, k)) -> Ms.Steers(s, w, h, k):
  (_, (_, ((_, (st, _)), _))) = a
  st

def rests.at(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +pl: Sa.Place, +s: Sa.Rest, +w: Ms.Built, +rs: List<&2, Sa.Row>, +i: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, +k: Ss.Here, a: Ms.Main.acts(w, Sa.Role{x, gs, b, sl, cs, q}, run, u, pl, s, rs, i, h, k)) -> Sa.Rest.is_at(s, run, pl, rs):
  (_, ((at, _), _)) = a
  at

def takes.at(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +pl: Sa.Place, +s: Sa.Rest, +w: Ms.Built, +rs: List<&2, Sa.Row>, +i: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, +k: Ss.Here, a: Ms.Main.acts(w, Sa.Role{x, gs, b, sl, cs, q}, run, u, pl, s, rs, i, h, k)) -> Ms.Rest.takes(s, i, pl, Ms.Talk.rest(u)):
  ((_, (tk, _)), _) = a
  tk

# the first row sets them to numbers of the pays
def steer.new(k: Ss.Here, h: Gc.And(Sa.Low.at(k, Ma.Dist.at(), Py.Pays.work(Tu.pays())), Sa.Low.at(k, Ma.Most.at(), Py.Pays.least(Tu.pays())))) -> An.Steer(k):
  (d, o) = h
  (Py.Pays.work(Tu.pays()), (Py.Pays.least(Tu.pays()), ((d, o), ({==}, {==}))))

def act.of(+b: Nat, +gs: Cl.Funs(), h: Mr.Linked(b, gs)) -> Mg.Name(gs, Ma.Fun.act(b)):
  (a, _) = h
  a

def offer.case(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +pl: Sa.Place, +n: Nat, +y: Rt.Layout, +ns: Nm.Names, +c: Ss.Call, +rs: List<&2, Sa.Row>, +i: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, +k: Ss.Here, +links: Mr.Linked(b, gs), +fix: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +same: Mr.Same(run, q),
  +acts: Ms.Main.acts(Ms.Built{y, ns, Tu.pays()}, Sa.Role{x, gs, b, sl, cs, q}, run, u, pl, Sa.Rest.offered{c}, rs, i, h, k), right: Th.Mines.right(run, Sa.Rows.mines(rs))) -> St.Main.next(names, Sa.Role{x, gs, b, sl, cs, q}, run, u, St.Rests.far(pl, Sa.Rest.offered{c}), Act.big(sl), n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)):
  +free = {free.of(x, gs, b, sl, cs, q, run, u, pl, Sa.Rest.offered{c}, Ms.Built{y, ns, Tu.pays()}, rs, i, h, k, acts, z => stay.two(k, h, z)) : Sa.Free.at(k)}
  +has = {Go.has.of(Ms.Built{y, ns, Tu.pays()}, x, gs, b, sl, cs, q, run, u, pl, Sa.Rest.offered{c}, rs, i, h, k, free, acts) : Go.Has(x, gs, b, sl, cs, q, run, u, pl, Sa.Rest.offered{c}, rs, i, k)}
  %rests.one(pl, c) : St.Main.next(names, Sa.Role{x, gs, b, sl, cs, q}, run, u, _, Act.big(sl), n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs))
  offer.has(names, x, gs, b, sl, cs, q, run, u, pl, n, c, rs, i, k, links, fix, in, same, free, has, right)

def wait.case(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +pl: Sa.Place, +n: Nat, +y: Rt.Layout, +ns: Nm.Names, +v: Fl.Val, +rs: List<&2, Sa.Row>, +i: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, +k: Ss.Here, +both: Mac.Slots.both(b, Tu.pays(), sl, gs), +fix: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +same: Mr.Same(run, q),
  +acts: Ms.Main.acts(Ms.Built{y, ns, Tu.pays()}, Sa.Role{x, gs, b, sl, cs, q}, run, u, pl, Sa.Rest.waits{v}, rs, i, h, k), right: Th.Mines.right(run, Sa.Rows.mines(rs))) -> St.Main.next(names, Sa.Role{x, gs, b, sl, cs, q}, run, u, St.Rests.far(pl, Sa.Rest.waits{v}), Act.big(sl), n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)):
  +free = {free.of(x, gs, b, sl, cs, q, run, u, pl, Sa.Rest.waits{v}, Ms.Built{y, ns, Tu.pays()}, rs, i, h, k, acts, z => stay.two(k, h, z)) : Sa.Free.at(k)}
  %rests.two(pl, v) : St.Main.next(names, Sa.Role{x, gs, b, sl, cs, q}, run, u, _, Act.big(sl), n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs))
  Go.waits(rs, names, x, gs, b, Tu.pays(), pays.fine(), sl, cs, q, run, u, pl, v, i, k, both, fix, in, same, free, n, Act.big(sl), K.le.refl(Act.big(sl)), ended.of(x, gs, b, sl, cs, q, run, u, pl, Sa.Rest.waits{v}, Ms.Built{y, ns, Tu.pays()}, rs, i, h, k, acts),
    Go.has.of(Ms.Built{y, ns, Tu.pays()}, x, gs, b, sl, cs, q, run, u, pl, Sa.Rest.waits{v}, rs, i, h, k, free, acts), right)

# LEMMA: Act.law for a main by its parts
def act.any(s: Sa.Rest, +n: Nat, +names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +pl: Sa.Place, +y: Rt.Layout, +ns: Nm.Names, +rs: List<&2, Sa.Row>, +i: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, +k: Ss.Here, +both: Mac.Slots.both(b, Tu.pays(), sl, gs), +links: Mr.Linked(b, gs), +fix: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, sl), +same: Mr.Same(run, q), +fits: Es.Main.fits(Sa.Role{x, gs, b, sl, cs, q}, run, Tu.pays()),
  +acts: Ms.Main.acts(Ms.Built{y, ns, Tu.pays()}, Sa.Role{x, gs, b, sl, cs, q}, run, u, pl, s, rs, i, h, k), right: Th.Mines.right(run, Sa.Rows.mines(rs))) -> St.Main.next(names, Sa.Role{x, gs, b, sl, cs, q}, run, u, St.Rests.far(pl, s), Act.big(sl), n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)):
  match s acts right:
    case Sa.Rest.new{} +a _:
      An.new(pl, run, rs, Sa.Role{x, gs, b, sl, cs, q}, names, Tu.pays(), Ms.Built{y, ns, Tu.pays()}, fits, u, i, h, k, Act.big(sl), {==}, n, steer.new(k, steers.at(x, gs, b, sl, cs, q, run, u, pl, Sa.Rest.new{}, Ms.Built{y, ns, Tu.pays()}, rs, i, h, k, a)), act.of(b, gs, links), in, rests.at(x, gs, b, sl, cs, q, run, u, pl, Sa.Rest.new{}, Ms.Built{y, ns, Tu.pays()}, rs, i, h, k, a), takes.at(x, gs, b, sl, cs, q, run, u, pl, Sa.Rest.new{}, Ms.Built{y, ns, Tu.pays()}, rs, i, h, k, a), a)
    case Sa.Rest.asked{+f} +a _:
      An.asked(pl, run, rs, f, Sa.Role{x, gs, b, sl, cs, q}, names, Tu.pays(), Ms.Built{y, ns, Tu.pays()}, fits, u, i, h, k, Act.big(sl), {==}, n, An.steer.free(k, stay.two(k, h, steers.at(x, gs, b, sl, cs, q, run, u, pl, Sa.Rest.asked{f}, Ms.Built{y, ns, Tu.pays()}, rs, i, h, k, a))), act.of(b, gs, links), in, An.nil.of(run, pl, f, rs, rests.at(x, gs, b, sl, cs, q, run, u, pl, Sa.Rest.asked{f}, Ms.Built{y, ns, Tu.pays()}, rs, i, h, k, a)), takes.at(x, gs, b, sl, cs, q, run, u, pl, Sa.Rest.asked{f}, Ms.Built{y, ns, Tu.pays()}, rs, i, h, k, a), a)
    case Sa.Rest.offered{+c} +a right: offer.case(names, x, gs, b, sl, cs, q, run, u, pl, n, y, ns, c, rs, i, h, k, links, fix, in, same, a, right)
    case Sa.Rest.waits{+v} +a right: wait.case(names, x, gs, b, sl, cs, q, run, u, pl, n, y, ns, v, rs, i, h, k, both, fix, in, same, a, right)

def acted(+b: Nat, +y: Rt.Layout, +gs: Cl.Funs(), h: Links(b, y, gs)) -> Mac.Slots.both(b, Tu.pays(), Sl.Slots.of(y), gs):
  (a, (_, (_, (set, _)))) = h
  (a, set)

def resumed(+b: Nat, +y: Rt.Layout, +gs: Cl.Funs(), h: Links(b, y, gs)) -> Mr.Linked(b, gs):
  (a, (_, (res, _))) = h
  (a, res)

# LEMMA: with the program and the role by their parts
def act.at(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +p: S.Bytes(), +i: S.Bytes(), +us: List<&2, S.Bytes()>, fine: Rf.Role.fine(Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max)), built: Ms.Main.built(St.Main.made(~memory, Fs.Prog{st, ps}), names, Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max)), +fits: Es.Main.fits(Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max), Ro.Run{Fs.Prog{st, ps}, p, i, us}, Tu.pays()),
  +t: Ro.Talk, +pl: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +j: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, +k: Ss.Here, +acts: Ms.Main.acts(St.Main.made(~memory, Fs.Prog{st, ps}), Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max), Ro.Run{Fs.Prog{st, ps}, p, i, us}, t, pl, s, rs, j, h, k), right: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, p, i, us}, Sa.Rows.mines(rs)), +n: Nat) ->
  St.Main.next(names, Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max), Ro.Run{Fs.Prog{st, ps}, p, i, us}, t, St.Rests.far(pl, s), Act.count(Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max)), n, St.Role.call(Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max), b => Ma.Code.act(b), n, Nil{}, k)):
  match fine built:
    case Tuple{+fix, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, +own}}}}:
      +q = {Fs.Prog{st, ps} : Fs.Prog}
      +b = Rf.First(~limits, q)
      +gs = Rf.Src.funs(~memory, src)
      +l = {links(b, memory, Nm.Prog.names(q), gs, own) : Links(b, memory, gs)}
      act.any(s, n, names, Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Or.Starts(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, gs, b, Sl.Slots.of(memory), Rf.Prog.cuts(q, Cu.End.value{}), q, Ro.Run{Fs.Prog{st, ps}, p, i, us}, t, pl, memory, Nm.Prog.names(q), rs, j, h, k,
        acted(b, memory, gs, l), resumed(b, memory, gs, l), fix, slots.in(memory, laid), {==}, fits, acts, right)

# r is the role of the program
def act.eq(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, q: Fs.Prog, +p: S.Bytes(), +i: S.Bytes(), +us: List<&2, S.Bytes()>, er: {r == Or.Role(~memory, ~limits, q, src, max) : Sa.Role}, fine: Rf.Role.fine(r), built: Ms.Main.built(St.Main.made(~memory, q), names, r), fits: Es.Main.fits(r, Ro.Run{q, p, i, us}, Tu.pays()),
  +t: Ro.Talk, +pl: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +j: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, +k: Ss.Here, acts: Ms.Main.acts(St.Main.made(~memory, q), r, Ro.Run{q, p, i, us}, t, pl, s, rs, j, h, k), right: Th.Mines.right(Ro.Run{q, p, i, us}, Sa.Rows.mines(rs)), +n: Nat) ->
  St.Main.next(names, r, Ro.Run{q, p, i, us}, t, St.Rests.far(pl, s), Act.count(r), n, St.Role.call(r, b => Ma.Code.act(b), n, Nil{}, k)):
  match q er fine built fits acts right:
    case Fs.Prog{+st, +ps} +er +fine +built +fits +acts right:
      +fine2 = {(%er : Rf.Role.fine(_); fine) : Rf.Role.fine(Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max))}
      +built2 = {(%er : Ms.Main.built(St.Main.made(~memory, Fs.Prog{st, ps}), names, _); built) : Ms.Main.built(St.Main.made(~memory, Fs.Prog{st, ps}), names, Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max))}
      +fits2 = {(%er : Es.Main.fits(_, Ro.Run{Fs.Prog{st, ps}, p, i, us}, Tu.pays()); fits) : Es.Main.fits(Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max), Ro.Run{Fs.Prog{st, ps}, p, i, us}, Tu.pays())}
      +acts2 = {(%er : Ms.Main.acts(St.Main.made(~memory, Fs.Prog{st, ps}), _, Ro.Run{Fs.Prog{st, ps}, p, i, us}, t, pl, s, rs, j, h, k); acts) : Ms.Main.acts(St.Main.made(~memory, Fs.Prog{st, ps}), Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max), Ro.Run{Fs.Prog{st, ps}, p, i, us}, t, pl, s, rs, j, h, k)}
      %Equal.sym(Sa.Role, r, Or.Role(~memory, ~limits, Fs.Prog{st, ps}, src, max), er) : St.Main.next(names, _, Ro.Run{Fs.Prog{st, ps}, p, i, us}, t, St.Rests.far(pl, s), Act.count(_), n, St.Role.call(_, b => Ma.Code.act(b), n, Nil{}, k))
      act.at(~memory, ~limits, laid, src, max, names, st, ps, p, i, us, fine2, built2, fits2, t, pl, s, rs, j, h, k, acts2, right, n)

# FACT: Act.law of steps.bend
def act(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, of: St.Main.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +pl: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +j: Maybe<&2, Tt.Bytes()>, +h: Ss.Here, +k: Ss.Here,
  acts: Ms.Main.acts(St.Main.made(~memory, St.Run.prog(run)), r, run, t, pl, s, rs, j, h, k), right: Th.Mines.right(run, Sa.Rows.mines(rs)), +n: Nat) -> St.Main.next(names, r, run, t, St.Rests.far(pl, s), Act.count(r), n, St.Role.call(r, b => Ma.Code.act(b), n, Nil{}, k)):
  match run of acts right:
    case Ro.Run{+q, +p, +i, +us} Tuple{_, Tuple{+er, Tuple{+fine, Tuple{+built, +fits}}}} +acts right: act.eq(~memory, ~limits, laid, src, max, names, r, q, p, i, us, er, fine, built, fits, t, pl, s, rs, j, h, k, acts, right, n)

def act.wasm() -> St.Act.law(~Tune.layout(), ~Tune.limits(), ~(r => Act.count(r))):
  +src => +max => +names => +r => +run => of => +t => +p => +s => +rs => +i => +h => +k => acts => right => +n => act(~Tune.layout(), ~Tune.limits(), La.wasm(), src, max, names, r, run, of, t, p, s, rs, i, h, k, acts, right, n)

def act.spirv() -> St.Act.law(~Stu.layout(), ~Stu.limits(), ~(r => Act.count(r))):
  +src => +max => +names => +r => +run => of => +t => +p => +s => +rs => +i => +h => +k => acts => right => +n => act(~Stu.layout(), ~Stu.limits(), La.spirv(), src, max, names, r, run, of, t, p, s, rs, i, h, k, acts, right, n)

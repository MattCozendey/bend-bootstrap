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
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../names.bend as Nm
import ../pays.bend as Py
import ../slots.bend as Sl
import ../main.bend as Ma
import ./closed.bend as Cl
import ./names_spec.bend as Ns
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./talk_held.bend as Th
import ./state.bend as Sa
import ./steps.bend as St
import ../block.bend as Bl
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Gn
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Select/impl.bend as Sel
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
import ./stubs.bend as Sbs
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../target.bend as Tt
import ./message_fields.bend as Mf
import ./main_mark.bend as Mm
import ./main_kept.bend as Ke
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./main_settled.bend as Sd
import ./main_settle.bend as Se
import ./main_act.bend as Mac
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ./main_joined.bend as Jd
import ./main_law.bend as Ml
import ./main_go.bend as Go
import ./main_room.bend as Jr
import ./main_end_spec.bend as Es
import ./turn_open.bend as To
import ./offer_right.bend as Or

# The functions of a main
# -----------------------

def Own(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +gs: Cl.Funs()) -> Data:
  Gc.Funs.in(Ma.Role.funs(b, Sl.Layout.role(y), Tu.pays(), Sl.Slots.of(y), Co.Collect.funs(Ma.Code.collect(b), y), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No())), gs)

def pays.fine() -> Mm.Pays.fine(Tu.pays()):
  ({==}, ({==}, ({==}, {==})))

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

def far.same(pl: Sa.Place, +v: Fl.Val, +f: Fl.Frame, +j: Sa.Held, +rs: List<&2, Sa.Row>) -> {St.Runs.far(pl, Sa.Now.give{v}, Con{Sa.Row{f, Some{j}}, rs}) == St.Offers.far(pl) : St.Far}:
  match pl:
    case Sa.Place{_, _, _, _, _, _}: {==}

# FACT: Join.law of steps.bend
def join(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, of: St.Main.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +pl: Sa.Place, +v: Fl.Val, +f: Fl.Frame, +j: Sa.Held, +rs: List<&2, Sa.Row>, +o: Ss.Go, +ws: T.Mem(), +h: Ss.Here,
  runs: Sa.Main.runs(r, run, pl, Sa.Now.give{v}, Con{Sa.Row{f, Some{j}}, rs}, t, o, ws, h), right: Th.Mines.right(run, Sa.Rows.mines(Con{Sa.Row{f, Some{j}}, rs})), +n: Nat) -> St.Main.next(names, r, run, t, St.Offers.far(pl), Join.count(r), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Es.Role.funs(r))):
  match run of runs right:
    case Ro.Run{+q, +p, +i, +us} Tuple{Tuple{_, +main}, Tuple{+er, Tuple{+fine, Tuple{+built, _}}}} +runs right:
      %far.same(pl, v, f, j, rs) : St.Main.next(names, r, Ro.Run{q, p, i, us}, t, _, Join.count(r), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Es.Role.funs(r)))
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

# Where the next turn starts
# --------------------------

def Opened(s: Sa.Rest, p: Sa.Place, +j: S.Bytes(), +us: List<&2, S.Bytes()>) -> Sa.Place:
  match s p:
    case Sa.Rest.asked{f} Sa.Place{t, _, _, _, _, asked}: Sa.Place{1n+t, 1n, Some{f}, j, us, asked}
    case _ _: Sa.Place{0n, 1n, None{}, j, us, Nil{}}

# s waits for no offer: with the input j of the row the next turn opens
def Opens(+s: Sa.Rest, +run: Ro.Run, +u: Ro.Talk, +p: Sa.Place, +i: Maybe<&2, Tt.Bytes()>, +rs: List<&2, Sa.Row>) -> Data:
  Hp.Ex(S.Bytes(), j => Gc.And({i == Some{j} : Maybe<&2, Tt.Bytes()>}, Gc.And({rs == Nil{} : List<&2, Sa.Row>}, Gc.And(Es.Rest.opens(s, run, p, j, Opened(s, p, j, Ms.Talk.rest(u))), Gc.And(Sa.Main.talks(u, Opened(s, p, j, Ms.Talk.rest(u))),
    St.Far.less(St.Rests.far(p, s), St.Runs.far(Opened(s, p, j, Ms.Talk.rest(u)), Sa.Now.call{Ss.Call.done{Fl.Val.nil{}}}, Nil{})))))))

def place.t(p: Sa.Place) -> Nat:
  match p:
    case Sa.Place{t, _, _, _, _, _}: t

def place.asked(p: Sa.Place) -> List<&2, S.Bytes()>:
  match p:
    case Sa.Place{_, _, _, _, _, asked}: asked

def opens.new(run: Ro.Run, u: Ro.Talk, p: Sa.Place, +i: Maybe<&2, Tt.Bytes()>, +rs: List<&2, Sa.Row>, at: Sa.Rest.is_at(Sa.Rest.new{}, run, p, rs), ov: Ms.Talk.over(u, p), tk: Ms.Rest.takes(Sa.Rest.new{}, i, p, Ms.Talk.rest(u))) -> Opens(Sa.Rest.new{}, run, u, p, i, rs):
  match run u p at ov tk:
    case Ro.Run{+q, +y, +i0, +us} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked2} Sa.Place{+t, +m, +k, +j, +vs, +asked} Tuple{+er, +ep} Tuple{+ew, +ea} Tuple{+ei, +ev}:
      +p0 = {Sa.Place{0n, 0n, None{}, i0, us, Nil{}} : Sa.Place}
      +pl = {Sa.Place{t, m, k, j, vs, asked} : Sa.Place}
      +et = {Equal.cong(Sa.Place, Nat, x => place.t(x), pl, p0, ep) : {t == 0n : Nat}}
      +en = {Equal.trans(List<&2, S.Bytes()>, asked2, asked, Nil{}, ea, Equal.cong(Sa.Place, List<&2, S.Bytes()>, x => place.asked(x), pl, p0, ep)) : {asked2 == Nil{} : List<&2, S.Bytes()>}}
      (j, (ei, (er, ((({==}, ep), ({==}, (%ev : {Sa.Place{0n, 1n, None{}, j, _, Nil{}} == Sa.Place{0n, 1n, None{}, j, vs, Nil{}} : Sa.Place}; {==}))), (({==}, (en, ew)), Inr{(et, Inl{{==}})})))))

def opens.asked(+f: Fl.Val, run: Ro.Run, u: Ro.Talk, p: Sa.Place, +i: Maybe<&2, Tt.Bytes()>, +rs: List<&2, Sa.Row>, at: Sa.Rest.is_at(Sa.Rest.asked{f}, run, p, rs), ov: Ms.Talk.over(u, p), tk: Ms.Rest.takes(Sa.Rest.asked{f}, i, p, Ms.Talk.rest(u))) -> Opens(Sa.Rest.asked{f}, run, u, p, i, rs):
  match run u p at ov tk:
    case Ro.Run{+q, +y, +i0, +us} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked2} Sa.Place{+t, +m, +k, +j, +vs, +asked} Tuple{+er, +at2} Tuple{+ew, +ea} Tuple{+a, Tuple{+ei, +ev}}:
      (a, (ei, (er, ((({==}, at2), (rest, (ev, {==}))), (({==}, (ea, ew)), Inr{({==}, Inl{{==}})})))))

# the row of the next call says no more of how far it is
def far.call(p: Sa.Place, +c: Ss.Call, +d: Ss.Call) -> {St.Runs.far(p, Sa.Now.call{c}, Nil{}) == St.Runs.far(p, Sa.Now.call{d}, Nil{}) : St.Far}:
  match p:
    case Sa.Place{_, _, _, _, _, _}: {==}

# What Rt.turn gets
# -----------------

def steers.free(k: Ss.Here, h: Sa.Free.at(k)) -> Hp.Ex(Nat, d => Hp.Ex(Nat, o => Gc.And(Gc.And(Sa.Low.at(k, Ma.Dist.at(), d), Sa.Low.at(k, Ma.Most.at(), o)), Gc.And(Sa.Small(d), Gc.Le(o, Ma.Offer.words()))))):
  match k h:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{+d, Tuple{+c, Tuple{+o, Tuple{Tuple{+ed, Tuple{_, +eo}}, Tuple{+sd, Tuple{_, +lo}}}}}}: (d, (o, ((ed, eo), (sd, lo))))

def Steered(+k: Ss.Here) -> Data:
  Hp.Ex(Nat, d => Hp.Ex(Nat, o => Gc.And(Gc.And(Sa.Low.at(k, Ma.Dist.at(), d), Sa.Low.at(k, Ma.Most.at(), o)), Gc.And(Sa.Small(d), Gc.Le(o, Ma.Offer.words())))))

def steers.of(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +u: Ro.Talk, k: Ss.Here, h: Steered(k), sls: Ms.Main.slots(Sa.Role{x, gs, b, sl, cs, q}, Nil{}, u, k)) -> Es.Main.steers(Sa.Role{x, gs, b, sl, cs, q}, u, k):
  match k h sls:
    case Ss.Here{+m, +r, +g, +new, +old} h sls: (h, sls)

def list.held(k: Ss.Here, +j: S.Bytes(), at: Ms.Input.at(Some{j}, k), fl: Sa.Bottom.at(k)) -> Ss.Here.all(k, Re.Pair.trees(Re.Tree.of(Fs.Bytes.val(j)), Re.Frames.tree(Nil{})), [Nt.Mem.get(Mr.Here.mem(k), Ma.Word.at()), Ts.Turn.frame()]):
  match k at fl:
    case Ss.Here{+m, +r, +g, +new, +old} at fl: (at, (fl, Unit{}))

def opened(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +u: Ro.Talk, +s: Sa.Rest, +j: S.Bytes(), +k: Ss.Here, +zero: {Sa.Rest.number(s) == 0n : Nat}, fine: Sa.Rest.fine(b, s, Nil{}), next: Sa.Next.holds(k, Sa.Rest.tree(b, s, Nil{})), live: Ss.Here.live(x, k), room: Ss.Here.room(k, 3n),
  at: Ms.Input.at(Some{j}, k), fl: Sa.Floor.at(k), st: Steered(k), sls: Ms.Main.slots(Sa.Role{x, gs, b, sl, cs, q}, Nil{}, u, k), rest: Sa.Low.at(k, Ma.Rest.at(), Sa.Rest.number(s))) -> Es.Main.opens(Sa.Role{x, gs, b, sl, cs, q}, u, s, j, Nt.Mem.get(Mr.Here.mem(k), Ma.Word.at()), k):
  (bottom, spans) = fl
  (fine, (next, (((live, Go.room.less(k, room)), list.held(k, j, at, bottom)), (steers.of(x, gs, b, sl, cs, q, u, k, st, sls), ((%zero : Sa.Low.at(k, Ma.Rest.at(), _); rest), spans)))))

# How the turn goes
# -----------------

def turn.next(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +a: St.Far, +p: Sa.Place, +far: St.Far.less(a, St.Runs.far(p, Sa.Now.call{Ss.Call.done{Fl.Val.nil{}}}, Nil{})), +big: Nat, +n: Nat, +m: Nat, +fu: St.Fuel(big, n, m), +e: Nt.Res, g: Es.Turn.goes(Sa.Role{x, gs, b, sl, cs, q}, run, u, p, m, e)) -> St.Main.next(names, Sa.Role{x, gs, b, sl, cs, q}, run, u, a, big, n, e):
  match g:
    case Inl{+no}: Inl{Inr{Inl{Inr{Inl{no}}}}}
    case Inr{Tuple{+c, Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{+ee, +runs}}}}}}:
      Inr{Inl{(p, (Sa.Now.call{c}, (Nil{}, (o, (ws, (h, (m, (ee, (fu, ((%far.call(p, Ss.Call.done{Fl.Val.nil{}}, c) : St.Far.less(a, _); far), (runs, Unit{})))))))))))}}

def few(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +u: Ro.Talk, +a: St.Far, +big: Nat, +n: Nat, +e: Nt.Res, em: {e == Nt.Res.more{} : Nt.Res}, lt: Gc.Lt(n, big)) -> St.Main.next(names, r, run, u, a, big, n, e):
  Inl{Inl{Inr{(em, lt)}}}

def fuel.over(+big: Nat, +some: Gc.Le(2n, big), +n: Nat, +m: Nat, +e: {n == 1n+m : Nat}) -> St.Fuel(big, n, m):
  %Equal.sym(Nat, n, 1n+m, e) : St.Fuel(big, _, m)
  (K.lt.next(m), L.lin([big, m], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{2n}, L.V{0n}}], (some, Unit{}), {==}))

# with one step Fun.act is at its end, or it is where it is with two
def one.of(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +a: St.Far, +p: Sa.Place, +far: St.Far.less(a, St.Runs.far(p, Sa.Now.call{Ss.Call.done{Fl.Val.nil{}}}, Nil{})), +big: Nat, +some: Gc.Le(2n, big), +e1: Nt.Res, +e2: Nt.Res, c: Gc.Alt({e1 == Nt.Res.more{} : Nt.Res}, {e2 == e1 : Nt.Res}), g: Es.Turn.goes(Sa.Role{x, gs, b, sl, cs, q}, run, u, p, 0n, e2)) ->
  St.Main.next(names, Sa.Role{x, gs, b, sl, cs, q}, run, u, a, big, 1n, e1):
  match c:
    case Inl{em}: few(names, Sa.Role{x, gs, b, sl, cs, q}, run, u, a, big, 1n, e1, em, K.le.lt(1n, big, some))
    case Inr{+w}: turn.next(names, x, gs, b, sl, cs, q, run, u, a, p, far, big, 1n, 0n, fuel.over(big, some, 1n, 0n, {==}), e1, (%w : Es.Turn.goes(Sa.Role{x, gs, b, sl, cs, q}, run, u, p, 0n, _); g))

# with 1 + n steps Fun.act is Rt.turn with n, on the word of the input
def act.turns(x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, sl: Sl.Slots, k: Ss.Here, +name: Mg.Name(gs, Ma.Fun.act(b)), in: Mr.Slots.fine(x, sl), live: Ss.Here.live(x, k), rest: Sa.Low.at(k, Ma.Rest.at(), 0n), +m: Nat) ->
  Gc.And({Gc.Fn.run(1n+m, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) == Gc.Fn.run(m, Nt.Fn.rt{Rt.Rt.turn()}, [Nt.Mem.get(Mr.Here.mem(k), 27n)], Ss.Here.state(k), gs) : Nt.Res}, {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) == Nt.Res.more{} : Nt.Res}):
  match x sl k in live rest:
    case Ss.Fix{+y, +l, +max, +ds, +ps} Sl.Slots{+a, +c} Ss.Here{+o, +r, +g, +new, +old} +in +live +e: Mac.act.turn(y, l, max, a, c, o, r, g, new, old, in, Sh.live.out(y, l, max, ds, ps, o, r, g, new, old, live), b, gs, name, e, m)

# LEMMA: Act.law when no offer waits
def turned(n: Nat, +names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +p1: Sa.Place, +j: S.Bytes(), +k: Ss.Here, +far: St.Far.less(St.Rests.far(p, s), St.Runs.far(p1, Sa.Now.call{Ss.Call.done{Fl.Val.nil{}}}, Nil{})), +big: Nat, +some: Gc.Le(2n, big),
  +name: Mg.Name(gs, Ma.Fun.act(b)), +in: Mr.Slots.fine(x, sl), +live: Ss.Here.live(x, k), +rest0: Sa.Low.at(k, Ma.Rest.at(), 0n), +fits: Es.Main.fits(Sa.Role{x, gs, b, sl, cs, q}, run, Tu.pays()), +opens: Es.Rest.opens(s, run, p, j, p1), +talks: Sa.Main.talks(u, p1), +main: Es.Main.opens(Sa.Role{x, gs, b, sl, cs, q}, u, s, j, Nt.Mem.get(Mr.Here.mem(k), 27n), k)) ->
  St.Main.next(names, Sa.Role{x, gs, b, sl, cs, q}, run, u, St.Rests.far(p, s), big, n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)):
  match n:
    case 0n: few(names, Sa.Role{x, gs, b, sl, cs, q}, run, u, St.Rests.far(p, s), big, 0n, Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), L.snd({Gc.Fn.run(1n+0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) == Gc.Fn.run(0n, Nt.Fn.rt{Rt.Rt.turn()}, [Nt.Mem.get(Mr.Here.mem(k), 27n)], Ss.Here.state(k), gs) : Nt.Res}, {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) == Nt.Res.more{} : Nt.Res}, act.turns(x, gs, b, sl, k, name, in, live, rest0, 0n)), K.le.lt(0n, big, K.le.trans(1n, 2n, big, {==}, some)))
    case 1n: one.of(names, x, gs, b, sl, cs, q, run, u, St.Rests.far(p, s), p1, far, big, some, Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), Gc.Fn.run(2n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), Go.again(Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), (%Equal.sym(Nt.Res, Gc.Fn.run(2n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), Gc.Fn.run(1n, Nt.Fn.rt{Rt.Rt.turn()}, [Nt.Mem.get(Mr.Here.mem(k), 27n)], Ss.Here.state(k), gs), L.fst({Gc.Fn.run(1n+1n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) == Gc.Fn.run(1n, Nt.Fn.rt{Rt.Rt.turn()}, [Nt.Mem.get(Mr.Here.mem(k), 27n)], Ss.Here.state(k), gs) : Nt.Res}, {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) == Nt.Res.more{} : Nt.Res}, act.turns(x, gs, b, sl, k, name, in, live, rest0, 1n))) : Es.Turn.goes(Sa.Role{x, gs, b, sl, cs, q}, run, u, p1, 0n, _); To.turn.goes(s, Sa.Role{x, gs, b, sl, cs, q}, run, Tu.pays(), fits, u, p, p1, j, opens, talks, Nt.Mem.get(Mr.Here.mem(k), 27n), k, main, 0n)))
    case 2n+(+m): turn.next(names, x, gs, b, sl, cs, q, run, u, St.Rests.far(p, s), p1, far, big, 2n+m, m, Ml.fuel.two(big, some, m), Gc.Fn.run(2n+m, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), (%Equal.sym(Nt.Res, Gc.Fn.run(2n+m, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), Gc.Fn.run(1n+m, Nt.Fn.rt{Rt.Rt.turn()}, [Nt.Mem.get(Mr.Here.mem(k), 27n)], Ss.Here.state(k), gs), L.fst({Gc.Fn.run(1n+1n+m, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) == Gc.Fn.run(1n+m, Nt.Fn.rt{Rt.Rt.turn()}, [Nt.Mem.get(Mr.Here.mem(k), 27n)], Ss.Here.state(k), gs) : Nt.Res}, {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) == Nt.Res.more{} : Nt.Res}, act.turns(x, gs, b, sl, k, name, in, live, rest0, 1n+m))) : Es.Turn.goes(Sa.Role{x, gs, b, sl, cs, q}, run, u, p1, m, _); To.turn.goes(s, Sa.Role{x, gs, b, sl, cs, q}, run, Tu.pays(), fits, u, p, p1, j, opens, talks, Nt.Mem.get(Mr.Here.mem(k), 27n), k, main, m)))

def Act.big(+sl: Sl.Slots) -> Nat:
  4n+Sl.Slots.most(sl)

def rests.one(pl: Sa.Place, +c: Ss.Call) -> {Ml.At.far(pl, 1n) == St.Rests.far(pl, Sa.Rest.offered{c}) : St.Far}:
  match pl:
    case Sa.Place{_, _, _, _, _, _}: {==}

def rests.two(pl: Sa.Place, +v: Fl.Val) -> {Ml.At.far(pl, 1n) == St.Rests.far(pl, Sa.Rest.waits{v}) : St.Far}:
  match pl:
    case Sa.Place{_, _, _, _, _, _}: {==}

def talks.offered(u: Ro.Talk, pl: Sa.Place, +i: Maybe<&2, Tt.Bytes()>, +c: Ss.Call, ov: Ms.Talk.over(u, pl), tk: Ms.Rest.takes(Sa.Rest.offered{c}, i, pl, Ms.Talk.rest(u))) -> Sa.Main.talks(u, pl):
  match u pl ov tk:
    case Ro.Talk{_, _, _, +wait, _, _, +rest, +asked2} Sa.Place{_, _, _, _, +us, +asked} Tuple{+ew, +ea} Tuple{_, +ev}: (Equal.sym(List<&2, S.Bytes()>, us, rest, ev), (ea, ew))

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
    case Tuple{+still, Tuple{Tuple{+ov, +tk}, Tuple{_, +room}}}: Go.offered(n, names, x, gs, b, Tu.pays(), pays.fine(), sl, cs, q, run, u, pl, c, rs, i, k, links, fix, in, same, free, Act.big(sl), {==}, still, talks.offered(u, pl, i, c, ov, tk), room, right)

# no offer waits: what Main.acts has, in the words of Rt.turn
def turn.parts(+n: Nat, +names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +u: Ro.Talk, +pl: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +i: Maybe<&2, Tt.Bytes()>, +k: Ss.Here, +big: Nat, +some: Gc.Le(2n, big), +name: Mg.Name(gs, Ma.Fun.act(b)), +in: Mr.Slots.fine(x, sl), +zero: {Sa.Rest.number(s) == 0n : Nat}, +fits: Es.Main.fits(Sa.Role{x, gs, b, sl, cs, q}, run, Tu.pays()), +std: Steered(k),
  +at: Sa.Rest.is_at(s, run, pl, rs), +fine: Sa.Rest.fine(b, s, rs), +rows: Sa.Rows.fine(cs, run, rs), +sls: Ms.Main.slots(Sa.Role{x, gs, b, sl, cs, q}, rs, u, k), +rest: Sa.Low.at(k, Ma.Rest.at(), Sa.Rest.number(s)), +input: Ms.Input.at(i, k), +live: Ss.Here.live(x, k), +room: Ss.Here.room(k, 3n), +next: Sa.Next.holds(k, Sa.Rest.tree(b, s, rs)), +fl: Sa.Floor.at(k), o: Opens(s, run, u, pl, i, rs)) ->
  St.Main.next(names, Sa.Role{x, gs, b, sl, cs, q}, run, u, St.Rests.far(pl, s), big, n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)):
  match o:
    case Tuple{+j, Tuple{+ei, Tuple{+er, Tuple{+op, Tuple{+tk, +far}}}}}:
      +fine1 = {(%er : Sa.Rest.fine(b, s, _); fine) : Sa.Rest.fine(b, s, Nil{})}
      +sls1 = {(%er : Ms.Main.slots(Sa.Role{x, gs, b, sl, cs, q}, _, u, k); sls) : Ms.Main.slots(Sa.Role{x, gs, b, sl, cs, q}, Nil{}, u, k)}
      +next1 = {(%er : Sa.Next.holds(k, Sa.Rest.tree(b, s, _)); next) : Sa.Next.holds(k, Sa.Rest.tree(b, s, Nil{}))}
      +in1 = {(%ei : Ms.Input.at(_, k); input) : Ms.Input.at(Some{j}, k)}
      turned(n, names, x, gs, b, sl, cs, q, run, u, pl, s, Opened(s, pl, j, Ms.Talk.rest(u)), j, k, far, big, some, name, in, live, (%zero : Sa.Low.at(k, Ma.Rest.at(), _); rest), fits, op, tk,
        opened(x, gs, b, sl, cs, q, u, s, j, k, zero, fine1, next1, live, room, in1, fl, std, sls1, rest))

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
    case Sa.Rest.new{} Tuple{Tuple{+ov, Tuple{+tk, _}}, Tuple{Tuple{+at, Tuple{+fine, +rows}}, Tuple{Tuple{+sls, Tuple{Tuple{+ed, +eo}, Tuple{+rest, +input}}}, Tuple{+live, Tuple{+room, Tuple{+next, +fl}}}}}} _:
      turn.parts(n, names, x, gs, b, sl, cs, q, run, u, pl, Sa.Rest.new{}, rs, i, k, Act.big(sl), {==}, act.of(b, gs, links), in, {==}, fits, (Py.Pays.work(Tu.pays()), (Py.Pays.least(Tu.pays()), ((ed, eo), ({==}, {==})))), at, fine, rows, sls, rest, input, live, room, next, fl, opens.new(run, u, pl, i, rs, at, ov, tk))
    case Sa.Rest.asked{+f} Tuple{Tuple{+ov, Tuple{+tk, _}}, Tuple{Tuple{+at, Tuple{+fine, +rows}}, Tuple{Tuple{+sls, Tuple{Tuple{_, +free}, Tuple{+rest, +input}}}, Tuple{+live, Tuple{+room, Tuple{+next, +fl}}}}}} _:
      turn.parts(n, names, x, gs, b, sl, cs, q, run, u, pl, Sa.Rest.asked{f}, rs, i, k, Act.big(sl), {==}, act.of(b, gs, links), in, {==}, fits, steers.free(k, free), at, fine, rows, sls, rest, input, live, room, next, fl, opens.asked(f, run, u, pl, i, rs, at, ov, tk))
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

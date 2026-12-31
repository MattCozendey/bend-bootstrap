# roles: a step of a helper for one list of calls
# ===============================================
#
# From the state for the talk t and a right row to the end of the step, for one list ws of calls for the new talk u: Enter, the row, and the
# chain of work_chain.bend. The laws of steps.bend are premises.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_more.bend as Mo
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/run_input.bend as Ri
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../target.bend as T
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ../names.bend as Nm
import ../worker.bend as Wo
import ./slots_number.bend as Nu
import ./talk_held.bend as Th
import ./role_fine.bend as Rf
import ./never.bend as Nv
import ./state.bend as Sa
import ./steps.bend as Sp
import ./go_spec.bend as Gs
import ./main_row_spec.bend as Ms
import ./work_row_spec.bend as Ws
import ./main_end_spec.bend as Me
import ./queue_calls.bend as Qa
import ./work_near.bend as Ne
import ./work_chain.bend as Ch
import ./work_real.bend as Re
import ./work_lists.bend as Li
import ./work_pull.bend as Pu
import ./work_mix.bend as Mi

# The role
# --------

# the cuts and the blocks of the helper of q
def Parts(~limits: Cfg.Limits, +q: Fs.Prog, +r: Sa.Role) -> Data:
  Gc.And({Sa.Role.cuts(r) == Nv.Prog.cuts(q) : List<&2, Cu.Cut>}, {Ch.Role.bs(r) == Re.Bs(~limits, q) : List<&2, Fl.Block>})

def role.own(~memory: Rt.Layout, ~limits: Cfg.Limits, q: Fs.Prog, +src: Rup.Source, +max: Nat) -> Parts(~limits, q, Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)):
  match q:
    case Fs.Prog{+st, +ps}: ({==}, {==})

def role.parts(~memory: Rt.Layout, ~limits: Cfg.Limits, +q: Fs.Prog, +src: Rup.Source, +max: Nat, +r: Sa.Role, +e: {r == Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max) : Sa.Role}) -> Parts(~limits, q, r):
  %Equal.sym(Sa.Role, r, Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max), e) : Parts(~limits, q, _)
  role.own(~memory, ~limits, q, src, max)

# o is one of the wrong calls of Works.wrong
def Bad(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +o: Pa.Offer) -> Data:
  Gc.Alt(Sa.Job.wrong(cs, bs, o), Gc.Alt(Sa.Job.loose(cs, bs, o), Sa.Offer.mixed(o)))

def Wrongs(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Li.Tab()) -> Data:
  Hp.Ex(U32, k => Hp.Ex(Pa.Offer, o => Gc.And({Li.Get(us, k) == Some{o} : Maybe<&2, Pa.Offer>}, Bad(cs, bs, o))))

def wrong.open(r: Sa.Role, +us: Li.Tab(), h: Sa.Works.wrong(r, us)) -> Wrongs(Sa.Role.cuts(r), Ch.Role.bs(r), us):
  match r h:
    case Sa.Role{_, _, _, _, _, _} h1: h1

def wrong.shut(r: Sa.Role, +us: Li.Tab(), h: Wrongs(Sa.Role.cuts(r), Ch.Role.bs(r), us)) -> Sa.Works.wrong(r, us):
  match r h:
    case Sa.Role{_, _, _, _, _, _} h1: h1

# a call that the run has itself is not bad
def own.fine(~limits: Cfg.Limits, nv: Nv.Never(~limits), kd: Sp.Kinds.law(~limits), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Nv.Bs(), +good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs}), +o: Pa.Offer, h: Li.Own(Ro.Run{q, p, i, rs}, o), +b: Bad(Nv.Prog.cuts(q), Re.Bs(~limits, q), o)) -> Empty:
  (+u, s) = h
  Re.fine(~limits, nv, kd, q, p, i, rs, good, o, K.p2.fst(Nv.Real(q, i, rs, o), Sa.Offer.same(u, o), Re.stands.real(q, p, i, rs, u, o, s)), b)

def back.with(~limits: Cfg.Limits, nv: Nv.Never(~limits), kd: Sp.Kinds.law(~limits), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Nv.Bs(), +good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs}), +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +ec: {cs == Nv.Prog.cuts(q) : List<&2, Cu.Cut>}, +eb: {bs == Re.Bs(~limits, q) : List<&2, Fl.Block>}, +ws: Li.Tab(), +k: U32, +o: Pa.Offer, +b: Bad(cs, bs, o), h: Li.Got(Ro.Run{q, p, i, rs}, Some{o}, Li.Get(ws, k))) -> Wrongs(cs, bs, ws):
  match h:
    case Inl{+e}: (k, (o, (e, b)))
    case Inr{own}: Empty.absurd(Wrongs(cs, bs, ws), own.fine(~limits, nv, kd, q, p, i, rs, good, o, own, (%ec : Bad(_, Re.Bs(~limits, q), o); %eb : Bad(cs, _, o); b)))

def back.open(~limits: Cfg.Limits, nv: Nv.Never(~limits), kd: Sp.Kinds.law(~limits), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Nv.Bs(), +good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs}), +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, pa: Gc.And({cs == Nv.Prog.cuts(q) : List<&2, Cu.Cut>}, {bs == Re.Bs(~limits, q) : List<&2, Fl.Block>}), +us: Li.Tab(), +ws: Li.Tab(), +f: Li.From(Ro.Run{q, p, i, rs}, us, ws), h: Wrongs(cs, bs, us)) -> Wrongs(cs, bs, ws):
  match pa h:
    case Tuple{+ec, +eb} Tuple{+k, Tuple{+o, Tuple{+e, +b}}}:
      back.with(~limits, nv, kd, q, p, i, rs, good, cs, bs, ec, eb, ws, k, o, b, (%e : Li.Got(Ro.Run{q, p, i, rs}, _, Li.Get(ws, k)); Li.from.at(Ro.Run{q, p, i, rs}, us, ws, k, f)))

# FACT: when one of us is wrong, one of ws is
def wrong.back(~memory: Rt.Layout, ~limits: Cfg.Limits, nv: Nv.Never(~limits), kd: Sp.Kinds.law(~limits), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +us: Li.Tab(), +ws: Li.Tab(), +f: Li.From(run, us, ws), h: Sa.Works.wrong(r, us)) -> Sa.Works.wrong(r, ws):
  match run of f:
    case Ro.Run{+q, +p, +i, +rs} Tuple{Tuple{+good, _}, Tuple{+e, _}} +f1:
      wrong.shut(r, ws, back.open(~limits, nv, kd, q, p, i, rs, good, Sa.Role.cuts(r), Ch.Role.bs(r), role.parts(~memory, ~limits, q, src, max, r, e), us, ws, f1, wrong.open(r, us, h)))

# Before the step
# ---------------

# Work.state, as data
def State(+y: Rt.Layout, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +st: Nt.State) -> Data:
  Gc.Alt(Sa.Role.starts(y, Ss.Fix.max(Sa.Role.fix(r)), False{}, run, t, st), Gc.And(Sa.Work.talk(t), Gc.And(Sa.Works.stand(run, Sa.Talk.work(t)), Sa.Work.all(Sa.Works.likes(Sa.Talk.work(t)), r, t, st))))

def state.data(+y: Rt.Layout, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +st: Nt.State, h: Sa.Work.state(y, r, run, t, st)) -> State(y, r, run, t, st):
  match h:
    case Inl{a}: Inl{a}
    case Inr{Tuple{a, Tuple{b, c}}}: Inr{(a, (b, c))}

def first.work(run: Ro.Run, +t: Ro.Talk, h: Sa.Talk.first(run, False{}, t)) -> {Sa.Talk.work(t) == Nil{} : Li.Tab()}:
  match run h:
    case Ro.Run{_, _, _, +rs} +e: Equal.cong(Ro.Talk, Li.Tab(), x => Sa.Talk.work(x), t, Ro.Talk.new(False{}, rs), e)

def starts.work(+y: Rt.Layout, +max: Nat, +run: Ro.Run, +t: Ro.Talk, +st: Nt.State, h: Sa.Role.starts(y, max, False{}, run, t, st)) -> {Sa.Talk.work(t) == Nil{} : Li.Tab()}:
  (a, _) = h
  first.work(run, t, a)

def state.stand(+y: Rt.Layout, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +st: Nt.State, h: State(y, r, run, t, st)) -> Sa.Works.stand(run, Sa.Talk.work(t)):
  match h:
    case Inl{a}: (%Equal.sym(Li.Tab(), Sa.Talk.work(t), Nil{}, starts.work(y, Ss.Fix.max(Sa.Role.fix(r)), run, t, st, a)) : Sa.Works.stand(run, _); Unit{})
    case Inr{Tuple{_, Tuple{b, _}}}: b

def nil.same(us: Li.Tab(), h: Sa.Works.same(Nil{}, us)) -> {us == Nil{} : Li.Tab()}:
  match us h:
    case Nil{} _: {==}
    case Con{+x, +more} h1: Empty.absurd({Con{x, more} == Nil{} : Li.Tab()}, h1)

def before.if(~memory: Rt.Layout, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +us: Li.Tab(), +st: Nt.State, +a: Sa.Work.talk(t), h: Gc.Alt(Sa.Works.wrong(r, us), Sa.Work.is_at(r, t, st, us))) -> Gc.Alt(Sa.Works.wrong(r, us), Sp.Work.before(~memory, r, run, t, us, st)):
  match h:
    case Inl{b}: Inl{b}
    case Inr{b}: Inr{Inr{(a, b)}}

# FACT: the state before the step, for each list for the old talk
def before(~memory: Rt.Layout, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +us: Li.Tab(), +st: Nt.State, +same: Sa.Works.same(Sa.Talk.work(t), us), h: State(memory, r, run, t, st)) -> Gc.Alt(Sa.Works.wrong(r, us), Sp.Work.before(~memory, r, run, t, us, st)):
  match h:
    case Inl{+a}: Inr{Inl{(a, nil.same(us, (%starts.work(memory, Ss.Fix.max(Sa.Role.fix(r)), run, t, st, a) : Sa.Works.same(_, us); same)))}}
    case Inr{Tuple{+a, Tuple{_, c}}}: before.if(~memory, r, run, t, us, st, a, Li.all.at(Sa.Works.likes(Sa.Talk.work(t)), us, r, t, st, Li.likes.in(Sa.Talk.work(t), us, same), c))

# How the step ends
# -----------------

def Stopped(+w: Nt.Turn) -> Data:
  Gc.Alt({w == Nt.Turn.memory{} : Nt.Turn}, Gc.Alt({w == Nt.Turn.none{} : Nt.Turn}, {w == Nt.Turn.trap{} : Nt.Turn}))

def status.stops(+e: Nt.Res, h: Sp.Gives.up(e)) -> Stopped(Ri.Status(e)):
  match h:
    case Inl{Tuple{+z, +q}}: (%Equal.sym(Nt.Res, e, Nt.Res.ret{Nt.Status.memory(), z}, q) : Stopped(Ri.Status(_)); Inl{{==}})
    case Inr{Inl{Tuple{+z, +q}}}: (%Equal.sym(Nt.Res, e, Nt.Res.ret{Nt.Status.none(), z}, q) : Stopped(Ri.Status(_)); Inr{Inl{{==}}})
    case Inr{Inr{+q}}: (%Equal.sym(Nt.Res, e, Nt.Res.trap{}, q) : Stopped(Ri.Status(_)); Inr{Inr{{==}}})

# with y known, f steps are fewer than n
def Late(y: Maybe<&2, Nat>, +f: Nat, +n: Nat) -> Data:
  match y:
    case None{}: Unit
    case Some{_}: Gc.Lt(f, n)

def late(y: Maybe<&2, Nat>, +f: Nat, +n: Nat, +h: Gc.Lt(f, n)) -> Late(y, f, n):
  match y:
    case None{}: Unit{}
    case Some{_}: h

# WHAT THE TURN w IS, for the calls ws of the talk u: one of them is wrong, or the helper gave up, or it had too few steps, or it says its message
def Shown(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +u: Ro.Talk, +ws: Li.Tab(), +y: Maybe<&2, Nat>, +f: Nat, +most: Nat, +w: Nt.Turn) -> Data:
  Gc.Alt(Sa.Works.wrong(r, ws), Gc.Alt(Stopped(w), Gc.Alt(Gc.And({w == Nt.Turn.more{} : Nt.Turn}, Late(y, f, most)), Hp.Ex(Nt.Res, e => Gc.And({w == Ri.Status(e) : Nt.Turn}, Ch.Told(names, prog, r, u, ws, e))))))

# the place from which each chain starts: no more calls wait than there are tickets with a slot
def Start() -> Sp.Near:
  Sp.Near{1n+Nu.Room(), 0n, 0n}

def Chain(y: Maybe<&2, Nat>, +b: Nat) -> Nat:
  match y:
    case None{}: 0n
    case Some{+y}: Ne.Most(y, b, Start())

# more than the steps that a step needs
def Whole(+enter: Nat, +row: Nat, +chain: Nat) -> Nat:
  Nat.add(enter, Nat.add(row, chain))

def left.start(+y: Nat, +n: Nat, k: Nat, +hn: Gc.Le(n, Nu.Room()), +hk: Gc.Le(k, 1n)) -> Gc.Le(Ne.Left(y, Sp.Near{Nat.add(k, n), Nat.sub(1n, k), 0n}), Ne.Left(y, Start())):
  match k hk:
    case 0n _:
      +m = {Ne.mul.up(n, 1n+Nu.Room(), 3n+y, K.le.succ(n, Nu.Room(), hn)) : Gc.Le(Nat.mul(n, 3n+y), Nat.mul(1n+Nu.Room(), 3n+y))}
      L.lin([Nat.mul(n, 3n+y), Nat.mul(1n+Nu.Room(), 3n+y), Nat.sub(y, 0n)], L.P{L.V{0n}, L.C{1n}}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}, [L.F{L.V{0n}, L.V{1n}}], (m, Unit{}), {==})
    case 1n _:
      +m = {Ne.mul.up(1n+n, 1n+Nu.Room(), 3n+y, hn) : Gc.Le(Nat.mul(1n+n, 3n+y), Nat.mul(1n+Nu.Room(), 3n+y))}
      L.lin([Nat.mul(1n+n, 3n+y), Nat.mul(1n+Nu.Room(), 3n+y), Nat.sub(y, 0n)], L.P{L.V{0n}, L.P{L.C{2n}, L.V{2n}}}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}, [L.F{L.V{0n}, L.V{1n}}], (m, Unit{}), {==})
    case 2n+(+j) h: K.ff(Gc.Le(Ne.Left(y, Sp.Near{Nat.add(2n+j, n), 0n, 0n}), Ne.Left(y, Start())), h)

def short.start(y: Maybe<&2, Nat>, +b: Nat, +n: Nat, +k: Nat, +m: Nat, +hn: Gc.Le(n, Nu.Room()), +hk: Gc.Le(k, 1n), h: Ch.Short(y, b, Sp.Near{Nat.add(k, n), Nat.sub(1n, k), 0n}, m)) -> Late(y, m, Chain(y, b)):
  match y h:
    case None{} _: Unit{}
    case Some{+y} +h1: K.lt.le.lt(m, Ne.Most(y, b, Sp.Near{Nat.add(k, n), Nat.sub(1n, k), 0n}), Ne.Most(y, b, Start()), h1, Ne.mul.up(1n+Ne.Left(y, Sp.Near{Nat.add(k, n), Nat.sub(1n, k), 0n}), 1n+Ne.Left(y, Start()), b, left.start(y, n, k, hn, hk)))

# the end of the chain, without the place where it began
def Ended(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +u: Ro.Talk, +ws: Li.Tab(), +y: Maybe<&2, Nat>, +b: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Sa.Works.wrong(r, ws), Gc.Alt(Gc.And({e == Nt.Res.more{} : Nt.Res}, Late(y, n, Chain(y, b))), Gc.Alt(Sp.Gives.up(e), Ch.Told(names, prog, r, u, ws, e))))

def ended.of(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +u: Ro.Talk, +ws: Li.Tab(), +y: Maybe<&2, Nat>, +b: Nat, +q: Nat, +k: Nat, +n: Nat, +e: Nt.Res, +hq: Gc.Le(q, Nu.Room()), +hk: Gc.Le(k, 1n), h: Ch.Ends(names, prog, r, u, ws, y, b, Sp.Near{Nat.add(k, q), Nat.sub(1n, k), 0n}, n, e)) -> Ended(names, prog, r, u, ws, y, b, n, e):
  match h:
    case Inl{a}: Inl{a}
    case Inr{Inl{Tuple{em, s}}}: Inr{Inl{(em, short.start(y, b, q, k, n, hq, hk, s))}}
    case Inr{Inr{a}}: Inr{Inr{a}}

# After the row
# -------------

# the call that runs is the same one in both lists
def Kept(js: List<&2, Th.Call>, +us: Li.Tab(), +ws: Li.Tab()) -> Data:
  match js:
    case Nil{}: Unit
    case Con{Th.Call{+k, _}, _}: {Li.Get(us, k) == Li.Get(ws, k) : Maybe<&2, Pa.Offer>}

def jobs.to(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Li.Tab(), +ws: Li.Tab(), +k: U32, +d: Ss.Call, +e: {Li.Get(us, k) == Li.Get(ws, k) : Maybe<&2, Pa.Offer>}, h: Hp.Ex(Nat, n => Sa.Jobs.at(cs, bs, us, k, n, d))) -> Hp.Ex(Nat, n => Sa.Jobs.at(cs, bs, ws, k, n, d)):
  (+n, (+o, (+q, more))) = h
  (n, (o, ((%e : {_ == Some{o} : Maybe<&2, Pa.Offer>}; q), more)))

def fine.to(js: List<&2, Th.Call>, c: Sa.Stop, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Li.Tab(), +ws: Li.Tab(), k: Kept(js, us, ws), h: Sa.Stop.fine(js, c, cs, bs, us)) -> Sa.Stop.fine(js, c, cs, bs, ws):
  match js c k h:
    case Nil{} Sa.Stop.none{} _ _: Unit{}
    case Nil{} Sa.Stop.next{} _ _: Unit{}
    case Nil{} Sa.Stop.refused{} _ h1: h1
    case Nil{} Sa.Stop.at{_} _ h1: h1
    case Con{+x, Nil{}} Sa.Stop.refused{} _ _: Unit{}
    case Con{Th.Call{+t, +o}, Nil{}} Sa.Stop.at{+d} +e Tuple{a, b}: (jobs.to(cs, bs, us, ws, t, d, e, a), b)
    case Con{Th.Call{+t, +o}, Nil{}} Sa.Stop.none{} _ h1: h1
    case Con{Th.Call{+t, +o}, Nil{}} Sa.Stop.next{} _ h1: h1
    case Con{Th.Call{+t, +o}, Con{+y, +more}} Sa.Stop.none{} _ h1: h1
    case Con{Th.Call{+t, +o}, Con{+y, +more}} Sa.Stop.next{} _ h1: h1
    case Con{Th.Call{+t, +o}, Con{+y, +more}} Sa.Stop.refused{} _ h1: h1
    case Con{Th.Call{+t, +o}, Con{+y, +more}} Sa.Stop.at{_} _ h1: h1

# FACT: what goes on after the row, for the list ws
def goes.to(r: Sa.Role, +u: Ro.Talk, +us: Li.Tab(), +ws: Li.Tab(), +js: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +h: Ss.Here, +k: Ss.Here, +e: Kept(js, us, ws), g: Ws.Work.goes(r, u, us, js, c, qs, h, k)) -> Ws.Work.goes(r, u, ws, js, c, qs, h, k):
  match r g:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} Tuple{Tuple{a, Tuple{sl, f}}, more}: ((a, (sl, fine.to(js, c, cs, Ss.Fix.bs(x), us, ws, e, f))), more)

def goes.slots(r: Sa.Role, +u: Ro.Talk, +us: Li.Tab(), +js: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +h: Ss.Here, +k: Ss.Here, g: Ws.Work.goes(r, u, us, js, c, qs, h, k)) -> Ws.Work.slots(r, u, js, qs, k):
  match r g:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} Tuple{Tuple{_, Tuple{sl, _}}, _}: sl

def seen.of(t: Ro.Talk, +cs: List<&2, Cu.Cut>, +js: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +qs: Th.Nexts(), +ss: Th.Seens(), +m: List<&2, Nt.Wd>, h: Th.Worker.has(t, cs, js, ds, qs, ss, m)) -> Th.Calls.seen(js, Sa.Talk.work(t)):
  match t h:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{a, _}, _}}}}: a

# what the slots say of the calls
def Known(+t: Ro.Talk, +js: List<&2, Th.Call>, +qs: Th.Nexts()) -> Data:
  Gc.And(Th.Calls.seen(js, Sa.Talk.work(t)), Gc.Le(List.length(&2, Th.Next, qs), Nu.Room()))

def known.has(+t: Ro.Talk, +cs: List<&2, Cu.Cut>, +js: List<&2, Th.Call>, +qs: Th.Nexts(), +ss: Th.Seens(), +m: List<&2, Nt.Wd>, +h: Th.Worker.has(t, cs, js, Nil{}, qs, ss, m)) -> Known(t, js, qs):
  (seen.of(t, cs, js, Nil{}, qs, ss, m, h), Qa.queue.few(t, cs, js, Nil{}, qs, ss, m, h))

def known.slots(r: Sa.Role, +t: Ro.Talk, +js: List<&2, Th.Call>, +qs: Th.Nexts(), h: Ss.Here, g: Ws.Work.slots(r, t, js, qs, h)) -> Known(t, js, qs):
  match r h g:
    case Sa.Role{_, _, _, +s, +cs, _} Ss.Here{+m, +g, +e, +new, +old} Tuple{+ss, Tuple{_, +a}}: known.has(t, cs, js, qs, ss, m, a)

def keeps.seen(r: Sa.Role, +t: Ro.Talk, +js: List<&2, Th.Call>, +qs: Th.Nexts(), h: Ss.Here, g: Sa.Work.keeps(r, t, js, Nil{}, qs, h)) -> Th.Calls.seen(js, Sa.Talk.work(t)):
  match r h g:
    case Sa.Role{_, _, _, +s, +cs, _} Ss.Here{+m, +g, +e, +new, +old} Tuple{_, Tuple{+ss, Tuple{_, Tuple{a, _}}}}: seen.of(t, cs, js, Nil{}, qs, ss, m, a)

def rests.seen(r: Sa.Role, +t: Ro.Talk, +us: Li.Tab(), +js: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +h: Ss.Here, g: Sa.Work.rests(r, t, us, js, c, qs, h)) -> Th.Calls.seen(js, Sa.Talk.work(t)):
  match r g:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} Tuple{a, _}: keeps.seen(Sa.Role{x, gs, b, s, cs, q}, t, js, qs, h, a)

# FACT: the call that runs before the row is one of the old talk
def steps.seen(+r: Sa.Role, +t: Ro.Talk, +us: Li.Tab(), +js: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +h: Ss.Here, g: Ws.Work.steps(r, t, us, js, c, qs, h)) -> Th.Calls.seen(js, Sa.Talk.work(t)):
  match g:
    case Tuple{_, Inl{Tuple{a, _}}}: rests.seen(r, t, us, js, c, qs, h, a)
    case Tuple{_, Inr{Tuple{+e, _}}}: (%Equal.sym(List<&2, Th.Call>, js, Nil{}, e) : Th.Calls.seen(_, Sa.Talk.work(t)); Unit{})

def kept.both(js: List<&2, Th.Call>, +work: Li.Tab(), +v: Li.Tab(), +w2: Li.Tab(), +ws: Li.Tab(), +a: Sa.Works.same(work, v), +b: Sa.Works.same(w2, ws), h1: Th.Calls.seen(js, work), h2: Th.Calls.seen(js, w2)) -> Kept(js, Mi.Mix(work, v, w2, ws), ws):
  match js h1 h2:
    case Nil{} _ _: Unit{}
    case Con{Th.Call{+k, +o}, _} Tuple{+e1, _} Tuple{+e2, _}: Mi.kept(work, v, w2, ws, k, o, a, b, e1, e2)

def kept.of(+js: List<&2, Th.Call>, +c: Sa.Stop, +j2: List<&2, Th.Call>, +c2: Sa.Stop, +work: Li.Tab(), +v: Li.Tab(), +w2: Li.Tab(), +ws: Li.Tab(), +a: Sa.Works.same(work, v), +b: Sa.Works.same(w2, ws), st: Ws.Run.stays(js, c, j2, c2), h1: Th.Calls.seen(js, work), h2: Th.Calls.seen(j2, w2)) -> Kept(j2, Mi.Mix(work, v, w2, ws), ws):
  match st:
    case Inl{Tuple{+e, _}}: kept.both(j2, work, v, w2, ws, a, b, (%Equal.sym(List<&2, Th.Call>, j2, js, e) : Th.Calls.seen(_, work); h1), h2)
    case Inr{Tuple{+e, _}}: (%Equal.sym(List<&2, Th.Call>, j2, Nil{}, e) : Kept(_, Mi.Mix(work, v, w2, ws), ws); Unit{})

# From the row to the end
# -----------------------

def fine.nil(js: List<&2, Th.Call>, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Li.Tab(), h: Sa.Stop.fine(js, Sa.Stop.none{}, cs, bs, us)) -> {js == Nil{} : List<&2, Th.Call>}:
  match js h:
    case Nil{} _: {==}
    case Con{Th.Call{+t, +o}, Nil{}} h1: Empty.absurd({[Th.Call{t, o}] == Nil{} : List<&2, Th.Call>}, h1)
    case Con{Th.Call{+t, +o}, Con{+y, +more}} h1: Empty.absurd({Con{Th.Call{t, o}, Con{y, more}} == Nil{} : List<&2, Th.Call>}, h1)

def goes.none(r: Sa.Role, +u: Ro.Talk, +us: Li.Tab(), +js: List<&2, Th.Call>, +qs: Th.Nexts(), +h: Ss.Here, +k: Ss.Here, g: Ws.Work.goes(r, u, us, js, Sa.Stop.none{}, qs, h, k)) -> {js == Nil{} : List<&2, Th.Call>}:
  match r g:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} Tuple{Tuple{_, Tuple{_, f}}, _}: fine.nil(js, cs, Ss.Fix.bs(x), us, f)

def starts.call(r: Sa.Role, +k: Ss.Here, +n: Nat, +e: Nt.Res, h: Ws.Starts(r, Sa.Stop.none{}, k, n, e)) -> {e == Sp.Role.call(r, u => Wo.Code.next(u), n, Nil{}, k) : Nt.Res}:
  match r h:
    case Sa.Role{_, _, _, _, _, _} h1: h1

def within.go(y: Maybe<&2, Nat>, +r: Sa.Role, +us: Li.Tab(), kn: Ch.Known(y, r, us), +n: Nat) -> Ch.Within(y, Sp.Near{n, 0n, 0n}):
  match y kn:
    case None{} _: Unit{}
    case Some{0n} x: Empty.absurd(Ch.Within(Some{0n}, Sp.Near{n, 0n, 0n}), x)
    case Some{1n+_} _: {==}

def after.next(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, +s: Nat, laws: Ch.Many(~memory, ~limits, ~steps, 1n+s), rest: Sp.Rest.law(~memory, ~limits), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +u: Ro.Talk, +ws: Li.Tab(), +same: Sa.Works.same(Sa.Talk.work(u), ws), +y: Maybe<&2, Nat>, +kn: Ch.Known(y, r, ws), +qs: Th.Nexts(), +hq: Gc.Le(List.length(&2, Th.Next, qs), Nu.Room()),
  +h: Ss.Here, +k: Ss.Here, +g: Ws.Work.goes(r, u, ws, Nil{}, Sa.Stop.none{}, qs, h, k), +n: Nat, +le: Gc.Le(n, s), +e: Nt.Res, +ec: {e == Sp.Role.call(r, u => Wo.Code.next(u), n, Nil{}, k) : Nt.Res}) -> Ended(names, Ch.Prog(~memory, src), r, u, ws, y, steps(r), n, e):
  match laws:
    case Tuple{Tuple{nx, _}, more}:
      %Equal.sym(Nt.Res, e, Sp.Role.call(r, u => Wo.Code.next(u), n, Nil{}, k), ec) : Ended(names, Ch.Prog(~memory, src), r, u, ws, y, steps(r), n, _)
      +e1 = Sp.Role.call(r, u => Wo.Code.next(u), n, Nil{}, k)
      ended.of(names, Ch.Prog(~memory, src), r, u, ws, y, steps(r), List.length(&2, Th.Next, qs), 0n, n, e1, hq, {==},
        Ch.chain(~memory, ~limits, ~steps, s, more, src, max, names, r, run, of, u, ws, same, y, kn, Sp.Idle.near(qs), Ch.within.idle(y, qs), n, le, e1, nx(src, max, names, r, run, of, u, ws, same, Nil{}, Nil{}, qs, k, rest(src, max, names, r, run, of, u, ws, qs, h, k, g), n)))

def after.stop(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, +s: Nat, laws: Ch.Many(~memory, ~limits, ~steps, 1n+s), go: Gs.Go.law(~memory, ~limits, ~steps), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +u: Ro.Talk, +ws: Li.Tab(), +same: Sa.Works.same(Sa.Talk.work(u), ws), +y: Maybe<&2, Nat>, +kn: Ch.Known(y, r, ws), +js: List<&2, Th.Call>, +c: Sa.Stop, cell: Gs.Cell(c), +qs: Th.Nexts(), +hq: Gc.Le(List.length(&2, Th.Next, qs), Nu.Room()),
  +h: Ss.Here, +k: Ss.Here, +g: Ws.Work.goes(r, u, ws, js, c, qs, h, k), +n: Nat, +le: Gc.Le(n, s), +e: Nt.Res, st: Ws.Starts(r, c, k, n, e)) -> Ended(names, Ch.Prog(~memory, src), r, u, ws, y, steps(r), n, e):
  match laws:
    case Tuple{_, more}:
      ended.of(names, Ch.Prog(~memory, src), r, u, ws, y, steps(r), List.length(&2, Th.Next, qs), 1n, n, e, hq, {==},
        Ch.chain(~memory, ~limits, ~steps, s, more, src, max, names, r, run, of, u, ws, same, y, kn, Sp.Near{1n+List.length(&2, Th.Next, qs), 0n, 0n}, within.go(y, r, ws, kn, 1n+List.length(&2, Th.Next, qs)), n, le, e, go(src, max, names, r, run, of, u, ws, js, c, cell, qs, h, k, g, n, e, st)))

# FACT: after the row the step ends
def after(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, +s: Nat, laws: Ch.Many(~memory, ~limits, ~steps, 1n+s), rest: Sp.Rest.law(~memory, ~limits), go: Gs.Go.law(~memory, ~limits, ~steps), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +u: Ro.Talk, +ws: Li.Tab(), +same: Sa.Works.same(Sa.Talk.work(u), ws), +y: Maybe<&2, Nat>, +kn: Ch.Known(y, r, ws), +js: List<&2, Th.Call>, c: Sa.Stop, +qs: Th.Nexts(), +hq: Gc.Le(List.length(&2, Th.Next, qs), Nu.Room()),
  +h: Ss.Here, +k: Ss.Here, +g: Ws.Work.goes(r, u, ws, js, c, qs, h, k), +n: Nat, +le: Gc.Le(n, s), +e: Nt.Res, st: Ws.Starts(r, c, k, n, e)) -> Ended(names, Ch.Prog(~memory, src), r, u, ws, y, steps(r), n, e):
  match c g st:
    case Sa.Stop.none{} +g1 st1:
      +ej = {goes.none(r, u, ws, js, qs, h, k, g1) : {js == Nil{} : List<&2, Th.Call>}}
      after.next(~memory, ~limits, ~steps, s, laws, rest, src, max, names, r, run, of, u, ws, same, y, kn, qs, hq, h, k, (%ej : Ws.Work.goes(r, u, ws, _, Sa.Stop.none{}, qs, h, k); g1), n, le, e, starts.call(r, k, n, e, st1))
    case Sa.Stop.next{} +g1 st1: after.stop(~memory, ~limits, ~steps, s, laws, go, src, max, names, r, run, of, u, ws, same, y, kn, js, Sa.Stop.next{}, Unit{}, qs, hq, h, k, g1, n, le, e, st1)
    case Sa.Stop.refused{} +g1 st1: after.stop(~memory, ~limits, ~steps, s, laws, go, src, max, names, r, run, of, u, ws, same, y, kn, js, Sa.Stop.refused{}, Unit{}, qs, hq, h, k, g1, n, le, e, st1)
    case Sa.Stop.at{+d} +g1 st1: after.stop(~memory, ~limits, ~steps, s, laws, go, src, max, names, r, run, of, u, ws, same, y, kn, js, Sa.Stop.at{d}, Unit{}, qs, hq, h, k, g1, n, le, e, st1)

# The number of steps
# -------------------

def Length(+ss: List<&2, Ro.Say<T.Bytes()>>) -> Nat:
  By.len(Ro.Says.bytes(ss))

def Count(+ss: List<&2, Ro.Say<T.Bytes()>>) -> Nat:
  List.length(&2, Ro.Say<T.Bytes()>, ss)

# a row has no more commands than bytes, or so. simrow has the lemma
def Few(+r: Sa.Role, +ss: List<&2, Ro.Say<T.Bytes()>>) -> Data:
  Gc.Le(2n+Count(ss), Ws.Row.steps(Length(ss), Ms.Role.slots(r)))

# the run of the row with q steps
def Row.run(+r: Sa.Role, +ss: List<&2, Ro.Say<T.Bytes()>>, +a: Nat, +h: Ss.Here, +q: Nat) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{Length(ss)}], Ss.Here.state(h), Ms.Role.funs(r))

def ended.stop(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +u: Ro.Talk, +ws: Li.Tab(), +y: Maybe<&2, Nat>, +b: Nat, +n: Nat, +e: Nt.Res, h: Sp.Gives.up(e)) -> Ended(names, prog, r, u, ws, y, b, n, e):
  Inr{Inr{Inl{h}}}

# so many steps the row takes
def Took(+ss: List<&2, Ro.Say<T.Bytes()>>, +q: Nat, +names: B.Names, +prog: Nt.Program, +r: Sa.Role, +u: Ro.Talk, +ws: Li.Tab(), +y: Maybe<&2, Nat>, +b: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Nat, n => Gc.And(Gc.Le(q, Nat.add(2n+Count(ss), n)), Ended(names, prog, r, u, ws, y, b, n, e)))

def left.le(+c: Nat, +n: Nat, +q: Nat, +e: {q == Nat.add(2n+c, n) : Nat}) -> Gc.Le(n, q):
  %Equal.sym(Nat, q, Nat.add(2n+c, n), e) : Gc.Le(n, _)
  L.le.up(2n+c, n)

# FACT: from the row to the end, when the row has its steps. t: the old talk, v: a list for it
def row(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, +s: Nat, laws: Ch.Many(~memory, ~limits, ~steps, 1n+s), rest: Sp.Rest.law(~memory, ~limits), go: Gs.Go.law(~memory, ~limits, ~steps), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +u: Ro.Talk, +v: Li.Tab(), +ws: Li.Tab(), +sv: Sa.Works.same(Sa.Talk.work(t), v), +same: Sa.Works.same(Sa.Talk.work(u), ws), +y: Maybe<&2, Nat>, +kn: Ch.Known(y, r, ws), +js: List<&2, Th.Call>, +c: Sa.Stop, +seen: Th.Calls.seen(js, Sa.Talk.work(t)),
  +ss: List<&2, Ro.Say<T.Bytes()>>, +h: Ss.Here, +q: Nat, +le: Gc.Le(q, s), +e: Nt.Res, g: Ws.Row.goes(r, u, Mi.Mix(Sa.Talk.work(t), v, Sa.Talk.work(u), ws), js, c, ss, h, q, e)) -> Took(ss, q, names, Ch.Prog(~memory, src), r, u, ws, y, steps(r), e):
  match g:
    case Inl{Tuple{+z, +ez}}: (q, (L.le.up(2n+Count(ss), q), ended.stop(names, Ch.Prog(~memory, src), r, u, ws, y, steps(r), q, e, Inr{Inl{(z, ez)}})))
    case Inr{Tuple{+j2, Tuple{+c2, Tuple{+qs, Tuple{+k, Tuple{+n, Tuple{+eq, Tuple{+st, Tuple{+w, x}}}}}}}}}:
      +us = {Mi.Mix(Sa.Talk.work(t), v, Sa.Talk.work(u), ws) : Li.Tab()}
      +kq = {known.slots(r, u, j2, qs, k, goes.slots(r, u, us, j2, c2, qs, h, k, w)) : Known(u, j2, qs)}
      +ke = {kept.of(js, c, j2, c2, Sa.Talk.work(t), v, Sa.Talk.work(u), ws, sv, same, st, seen, K.p2.fst(Th.Calls.seen(j2, Sa.Talk.work(u)), Gc.Le(List.length(&2, Th.Next, qs), Nu.Room()), kq)) : Kept(j2, us, ws)}
      (n, ((%eq : Gc.Le(q, _); K.le.refl(q)), after(~memory, ~limits, ~steps, s, laws, rest, go, src, max, names, r, run, of, u, ws, same, y, kn, j2, c2, qs, K.p2.snd(Th.Calls.seen(j2, Sa.Talk.work(u)), Gc.Le(List.length(&2, Th.Next, qs), Nu.Room()), kq), h, k, goes.to(r, u, us, ws, j2, c2, qs, h, k, ke, w), n, K.le.trans(n, q, s, left.le(Count(ss), n, q, eq), le), e, x)))

# More steps
# ----------

def code.more(m: Maybe<&2, Nt.Ins>, +n: Nat, +k: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Gc.Alt({Nt.Res.code(m, c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Res.more{} : Nt.Res}, {Nt.Res.code(m, c => Nt.Ins.run(Nat.add(k, n), c, ws, s, fs)) == Nt.Res.code(m, c => Nt.Ins.run(n, c, ws, s, fs)) : Nt.Res}):
  match m:
    case Some{+c}: Hp.more(n, k, c, ws, s, fs)
    case None{}: Inr{{==}}

# FACT: a run that ended does the same with more steps
def run.more(+r: Sa.Role, +ss: List<&2, Ro.Say<T.Bytes()>>, +a: Nat, +h: Ss.Here, +n: Nat, +k: Nat) -> Gc.Alt({Row.run(r, ss, a, h, n) == Nt.Res.more{} : Nt.Res}, {Row.run(r, ss, a, h, Nat.add(k, n)) == Row.run(r, ss, a, h, n) : Nt.Res}):
  code.more(Nt.Fun.code(Nt.Fun.find(Ms.Role.funs(r), Nt.Fn.rt{Rt.Rt.run()}), 2n), n, k, [Nt.Wd.adr{a}, Nt.Wd.num{Length(ss)}], Ss.Here.state(h), Ms.Role.funs(r))

# The turn
# --------

def Most(+r: Sa.Role, +ss: List<&2, Ro.Say<T.Bytes()>>, +enter: Nat, +y: Maybe<&2, Nat>, +b: Nat) -> Nat:
  Whole(enter, Ws.Row.steps(Length(ss), Ms.Role.slots(r)), Chain(y, b))

# f is too small for the row, or the row ran with f steps
def Enough(+r: Sa.Role, +ss: List<&2, Ro.Say<T.Bytes()>>, +f: Nat, +q: Nat) -> Data:
  Gc.Alt(Gc.Lt(f, Ws.Row.steps(Length(ss), Ms.Role.slots(r))), {q == f : Nat})

def late.of(y: Maybe<&2, Nat>, +r: Sa.Role, +ss: List<&2, Ro.Say<T.Bytes()>>, +enter: Nat, +b: Nat, +f: Nat, +q: Nat, +n: Nat, +few: Few(r, ss), +le: Gc.Le(q, Nat.add(2n+Count(ss), n)), c: Enough(r, ss, f, q), l: Late(y, n, Chain(y, b))) -> Late(y, f, Most(r, ss, enter, y, b)):
  match y c l:
    case None{} _ _: Unit{}
    case Some{+y} Inl{+lt} _:
      +ro = Ws.Row.steps(Length(ss), Ms.Role.slots(r))
      +ch = Ne.Most(y, b, Start())
      K.lt.le.lt(f, ro, Most(r, ss, enter, Some{y}, b), lt, L.lin([enter, ro, ch], L.V{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, [], Unit{}, {==}))
    case Some{+y} Inr{+e} +l1:
      +ro = Ws.Row.steps(Length(ss), Ms.Role.slots(r))
      +ch = Ne.Most(y, b, Start())
      K.le.lt(f, Most(r, ss, enter, Some{y}, b), L.lin([enter, ro, ch, f, Count(ss), n], L.P{L.C{1n}, L.V{3n}}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, [L.F{L.V{3n}, L.P{L.P{L.C{2n}, L.V{4n}}, L.V{5n}}}, L.F{L.P{L.C{2n}, L.V{4n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{5n}}, L.V{2n}}],
        ((%e : Gc.Le(_, Nat.add(2n+Count(ss), n)); le), (few, (K.lt.le(n, ch, l1), Unit{}))), {==}))

def shown.ended(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +u: Ro.Talk, +ws: Li.Tab(), +y: Maybe<&2, Nat>, +b: Nat, +ss: List<&2, Ro.Say<T.Bytes()>>, +enter: Nat, +f: Nat, +q: Nat, +n: Nat, +few: Few(r, ss), +le: Gc.Le(q, Nat.add(2n+Count(ss), n)), +c: Enough(r, ss, f, q), +e: Nt.Res, +w: Nt.Turn, +ew: {w == Ri.Status(e) : Nt.Turn}, h: Ended(names, prog, r, u, ws, y, b, n, e)) ->
  Shown(names, prog, r, u, ws, y, f, Most(r, ss, enter, y, b), w):
  match h:
    case Inl{a}: Inl{a}
    case Inr{Inl{Tuple{+em, l}}}: Inr{Inr{Inl{((%em : {w == Ri.Status(_) : Nt.Turn}; ew), late.of(y, r, ss, enter, b, f, q, n, few, le, c, l))}}}
    case Inr{Inr{Inl{a}}}: Inr{Inl{(%Equal.sym(Nt.Turn, w, Ri.Status(e), ew) : Stopped(_); status.stops(e, a))}}
    case Inr{Inr{Inr{a}}}: Inr{Inr{Inr{(e, (ew, a))}}}

def shown.took(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +u: Ro.Talk, +ws: Li.Tab(), +y: Maybe<&2, Nat>, +b: Nat, +ss: List<&2, Ro.Say<T.Bytes()>>, +enter: Nat, +f: Nat, +q: Nat, +few: Few(r, ss), +c: Enough(r, ss, f, q), +e: Nt.Res, +w: Nt.Turn, +ew: {w == Ri.Status(e) : Nt.Turn}, h: Took(ss, q, names, prog, r, u, ws, y, b, e)) -> Shown(names, prog, r, u, ws, y, f, Most(r, ss, enter, y, b), w):
  (+n, (+le, a)) = h
  shown.ended(names, prog, r, u, ws, y, b, ss, enter, f, q, n, few, le, c, e, w, ew, a)

def short.more(y: Maybe<&2, Nat>, +r: Sa.Role, +ss: List<&2, Ro.Say<T.Bytes()>>, +enter: Nat, +b: Nat, +f: Nat, +lt: Gc.Lt(f, Ws.Row.steps(Length(ss), Ms.Role.slots(r)))) -> Late(y, f, Most(r, ss, enter, y, b)):
  match y:
    case None{}: Unit{}
    case Some{+y}: K.lt.le.lt(f, Ws.Row.steps(Length(ss), Ms.Role.slots(r)), Most(r, ss, enter, Some{y}, b), lt, L.lin([enter, Ws.Row.steps(Length(ss), Ms.Role.slots(r)), Ne.Most(y, b, Start())], L.V{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, [], Unit{}, {==}))

# with too few steps for the row: the run did not end, or it does the same with enough of them
def shown.few(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +u: Ro.Talk, +ws: Li.Tab(), +y: Maybe<&2, Nat>, +b: Nat, +ss: List<&2, Ro.Say<T.Bytes()>>, +enter: Nat, +f: Nat, +few: Few(r, ss), +lt: Gc.Lt(f, Ws.Row.steps(Length(ss), Ms.Role.slots(r))), +a: Nat, +h: Ss.Here, +w: Nt.Turn, +ew: {w == Ri.Status(Row.run(r, ss, a, h, f)) : Nt.Turn},
  m: Gc.Alt({Row.run(r, ss, a, h, f) == Nt.Res.more{} : Nt.Res}, {Row.run(r, ss, a, h, Nat.add(Ws.Row.steps(Length(ss), Ms.Role.slots(r)), f)) == Row.run(r, ss, a, h, f) : Nt.Res}),
  t: Took(ss, Nat.add(Ws.Row.steps(Length(ss), Ms.Role.slots(r)), f), names, prog, r, u, ws, y, b, Row.run(r, ss, a, h, Nat.add(Ws.Row.steps(Length(ss), Ms.Role.slots(r)), f)))) -> Shown(names, prog, r, u, ws, y, f, Most(r, ss, enter, y, b), w):
  match m:
    case Inl{+em}: Inr{Inr{Inl{((%em : {w == Ri.Status(_) : Nt.Turn}; ew), short.more(y, r, ss, enter, b, f, lt))}}}
    case Inr{+e}:
      +q = Nat.add(Ws.Row.steps(Length(ss), Ms.Role.slots(r)), f)
      shown.took(names, prog, r, u, ws, y, b, ss, enter, f, q, few, Inl{lt}, Row.run(r, ss, a, h, f), w, ew, (%e : Took(ss, q, names, prog, r, u, ws, y, b, _); t))

# One step
# --------

def built.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run)) -> Ws.Work.built(memory, Nm.Prog.names(Sp.Run.prog(run)), names, r):
  match run of:
    case Ro.Run{+q, +p, +i, +rs} Tuple{_, Tuple{_, Tuple{_, b}}}: b

def funs.same(r: Sa.Role) -> {Me.Role.funs(r) == Ms.Role.funs(r) : List<&2, Nt.Fun>}:
  match r:
    case Sa.Role{_, _, _, _, _, _}: {==}

# the row with q steps, for the list of both talks
def rowed(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, +s: Nat, laws: Ch.Many(~memory, ~limits, ~steps, 1n+s), rest: Sp.Rest.law(~memory, ~limits), go: Gs.Go.law(~memory, ~limits, ~steps), rw: Ws.Row.is_right(), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +u: Ro.Talk, +v: Li.Tab(), +ws: Li.Tab(), +sv: Sa.Works.same(Sa.Talk.work(t), v), +same: Sa.Works.same(Sa.Talk.work(u), ws), +y: Maybe<&2, Nat>, +kn: Ch.Known(y, r, ws),
  +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, +hear: {Ro.Says.hear(ss, False{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, +js: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +h: Ss.Here, +a: Nat, +g: Ws.Work.steps(r, t, Mi.Mix(Sa.Talk.work(t), v, Sa.Talk.work(u), ws), js, c, qs, h), +there: Ms.Row.there(Ms.Role.y(r), ss, a, h),
  +q: Nat, +le: Gc.Le(q, s), +ro: Gc.Le(Ws.Row.steps(Length(ss), Ms.Role.slots(r)), q)) -> Took(ss, q, names, Ch.Prog(~memory, src), r, u, ws, y, steps(r), Row.run(r, ss, a, h, q)):
  +us = {Mi.Mix(Sa.Talk.work(t), v, Sa.Talk.work(u), ws) : Li.Tab()}
  row(~memory, ~limits, ~steps, s, laws, rest, go, src, max, names, r, run, of, t, u, v, ws, sv, same, y, kn, js, c, steps.seen(r, t, us, js, c, qs, h, g), ss, h, q, le, Row.run(r, ss, a, h, q),
    rw(memory, Nm.Prog.names(Sp.Run.prog(run)), names, r, built.of(~memory, ~limits, src, max, names, r, run, of), t, us, js, c, qs, h, g, ss, u, cl, hear, a, there, q, ro))

def fuel.if(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, +s: Nat, b: Bool, laws: Ch.Many(~memory, ~limits, ~steps, 1n+s), rest: Sp.Rest.law(~memory, ~limits), go: Gs.Go.law(~memory, ~limits, ~steps), rw: Ws.Row.is_right(), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +u: Ro.Talk, +v: Li.Tab(), +ws: Li.Tab(), +sv: Sa.Works.same(Sa.Talk.work(t), v), +same: Sa.Works.same(Sa.Talk.work(u), ws), +y: Maybe<&2, Nat>, +kn: Ch.Known(y, r, ws),
  +ss: List<&2, Ro.Say<T.Bytes()>>, +few: Few(r, ss), +enter: Nat, +cl: List<&2, Ro.Claim>, +hear: {Ro.Says.hear(ss, False{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, +js: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +h: Ss.Here, +a: Nat, +g: Ws.Work.steps(r, t, Mi.Mix(Sa.Talk.work(t), v, Sa.Talk.work(u), ws), js, c, qs, h), +there: Ms.Row.there(Ms.Role.y(r), ss, a, h),
  +f: Nat, +w: Nt.Turn, +ew: {w == Ri.Status(Row.run(r, ss, a, h, f)) : Nt.Turn}, +e: {Nat.is_lt(f, Ws.Row.steps(Length(ss), Ms.Role.slots(r))) == b : Bool}, +es: {s == Nat.add(Ws.Row.steps(Length(ss), Ms.Role.slots(r)), f) : Nat}) -> Shown(names, Ch.Prog(~memory, src), r, u, ws, y, f, Most(r, ss, enter, y, steps(r)), w):
  match b e:
    case True{} +lt:
      +ro = Ws.Row.steps(Length(ss), Ms.Role.slots(r))
      +q = Nat.add(ro, f)
      shown.few(names, Ch.Prog(~memory, src), r, u, ws, y, steps(r), ss, enter, f, few, lt, a, h, w, ew, run.more(r, ss, a, h, f, ro),
        rowed(~memory, ~limits, ~steps, s, laws, rest, go, rw, src, max, names, r, run, of, t, u, v, ws, sv, same, y, kn, ss, cl, hear, js, c, qs, h, a, g, there, q, (%Equal.sym(Nat, s, q, es) : Gc.Le(q, _); K.le.refl(q)), K.le.add(ro, f)))
    case False{} +no:
      +ro = Ws.Row.steps(Length(ss), Ms.Role.slots(r))
      shown.took(names, Ch.Prog(~memory, src), r, u, ws, y, steps(r), ss, enter, f, f, few, Inr{{==}}, Row.run(r, ss, a, h, f), w, ew,
        rowed(~memory, ~limits, ~steps, s, laws, rest, go, rw, src, max, names, r, run, of, t, u, v, ws, sv, same, y, kn, ss, cl, hear, js, c, qs, h, a, g, there, f, (%Equal.sym(Nat, s, Nat.add(ro, f), es) : Gc.Le(f, _); L.le.up(ro, f)), K.lt.not(f, ro, no)))

def At(+r: Sa.Role, +t: Ro.Talk, +us: Li.Tab(), +h: Ss.Here) -> Data:
  Hp.Ex(List<&2, Th.Call>, js => Hp.Ex(Sa.Stop, c => Hp.Ex(Th.Nexts(), qs => Ws.Work.steps(r, t, us, js, c, qs, h))))

def enter.late(y: Maybe<&2, Nat>, +r: Sa.Role, +ss: List<&2, Ro.Say<T.Bytes()>>, +enter: Nat, +b: Nat, +f: Nat, +lt: Gc.Lt(f, enter)) -> Late(y, f, Most(r, ss, enter, y, b)):
  match y:
    case None{}: Unit{}
    case Some{+y}: K.lt.le.lt(f, enter, Most(r, ss, enter, Some{y}, b), lt, K.le.add(enter, Nat.add(Ws.Row.steps(Length(ss), Ms.Role.slots(r)), Ne.Most(y, b, Start()))))

def entered(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, rest: Sp.Rest.law(~memory, ~limits), go: Gs.Go.law(~memory, ~limits, ~steps), rw: Ws.Row.is_right(), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +u: Ro.Talk, +v: Li.Tab(), +ws: Li.Tab(), +sv: Sa.Works.same(Sa.Talk.work(t), v), +same: Sa.Works.same(Sa.Talk.work(u), ws), +y: Maybe<&2, Nat>, +kn: Ch.Known(y, r, ws),
  +ss: List<&2, Ro.Say<T.Bytes()>>, +few: Few(r, ss), +enter: Nat, +cl: List<&2, Ro.Claim>, +hear: {Ro.Says.hear(ss, False{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, +f: Nat, laws: Ch.Many(~memory, ~limits, ~steps, 1n+Nat.add(Ws.Row.steps(Length(ss), Ms.Role.slots(r)), f)), +w: Nt.Turn,
  h: Sp.Enters(Me.Role.funs(r), Ms.Role.y(r), ss, h => At(r, t, Mi.Mix(Sa.Talk.work(t), v, Sa.Talk.work(u), ws), h), enter, f, w)) -> Shown(names, Ch.Prog(~memory, src), r, u, ws, y, f, Most(r, ss, enter, y, steps(r)), w):
  match h:
    case Inl{a}: Inr{Inl{Inl{a}}}
    case Inr{Inl{Tuple{a, +lt}}}: Inr{Inr{Inl{(a, enter.late(y, r, ss, enter, steps(r), f, lt))}}}
    case Inr{Inr{Tuple{+h1, Tuple{+a, Tuple{Tuple{Tuple{+js, Tuple{+c, Tuple{+qs, +g}}}, +there}, +ew}}}}}:
      +s = Nat.add(Ws.Row.steps(Length(ss), Ms.Role.slots(r)), f)
      +ew1 = {(%funs.same(r) : {w == Ri.Status(Gc.Fn.run(f, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{Length(ss)}], Ss.Here.state(h1), _)) : Nt.Turn}; ew) : {w == Ri.Status(Row.run(r, ss, a, h1, f)) : Nt.Turn}}
      fuel.if(~memory, ~limits, ~steps, s, Nat.is_lt(f, Ws.Row.steps(Length(ss), Ms.Role.slots(r))), laws, rest, go, rw, src, max, names, r, run, of, t, u, v, ws, sv, same, y, kn, ss, few, enter, cl, hear, js, c, qs, h1, a, g, there, f, w, ew1, {==}, {==})

def one.with(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, nv: Nv.Never(~limits), kd: Sp.Kinds.law(~limits), en: Sp.Work.enter.law(~memory, ~limits, ~enter), rest: Sp.Rest.law(~memory, ~limits), go: Gs.Go.law(~memory, ~limits, ~steps), rw: Ws.Row.is_right(), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run),
  +t: Ro.Talk, +u: Ro.Talk, +st: Nt.State, +ws: Li.Tab(), +same: Sa.Works.same(Sa.Talk.work(u), ws), +y: Maybe<&2, Nat>, +kn: Ch.Known(y, r, ws), +ss: List<&2, Ro.Say<T.Bytes()>>, +few: Few(r, ss), +cl: List<&2, Ro.Claim>, +hear: {Ro.Says.hear(ss, False{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, +f: Nat, laws: Ch.Many(~memory, ~limits, ~steps, 1n+Nat.add(Ws.Row.steps(Length(ss), Ms.Role.slots(r)), f)),
  +v: Li.Tab(), +sv: Sa.Works.same(Sa.Talk.work(t), v), +fv: Li.From(run, v, ws), b: Gc.Alt(Sa.Works.wrong(r, Mi.Mix(Sa.Talk.work(t), v, Sa.Talk.work(u), ws)), Sp.Work.before(~memory, r, run, t, Mi.Mix(Sa.Talk.work(t), v, Sa.Talk.work(u), ws), st))) ->
  Shown(names, Ch.Prog(~memory, src), r, u, ws, y, f, Most(r, ss, enter(r)(Length(ss)), y, steps(r)), Nt.Program.turn(f, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st)):
  match b:
    case Inl{a}: Inl{wrong.back(~memory, ~limits, nv, kd, src, max, names, r, run, of, Mi.Mix(Sa.Talk.work(t), v, Sa.Talk.work(u), ws), ws, Mi.mix.from(run, Sa.Talk.work(t), v, Sa.Talk.work(u), ws, sv, fv), a)}
    case Inr{+a}: entered(~memory, ~limits, ~steps, rest, go, rw, src, max, names, r, run, of, t, u, v, ws, sv, same, y, kn, ss, few, enter(r)(Length(ss)), cl, hear, f, laws, Nt.Program.turn(f, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st), en(src, max, names, r, run, of, t, Mi.Mix(Sa.Talk.work(t), v, Sa.Talk.work(u), ws), st, a, ss, f))

def one.pulled(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, nv: Nv.Never(~limits), kd: Sp.Kinds.law(~limits), en: Sp.Work.enter.law(~memory, ~limits, ~enter), rest: Sp.Rest.law(~memory, ~limits), go: Gs.Go.law(~memory, ~limits, ~steps), rw: Ws.Row.is_right(), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run),
  +t: Ro.Talk, +u: Ro.Talk, +st: Nt.State, +state: State(memory, r, run, t, st), +ws: Li.Tab(), +same: Sa.Works.same(Sa.Talk.work(u), ws), +y: Maybe<&2, Nat>, +kn: Ch.Known(y, r, ws), +ss: List<&2, Ro.Say<T.Bytes()>>, +few: Few(r, ss), +cl: List<&2, Ro.Claim>, +hear: {Ro.Says.hear(ss, False{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, +f: Nat, laws: Ch.Many(~memory, ~limits, ~steps, 1n+Nat.add(Ws.Row.steps(Length(ss), Ms.Role.slots(r)), f)), p: Pu.Pull(run, t, u, ws)) ->
  Shown(names, Ch.Prog(~memory, src), r, u, ws, y, f, Most(r, ss, enter(r)(Length(ss)), y, steps(r)), Nt.Program.turn(f, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st)):
  (_, (+v, (+sv, +fv))) = p
  one.with(~memory, ~limits, ~steps, ~enter, nv, kd, en, rest, go, rw, src, max, names, r, run, of, t, u, st, ws, same, y, kn, ss, few, cl, hear, f, laws, v, sv, fv, before(~memory, r, run, t, Mi.Mix(Sa.Talk.work(t), v, Sa.Talk.work(u), ws), st, Mi.mix.same(Sa.Talk.work(t), v, Sa.Talk.work(u), ws, sv, same), state))

# FACT: a step of a helper for the list ws
def one(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, nv: Nv.Never(~limits), kd: Sp.Kinds.law(~limits), en: Sp.Work.enter.law(~memory, ~limits, ~enter), rest: Sp.Rest.law(~memory, ~limits), go: Gs.Go.law(~memory, ~limits, ~steps), rw: Ws.Row.is_right(), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run),
  +t: Ro.Talk, +u: Ro.Talk, +st: Nt.State, +state: State(memory, r, run, t, st), +ws: Li.Tab(), +same: Sa.Works.same(Sa.Talk.work(u), ws), +y: Maybe<&2, Nat>, +kn: Ch.Known(y, r, ws), +ss: List<&2, Ro.Say<T.Bytes()>>, +few: Few(r, ss), +cl: List<&2, Ro.Claim>, +hear: {Ro.Says.hear(ss, False{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, +own: Pu.Owns(run, cl), +f: Nat, laws: Ch.Many(~memory, ~limits, ~steps, 1n+Nat.add(Ws.Row.steps(Length(ss), Ms.Role.slots(r)), f))) ->
  Shown(names, Ch.Prog(~memory, src), r, u, ws, y, f, Most(r, ss, enter(r)(Length(ss)), y, steps(r)), Nt.Program.turn(f, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st)):
  one.pulled(~memory, ~limits, ~steps, ~enter, nv, kd, en, rest, go, rw, src, max, names, r, run, of, t, u, st, state, ws, same, y, kn, ss, few, cl, hear, f, laws, Pu.pull(run, names, ss, t, u, cl, ws, hear, state.stand(memory, r, run, t, st, state), own, same))

# In the memory of the WASM target
# --------------------------------

def Wasm.one(nv: Nv.Never(~Tune.limits()), kd: Sp.Kinds.law(~Tune.limits()), en: Sp.Work.enter.law(~Tune.layout(), ~Tune.limits(), ~Sp.Two), rest: Sp.Rest.law(~Tune.layout(), ~Tune.limits()), go: Gs.Go.law(~Tune.layout(), ~Tune.limits(), ~Sp.One), rw: Ws.Row.is_right(), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~Tune.layout(), ~Tune.limits(), src, max, names, r, run),
  +t: Ro.Talk, +u: Ro.Talk, +st: Nt.State, +state: State(Tune.layout(), r, run, t, st), +ws: Li.Tab(), +same: Sa.Works.same(Sa.Talk.work(u), ws), +y: Maybe<&2, Nat>, +kn: Ch.Known(y, r, ws), +ss: List<&2, Ro.Say<T.Bytes()>>, +few: Few(r, ss), +cl: List<&2, Ro.Claim>, +hear: {Ro.Says.hear(ss, False{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, +own: Pu.Owns(run, cl), +f: Nat, laws: Ch.Many(~Tune.layout(), ~Tune.limits(), ~Sp.One, 1n+Nat.add(Ws.Row.steps(Length(ss), Ms.Role.slots(r)), f))) ->
  Shown(names, Ch.Prog(~Tune.layout(), src), r, u, ws, y, f, Most(r, ss, Sp.Two(r)(Length(ss)), y, Sp.One(r)), Nt.Program.turn(f, Rup.Source.program(~Tune.layout(), src), Ro.Says.bytes(ss), st)):
  one(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, nv, kd, en, rest, go, rw, src, max, names, r, run, of, t, u, st, state, ws, same, y, kn, ss, few, cl, hear, own, f, laws)

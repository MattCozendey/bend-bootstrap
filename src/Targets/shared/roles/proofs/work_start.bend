# roles: a helper starts a call
# =============================
#
# Ins.start of ../worker.bend, from where Fun.next leaves it: the word w at the local 3 is the function that the block of the call made, or
# a word that says that the call could not be read. The function runs over the hook, which waits for its value. A call that could not be
# read has no value: the hook gets a word that says so, at once.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_env.bend as Sv
import ../../../../Compiler/Select/proofs/sim_val.bend as Va
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../Compiler/Select/proofs/sim_tail.bend as Tl
import ../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/turn_spec.bend as Tu
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../main.bend as Ma
import ../worker.bend as Wo
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./mark.bend as Mk
import ./call_spec.bend as C
import ./state.bend as St
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm
import ./main_cell.bend as Mc
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./main_settle.bend as Se
import ./work_calls.bend as Wc
import ./work_counts.bend as Wk

# What stays while calls run
# --------------------------

# what Work.runs says, but where the call k is. o: the call as the talk has it
def Work.holds(r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here) -> Data:
  match r:
    case St.Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(St.Work.keeps(St.Role{x, gs, b, s, cs, q}, t, [Th.Call{k, o}], ds, qs, h), Gc.And(St.Dones.fine(ds, vs, cs, Ss.Fix.bs(x), us),
        Gc.And(Hp.Ex(Gc.Tree, z => Gc.And(St.Dones.tree(ds, vs, z), St.Next.holds(h, z))), Gc.And(Ss.Here.tight(x, h), Gc.And(St.Counts.at(ds, h), St.Work.talk(t))))))

def Runs.res(r: St.Role, +u: Nat, +o: Ss.Go, +ws: T.Mem(), +h: Ss.Here) -> Nt.Res:
  Ss.Go.run(u, o, ws, Ss.Here.state(h), Mr.Funs.of(r))

# HOW IT GOES ON. The call of us at the ticket k runs, or it has no value: then the hook gets the word of Done.tree(None)
def Started(+r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +u: Nat, +z: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, h => Gc.And(Work.holds(r, t, us, k, o, ds, vs, qs, h), Gc.Alt({z == Runs.res(r, u, Ss.Go.jump{Cu.Hook.fn()}, [Nt.Wd.fun{Nt.Fn.rt{Sl.Rt.done()}}, Nt.Wd.nil{}], h) : Nt.Res},
    Hp.Ex(Ss.Call, c => Hp.Ex(Ss.Go, g => Hp.Ex(T.Mem(), ws => Gc.And({z == Runs.res(r, u, g, ws, h) : Nt.Res}, St.Work.runs(r, t, us, k, o, 0n, c, ds, vs, qs, g, ws, h))))))))

# The first call
# --------------

def First.call(+g: Nt.Fn, +vs: Fl.Val) -> Ss.Call:
  Ss.Call.block{g, Fl.Way.fun{False{}}, Fl.Val.con{Fl.Val.nullary(Pg.Program.name.nil()), vs}, [St.Hook.frame()]}

# the trees of its words
def First.trees(+g: Nt.Fn, +vs: Fl.Val) -> Gc.Tree:
  Gc.Tree.con{Re.Tree.of(Fl.Val.fun{g, vs}), Gc.Tree.con{Re.Tree.of(Fl.Val.nullary(Pg.Program.name.nil())), Gc.Tree.con{Re.Frames.tree([St.Hook.frame()]), Gc.Tree.nil{}}}}

def fun.tree(+g: Nt.Fn, +vs: Fl.Val, +us: Fl.Val, h: Gc.And({Re.Val.tree(vs, True{}) == Re.Val.tree(us, True{}) : Gc.Tree}, {Fl.Val.length(vs) == Fl.Val.length(us) : Nat})) -> {Re.Tree.of(Fl.Val.fun{g, vs}) == Re.Tree.of(Fl.Val.fun{g, us}) : Gc.Tree}:
  match h:
    case Tuple{a, b}:
      %a : {Re.Tree.of(Fl.Val.fun{g, vs}) == Re.Held.tree(Fl.Val.length(us), Nt.Wd.fun{g}, Nt.Cell.fun{}, g, _) : Gc.Tree}
      %b : {Re.Tree.of(Fl.Val.fun{g, vs}) == Re.Held.tree(_, Nt.Wd.fun{g}, Nt.Cell.fun{}, g, Re.Val.tree(vs, True{})) : Gc.Tree}
      {==}

# the word v of the talk's call is a function, and the call of us starts with a function of the same words
def Chosen(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Ro.Table(Pa.Offer), +k: U32, +v: Fl.Val) -> Data:
  Hp.Ex(Nt.Fn, g => Hp.Ex(Fl.Val, vs => Hp.Ex(Fl.Val, ws => Gc.And({v == Fl.Val.fun{g, vs} : Fl.Val}, Gc.And({Re.Tree.of(Fl.Val.fun{g, vs}) == Re.Tree.of(Fl.Val.fun{g, ws}) : Gc.Tree}, St.Jobs.at(cs, bs, us, k, 0n, First.call(g, ws)))))))

def first.good(+g: Nt.Fn, +ws: Fl.Val, +h: Ss.T(Re.Val.is_good(ws, Re.Place.held{}))) -> Ss.T(Ss.Call.is_good(First.call(g, ws))):
  +a = Re.Val.is_good(Fl.Val.nullary(Pg.Program.name.nil()), Re.Place.value{})
  +b = Re.Val.is_good(ws, Re.Place.held{})
  K.and.i(True{} && (a && b), Re.Frames.are_good([St.Hook.frame()]), K.and.i(True{}, a && b, {==}, K.and.i(a, b, {==}, h)), {==})

# no cut of the role has the function of the hook
def Cuts.own(cs: List<&2, Cu.Cut>) -> Data:
  match cs:
    case Nil{}: Unit
    case Con{Cu.Cut{_, _, _, Fl.Block{+u, _, _, _}}, rest}: Gc.And({St.Fn.is_hook(u) == False{} : Bool}, Cuts.own(rest))

def cuts.own(cs: List<&2, Cu.Cut>, +f: Nt.Fn, +g: Nt.Fn, +n: Nat, own: Cuts.own(cs), h: C.Cuts.has(cs, f, g, n)) -> {St.Fn.is_hook(g) == False{} : Bool}:
  match cs own h:
    case Nil{} _ no: Empty.absurd({St.Fn.is_hook(g) == False{} : Bool}, no)
    case Con{Cu.Cut{_, _, _, Fl.Block{+u, _, _, _}}, rest} Tuple{a, _} Inl{Tuple{_, Tuple{e, _}}}: (%e : {St.Fn.is_hook(_) == False{} : Bool}; a)
    case Con{Cu.Cut{_, _, _, Fl.Block{+u, _, _, _}}, rest} Tuple{_, b} Inr{h}: cuts.own(rest, f, g, n, b, h)

# FACT: so the first call stands over the hook
def first.over(+g: Nt.Fn, +vs: Fl.Val, +e: {St.Fn.is_hook(g) == False{} : Bool}) -> Ss.T(St.Call.over(First.call(g, vs))):
  %Equal.sym(Bool, St.Fn.is_hook(g), False{}, e) : Ss.T(Bool.pick(Bool, _, St.Hook.has(Fl.Way.fun{False{}}, Fl.Val.con{Fl.Val.nullary(Pg.Program.name.nil()), vs}, [St.Hook.frame()]), St.Frames.over([St.Hook.frame()])))
  {==}

# FACT: it starts at the cut of its frame, in no step
def chosen.of(o: Pa.Offer, u: Pa.Offer, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Ro.Table(Pa.Offer), +k: U32, +v: Fl.Val, +e: {Ro.Table.get(~Pa.Offer, us, k) == Some{u} : Maybe<&2, Pa.Offer>}, h: St.Offer.same(o, u), +good: Wc.Offer.good(u), +own: Cuts.own(cs), made: Th.Offer.made(o, cs, v)) -> Chosen(cs, bs, us, k, v):
  match o u h made:
    case Pa.Offer{+f, +vs, +hs} Pa.Offer{+f2, +ws, +ks} Tuple{+ef, Tuple{_, +same}} Tuple{+g, Tuple{+has, +ev}}:
      +t = {Wc.levels.tree(vs, ws, same) : Gc.And({Re.Val.tree(vs, True{}) == Re.Val.tree(ws, True{}) : Gc.Tree}, {Fl.Val.length(vs) == Fl.Val.length(ws) : Nat})}
      +el = {L.snd({Re.Val.tree(vs, True{}) == Re.Val.tree(ws, True{}) : Gc.Tree}, {Fl.Val.length(vs) == Fl.Val.length(ws) : Nat}, t) : {Fl.Val.length(vs) == Fl.Val.length(ws) : Nat}}
      (g, (vs, (ws, (ev, (fun.tree(g, vs, ws, t), (Pa.Offer{f2, ws, ks}, (e, ((g, ((%ef : C.Cuts.has(cs, _, g, Fl.Val.length(ws)); %el : C.Cuts.has(cs, f, g, _); has), {==})), (first.good(g, ws, good), first.over(g, ws, cuts.own(cs, f, g, Fl.Val.length(vs), own, has)))))))))))

def chosen(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +v: Fl.Val, made: Th.Offer.made(o, cs, v), +own: Cuts.own(cs), h: Wc.Has(us, k, o)) -> Chosen(cs, bs, us, k, v):
  match h:
    case Tuple{+u, Tuple{e, Tuple{same, +good}}}: chosen.of(o, u, cs, bs, us, k, v, e, same, good, own, made)

# What stays, from its parts
# --------------------------

def Dones(+ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +m: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots(), +w: Nt.Wd) -> Data:
  Hp.Ex(Gc.Tree, z => Gc.And(St.Dones.tree(ds, vs, z), Ah.Holds(z, m, new, old, w)))

def dones.keep(+ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +m: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots(), +n: T.Mem(), +new2: Ke.Spots(), +old2: Ke.Spots(), +k: Ah.Keeps(m, new, old, n, new2, old2), +w: Nt.Wd, h: Dones(ds, vs, m, new, old, w)) -> Dones(ds, vs, n, new2, old2, w):
  match h:
    case Tuple{+z, Tuple{a, b}}: (z, (a, Ah.keep(z, m, new, old, n, new2, old2, k, w, b)))

def holds.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(),
  +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +has: Th.Worker.has(t, cs, [Th.Call{k, o}], ds, qs, ss, m), +fd: St.Dones.fine(ds, vs, cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us),
  +dn: Dones(ds, vs, m, new, old, Mk.Regs.next(r)), +room: Gc.Le(Gc.Regs.hp(r), Hp.Regs.lim(r)), +sp: Wk.Steps(ds, m), +mk: Wk.Makes(m, r), +tk: St.Work.talk(t)) -> Work.holds(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, t, us, k, o, ds, vs, qs, Ss.Here{m, r, g, new, old}):
  ((L.fst(Hp.Ex(Nat, k1 => Gc.And({Nt.Mem.get(m, 38n) == Nt.Wd.num{k1} : Nt.Wd}, St.Small(k1))), Hp.Ex(Nat, e => Gc.And({Nt.Mem.get(m, 39n) == Nt.Wd.adr{e} : Nt.Wd}, Gc.Le(e, Gc.Regs.hp(r)))), mk),
    (ss, ((xs, Ke.st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h)), (has, Ke.st.floor(y, q, max, a, c, ss, xs, m, r, g, new, old, h))))), (fd, (dn, ((Mg.here.live(y, q, max, bl, ps, a, c, ss, xs, m, r, g, new, old, h), En.room.of(r, 0n, room)), (Wk.counts.of(ds, m, r, g, new, old, sp, mk), tk)))))

# FACT: with the place of the call, it is what Work.runs says
def runs.of(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here, w: Work.holds(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, ds, vs, qs, h),
  +i: Nat, +c: Ss.Call, +go: Ss.Go, +ws: T.Mem(), +job: St.Jobs.at(cs, Ss.Fix.bs(x), us, k, i, c), +at: St.Call.at(x, c, go, ws, h)) -> St.Work.runs(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, i, c, ds, vs, qs, go, ws, h):
  match w:
    case Tuple{a, Tuple{b1, Tuple{c1, Tuple{_, Tuple{d1, e1}}}}}: (a, ((job, b1), (c1, (at, (d1, e1)))))

# The code
# --------

def hp.exp(+m: T.Mem(), r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem()) -> {Nt.State.exp(R.St(m, r, g), Rt.Reg(Nt.Reg.hp()), ls) == Some{Nt.Wd.adr{Gc.Regs.hp(r)}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def Mem.one(+m: T.Mem()) -> T.Mem():
  Nt.Wds.set(m, 33n, Nt.Wd.num{1n})

def Mem.two(+m: T.Mem()) -> T.Mem():
  Nt.Wds.set(Mem.one(m), 38n, Nt.Wd.num{0n})

# a call runs, it made nothing yet, and it counts from Reg.hp on
def Mem.start(+m: T.Mem(), +r: Gc.Regs) -> T.Mem():
  Nt.Wds.set(Mem.two(m), 39n, Nt.Wd.adr{Gc.Regs.hp(r)})

def low.busy() -> Ke.Is.low(33n):
  ({==}, ({==}, {==}))

def low.made() -> Ke.Is.low(38n):
  ({==}, ({==}, {==}))

def low.base() -> Ke.Is.low(39n):
  ({==}, ({==}, {==}))

# the code after the three words
def Start.code(+w: Nt.Exp, +l: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.fun{}, w, Nt.Ins.cell{Nt.Cell.frame{}, [Rt.W(Nt.Wd.hdr{2n, Cu.Hook.fn()}), Rt.W(Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}})], Nt.Ins.goto{Sl.Exp.code(w), [w, Rt.W(Nt.Wd.ctor{Pg.Program.name.nil()}), Rt.L(l)]}},
    Nt.Ins.jump{Cu.Hook.fn(), [Wo.Exp.refused(), Rt.W(Nt.Wd.nil{})]})

def start.enter(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +w: Nt.Exp, +l: Nat, +ls: T.Mem(), +gs: R.Funs(), +u: Nat, +z: Nt.Res, go: Do.Does(Start.code(w, l), u, ls, R.St(Mem.start(m, r), r, g), gs, z)) ->
  Do.Does(Wo.Ins.start(w, l), u, ls, R.St(m, r, g), gs, z):
  (33n, (Nt.Wd.num{1n}, (R.St(Mem.one(m), r, g), ({==}, ({==}, (Ke.low.store(y, q, max, a, c, m, r, g, new, old, in, live, 33n, Nt.Wd.num{1n}, low.busy()),
    (38n, (Nt.Wd.num{0n}, (R.St(Mem.two(m), r, g), ({==}, ({==}, (Ke.low.store(y, q, max, a, c, Mem.one(m), r, g, new, old, in, live, 38n, Nt.Wd.num{0n}, low.made()),
      (39n, (Nt.Wd.adr{Gc.Regs.hp(r)}, (R.St(Mem.start(m, r), r, g), ({==}, (hp.exp(Mem.two(m), r, g, ls), (Ke.low.store(y, q, max, a, c, Mem.two(m), r, g, new, old, in, live, 39n, Nt.Wd.adr{Gc.Regs.hp(r)}, low.base()), go))))))))))))))))))

def start.stand(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old)) ->
  Gc.And(Ah.Keeps(m, new, old, Mem.start(m, r), new, old), Ke.Stand(y, q, max, a, c, ss, xs, Mem.start(m, r), r, g, new, old)):
  +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
  +hp = {Nt.Wd.adr{Gc.Regs.hp(r)} : Nt.Wd}
  +s1 = {Ke.low.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h, 33n, Nt.Wd.num{1n}, low.busy()) : Ke.Stand(y, q, max, a, c, ss, xs, Mem.one(m), r, g, new, old)}
  +s2 = {Ke.low.stand(y, q, max, a, c, ss, xs, Mem.one(m), r, g, new, old, in, s1, 38n, Nt.Wd.num{0n}, low.made()) : Ke.Stand(y, q, max, a, c, ss, xs, Mem.two(m), r, g, new, old)}
  +k1 = {Ke.low.keeps(y, q, max, a, c, m, r, g, new, old, in, live, 33n, Nt.Wd.num{1n}, low.busy()) : Ah.Keeps(m, new, old, Mem.one(m), new, old)}
  +k2 = {Ke.low.keeps(y, q, max, a, c, Mem.one(m), r, g, new, old, in, live, 38n, Nt.Wd.num{0n}, low.made()) : Ah.Keeps(Mem.one(m), new, old, Mem.two(m), new, old)}
  +k3 = {Ke.low.keeps(y, q, max, a, c, Mem.two(m), r, g, new, old, in, live, 39n, hp, low.base()) : Ah.Keeps(Mem.two(m), new, old, Mem.start(m, r), new, old)}
  (Ah.keeps.trans(m, new, old, Mem.two(m), new, old, Mem.start(m, r), new, old, Ah.keeps.trans(m, new, old, Mem.one(m), new, old, Mem.two(m), new, old, k1, k2), k3),
    Ke.low.stand(y, q, max, a, c, ss, xs, Mem.two(m), r, g, new, old, in, s2, 39n, hp, low.base()))

# the other low words
def start.low(+m: T.Mem(), +r: Gc.Regs, +i: Nat, +n8: {Nat.is_eq(38n, i) == False{} : Bool}, +n9: {Nat.is_eq(39n, i) == False{} : Bool}) -> Wk.Same(Mem.one(m), Mem.start(m, r), i):
  Equal.trans(Nt.Wd, Nt.Mem.get(Mem.start(m, r), i), Nt.Mem.get(Mem.two(m), i), Nt.Mem.get(Mem.one(m), i), Me.get.other(Mem.two(m), 39n, i, Nt.Wd.adr{Gc.Regs.hp(r)}, n9), Me.get.other(Mem.one(m), 38n, i, Nt.Wd.num{0n}, n8))

def start.other(+m: T.Mem(), +r: Gc.Regs, +i: Nat, +n3: {Nat.is_eq(33n, i) == False{} : Bool}, +n8: {Nat.is_eq(38n, i) == False{} : Bool}, +n9: {Nat.is_eq(39n, i) == False{} : Bool}) -> Wk.Same(m, Mem.start(m, r), i):
  Equal.trans(Nt.Wd, Nt.Mem.get(Mem.start(m, r), i), Nt.Mem.get(Mem.one(m), i), Nt.Mem.get(m, i), start.low(m, r, i, n8, n9), Me.get.other(m, 33n, i, Nt.Wd.num{1n}, n3))

def start.has(+t: Ro.Talk, +cs: List<&2, Cu.Cut>, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +qs: Th.Nexts(), +ss: Th.Seens(), +m: T.Mem(), +r: Gc.Regs, h: Th.Worker.has(t, cs, run, ds, qs, ss, Mem.one(m))) -> Th.Worker.has(t, cs, run, ds, qs, ss, Mem.start(m, r)):
  Wk.has.keep(t, cs, run, ds, qs, ss, Mem.one(m), Mem.start(m, r), start.low(m, r, 32n, {==}, {==}), start.low(m, r, 33n, {==}, {==}), start.low(m, r, 36n, {==}, {==}), start.low(m, r, 37n, {==}, {==}), h)

def start.steps(+ds: List<&2, Th.Call>, +m: T.Mem(), +r: Gc.Regs, +h: Wk.Steps(ds, m)) -> Wk.Steps(ds, Mem.start(m, r)):
  Wk.steps.keep(ds, m, Mem.start(m, r), start.other(m, r, 34n, {==}, {==}, {==}), start.other(m, r, 35n, {==}, {==}, {==}), h)

def start.makes(+m: T.Mem(), +r: Gc.Regs) -> Wk.Makes(Mem.start(m, r), r):
  ((0n, (Equal.trans(Nt.Wd, Nt.Mem.get(Mem.start(m, r), 38n), Nt.Mem.get(Mem.two(m), 38n), Nt.Wd.num{0n}, Me.get.other(Mem.two(m), 39n, 38n, Nt.Wd.adr{Gc.Regs.hp(r)}, {==}), Me.get.same(Mem.one(m), 38n, Nt.Wd.num{0n})), K.le.of_zero(U32.to_nat(1073741824)))),
    (Gc.Regs.hp(r), (Me.get.same(Mem.two(m), 39n, Nt.Wd.adr{Gc.Regs.hp(r)}), K.le.refl(Gc.Regs.hp(r)))))

# The hook's frame
# ----------------

def Hook.words() -> T.Mem():
  [Nt.Wd.hdr{2n, Cu.Hook.fn()}, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}}]

def Hook.trees() -> Gc.Tree:
  Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n, Cu.Hook.fn()}}, Gc.Tree.con{Re.Frames.tree(Nil{}), Gc.Tree.nil{}}}

def Hook.mem(+m: T.Mem(), +r: Gc.Regs) -> T.Mem():
  Nt.Mem.put(Hook.words(), m, Gc.Regs.hp(r))

def Hook.regs(+r: Gc.Regs) -> Gc.Regs:
  Ke.Up(r, Hook.words())

def Hook.wd(+r: Gc.Regs) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Gc.Regs.hp(r), True{}}

# the heap with it
def Hook.here(+y: Rt.Layout, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots()) -> Ss.Here:
  Ss.Here{Hook.mem(m, r), Hook.regs(r), g, Ke.New(y, r, new, Hook.words()), Ke.Old(y, r, old, Hook.words())}

def Hook.made(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots()) -> Data:
  Gc.And({Nt.State.cell(R.St(m, r, g), Nt.Cell.frame{}, Hook.words()) == Nt.Made{Hook.wd(r), R.St(Hook.mem(m, r), Hook.regs(r), g)} : Nt.Made}, Gc.And(Ah.Keeps(m, new, old, Hook.mem(m, r), Ke.New(y, r, new, Hook.words()), Ke.Old(y, r, old, Hook.words())),
    Gc.And(Ah.Holds(Re.Frames.tree([St.Hook.frame()]), Hook.mem(m, r), Ke.New(y, r, new, Hook.words()), Ke.Old(y, r, old, Hook.words()), Hook.wd(r)), Ke.Stand(y, q, max, a, c, ss, xs, Hook.mem(m, r), Hook.regs(r), g, Ke.New(y, r, new, Hook.words()), Ke.Old(y, r, old, Hook.words())))))

def hook.made.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  h: Gc.And(Ah.Cell.made(y, q, max, m, r, g, new, old, Nt.Cell.frame{}, Hook.words(), Hook.trees()), Ke.Stand(y, q, max, a, c, ss, xs, Hook.mem(m, r), Hook.regs(r), g, Ke.New(y, r, new, Hook.words()), Ke.Old(y, r, old, Hook.words())))) -> Hook.made(y, q, max, a, c, ss, xs, m, r, g, new, old):
  ((e, (_, (k, w))), s) = h
  (e, (k, (w, s)))

def hook.made(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +room: Gc.Le(2n+Gc.Regs.hp(r), Hp.Regs.lim(r))) ->
  Hook.made(y, q, max, a, c, ss, xs, m, r, g, new, old):
  hook.made.of(y, q, max, a, c, ss, xs, m, r, g, new, old, Ke.cell.stand(y, fine, q, max, a, c, ss, xs, m, r, g, new, old, in, h, Nt.Cell.frame{}, Hook.words(), Hook.trees(), (Inl{({==}, {==})}, (L.fst(St.Bottom.at(Ss.Here{m, r, g, new, old}), St.Spans.at(Ss.Here{m, r, g, new, old}), Ke.st.floor(y, q, max, a, c, ss, xs, m, r, g, new, old, h)), Unit{})), ({==}, ({==}, {==})), room))

def up.hp(r: Gc.Regs, +ws: T.Mem()) -> {Gc.Regs.hp(Ke.Up(r, ws)) == Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r)) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def up.next(r: Gc.Regs, +ws: T.Mem()) -> {Mk.Regs.next(Ke.Up(r, ws)) == Mk.Regs.next(r) : Nt.Wd}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def up.lim(r: Gc.Regs, +ws: T.Mem(), h: Gc.Le(Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r)), Hp.Regs.lim(r))) -> Gc.Le(Gc.Regs.hp(Ke.Up(r, ws)), Hp.Regs.lim(Ke.Up(r, ws))):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h: h

# FACT: a new cell leaves what the helper has. More words are made
def cell.makes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +ws: T.Mem(), h: Wk.Makes(m, r)) -> Wk.Makes(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Ke.Up(r, ws)):
  match h:
    case Tuple{Tuple{+k, Tuple{a1, sm}}, Tuple{+e, Tuple{b1, le}}}:
      +n = {Nt.Mem.put(ws, m, Gc.Regs.hp(r)) : T.Mem()}
      ((k, (Equal.trans(Nt.Wd, Nt.Mem.get(n, 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{k}, Ke.cell.low(y, q, max, a, c, m, r, g, new, old, in, live, ws, 38n, low.made()), a1), sm)), (e, (Equal.trans(Nt.Wd, Nt.Mem.get(n, 39n), Nt.Mem.get(m, 39n), Nt.Wd.adr{e}, Ke.cell.low(y, q, max, a, c, m, r, g, new, old, in, live, ws, 39n, low.base()), b1),
        (%Equal.sym(Nat, Gc.Regs.hp(Ke.Up(r, ws)), Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r)), up.hp(r, ws)) : Gc.Le(e, _); K.le.trans(e, Gc.Regs.hp(r), Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r)), le, L.le.up(Nv.Wds.length(ws), Gc.Regs.hp(r)))))))

def cell.has(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +ws: T.Mem(), +t: Ro.Talk, +cs: List<&2, Cu.Cut>, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +qs: Th.Nexts(), +ss: Th.Seens(), h: Th.Worker.has(t, cs, run, ds, qs, ss, m)) ->
  Th.Worker.has(t, cs, run, ds, qs, ss, Nt.Mem.put(ws, m, Gc.Regs.hp(r))):
  Wk.has.keep(t, cs, run, ds, qs, ss, m, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Ke.cell.low(y, q, max, a, c, m, r, g, new, old, in, live, ws, 32n, ({==}, ({==}, {==}))), Ke.cell.low(y, q, max, a, c, m, r, g, new, old, in, live, ws, 33n, low.busy()), Ke.cell.low(y, q, max, a, c, m, r, g, new, old, in, live, ws, 36n, ({==}, ({==}, {==}))),
    Ke.cell.low(y, q, max, a, c, m, r, g, new, old, in, live, ws, 37n, ({==}, ({==}, {==}))), h)

def cell.steps(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +a: Nat, +c: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +in: Ke.Slots.in(y, a, c), +live: Hp.Live(y, q, max, r, g, new, old), +ws: T.Mem(), +ds: List<&2, Th.Call>, +h: Wk.Steps(ds, m)) ->
  Wk.Steps(ds, Nt.Mem.put(ws, m, Gc.Regs.hp(r))):
  Wk.steps.keep(ds, m, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Ke.cell.low(y, q, max, a, c, m, r, g, new, old, in, live, ws, 34n, ({==}, ({==}, {==}))), Ke.cell.low(y, q, max, a, c, m, r, g, new, old, in, live, ws, 35n, ({==}, ({==}, {==}))), h)

# The function
# ------------

# the code from the test on. w: the word of the function g with the values vs
# us: any values of the call
def Began(+x: Ss.Fix, +g: Nt.Fn, +vs: Fl.Val, +us: Fl.Val, +ls: T.Mem(), +s: Nt.State, +h: Ss.Here, +gs: R.Funs(), +u: Nat) -> Data:
  Hp.Ex(Ss.Go, go => Hp.Ex(T.Mem(), ws => Gc.And(Do.Does(Start.code(Rt.L(3n), 5n), u, ls, s, gs, Ss.Go.run(u, go, ws, Ss.Here.state(h), gs)), Gc.And(Gc.And({Ss.Go.fn(go) == Some{g} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(go, First.call(g, us)))), Ss.Here.all(h, First.trees(g, vs), ws)))))

def fun.does(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +m: T.Mem(), +r: Gc.Regs, +e: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h2: Ss.Here, +tight: Ss.Here.tight(x, h2), +g: Nt.Fn, +vs: Fl.Val, +us: Fl.Val, +w: Nt.Wd, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w4: Nt.Wd, +kw: Nt.Wd, +gs: R.Funs(), +u: Nat,
  +ec: {Nt.State.cell(R.St(m, r, e), Nt.Cell.frame{}, Hook.words()) == Nt.Made{kw, Ss.Here.state(h2)} : Nt.Made}, +hw: Ss.Here.holds(h2, Re.Tree.of(Fl.Val.fun{g, vs}), w), +hk: Ss.Here.holds(h2, Re.Frames.tree([St.Hook.frame()]), kw), j: Hp.Ex(Va.Ad, i => {w == Va.Tree.word(Re.Tree.of(Fl.Val.fun{g, vs}), i) : Nt.Wd})) ->
  Began(x, g, vs, us, [w0, w1, w2, w, w4], R.St(m, r, e), h2, gs, u):
  match j:
    case Tuple{+i, +ew}:
      +v = {Fl.Val.fun{g, vs} : Fl.Val}
      +n = Fl.Val.length(vs)
      +ls = {[w0, w1, w2, w, w4] : T.Mem()}
      +l6 = {[w0, w1, w2, w, w4, kw] : T.Mem()}
      +h1 = {Ss.Here{m, r, e, new, old} : Ss.Here}
      +nw = {Nt.Wd.ctor{Pg.Program.name.nil()} : Nt.Wd}
      +hd = {Tl.Held.head(n, Nt.Wd.fun{g}, g) : Nt.Wd}
      +ws = {[w, nw, kw] : T.Mem()}
      +l3 = {Sv.exp.loc(h2, 3n, l6, w, {==}) : {Nt.State.exp(Ss.Here.state(h2), Rt.L(3n), l6) == Some{w} : Maybe<&2, Nt.Wd>}}
      (Ss.Go.goto{hd}, (ws, (Inl{(Rk.test.one(h1, Nt.Test.fun{}, Rt.L(3n), ls, w, True{}, Sv.exp.loc(h1, 3n, ls, w, {==}), (%Equal.sym(Nt.Wd, w, Va.Val.word(v, i), ew) : {Nt.Test.run(Nt.Test.fun{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; Va.test.fun(v, i, Nt.Wd.none{}, {==}))),
        (Hook.words(), (kw, (Ss.Here.state(h2), (Se.two.exps(h1, Rt.W(Nt.Wd.hdr{2n, Cu.Hook.fn()}), Rt.W(Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}}), ls, Nt.Wd.hdr{2n, Cu.Hook.fn()}, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}}, Sv.exp.imm(h1, Nt.Wd.hdr{2n, Cu.Hook.fn()}, ls), Sv.exp.imm(h1, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}}, ls)), (ec,
          (ws, (hd, (Sc.exps.con(h2, Rt.L(3n), [Rt.W(nw), Rt.L(5n)], l6, w, [nw, kw], l3, Se.two.exps(h2, Rt.W(nw), Rt.L(5n), l6, nw, kw, Sv.exp.imm(h2, nw, l6), Sv.exp.loc(h2, 5n, l6, kw, {==}))),
            (Tl.fun.code(n, g, Re.Val.tree(vs, True{}), x, fine, h2, tight, Rt.L(3n), l6, i, (%ew : {Nt.State.exp(Ss.Here.state(h2), Rt.L(3n), l6) == Some{_} : Maybe<&2, Nt.Wd>}; l3), (%ew : Ss.Here.holds(h2, Re.Tree.of(v), _); hw)), {==}))))))))))},
        ((Tl.fun.fn(n, g), {==}), Mc.all.con(h2, Re.Tree.of(v), Gc.Tree.con{Re.Tree.of(Fl.Val.nullary(Pg.Program.name.nil())), Gc.Tree.con{Re.Frames.tree([St.Hook.frame()]), Gc.Tree.nil{}}}, w, [nw, kw], hw,
          Mc.all.con(h2, Re.Tree.of(Fl.Val.nullary(Pg.Program.name.nil())), Gc.Tree.con{Re.Frames.tree([St.Hook.frame()]), Gc.Tree.nil{}}, nw, [kw], Sp.leaf.here(h2, nw, {==}), Mc.all.con(h2, Re.Frames.tree([St.Hook.frame()]), Gc.Tree.nil{}, kw, Nil{}, hk, Mc.all.nil(h2))))))))

# The start
# ---------

# the code that Fun.next jumps into, with its locals: the word w is that of the call
def Start.run(+u: Nat, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w: Nt.Wd, +w4: Nt.Wd, +s: Nt.State, +gs: R.Funs()) -> Nt.Res:
  Nt.Ins.run(1n+u, Wo.Ins.start(Rt.L(3n), 5n), [w0, w1, w2, w, w4], s, gs)

# the run and the call
def fun.end(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(),
  +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w: Nt.Wd, +w4: Nt.Wd, +u: Nat, +h2: Ss.Here, +wh: Work.holds(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, t, us, k, o, ds, vs, qs, h2), +tight: Ss.Here.tight(Ss.Fix{y, q, max, bl, ps}, h2),
  +f: Nt.Fn, +v1: Fl.Val, +u1: Fl.Val, +et: {Re.Tree.of(Fl.Val.fun{f, v1}) == Re.Tree.of(Fl.Val.fun{f, u1}) : Gc.Tree}, +job: St.Jobs.at(cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us, k, 0n, First.call(f, u1)), bg: Began(Ss.Fix{y, q, max, bl, ps}, f, v1, u1, [w0, w1, w2, w, w4], R.St(Mem.start(m, r), r, g), h2, gs, u)) ->
  Hp.Ex(Ss.Go, g1 => Hp.Ex(T.Mem(), ws => Gc.And({Start.run(u, w0, w1, w2, w, w4, R.St(m, r, g), gs) == Runs.res(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, u, g1, ws, h2) : Nt.Res}, St.Work.runs(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, t, us, k, o, 0n, First.call(f, u1), ds, vs, qs, g1, ws, h2)))):
  match job bg:
    case Tuple{+u0, Tuple{+e, Tuple{+j, Tuple{+good, +over}}}} Tuple{+go, Tuple{+ws, Tuple{+does, Tuple{+fn, +all}}}}:
      +ls = {[w0, w1, w2, w, w4] : T.Mem()}
      +z = {Ss.Go.run(u, go, ws, Ss.Here.state(h2), gs) : Nt.Res}
      (go, (ws, (Do.does.ok(Wo.Ins.start(Rt.L(3n), 5n), u, ls, R.St(m, r, g), gs, z, start.enter(y, q, max, a, c, m, r, g, new, old, in, live, Rt.L(3n), 5n, ls, gs, u, z, does)),
        runs.of(Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, c}, cs, pg, t, us, k, o, ds, vs, qs, h2, wh, 0n, First.call(f, u1), go, ws, (u0, (e, (j, (good, over)))), (fn, (tight, ((%et : Ss.Here.all(h2, Gc.Tree.con{_, Gc.Tree.con{Re.Tree.of(Fl.Val.nullary(Pg.Program.name.nil())), Gc.Tree.con{Re.Frames.tree([St.Hook.frame()]), Gc.Tree.nil{}}}}, ws); all), good)))))))

# the function g runs
def start.fun(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, bl, ps}), +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(),
  +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +has: Th.Worker.has(t, cs, [Th.Call{k, o}], ds, qs, ss, Mem.one(m)), +fd: St.Dones.fine(ds, vs, cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us), +dn: Dones(ds, vs, m, new, old, Mk.Regs.next(r)),
  +sp: Wk.Steps(ds, m), +tk: St.Work.talk(t), +room: Gc.Le(2n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w: Nt.Wd, +w4: Nt.Wd, +u: Nat, +v: Fl.Val, +hw: Ah.Holds(Re.Tree.of(v), m, new, old, w), ch: Chosen(cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us, k, v), hm: Hook.made(y, q, max, a, c, ss, xs, Mem.start(m, r), r, g, new, old)) ->
  Started(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, t, us, k, o, ds, vs, qs, u, Start.run(u, w0, w1, w2, w, w4, R.St(m, r, g), gs)):
  match ch hm:
    case Tuple{+f, Tuple{+v1, Tuple{+u1, Tuple{+ev, Tuple{+et, +job}}}}} Tuple{+ec, Tuple{+k2, Tuple{+hk, +s2}}}:
      +x = {Ss.Fix{y, q, max, bl, ps} : Ss.Fix}
      +m3 = {Mem.start(m, r) : T.Mem()}
      +n = {Hook.mem(m3, r) : T.Mem()}
      +r2 = {Hook.regs(r) : Gc.Regs}
      +new2 = {Ke.New(y, r, new, Hook.words()) : Ke.Spots()}
      +old2 = {Ke.Old(y, r, old, Hook.words()) : Ke.Spots()}
      +h2 = {Hook.here(y, m3, r, g, new, old) : Ss.Here}
      +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
      +both = {start.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h) : Gc.And(Ah.Keeps(m, new, old, m3, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m3, r, g, new, old))}
      +k1 = {L.fst(Ah.Keeps(m, new, old, m3, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m3, r, g, new, old), both) : Ah.Keeps(m, new, old, m3, new, old)}
      +kp = {Ah.keeps.trans(m, new, old, m3, new, old, n, new2, old2, k1, k2) : Ah.Keeps(m, new, old, n, new2, old2)}
      +rm = {up.lim(r, Hook.words(), room) : Gc.Le(Gc.Regs.hp(r2), Hp.Regs.lim(r2))}
      +l2 = {Mg.here.live(y, q, max, bl, ps, a, c, ss, xs, n, r2, g, new2, old2, s2) : Ss.Here.live(x, h2)}
      +tight = {(l2, En.room.of(r2, 0n, rm)) : Ss.Here.tight(x, h2)}
      +fv = {Fl.Val.fun{f, v1} : Fl.Val}
      +hv = {(%ev : Ss.Here.holds(h2, Re.Tree.of(_), w); Ah.keep(Re.Tree.of(v), m, new, old, n, new2, old2, kp, w, hw)) : Ss.Here.holds(h2, Re.Tree.of(fv), w)}
      +wh = {holds.of(y, q, max, bl, ps, gs, b, a, c, cs, pg, t, us, k, o, ds, vs, qs, ss, xs, n, r2, g, new2, old2, s2, cell.has(y, q, max, a, c, m3, r, g, new, old, in, live, Hook.words(), t, cs, [Th.Call{k, o}], ds, qs, ss, start.has(t, cs, [Th.Call{k, o}], ds, qs, ss, m, r, has)), fd,
        (%Equal.sym(Nt.Wd, Mk.Regs.next(r2), Mk.Regs.next(r), up.next(r, Hook.words())) : Dones(ds, vs, n, new2, old2, _); dones.keep(ds, vs, m, new, old, n, new2, old2, kp, Mk.Regs.next(r), dn)), rm,
        cell.steps(y, q, max, a, c, m3, r, g, new, old, in, live, Hook.words(), ds, start.steps(ds, m, r, sp)), cell.makes(y, q, max, a, c, m3, r, g, new, old, in, live, Hook.words(), start.makes(m, r)), tk) :
        Work.holds(St.Role{x, gs, b, Sl2.Slots{a, c}, cs, pg}, t, us, k, o, ds, vs, qs, h2)}
      (h2, (wh, Inr{(First.call(f, u1), fun.end(y, q, max, bl, ps, gs, b, a, c, in, cs, pg, t, us, k, o, ds, vs, qs, m, r, g, new, old, live, w0, w1, w2, w, w4, u, h2, wh, tight, f, v1, u1, et, job,
        fun.does(x, fine, m3, r, g, new, old, h2, tight, f, v1, u1, w, w0, w1, w2, w4, Hook.wd(r), gs, u, ec, hv, hk, Va.tree.word(Re.Tree.of(fv), h2, w, Sp.tree.value(fv), hv))))}))

# FACT a: from the jump of Fun.next into Ins.start, in one step. w: the word of the call o that the talk has at the ticket k; us: the calls of the
# program that those of the talk stand for. u: the steps left
def start(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, bl, ps}), +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +same: St.Works.same(St.Talk.work(t), us), +good: Wc.Works.good(us), +own: Cuts.own(cs), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(),
  +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +has: Th.Worker.has(t, cs, [Th.Call{k, o}], ds, qs, ss, Mem.one(m)), +fd: St.Dones.fine(ds, vs, cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us), +dn: Dones(ds, vs, m, new, old, Mk.Regs.next(r)),
  +sp: Wk.Steps(ds, m), +tk: St.Work.talk(t), +room: Gc.Le(2n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w: Nt.Wd, +w4: Nt.Wd, +u: Nat, +v: Fl.Val, +hw: Ah.Holds(Re.Tree.of(v), m, new, old, w), made: Th.Next.made(Some{o}, cs, v)) ->
  Started(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, t, us, k, o, ds, vs, qs, u, Start.run(u, w0, w1, w2, w, w4, R.St(m, r, g), gs)):
  match made:
    # Fun.next could not make the call: the offer has a value that the other side can not send (Th.Next.made), so its word is opq
    case Inl{+eq}:
      +m3 = {Mem.start(m, r) : T.Mem()}
      +ls = {[w0, w1, w2, w, w4] : T.Mem()}
      +h3 = {Ss.Here{m3, r, g, new, old} : Ss.Here}
      +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
      +both = {start.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h) : Gc.And(Ah.Keeps(m, new, old, m3, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m3, r, g, new, old))}
      +k1 = {L.fst(Ah.Keeps(m, new, old, m3, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m3, r, g, new, old), both) : Ah.Keeps(m, new, old, m3, new, old)}
      +s3 = {L.snd(Ah.Keeps(m, new, old, m3, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m3, r, g, new, old), both) : Ke.Stand(y, q, max, a, c, ss, xs, m3, r, g, new, old)}
      +no = {Nt.Wd.fun{Nt.Fn.rt{Sl.Rt.done()}} : Nt.Wd}
      +z = {Gc.Fn.run(u, Cu.Hook.fn(), [no, Nt.Wd.nil{}], R.St(m3, r, g), gs) : Nt.Res}
      +ew = {Va.leaf.word(h3, Nt.Wd.opq{}, w, (%eq : Ss.Here.holds(h3, Re.Tree.of(_), w); Ah.keep(Re.Tree.of(v), m, new, old, m3, new, old, k1, w, hw))) : {w == Nt.Wd.opq{} : Nt.Wd}}
      (h3, (holds.of(y, q, max, bl, ps, gs, b, a, c, cs, pg, t, us, k, o, ds, vs, qs, ss, xs, m3, r, g, new, old, s3, start.has(t, cs, [Th.Call{k, o}], ds, qs, ss, m, r, has), fd, dones.keep(ds, vs, m, new, old, m3, new, old, k1, Mk.Regs.next(r), dn),
          K.le.trans(Gc.Regs.hp(r), 2n+Gc.Regs.hp(r), Hp.Regs.lim(r), L.le.up(2n, Gc.Regs.hp(r)), room), start.steps(ds, m, r, sp), start.makes(m, r), tk),
        Inl{Do.does.ok(Wo.Ins.start(Rt.L(3n), 5n), u, ls, R.St(m, r, g), gs, z, start.enter(y, q, max, a, c, m, r, g, new, old, in, live, Rt.L(3n), 5n, ls, gs, u, z,
          Inr{(Rk.test.one(h3, Nt.Test.fun{}, Rt.L(3n), ls, w, False{}, Sv.exp.loc(h3, 3n, ls, w, {==}), (%Equal.sym(Nt.Wd, w, Nt.Wd.opq{}, ew) : {Nt.Test.run(Nt.Test.fun{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; {==})),
            ([no, Nt.Wd.nil{}], (Se.two.exps(h3, Wo.Exp.refused(), Rt.W(Nt.Wd.nil{}), ls, no, Nt.Wd.nil{}, Sv.exp.imm(h3, no, ls), Sv.exp.imm(h3, Nt.Wd.nil{}, ls)), {==})))}))}))
    case Inr{+mo}:
      +m3 = {Mem.start(m, r) : T.Mem()}
      +both = {start.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h) : Gc.And(Ah.Keeps(m, new, old, m3, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m3, r, g, new, old))}
      start.fun(y, q, max, bl, ps, fine, gs, b, a, c, in, cs, pg, t, us, k, o, ds, vs, qs, ss, xs, m, r, g, new, old, h, has, fd, dn, sp, tk, room, w0, w1, w2, w, w4, u, v, hw,
        chosen(cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us, k, o, v, mo, own, Wc.works.at(St.Talk.work(t), us, k, o, same, good, Wk.has.call(t, cs, k, o, ds, qs, ss, Mem.one(m), has))),
        hook.made(y, Mg.fix.layout(y, q, max, bl, ps, fine), q, max, a, c, ss, xs, m3, r, g, new, old, in, L.snd(Ah.Keeps(m, new, old, m3, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m3, r, g, new, old), both), room))

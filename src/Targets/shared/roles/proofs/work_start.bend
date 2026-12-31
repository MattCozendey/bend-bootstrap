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
        Gc.And(Hp.Ex(Gc.Tree, z => Gc.And(St.Dones.tree(ds, vs, z), St.Next.holds(h, z))), Gc.And(Ss.Here.tight(x, h), Wk.Work.counts(ds, h)))))

def Runs.res(r: St.Role, +u: Nat, +o: Ss.Go, +ws: T.Mem(), +h: Ss.Here) -> Nt.Res:
  Ss.Go.run(u, o, ws, Ss.Here.state(h), Mr.Funs.of(r))

# HOW IT GOES ON. The call of us at the ticket k runs, or it has no value: then the hook gets the word of Done.tree(None)
def Started(+r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +u: Nat, +z: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, h => Gc.And(Work.holds(r, t, us, k, o, ds, vs, qs, h), Gc.Alt({z == Runs.res(r, u, Ss.Go.jump{Cu.Hook.fn()}, [Nt.Wd.fun{Nt.Fn.rt{Sl.Rt.done()}}, Nt.Wd.nil{}], h) : Nt.Res},
    Hp.Ex(Ss.Call, c => Hp.Ex(Ss.Go, g => Hp.Ex(T.Mem(), ws => Gc.And({z == Runs.res(r, u, g, ws, h) : Nt.Res}, St.Work.runs(r, t, us, k, o, c, ds, vs, qs, g, ws, h))))))))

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
  Hp.Ex(Nt.Fn, g => Hp.Ex(Fl.Val, vs => Hp.Ex(Fl.Val, ws => Gc.And({v == Fl.Val.fun{g, vs} : Fl.Val}, Gc.And({Re.Tree.of(Fl.Val.fun{g, vs}) == Re.Tree.of(Fl.Val.fun{g, ws}) : Gc.Tree}, St.Jobs.at(cs, bs, us, k, First.call(g, ws)))))))

def first.good(+g: Nt.Fn, +ws: Fl.Val, +h: Ss.T(Re.Val.is_good(ws, Re.Place.held{}))) -> Ss.T(Ss.Call.is_good(First.call(g, ws))):
  +a = Re.Val.is_good(Fl.Val.nullary(Pg.Program.name.nil()), Re.Place.value{})
  +b = Re.Val.is_good(ws, Re.Place.held{})
  K.and.i(True{} && (a && b), Re.Frames.are_good([St.Hook.frame()]), K.and.i(True{}, a && b, {==}, K.and.i(a, b, {==}, h)), {==})

# FACT: it starts at the cut of its frame, in no step
def chosen.of(o: Pa.Offer, u: Pa.Offer, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Ro.Table(Pa.Offer), +k: U32, +v: Fl.Val, +e: {Ro.Table.get(~Pa.Offer, us, k) == Some{u} : Maybe<&2, Pa.Offer>}, h: St.Offer.same(o, u), +good: Wc.Offer.good(u), made: Th.Offer.made(o, cs, v)) -> Chosen(cs, bs, us, k, v):
  match o u h made:
    case Pa.Offer{+f, +vs, +hs} Pa.Offer{+f2, +ws, +ks} Tuple{+ef, Tuple{_, +same}} Tuple{+g, Tuple{+has, +ev}}:
      +t = {Wc.levels.tree(vs, ws, same) : Gc.And({Re.Val.tree(vs, True{}) == Re.Val.tree(ws, True{}) : Gc.Tree}, {Fl.Val.length(vs) == Fl.Val.length(ws) : Nat})}
      +el = {L.snd({Re.Val.tree(vs, True{}) == Re.Val.tree(ws, True{}) : Gc.Tree}, {Fl.Val.length(vs) == Fl.Val.length(ws) : Nat}, t) : {Fl.Val.length(vs) == Fl.Val.length(ws) : Nat}}
      (g, (vs, (ws, (ev, (fun.tree(g, vs, ws, t), (Pa.Offer{f2, ws, ks}, (e, ((g, (0n, ((%ef : C.Cuts.has(cs, _, g, Fl.Val.length(ws)); %el : C.Cuts.has(cs, f, g, _); has), {==}))), first.good(g, ws, good)))))))))

def chosen(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +v: Fl.Val, made: Th.Offer.made(o, cs, v), h: Wc.Has(us, k, o)) -> Chosen(cs, bs, us, k, v):
  match h:
    case Tuple{+u, Tuple{e, Tuple{same, +good}}}: chosen.of(o, u, cs, bs, us, k, v, e, same, good, made)

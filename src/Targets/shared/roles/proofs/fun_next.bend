# roles: Next.law of steps.bend
# =============================
#
# Fun.next of a helper with any number of steps. work_room_next.bend gives the room for a cell of 2 words, queue_next.bend the next call that somebody needs,
# and work_start.bend its first step. FACT next: together this is what Work.next says.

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
import ./cut_own.bend as Co2
import ./work_counts.bend as Wk
import ./work_start.bend as Ws
import ./work_any.bend as Wy
import ./work_room.bend as Wr
import ./work_room_next.bend as Wrn
import ./work_real.bend as Wre
import ./work_mix.bend as Mi
import ./steps.bend as Sb
import ./queue_spec.bend as Q
import ./queue_next.bend as Qn
import ./queue_proof.bend as Qp
import ./queue_calls.bend as Qa
import ./queue_submit.bend as Qs
import ./queue_facts.bend as Qf
import ./queue_run.bend as Qr
import ./slots_number.bend as Nu
import ./talk_slots.bend as Ts
import ./commands_held.bend as Ch
import ./field_spec.bend as S
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A

# The levels of the call that starts
# ----------------------------------

def Good(+x: Fl.Val) -> Data:
  Ss.T(Re.Val.is_good(x, Re.Place.value{}))

def Held(+x: Fl.Val) -> Data:
  Ss.T(Re.Val.is_good(x, Re.Place.held{}))

def Kinded(+x: Fl.Val) -> Bool:
  Bool.or(Fl.Val.is_term(x), St.Val.is_list(x))

# a level that stands for the good level x, and is a term or a list of terms
def level.good(+x: Fl.Val, +y: Fl.Val, +g: Good(x), +k: {Kinded(y) == True{} : Bool}, h: St.Level.same(x, y)) -> Good(y):
  match h:
    case Inl{+e}: (%e : Good(_); g)
    case Inr{+e}:
      +k2 = {(%Equal.sym(Fl.Val, Fl.Val.con{x, Fl.Val.nil{}}, y, e) : {Kinded(_) == True{} : Bool}; k) : {Kinded(Fl.Val.con{x, Fl.Val.nil{}}) == True{} : Bool}}
      %e : Good(_)
      K.and.i(Fl.Val.is_term(x) && Re.Val.is_good(x, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(x), Re.Val.is_good(x, Re.Place.value{}), K.and.l(Fl.Val.is_term(x), True{}, k2), g), {==})

def levels.good(vs: Fl.Val, us: Fl.Val, h: St.Levels.same(vs, us), g: Held(vs), k: Ss.T(St.Levels.are_kinds(us))) -> Held(us):
  match vs us h g k:
    case Fl.Val.nil{} Fl.Val.nil{} _ _ _: {==}
    case Fl.Val.con{+x, +xs} Fl.Val.con{+y, +ys} Tuple{l, m} +g1 +k1:
      K.and.i(Re.Val.is_good(y, Re.Place.value{}), Re.Val.is_good(ys, Re.Place.held{}), level.good(x, y, K.and.l(Re.Val.is_good(x, Re.Place.value{}), Re.Val.is_good(xs, Re.Place.held{}), g1), K.and.l(Kinded(y), St.Levels.are_kinds(ys), k1), l),
        levels.good(xs, ys, m, K.and.r(Re.Val.is_good(x, Re.Place.value{}), Re.Val.is_good(xs, Re.Place.held{}), g1), K.and.r(Kinded(y), St.Levels.are_kinds(ys), k1)))
    case Fl.Val.lab{+k0} +us1 h1 _ _: Empty.absurd(Held(us1), h1)
    case Fl.Val.rfl{} +us1 h1 _ _: Empty.absurd(Held(us1), h1)
    case Fl.Val.opq{} +us1 h1 _ _: Empty.absurd(Held(us1), h1)
    case Fl.Val.tup{+q0, +x0, +y0} +us1 h1 _ _: Empty.absurd(Held(us1), h1)
    case Fl.Val.ctor{+k0, +w0} +us1 h1 _ _: Empty.absurd(Held(us1), h1)
    case Fl.Val.nat{+n0} +us1 h1 _ _: Empty.absurd(Held(us1), h1)
    case Fl.Val.u32{+u0} +us1 h1 _ _: Empty.absurd(Held(us1), h1)
    case Fl.Val.word{+n0, +w0} +us1 h1 _ _: Empty.absurd(Held(us1), h1)
    case Fl.Val.odd{+k0} +us1 h1 _ _: Empty.absurd(Held(us1), h1)
    case Fl.Val.fun{+f0, +w0} +us1 h1 _ _: Empty.absurd(Held(us1), h1)
    case Fl.Val.exp{+f0, +w0} +us1 h1 _ _: Empty.absurd(Held(us1), h1)
    case Fl.Val.nil{} Fl.Val.con{+x0, +xs0} h1 _ _: Empty.absurd(Held(Fl.Val.con{x0, xs0}), h1)
    case Fl.Val.nil{} Fl.Val.lab{+k0} h1 _ _: Empty.absurd(Held(Fl.Val.lab{k0}), h1)
    case Fl.Val.nil{} Fl.Val.rfl{} h1 _ _: Empty.absurd(Held(Fl.Val.rfl{}), h1)
    case Fl.Val.nil{} Fl.Val.opq{} h1 _ _: Empty.absurd(Held(Fl.Val.opq{}), h1)
    case Fl.Val.nil{} Fl.Val.tup{+q0, +x0, +y0} h1 _ _: Empty.absurd(Held(Fl.Val.tup{q0, x0, y0}), h1)
    case Fl.Val.nil{} Fl.Val.ctor{+k0, +w0} h1 _ _: Empty.absurd(Held(Fl.Val.ctor{k0, w0}), h1)
    case Fl.Val.nil{} Fl.Val.nat{+n0} h1 _ _: Empty.absurd(Held(Fl.Val.nat{n0}), h1)
    case Fl.Val.nil{} Fl.Val.u32{+u0} h1 _ _: Empty.absurd(Held(Fl.Val.u32{u0}), h1)
    case Fl.Val.nil{} Fl.Val.word{+n0, +w0} h1 _ _: Empty.absurd(Held(Fl.Val.word{n0, w0}), h1)
    case Fl.Val.nil{} Fl.Val.odd{+k0} h1 _ _: Empty.absurd(Held(Fl.Val.odd{k0}), h1)
    case Fl.Val.nil{} Fl.Val.fun{+f0, +w0} h1 _ _: Empty.absurd(Held(Fl.Val.fun{f0, w0}), h1)
    case Fl.Val.nil{} Fl.Val.exp{+f0, +w0} h1 _ _: Empty.absurd(Held(Fl.Val.exp{f0, w0}), h1)
    case Fl.Val.con{+x, +xs} Fl.Val.nil{} h1 _ _: Empty.absurd(Held(Fl.Val.nil{}), h1)
    case Fl.Val.con{+x, +xs} Fl.Val.lab{+k0} h1 _ _: Empty.absurd(Held(Fl.Val.lab{k0}), h1)
    case Fl.Val.con{+x, +xs} Fl.Val.rfl{} h1 _ _: Empty.absurd(Held(Fl.Val.rfl{}), h1)
    case Fl.Val.con{+x, +xs} Fl.Val.opq{} h1 _ _: Empty.absurd(Held(Fl.Val.opq{}), h1)
    case Fl.Val.con{+x, +xs} Fl.Val.tup{+q0, +x0, +y0} h1 _ _: Empty.absurd(Held(Fl.Val.tup{q0, x0, y0}), h1)
    case Fl.Val.con{+x, +xs} Fl.Val.ctor{+k0, +w0} h1 _ _: Empty.absurd(Held(Fl.Val.ctor{k0, w0}), h1)
    case Fl.Val.con{+x, +xs} Fl.Val.nat{+n0} h1 _ _: Empty.absurd(Held(Fl.Val.nat{n0}), h1)
    case Fl.Val.con{+x, +xs} Fl.Val.u32{+u0} h1 _ _: Empty.absurd(Held(Fl.Val.u32{u0}), h1)
    case Fl.Val.con{+x, +xs} Fl.Val.word{+n0, +w0} h1 _ _: Empty.absurd(Held(Fl.Val.word{n0, w0}), h1)
    case Fl.Val.con{+x, +xs} Fl.Val.odd{+k0} h1 _ _: Empty.absurd(Held(Fl.Val.odd{k0}), h1)
    case Fl.Val.con{+x, +xs} Fl.Val.fun{+f0, +w0} h1 _ _: Empty.absurd(Held(Fl.Val.fun{f0, w0}), h1)
    case Fl.Val.con{+x, +xs} Fl.Val.exp{+f0, +w0} h1 _ _: Empty.absurd(Held(Fl.Val.exp{f0, w0}), h1)

# The call of us at the ticket k
# ------------------------------

def Vals(u: Pa.Offer) -> Fl.Val:
  match u:
    case Pa.Offer{_, vs, _}: vs

def call.good(o: Pa.Offer, u: Pa.Offer, +cs: List<&2, Cu.Cut>, +v: Fl.Val, h: St.Offer.same(o, u), +gv: Good(v), made: Th.Offer.made(o, cs, v), +k: Ss.T(St.Levels.are_kinds(Vals(u)))) -> Wc.Offer.good(u):
  match o u h made k:
    case Pa.Offer{+f, +vs, +hs} Pa.Offer{+g, +us, +ks} Tuple{_, Tuple{_, l}} Tuple{+c, Tuple{_, +e}} +k1: levels.good(vs, us, l, (%e : Good(_); gv), k1)

# v is no value, or us has a good call for o
def Made(+us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +cs: List<&2, Cu.Cut>, +v: Fl.Val) -> Data:
  Gc.Alt({v == Fl.Val.opq{} : Fl.Val}, Gc.And(Th.Offer.made(o, cs, v), Wc.Has(us, k, o)))

def mixed.of(u: Pa.Offer, +e: {St.Levels.are_kinds(Vals(u)) == False{} : Bool}) -> St.Offer.mixed(u):
  match u e:
    case Pa.Offer{_, _, _} e1: e1

def made.if(d: Bool, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +u: Pa.Offer, +v: Fl.Val, +e: {St.Levels.are_kinds(Vals(u)) == d : Bool}, +g: {Ro.Table.get(~Pa.Offer, us, k) == Some{u} : Maybe<&2, Pa.Offer>}, +h: St.Offer.same(o, u), +gv: Good(v), +mo: Th.Offer.made(o, cs, v)) -> Gc.Alt(St.Works.wrong(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, us), Made(us, k, o, cs, v)):
  match d e:
    case False{} +e1: Inl{(k, (u, (g, Inr{Inr{mixed.of(u, e1)}})))}
    case True{} +e1: Inr{Inr{(mo, (u, (g, (h, call.good(o, u, cs, v, h, gv, mo, e1)))))}}

def made.both(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +v: Fl.Val, +gv: Good(v), +mo: Th.Offer.made(o, cs, v), m: Maybe<&2, Pa.Offer>, +e: {Ro.Table.get(~Pa.Offer, us, k) == m : Maybe<&2, Pa.Offer>}, h: Mi.Both(Some{o}, m)) -> Gc.Alt(St.Works.wrong(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, us), Made(us, k, o, cs, v)):
  match m e h:
    case Some{+u} +e1 +h1: made.if(St.Levels.are_kinds(Vals(u)), y, q, max, bl, ps, gs, b, a, cs, pg, us, k, o, u, v, {==}, e1, h1, gv, mo)
    case None{} _ h1: Empty.absurd(Gc.Alt(St.Works.wrong(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, us), Made(us, k, o, cs, v)), h1)

# FACT: one of us is wrong, or the call has a place
def made.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +same: St.Works.same(St.Talk.work(t), us), +k: U32, +o: Pa.Offer, +e: {Ro.Table.get(~Pa.Offer, St.Talk.work(t), k) == Some{o} : Maybe<&2, Pa.Offer>}, +v: Fl.Val, +gv: Good(v), made: Th.Next.made(Some{o}, cs, v)) -> Gc.Alt(St.Works.wrong(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, us), Made(us, k, o, cs, v)):
  match made:
    case Inl{+eq}: Inr{Inl{eq}}
    case Inr{+mo}: made.both(y, q, max, bl, ps, gs, b, a, cs, pg, us, k, o, v, gv, mo, Ro.Table.get(~Pa.Offer, us, k), {==}, (%e : Mi.Both(_, Ro.Table.get(~Pa.Offer, us, k)); Mi.same.at(St.Talk.work(t), us, k, same)))

# The call starts
# ---------------

# work_start.start, where only the call that starts needs a place in us
def start(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, bl, ps}), +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +own: Co2.Cuts.own(cs), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(),
  +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +has: Th.Worker.has(t, cs, [Th.Call{k, o}], ds, qs, ss, Ws.Mem.one(m)), +fd: St.Dones.fine(ds, vs, cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us), +dn: Ws.Dones(ds, vs, m, new, old, Mk.Regs.next(r)),
  +sp: Wk.Steps(ds, m), +tk: St.Work.talk(t), +room: Gc.Le(2n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w: Nt.Wd, +w4: Nt.Wd, +u: Nat, +v: Fl.Val, +hw: Ah.Holds(Re.Tree.of(v), m, new, old, w), made: Made(us, k, o, cs, v)) ->
  Ws.Started(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, t, us, k, o, ds, vs, qs, u, Ws.Start.run(u, w0, w1, w2, w, w4, R.St(m, r, g), gs)):
  match made:
    # Fun.next could not make the call: the offer has a value that the other side can not send (Th.Next.made), so its word is opq
    case Inl{+eq}:
      +m3 = {Ws.Mem.start(m, r) : T.Mem()}
      +ls = {[w0, w1, w2, w, w4] : T.Mem()}
      +h3 = {Ss.Here{m3, r, g, new, old} : Ss.Here}
      +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
      +both = {Ws.start.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h) : Gc.And(Ah.Keeps(m, new, old, m3, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m3, r, g, new, old))}
      +k1 = {L.fst(Ah.Keeps(m, new, old, m3, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m3, r, g, new, old), both) : Ah.Keeps(m, new, old, m3, new, old)}
      +s3 = {L.snd(Ah.Keeps(m, new, old, m3, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m3, r, g, new, old), both) : Ke.Stand(y, q, max, a, c, ss, xs, m3, r, g, new, old)}
      +no = {Nt.Wd.fun{Nt.Fn.rt{Sl.Rt.done()}} : Nt.Wd}
      +z = {Gc.Fn.run(u, Cu.Hook.fn(), [no, Nt.Wd.nil{}], R.St(m3, r, g), gs) : Nt.Res}
      +ew = {Va.leaf.word(h3, Nt.Wd.opq{}, w, (%eq : Ss.Here.holds(h3, Re.Tree.of(_), w); Ah.keep(Re.Tree.of(v), m, new, old, m3, new, old, k1, w, hw))) : {w == Nt.Wd.opq{} : Nt.Wd}}
      (h3, (Ws.holds.of(y, q, max, bl, ps, gs, b, a, c, cs, pg, t, us, k, o, ds, vs, qs, ss, xs, m3, r, g, new, old, s3, Ws.start.has(t, cs, [Th.Call{k, o}], ds, qs, ss, m, r, has), fd, Ws.dones.keep(ds, vs, m, new, old, m3, new, old, k1, Mk.Regs.next(r), dn),
          K.le.trans(Gc.Regs.hp(r), 2n+Gc.Regs.hp(r), Hp.Regs.lim(r), L.le.up(2n, Gc.Regs.hp(r)), room), Ws.start.steps(ds, m, r, sp), Ws.start.makes(m, r), tk),
        Inl{Do.does.ok(Wo.Ins.start(Rt.L(3n), 5n), u, ls, R.St(m, r, g), gs, z, Ws.start.enter(y, q, max, a, c, m, r, g, new, old, in, live, Rt.L(3n), 5n, ls, gs, u, z,
          Inr{(Rk.test.one(h3, Nt.Test.fun{}, Rt.L(3n), ls, w, False{}, Sv.exp.loc(h3, 3n, ls, w, {==}), (%Equal.sym(Nt.Wd, w, Nt.Wd.opq{}, ew) : {Nt.Test.run(Nt.Test.fun{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; {==})),
            ([no, Nt.Wd.nil{}], (Se.two.exps(h3, Wo.Exp.refused(), Rt.W(Nt.Wd.nil{}), ls, no, Nt.Wd.nil{}, Sv.exp.imm(h3, no, ls), Sv.exp.imm(h3, Nt.Wd.nil{}, ls)), {==})))}))}))
    case Inr{Tuple{+mo, +hu}}:
      +m3 = {Ws.Mem.start(m, r) : T.Mem()}
      +both = {Ws.start.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h) : Gc.And(Ah.Keeps(m, new, old, m3, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m3, r, g, new, old))}
      Ws.start.fun(y, q, max, bl, ps, fine, gs, b, a, c, in, cs, pg, t, us, k, o, ds, vs, qs, ss, xs, m, r, g, new, old, h, has, fd, dn, sp, tk, room, w0, w1, w2, w, w4, u, v, hw,
        Ws.chosen(cs, Ss.Fix.bs(Ss.Fix{y, q, max, bl, ps}), us, k, o, v, mo, own, hu),
        Ws.hook.made(y, Mg.fix.layout(y, q, max, bl, ps, fine), q, max, a, c, ss, xs, m3, r, g, new, old, in, L.snd(Ah.Keeps(m, new, old, m3, new, old), Ke.Stand(y, q, max, a, c, ss, xs, m3, r, g, new, old), both), room))

# Steps
# -----

# enough steps for Fun.next, when there is room
def Cost() -> Nat:
  Nat.add(Nu.Room(), 3n+Qs.Count())

def Len(+qs: Th.Nexts()) -> Nat:
  List.length(&2, Th.Next, qs)

def sub.back(n: Nat, +b: Nat) -> Gc.Le(n, Nat.add(b, Nat.sub(n, b))):
  match n b:
    case 0n _: K.le.of_zero(Nat.add(b, Nat.sub(0n, b)))
    case 1n+(+p) 0n: K.le.refl(1n+p)
    case 1n+(+p) 1n+(+c): sub.back(p, c)

# i steps, u left after the first step of the call
def fuel.start(+i: Nat, +u: Nat, +n: Nat, +c: Nat, +room: Nat, +lr: Gc.Le(n, room), +up: Gc.Le(1n+u, i), +lo: Gc.Le(Nat.sub(i, 1n+n), 1n+u)) -> Sb.Fuel(Nat.add(room, 3n+c), i, u):
  (K.le.lt(u, i, up), L.lin([i, n, Nat.sub(i, 1n+n), u, room, c], L.V{0n}, L.P{L.P{L.V{4n}, L.P{L.C{3n}, L.V{5n}}}, L.V{3n}}, [L.F{L.V{0n}, L.P{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}}, L.F{L.V{2n}, L.P{L.C{1n}, L.V{3n}}}, L.F{L.V{1n}, L.V{4n}}], (sub.back(i, 1n+n), (lo, (lr, Unit{}))), {==}))

def fuel.over(+i: Nat, +u: Nat, +n: Nat, +c: Nat, +room: Nat, +lr: Gc.Le(n, room), +up: Gc.Le(1n+u, i), +lo: Gc.Le(Nat.sub(i, 1n+n), u)) -> Sb.Fuel(Nat.add(room, 3n+c), i, u):
  fuel.start(i, u, n, c, room, lr, up, K.le.trans(Nat.sub(i, 1n+n), u, 1n+u, lo, L.le.up(1n, u)))

def fuel.few(+i: Nat, +n: Nat, +c: Nat, +room: Nat, +lr: Gc.Le(n, room), +lt: Gc.Lt(i, Nat.add(n, 3n+c))) -> Gc.Lt(i, Nat.add(room, 3n+c)):
  K.lt.le.lt(i, Nat.add(n, 3n+c), Nat.add(room, 3n+c), lt, L.le.right(n, room, 3n+c, lr))

# How it goes on
# --------------

def all.refused(+h: Ss.Here) -> Ss.Here.all(h, St.Refused.trees(), [Nt.Wd.fun{Nt.Fn.rt{Sl.Rt.done()}}, Nt.Wd.nil{}]):
  Mc.all.con(h, Gc.Tree.leaf{Nt.Wd.fun{Nt.Fn.rt{Sl.Rt.done()}}}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.nil{}}, Gc.Tree.nil{}}, Nt.Wd.fun{Nt.Fn.rt{Sl.Rt.done()}}, [Nt.Wd.nil{}], Sp.leaf.here(h, Nt.Wd.fun{Nt.Fn.rt{Sl.Rt.done()}}, {==}),
    Mc.all.con(h, Gc.Tree.leaf{Nt.Wd.nil{}}, Gc.Tree.nil{}, Nt.Wd.nil{}, Nil{}, Sp.leaf.here(h, Nt.Wd.nil{}, {==}), Mc.all.nil(h)))

# FACT: what Ins.start comes to is an end of Work.next. u: the steps left
def started(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +k: U32, +o: Pa.Offer, +rest: Th.Nexts(), +u: Nat, +i: Nat, +z: Nt.Res, +fu: Sb.Fuel(Cost(), i, u), +lt: Gc.Le(1n+Len(rest), Len(qs)), h: Ws.Started(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, k, o, ds, vs, rest, u, z)) -> Sb.Work.next(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, Sb.Idle.near(qs), Cost(), i, z):
  match h:
    case Tuple{+h1, Tuple{Tuple{+ke, Tuple{+fd, Tuple{+dn, Tuple{+ti, Tuple{+cn, +tk}}}}}, Inl{+e}}}:
      Inr{Inr{Inr{Inr{Inl{(k, (o, (ds, (vs, (rest, (Ss.Go.jump{Cu.Hook.fn()}, ([Nt.Wd.fun{Nt.Fn.rt{Sl.Rt.done()}}, Nt.Wd.nil{}], (h1, (u, (e, (fu, (Inl{K.le.lt(Len(rest), Len(qs), lt)}, (ke, (fd, (dn, (({==}, (ti, all.refused(h1))), (cn, tk)))))))))))))))))}}}}}
    case Tuple{+h1, Tuple{_, Inr{Tuple{+c, Tuple{+g, Tuple{+ws, Tuple{+e, runs}}}}}}}:
      Inr{Inr{Inr{Inl{(k, (o, (0n, (c, (ds, (vs, (rest, (g, (ws, (h1, (u, (e, (fu, (Inl{K.le.lt(Len(rest), Len(qs), lt)}, runs))))))))))))))}}}}

# The words below the slots stay
# ------------------------------

def left.flat(+m: T.Mem(), +n: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots(), lf: Q.Left(m, new, old, n)) -> {Nt.Mem.get(n, 1n) == Nt.Mem.get(m, 1n) : Nt.Wd}:
  match lf:
    case Tuple{_, Tuple{+w, _}}: Ch.words.at(31n, 1n, m, n, 0n, {==}, w)

def left.done(+m: T.Mem(), +n: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots(), lf: Q.Left(m, new, old, n)) -> {Nt.Mem.get(n, 34n) == Nt.Mem.get(m, 34n) : Nt.Wd}:
  match lf:
    case Tuple{_, Tuple{_, Tuple{+w, _}}}: Ch.words.at(3n, 1n, m, n, 33n, {==}, w)

def left.turns(+m: T.Mem(), +n: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots(), lf: Q.Left(m, new, old, n)) -> {Nt.Mem.get(n, 35n) == Nt.Mem.get(m, 35n) : Nt.Wd}:
  match lf:
    case Tuple{_, Tuple{_, Tuple{+w, _}}}: Ch.words.at(3n, 2n, m, n, 33n, {==}, w)

def left.keeps(+m: T.Mem(), +n: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots(), lf: Q.Left(m, new, old, n)) -> Ah.Keeps(m, new, old, n, new, old):
  (k, _) = lf
  k

def flats.keep(+m: T.Mem(), +n: T.Mem(), +max: Nat, +e: {Nt.Mem.get(n, 1n) == Nt.Mem.get(m, 1n) : Nt.Wd}, h: Ah.Flats(m, max)) -> Ah.Flats(n, max):
  (+ds, a) = h
  (ds, (%Equal.sym(Nt.Wd, Nt.Mem.get(n, 1n), Nt.Mem.get(m, 1n), e) : A.Flat.is(_, ds, max); a))

# No call is left
# ---------------

def near.last(qs: Th.Nexts()) -> Sb.Near.less(Sb.Idle.near(qs), Sb.Last.near(Nil{})):
  match qs:
    case Nil{}: Inr{({==}, Inl{{==}})}
    case Con{_, _}: Inl{{==}}

def over.last(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +n: T.Mem(), +ss: Th.Seens(), +xs: T.Slots(), +tb: Th.Table(ss, xs, n, new, old, a, Qs.Count()), +has: Th.Worker.has(t, cs, Nil{}, ds, Nil{}, ss, n), +lf: Q.Left(m, new, old, n), +fl: St.Floor.at(Ss.Here{m, r, g, new, old}),
  h: Sb.Work.idle(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, ds, vs, qs, Ss.Here{m, r, g, new, old})) -> Sb.Work.last(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, Nil{}, St.Stop.none{}, ds, vs, Nil{}, Nt.Wd.nil{}, Ss.Here{n, r, g, new, old}):
  match h:
    case Tuple{_, Tuple{+fd, Tuple{+dn, Tuple{Tuple{Tuple{+live, +flat}, +room}, Tuple{Tuple{Tuple{+low, +few}, _}, +tk}}}}}:
      +kp = {left.keeps(m, n, new, old, lf) : Ah.Keeps(m, new, old, n, new, old)}
      +k1 = {(Unit{}, (ss, ((xs, tb), (has, Ke.floor.mem(r, g, m, new, old, n, new, old, kp, fl))))) : St.Work.keeps(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, Nil{}, ds, Nil{}, Ss.Here{n, r, g, new, old})}
      +k2 = {((live, flats.keep(m, n, max, left.flat(m, n, new, old, lf), flat)), room) : Ss.Here.tight(Ss.Fix{y, q, max, bl, ps}, Ss.Here{n, r, g, new, old})}
      +k3 = {Sp.leaf.here(Ss.Here{n, r, g, new, old}, Nt.Wd.nil{}, {==}) : Ss.Here.holds(Ss.Here{n, r, g, new, old}, Gc.Tree.leaf{Nt.Wd.nil{}}, Nt.Wd.nil{})}
      +k4 = {Ws.dones.keep(ds, vs, m, new, old, n, new, old, kp, Mk.Regs.next(r), dn) : Ws.Dones(ds, vs, n, new, old, Mk.Regs.next(r))}
      +k5 = {Equal.trans(Nt.Wd, Nt.Mem.get(n, 34n), Nt.Mem.get(m, 34n), Nt.Wd.num{Wk.Len(ds)}, left.done(m, n, new, old, lf), low) : {Nt.Mem.get(n, 34n) == Nt.Wd.num{Wk.Len(ds)} : Nt.Wd}}
      ((k1, Unit{}), (fd, (k4, ((k2, k3), ((k5, K.lt.weak(Wk.Len(ds), Wo.Done.most(), few)), tk)))))

def over(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +n: T.Mem(), +u: Nat, +i: Nat, +z: Nt.Res, +e: {z == Gc.Fn.run(u, Nt.Fn.rt{Wo.Code.finish(b)}, [Nt.Wd.nil{}], R.St(n, r, g), gs) : Nt.Res}, +fu: Sb.Fuel(Cost(), i, u), +ss: Th.Seens(), +xs: T.Slots(), +tb: Th.Table(ss, xs, n, new, old, a, Qs.Count()), +has: Th.Worker.has(t, cs, Nil{}, ds, Nil{}, ss, n), +lf: Q.Left(m, new, old, n), +fl: St.Floor.at(Ss.Here{m, r, g, new, old}),
  h: Sb.Work.idle(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, ds, vs, qs, Ss.Here{m, r, g, new, old})) -> Sb.Work.next(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, Sb.Idle.near(qs), Cost(), i, z):
  Inr{Inr{Inr{Inr{Inr{Inr{(Nil{}, (St.Stop.none{}, (ds, (vs, (Nil{}, (Nt.Wd.nil{}, (Ss.Here{n, r, g, new, old}, (u, (e, (fu, (near.last(qs), over.last(y, q, max, bl, ps, gs, b, a, cs, pg, t, us, ds, vs, qs, m, r, g, new, old, n, ss, xs, tb, has, lf, fl, h))))))))))))}}}}}}

# A call starts
# -------------

def started.or(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +k: U32, +o: Pa.Offer, +rest: Th.Nexts(), +v: Fl.Val, +i: Nat, +z: Nt.Res, w: Gc.Alt(St.Works.wrong(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, us), Made(us, k, o, cs, v)), go: Made(us, k, o, cs, v) -> Sb.Work.next(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, Sb.Idle.near(qs), Cost(), i, z)) -> Sb.Work.next(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, Sb.Idle.near(qs), Cost(), i, z):
  match w:
    case Inl{x}: Inl{x}
    case Inr{x}: go(x)

def starts(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, bl, ps}), +own: Co2.Cuts.own(cs), +in: Ke.Slots.in(y, a, Qs.Count()), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +same: St.Works.same(St.Talk.work(t), us), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +n: T.Mem(), j: Nat, +some: Gc.Le(1n, j), +i: Nat, +z: Nt.Res, +k: U32, +o: Pa.Offer, +rest: Th.Nexts(), +st: Nat, +w: Nt.Wd, +e: {z == Nt.Ins.run(j, Wo.Ins.start(Rt.L(3n), 5n), Qn.Locs(k, st, w), R.St(n, r, g), gs) : Nt.Res}, +up: Gc.Le(j, i), +lo: Gc.Le(Nat.sub(i, 1n+Len(qs)), j), +few: Gc.Le(Len(qs), Nu.Room()), +lt: Gc.Le(1n+Len(rest), Len(qs)),
  +v: Fl.Val, +mo: Th.Next.made(Some{o}, cs, v), +gv: Good(v), +hw: Ah.Holds(Re.Tree.of(v), n, new, old, w), +ss: Th.Seens(), +xs: T.Slots(), +tb: Th.Table(ss, xs, n, new, old, a, Qs.Count()), +has: Th.Worker.has(t, cs, [Th.Call{k, o}], ds, rest, ss, Ws.Mem.one(n)), +lf: Q.Left(m, new, old, n), +fl: St.Floor.at(Ss.Here{m, r, g, new, old}), +ro: Gc.Le(2n+Gc.Regs.hp(r), Hp.Regs.lim(r)), h: Sb.Work.idle(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, ds, vs, qs, Ss.Here{m, r, g, new, old})) -> Sb.Work.next(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, Sb.Idle.near(qs), Cost(), i, z):
  match j some e up lo h:
    case 0n s1 _ _ _ _: K.ff(Sb.Work.next(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, Sb.Idle.near(qs), Cost(), i, z), s1)
    case 1n+(+u) _ +e1 +up1 +lo1 Tuple{_, Tuple{+fd, Tuple{+dn, Tuple{Tuple{Tuple{+live, +flat}, +room}, Tuple{+cn, +tk}}}}}:
      +kp = {left.keeps(m, n, new, old, lf) : Ah.Keeps(m, new, old, n, new, old)}
      started.or(y, q, max, bl, ps, gs, b, a, cs, pg, t, us, ds, vs, qs, k, o, rest, v, i, z, made.of(y, q, max, bl, ps, gs, b, a, cs, pg, t, us, same, k, o, Wk.has.call(t, cs, k, o, ds, rest, ss, Ws.Mem.one(n), has), v, gv, mo),
        +mk => started(y, q, max, bl, ps, gs, b, a, cs, pg, t, us, ds, vs, qs, k, o, rest, u, i, z, fuel.start(i, u, Len(qs), Qs.Count(), Nu.Room(), few, up1, lo1), lt,
          (%Equal.sym(Nt.Res, z, Ws.Start.run(u, S.Wd.u32(k), Nt.Wd.num{Nu.Ticket(k)}, Nt.Wd.num{1n+st}, w, Nt.Wd.num{0n}, R.St(n, r, g), gs), e1) : Ws.Started(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, k, o, ds, vs, rest, u, _);
            start(y, q, max, bl, ps, fine, gs, b, a, Qs.Count(), in, cs, pg, t, us, own, k, o, ds, vs, rest, ss, xs, n, r, g, new, old, (live, (flats.keep(m, n, max, left.flat(m, n, new, old, lf), flat), (tb, Ke.floor.mem(r, g, m, new, old, n, new, old, kp, fl)))), has, fd,
              Ws.dones.keep(ds, vs, m, new, old, n, new, old, kp, Mk.Regs.next(r), dn), Wk.steps.keep(ds, m, n, left.done(m, n, new, old, lf), left.turns(m, n, new, old, lf), cn), tk, ro, S.Wd.u32(k), Nt.Wd.num{Nu.Ticket(k)}, Nt.Wd.num{1n+st}, w, Nt.Wd.num{0n}, u, v, hw, mk))))

# The queue
# ---------

# how the end of the queue goes on
def went.over(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Qf.Works(), +rst: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +same: St.Works.same(work, us), +eo: {open == Nil{} : Ro.Table(Ro.Open)}, +sn: Th.Calls.seen(ds, work), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +fl: St.Floor.at(Ss.Here{m, r, g, new, old}), +ro: Gc.Le(2n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +few: Gc.Le(Len(qs), Nu.Room()), +i: Nat, +z: Nt.Res, +n: T.Mem(), +u: Nat, +ss: Th.Seens(), +xs: T.Slots(), +e: {z == Gc.Fn.run(u, Nt.Fn.rt{Wo.Code.finish(b)}, [Nt.Wd.nil{}], R.St(n, r, g), gs) : Nt.Res}, +lo: Gc.Le(Nat.sub(i, 1n+Len(qs)), u), +up: Gc.Le(1n+u, i), +tb: Th.Table(ss, xs, n, new, old, a, Qs.Count()), +hs: Qs.Has(got, work, cs, Nil{}, Nil{}, ss, n), +lf: Q.Left(m, new, old, n), +df: Qa.Differ(Th.Calls.names(ds, Th.Nexts.names(Nil{}))), h: Sb.Work.idle(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, us, ds, vs, qs, Ss.Here{m, r, g, new, old})) -> Sb.Work.next(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, us, Sb.Idle.near(qs), Cost(), i, z):
  over(y, q, max, bl, ps, gs, b, a, cs, pg, Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, us, ds, vs, qs, m, r, g, new, old, n, u, i, z, e, fuel.over(i, u, Len(qs), Qs.Count(), Nu.Room(), few, up, lo), ss, xs, tb, Qa.done.in(Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, cs, Nil{}, ds, Nil{}, ss, n, sn, df, Qp.has.of(got, sent, lent, wait, open, work, rst, asked, cs, Nil{}, Nil{}, ss, n, eo, hs)), lf, fl, h)

def went.start(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, bl, ps}), +own: Co2.Cuts.own(cs), +in: Ke.Slots.in(y, a, Qs.Count()), +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Qf.Works(), +rst: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +same: St.Works.same(work, us), +eo: {open == Nil{} : Ro.Table(Ro.Open)}, +sn: Th.Calls.seen(ds, work), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +fl: St.Floor.at(Ss.Here{m, r, g, new, old}), +ro: Gc.Le(2n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +few: Gc.Le(Len(qs), Nu.Room()), +i: Nat, +z: Nt.Res, +t: U32, +o: Pa.Offer, +rest: Th.Nexts(), +lt: Gc.Le(1n+Len(rest), Len(qs)), +n: T.Mem(), +u: Nat, +w: Nt.Wd, +st: Nat, +ss: Th.Seens(), +xs: T.Slots(), +e: {z == Nt.Ins.run(u, Wo.Ins.start(Rt.L(3n), 5n), Qn.Locs(t, st, w), R.St(n, r, g), gs) : Nt.Res}, +lo: Gc.Le(Nat.sub(i, 1n+Len(qs)), u), +up: Gc.Le(u, i), +some: Gc.Le(1n, u),
  +v: Fl.Val, +mo: Th.Next.made(Some{o}, cs, v), +gv: Good(v), +hw: Ah.Holds(Re.Tree.of(v), n, new, old, w), +tb: Th.Table(ss, xs, n, new, old, a, Qs.Count()), +hs: Qs.Has(got, work, cs, [Th.Call{t, o}], rest, ss, Qn.Busied(n)), +lf: Q.Left(m, new, old, n), +df: Qa.Differ(Th.Calls.names([Th.Call{t, o}], Th.Calls.names(ds, Th.Nexts.names(rest)))), h: Sb.Work.idle(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, us, ds, vs, qs, Ss.Here{m, r, g, new, old})) -> Sb.Work.next(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, us, Sb.Idle.near(qs), Cost(), i, z):
  starts(y, q, max, bl, ps, gs, b, a, cs, pg, fine, own, in, Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, us, ds, vs, qs, same, m, r, g, new, old, n, u, some, i, z, t, o, rest, st, w, e, up, lo, few, lt, v, mo, gv, hw, ss, xs, tb, Qa.done.in(Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, cs, [Th.Call{t, o}], ds, rest, ss, Qn.Busied(n), sn, df, Qp.has.of(got, sent, lent, wait, open, work, rst, asked, cs, [Th.Call{t, o}], rest, ss, Qn.Busied(n), eo, hs)), lf, fl, ro, h)

# FACT: ql: those of the queue that are left
def went(ql: Th.Nexts(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, bl, ps}), +own: Co2.Cuts.own(cs), +in: Ke.Slots.in(y, a, Qs.Count()), +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Qf.Works(), +rst: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +same: St.Works.same(work, us), +eo: {open == Nil{} : Ro.Table(Ro.Open)}, +sn: Th.Calls.seen(ds, work), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +fl: St.Floor.at(Ss.Here{m, r, g, new, old}), +ro: Gc.Le(2n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +few: Gc.Le(Len(qs), Nu.Room()), +i: Nat, +z: Nt.Res, +lq: Gc.Le(Len(ql), Len(qs)), +df: Qa.Differ(Th.Calls.names(ds, Th.Nexts.names(ql))), +h: Sb.Work.idle(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, us, ds, vs, qs, Ss.Here{m, r, g, new, old}), w: Qn.Went(ql, b, a, r, g, new, old, cs, gs, got, work, m, Nat.sub(i, 1n+Len(qs)), i, z)) -> Sb.Work.next(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, us, Sb.Idle.near(qs), Cost(), i, z):
  match ql lq df w:
    case Nil{} _ +df1 Tuple{+n, Tuple{+u, Tuple{+ss, Tuple{+xs, Tuple{+e, Tuple{Tuple{+lo, +up}, Tuple{+tb, Tuple{+hs, +lf}}}}}}}}: went.over(y, q, max, bl, ps, gs, b, a, cs, pg, got, sent, lent, wait, open, work, rst, asked, us, ds, vs, qs, same, eo, sn, m, r, g, new, old, fl, ro, few, i, z, n, u, ss, xs, e, lo, up, tb, hs, lf, df1, h)
    case Con{Th.Next{+t, Some{+o}}, +rest} +lt +df1 Tuple{+n, Tuple{+u, Tuple{+w1, Tuple{+st, Tuple{+ss, Tuple{+xs, Tuple{+e, Tuple{Tuple{+lo, Tuple{+up, +some}}, Tuple{Tuple{+v, Tuple{+mo, Tuple{+gv, +hw}}}, Tuple{Tuple{+tb, _}, Tuple{+hs, Tuple{_, +lf}}}}}}}}}}}}:
      went.start(y, q, max, bl, ps, gs, b, a, cs, pg, fine, own, in, got, sent, lent, wait, open, work, rst, asked, us, ds, vs, qs, same, eo, sn, m, r, g, new, old, fl, ro, few, i, z, t, o, rest, lt, n, u, w1, st, ss, xs, e, lo, up, some, v, mo, gv, hw, tb, hs, lf, Qa.turned(Con{Th.Next{t, Some{o}}, rest}, ds, df1), h)
    case Con{Th.Next{+t, None{}}, +rest} +lt +df1 w1: went(rest, y, q, max, bl, ps, gs, b, a, cs, pg, fine, own, in, got, sent, lent, wait, open, work, rst, asked, us, ds, vs, qs, same, eo, sn, m, r, g, new, old, fl, ro, few, i, z, K.le.trans(Len(rest), 1n+Len(rest), Len(qs), L.le.up(1n, Len(rest)), lt), Qa.differ.drop(ds, t, Th.Nexts.names(rest), df1), h, w1)

def any(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, bl, ps}), +own: Co2.Cuts.own(cs), +in: Ke.Slots.in(y, a, Qs.Count()), +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Qf.Works(), +rst: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +same: St.Works.same(work, us), +eo: {open == Nil{} : Ro.Table(Ro.Open)}, +sn: Th.Calls.seen(ds, work), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +fl: St.Floor.at(Ss.Here{m, r, g, new, old}), +ro: Gc.Le(2n+Gc.Regs.hp(r), Hp.Regs.lim(r)), +few: Gc.Le(Len(qs), Nu.Room()), +i: Nat, +z: Nt.Res, +df: Qa.Differ(Th.Calls.names(ds, Th.Nexts.names(qs))), +h: Sb.Work.idle(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, us, ds, vs, qs, Ss.Here{m, r, g, new, old}), w: Qn.Any(qs, i, b, a, r, g, new, old, cs, gs, got, work, m, Nat.sub(i, 1n+Len(qs)), i, z)) -> Sb.Work.next(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, us, Sb.Idle.near(qs), Cost(), i, z):
  match w:
    case Inl{Tuple{+e, +lt}}: Inr{Inl{(e, fuel.few(i, Len(qs), Qs.Count(), Nu.Room(), few, lt))}}
    case Inr{w1}: went(qs, y, q, max, bl, ps, gs, b, a, cs, pg, fine, own, in, got, sent, lent, wait, open, work, rst, asked, us, ds, vs, qs, same, eo, sn, m, r, g, new, old, fl, ro, few, i, z, K.le.refl(Len(qs)), df, h, w1)

# Fun.next with room
# ------------------

def room.le(r: Gc.Regs, h: Gc.Regs.room(r, 2n)) -> Gc.Le(2n+Gc.Regs.hp(r), Hp.Regs.lim(r)):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h1: h1

# all that the queue asks for
def parts(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, bl, ps}), +own: Co2.Cuts.own(cs), +in: Ke.Slots.in(y, a, Qs.Count()), +here: Qr.Found(Qn.Next(b, a, Qs.Count()), gs), +free: Qr.Found(Sl2.Fun.free(Wo.Code.slots(b), Sl2.Slots{a, Qs.Count()}), gs), +trim: Qr.Found(Sl2.Fun.trim(Wo.Code.slots(b), Sl2.Slots{a, Qs.Count()}), gs), +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Qf.Works(), +rst: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +same: St.Works.same(work, us), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +fl: St.Floor.at(Ss.Here{m, r, g, new, old}), +ro: Qn.Free(r, Gc.Regs.end(r)), +live: Hp.Live(y, q, max, r, g, new, old), +few: Gc.Le(Len(qs), Nu.Room()), +i: Nat, +ss: Th.Seens(), +xs: T.Slots(), +tb: Th.Table(ss, xs, m, new, old, a, Qs.Count()), +h: Sb.Work.idle(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, us, ds, vs, qs, Ss.Here{m, r, g, new, old}),
  d: Gc.And(Th.Worker.has(Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, cs, Nil{}, Nil{}, qs, ss, m), Gc.And(Qa.Dones(Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, ds), Qa.Differ(Th.Calls.names(ds, Th.Nexts.names(qs)))))) -> Sb.Work.next(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, us, Sb.Idle.near(qs), Cost(), i, Qn.Run(b, i, m, r, g, gs)):
  match d:
    case Tuple{Tuple{+hg, Tuple{Tuple{+eo, +hd}, Tuple{Tuple{+hb, Tuple{+hf, +hl}}, Tuple{_, Tuple{+hs, +hn}}}}}, Tuple{+sn, +df}}:
      any(y, q, max, bl, ps, gs, b, a, cs, pg, fine, own, in, got, sent, lent, wait, open, work, rst, asked, us, ds, vs, qs, same, eo, sn, m, r, g, new, old, fl, room.le(r, K.p2.fst(Gc.Regs.room(r, 2n), Gc.Le(Hp.Regs.lim(r), Gc.Regs.end(r)), ro)), few, i, Qn.Run(b, i, m, r, g, gs), df, h,
        Qn.next.any(qs, i, b, a, Gc.Regs.end(r), r, g, new, old, cs, gs, Ke.in.a(y, a, Qs.Count(), in), Ke.low.cells(y, q, max, a, Qs.Count(), r, g, new, old, in, live), Ke.place(y, q, max, a, Qs.Count(), r, g, new, old, in, live), ro, here, free, trim, m, ss, xs, tb, got, work, hg, hd, hb, hf, hl, hs, hn, Nat.sub(i, 1n+Len(qs)), i, K.le.refl(i), K.le.refl(Nat.sub(i, 1n+Len(qs)))))

def opened(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, bl, ps}), +own: Co2.Cuts.own(cs), +in: Ke.Slots.in(y, a, Qs.Count()), +here: Qr.Found(Qn.Next(b, a, Qs.Count()), gs), +free: Qr.Found(Sl2.Fun.free(Wo.Code.slots(b), Sl2.Slots{a, Qs.Count()}), gs), +trim: Qr.Found(Sl2.Fun.trim(Wo.Code.slots(b), Sl2.Slots{a, Qs.Count()}), gs), t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +same: St.Works.same(St.Talk.work(t), us), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +ro: Qn.Free(r, Gc.Regs.end(r)), +live: Hp.Live(y, q, max, r, g, new, old), +i: Nat, +h: Sb.Work.idle(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, ds, vs, qs, Ss.Here{m, r, g, new, old}), ke: St.Work.keeps(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, Nil{}, ds, qs, Ss.Here{m, r, g, new, old})) -> Sb.Work.next(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, Sb.Idle.near(qs), Cost(), i, Qn.Run(b, i, m, r, g, gs)):
  match t same h ke:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rst, +asked} +same1 +h1 Tuple{_, Tuple{+ss, Tuple{Tuple{+xs, +tb}, Tuple{+has, +fl}}}}:
      parts(y, q, max, bl, ps, gs, b, a, cs, pg, fine, own, in, here, free, trim, got, sent, lent, wait, open, work, rst, asked, us, ds, vs, qs, same1, m, r, g, new, old, fl, ro, live, Qa.queue.few(Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, cs, Nil{}, ds, qs, ss, m, has), i, ss, xs, tb, h1, Qa.done.out(Ro.Talk{got, sent, lent, wait, open, work, rst, asked}, cs, ds, qs, ss, m, has))

# FACT: from the room to an end of Work.next
def roomy(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, bl, ps}), +own: Co2.Cuts.own(cs), +in: Ke.Slots.in(y, a, Qs.Count()), +here: Qr.Found(Qn.Next(b, a, Qs.Count()), gs), +free: Qr.Found(Sl2.Fun.free(Wo.Code.slots(b), Sl2.Slots{a, Qs.Count()}), gs), +trim: Qr.Found(Sl2.Fun.trim(Wo.Code.slots(b), Sl2.Slots{a, Qs.Count()}), gs), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +same: St.Works.same(St.Talk.work(t), us), h: Ss.Here, +i: Nat, +ro: Q.Place.room(Wrn.Place(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, h)), at0: Sb.Work.idle(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, ds, vs, qs, h)) -> Sb.Work.next(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, Sb.Idle.near(qs), Cost(), i, Wrn.Run(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, i, h)):
  match h ro at0:
    case Ss.Here{+m, +r, +g, +new, +old} +ro1 Tuple{+ke, Tuple{+fd, Tuple{+dn, Tuple{Tuple{Tuple{+live, +flat}, +room}, +rs}}}}:
      opened(y, q, max, bl, ps, gs, b, a, cs, pg, fine, own, in, here, free, trim, t, us, ds, vs, qs, same, m, r, g, new, old, ro1, live, i, (ke, (fd, (dn, (((live, flat), room), rs)))), ke)

# With room or without
# --------------------

# enough steps for all of it
def Big(+r: St.Role) -> Nat:
  Nat.add(Wrn.Steps(r), Cost())

def big.few(+s: Nat, +c: Nat, +n: Nat, +m: Nat, +le: Gc.Le(n, Nat.add(s, m)), +lt: Gc.Lt(m, c)) -> Gc.Lt(n, Nat.add(s, c)):
  K.le.lt(n, Nat.add(s, c), L.lin([s, c, n, m], L.P{L.C{1n}, L.V{2n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.V{2n}, L.P{L.V{0n}, L.V{3n}}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{1n}}], (le, (K.lt.le(m, c, lt), Unit{})), {==}))

def big.fuel(+s: Nat, +c: Nat, +n: Nat, +m: Nat, +mn: Gc.Le(m, n), +le: Gc.Le(n, Nat.add(s, m)), +k: Nat, f: Sb.Fuel(c, m, k)) -> Sb.Fuel(Nat.add(s, c), n, k):
  (+lt, +lo) = f
  (K.lt.le.lt(k, m, n, lt, mn), L.lin([s, c, n, m, k], L.V{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{4n}}, [L.F{L.V{2n}, L.P{L.V{0n}, L.V{3n}}}, L.F{L.V{3n}, L.P{L.V{1n}, L.V{4n}}}], (le, (lo, Unit{})), {==}))

def near.closes(+qs: Th.Nexts()) -> Sb.Near.less(Sb.Idle.near(qs), Sb.Last.near(qs)):
  Inr{({==}, Inl{{==}})}

def joined(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, bl, ps}), +own: Co2.Cuts.own(cs), +in: Ke.Slots.in(y, a, Qs.Count()), +here: Qr.Found(Qn.Next(b, a, Qs.Count()), gs), +free: Qr.Found(Sl2.Fun.free(Wo.Code.slots(b), Sl2.Slots{a, Qs.Count()}), gs), +trim: Qr.Found(Sl2.Fun.trim(Wo.Code.slots(b), Sl2.Slots{a, Qs.Count()}), gs), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +same: St.Works.same(St.Talk.work(t), us), +n: Nat, +e: Nt.Res, h: Wrn.Ends(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, ds, vs, qs, n, e)) -> Sb.Work.next(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, Sb.Idle.near(qs), Big(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}), n, e):
  match h:
    case Inl{Tuple{+w, +lt}}: Inr{Inl{(w, K.lt.add(n, Wrn.Steps(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}), Cost(), lt))}}
    case Inr{Inl{w}}: Inr{Inr{Inl{Inl{w}}}}
    case Inr{Inr{Inl{Tuple{+h2, Tuple{+m, Tuple{+ee, Tuple{Tuple{+mn, +le}, Tuple{+ro, +at2}}}}}}}}:
      %Equal.sym(Nt.Res, e, Wrn.Run(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, m, h2), ee) : Sb.Work.next(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, Sb.Idle.near(qs), Big(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}), n, _)
      Wy.moved(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, Sb.Idle.near(qs), Cost(), Big(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}), n, m, Wrn.Run(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, m, h2), lt => big.few(Wrn.Steps(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}), Cost(), n, m, le, lt), +k => f => big.fuel(Wrn.Steps(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}), Cost(), n, m, mn, le, k, f), roomy(y, q, max, bl, ps, gs, b, a, cs, pg, fine, own, in, here, free, trim, t, us, ds, vs, qs, same, h2, m, ro, at2))
    case Inr{Inr{Inr{Tuple{+w, Tuple{+h2, Tuple{+m, Tuple{+ee, Tuple{Tuple{+lt, +le}, last}}}}}}}}:
      Inr{Inr{Inr{Inr{Inr{Inr{(Nil{}, (St.Stop.next{}, (ds, (vs, (qs, (w, (h2, (m, (ee, ((lt, K.le.trans(n, Nat.add(Wrn.Steps(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}), m), Nat.add(Big(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}), m), le, L.le.right(Wrn.Steps(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}), Big(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}), m, K.le.add(Wrn.Steps(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}), Cost())))), (near.closes(qs), last)))))))))))}}}}}}

# FACT: Fun.next of a helper whose slots start at a
def next.at(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +bl: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, bl, ps}), +own: Co2.Cuts.own(cs), +in: Ke.Slots.in(y, a, Qs.Count()), +here: Qr.Found(Qn.Next(b, a, Qs.Count()), gs), +free: Qr.Found(Sl2.Fun.free(Wo.Code.slots(b), Sl2.Slots{a, Qs.Count()}), gs), +trim: Qr.Found(Sl2.Fun.trim(Wo.Code.slots(b), Sl2.Slots{a, Qs.Count()}), gs), +y0: Rt.Layout, +asks: Wr.Role.asks(y0, St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +same: St.Works.same(St.Talk.work(t), us), +h: Ss.Here, +at0: Sb.Work.idle(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, ds, vs, qs, h), +n: Nat) -> Sb.Work.next(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, t, us, Sb.Idle.near(qs), Big(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}), n, Wrn.Run(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, n, h)):
  joined(y, q, max, bl, ps, gs, b, a, cs, pg, fine, own, in, here, free, trim, t, us, ds, vs, qs, same, n, Wrn.Run(St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, n, h), Wrn.next(y0, St.Role{Ss.Fix{y, q, max, bl, ps}, gs, b, Sl2.Slots{a, Qs.Count()}, cs, pg}, asks, here, t, us, ds, vs, qs, h, at0, n))


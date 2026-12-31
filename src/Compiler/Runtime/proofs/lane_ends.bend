# collector of a lane: the functions of the end of a turn
# =======================================================
#
# Rt.output and what it calls, Rt.strict with the array functions that read one element, name no
# place of the layout. So in the program of a lane they do what they do in that for one lane
# (lane_regs.bend). Rt.done names one place, the end of the nursery. FACT done: it runs as the code
# with the number of the lane there does.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu
import ../../../Session/impl.bend as Sn
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../../../Program/impl.bend as Pg
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_does.bend as D
import ./gc_funs.bend as Fu
import ./lane_regs.bend as R
import ./lane_sweep.bend as Sw
import ./lane_room.bend as Lm
import ./lane_reserve.bend as Rv
import ./lane_whole.bend as W

def Funs() -> Data:
  List<&2, Nt.Fun>

def Words() -> Data:
  List<&2, Nt.Wd>

def Strict.fun() -> Nt.Fun:
  Rt.Norm.of(Rt.Rt.strict(), 1n, Rt.A(Rt.Strict.fields()), 0n, Nt.Wd.odd{Pg.Program.name.unit()})

def End.funs() -> List<&2, Nat>:
  [2n, 8n, 19n, 20n, Nu.n27(), Nu.n28(), Nu.n29(), Nu.n30(), Nu.n31(), Nu.n72(), Nu.n73(), Nu.n74(), Nu.n84(), Nu.n85()]

def entries(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +fs: Funs(), +gs: Funs(), +old: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +new: Sp.Funs.in(W.Funs(y), gs)) -> R.Entries(End.funs(), y, q, End.funs(), fs, gs):
  +us = End.funs()
  +ds = Rt.Runtime.funs.of(y)
  +es = W.Funs(y)
  (Sw.low.entry(2n, D.Fun.takes(Rt.Fun.split()), D.Fun.body(Rt.Fun.split()), y, fine, q, us, fs, gs, Fu.find(es, 2n, Rl.Fun.of(Rt.Fun.split(), y), gs, new, {==}), Fu.find(ds, 2n, Rt.Fun.split(), fs, old, {==}), {==}, {==}),
    (Sw.low.entry(8n, D.Fun.takes(Rt.Fun.ensure(y)), D.Fun.body(Rt.Fun.ensure(y)), y, fine, q, us, fs, gs, Fu.find(es, 8n, Rl.Fun.of(Rt.Fun.ensure(y), y), gs, new, {==}), Fu.find(ds, 8n, Rt.Fun.ensure(y), fs, old, {==}), {==}, {==}),
    (Sw.low.entry(19n, D.Fun.takes(Rt.Fun.fields()), D.Fun.body(Rt.Fun.fields()), y, fine, q, us, fs, gs, Fu.find(es, 19n, Rl.Fun.of(Rt.Fun.fields(), y), gs, new, {==}), Fu.find(ds, 19n, Rt.Fun.fields(), fs, old, {==}), {==}, {==}),
    (Sw.low.entry(20n, D.Fun.takes(Rt.Fun.chain()), D.Fun.body(Rt.Fun.chain()), y, fine, q, us, fs, gs, Fu.find(es, 20n, Rl.Fun.of(Rt.Fun.chain(), y), gs, new, {==}), Fu.find(ds, 20n, Rt.Fun.chain(), fs, old, {==}), {==}, {==}),
    (Sw.low.entry(Nu.n27(), D.Fun.takes(Rt.Fun.output()), D.Fun.body(Rt.Fun.output()), y, fine, q, us, fs, gs, Fu.find(es, Nu.n27(), Rl.Fun.of(Rt.Fun.output(), y), gs, new, {==}), Fu.find(ds, Nu.n27(), Rt.Fun.output(), fs, old, {==}), {==}, {==}),
    (Sw.low.entry(Nu.n28(), D.Fun.takes(Rt.Fun.byte()), D.Fun.body(Rt.Fun.byte()), y, fine, q, us, fs, gs, Fu.find(es, Nu.n28(), Rl.Fun.of(Rt.Fun.byte(), y), gs, new, {==}), Fu.find(ds, Nu.n28(), Rt.Fun.byte(), fs, old, {==}), {==}, {==}),
    (Sw.low.entry(Nu.n29(), D.Fun.takes(Rt.Fun.bits()), D.Fun.body(Rt.Fun.bits()), y, fine, q, us, fs, gs, Fu.find(es, Nu.n29(), Rl.Fun.of(Rt.Fun.bits(), y), gs, new, {==}), Fu.find(ds, Nu.n29(), Rt.Fun.bits(), fs, old, {==}), {==}, {==}),
    (Sw.low.entry(Nu.n30(), D.Fun.takes(Rt.Fun.bit()), D.Fun.body(Rt.Fun.bit()), y, fine, q, us, fs, gs, Fu.find(es, Nu.n30(), Rl.Fun.of(Rt.Fun.bit(), y), gs, new, {==}), Fu.find(ds, Nu.n30(), Rt.Fun.bit(), fs, old, {==}), {==}, {==}),
    (Sw.low.entry(Nu.n31(), D.Fun.takes(Strict.fun()), D.Fun.body(Strict.fun()), y, fine, q, us, fs, gs, Fu.find(es, Nu.n31(), Rl.Fun.of(Strict.fun(), y), gs, new, {==}), Fu.find(ds, Nu.n31(), Strict.fun(), fs, old, {==}), {==}, {==}),
    (Sw.low.entry(Nu.n72(), D.Fun.takes(Rt.Fun.leaf()), D.Fun.body(Rt.Fun.leaf()), y, fine, q, us, fs, gs, Fu.find(es, Nu.n72(), Rl.Fun.of(Rt.Fun.leaf(), y), gs, new, {==}), Fu.find(ds, Nu.n72(), Rt.Fun.leaf(), fs, old, {==}), {==}, {==}),
    (Sw.low.entry(Nu.n73(), D.Fun.takes(Rt.Fun.array.get()), D.Fun.body(Rt.Fun.array.get()), y, fine, q, us, fs, gs, Fu.find(es, Nu.n73(), Rl.Fun.of(Rt.Fun.array.get(), y), gs, new, {==}), Fu.find(ds, Nu.n73(), Rt.Fun.array.get(), fs, old, {==}), {==}, {==}),
    (Sw.low.entry(Nu.n74(), D.Fun.takes(Rt.Fun.array.old()), D.Fun.body(Rt.Fun.array.old()), y, fine, q, us, fs, gs, Fu.find(es, Nu.n74(), Rl.Fun.of(Rt.Fun.array.old(), y), gs, new, {==}), Fu.find(ds, Nu.n74(), Rt.Fun.array.old(), fs, old, {==}), {==}, {==}),
    (Sw.low.entry(Nu.n84(), D.Fun.takes(Rt.Fun.array.find()), D.Fun.body(Rt.Fun.array.find()), y, fine, q, us, fs, gs, Fu.find(es, Nu.n84(), Rl.Fun.of(Rt.Fun.array.find(), y), gs, new, {==}), Fu.find(ds, Nu.n84(), Rt.Fun.array.find(), fs, old, {==}), {==}, {==}),
    (Sw.low.entry(Nu.n85(), D.Fun.takes(Rt.Fun.array.cell()), D.Fun.body(Rt.Fun.array.cell()), y, fine, q, us, fs, gs, Fu.find(es, Nu.n85(), Rl.Fun.of(Rt.Fun.array.cell(), y), gs, new, {==}), Fu.find(ds, Nu.n85(), Rt.Fun.array.cell(), fs, old, {==}), {==}, {==}),
    Unit{}))))))))))))))

# The end of the nursery
# ----------------------

def lim.any(q: R.Places, +a: Nat, b: Bool) -> {R.Adr.if(False{}, True{}, b, a, q) == Lm.Lim(q) : Nat}:
  match q b:
    case R.Places{_, _, _} True{}:
      {==}
    case R.Places{_, _, _} False{}:
      {==}

def lim.put(+y: Rt.Layout, +wide: Rv.Wide(y), +q: R.Places) -> {R.Adr.put(Rt.Layout.lim(y), y, q) == Lm.Lim(q) : Nat}:
  +a = Rt.Layout.lim(y)
  %Equal.sym(Bool, Nat.is_eq(a, Rt.Layout.start(y)), False{}, Sw.eq.not(a, Rt.Layout.start(y), wide)) : {R.Adr.if(_, Nat.is_eq(a, a), Nat.is_eq(a, Rt.Layout.old(y)), a, q) == Lm.Lim(q) : Nat}
  %Equal.sym(Bool, Nat.is_eq(a, a), True{}, K.eq.refl(a)) : {R.Adr.if(False{}, _, Nat.is_eq(a, Rt.Layout.old(y)), a, q) == Lm.Lim(q) : Nat}
  lim.any(q, a, Nat.is_eq(a, Rt.Layout.old(y)))

# Rt.done
# -------
#
# as Rt.Fun.done, with the address a for the end of the nursery

def Free.at(+y: Rt.Layout, +a: Nat) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.eq{}, Rt.Reg(Nt.Reg.lim()), Rt.A(a), Rt.Reg(Nt.Reg.top()), Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.N(Rt.Layout.spare(y)))}

def Done.at(+y: Rt.Layout, +a: Nat) -> Nt.Ins:
  +ask = Sn.Session.name.do()
  Rt.Ctor(Rt.L(0n), Rt.If.ctor(ask, 2n, Rt.L(2n),
    Nt.Ins.let{Nt.Exp.field{ask, Rt.L(2n), 0n}, Nt.Ins.let{Nt.Exp.field{ask, Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Rt.Go(Rt.Rt.output(), [Rt.L(3n), Free.at(y, a), Rt.N(0n), Rt.W(Nt.Status.more())])}}},
    Rt.Go(Rt.Rt.output(), [Rt.L(0n), Free.at(y, a), Rt.N(0n), Rt.W(Nt.Status.ok())])))

def done.put(+y: Rt.Layout, +wide: Rv.Wide(y), +q: R.Places) -> {R.Ins.put(D.Fun.body(Rt.Fun.done(y)), y, q) == Done.at(y, Lm.Lim(q)) : Nt.Ins}:
  %Equal.sym(Nat, R.Adr.put(Rt.Layout.lim(y), y, q), Lm.Lim(q), lim.put(y, wide, q)) : {Done.at(y, _) == Done.at(y, Lm.Lim(q)) : Nt.Ins}
  {==}

# LEMMA
def done.wide(+n: Nat, +ws: Words(), +s: Nt.State, +eight: R.Eight(s), +y: Rt.Layout, +fine: Sp.Layout.fine(y), +wide: Rv.Wide(y), +q: R.Places, +xs: Words(), +placed: R.Placed(xs, q), +fs: Funs(), +gs: Funs(), +old: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +new: Sp.Funs.in(W.Funs(y), gs)) ->
  {Nt.Ins.run(n, Rl.Ins.at(D.Fun.body(Rt.Fun.done(y)), y), ws, R.State.wide(s, xs), gs) == R.Res.wide(Nt.Ins.run(n, Done.at(y, Lm.Lim(q)), ws, s, fs), xs) : Nt.Res}:
  +c = D.Fun.body(Rt.Fun.done(y))
  %done.put(y, wide, q) : {Nt.Ins.run(n, Rl.Ins.at(c, y), ws, R.State.wide(s, xs), gs) == R.Res.wide(Nt.Ins.run(n, _, ws, s, fs), xs) : Nt.Res}
  R.wide.eq(Nt.Ins.run(n, Rl.Ins.at(c, y), ws, R.State.wide(s, xs), gs), Nt.Ins.run(n, R.Ins.put(c, y, q), ws, s, fs), xs,
    R.run(n, c, ws, s, eight, y, q, xs, placed, End.funs(), fs, gs, entries(y, fine, q, fs, gs, old, new), {==}))

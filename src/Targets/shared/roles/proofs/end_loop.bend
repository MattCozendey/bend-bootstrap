# The loop of Rt.output (done_loop.bend of Compiler/Select/proofs), up to the code for the end of the list
# ======================================================================================================
#
# The copy for any list gs that has the functions of end_funs.bend. A script made it.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/sim_test.bend as St
import ../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../Compiler/Select/proofs/sim_arm.bend as Sm
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/done_read.bend as Dr
import ../../../../Compiler/Select/proofs/done_parts.bend as Dp
import ../../../../Compiler/Select/proofs/done_cases.bend as Dc
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../Compiler/Select/proofs/done_later.bend as Dl
import ../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../../../../Compiler/Select/proofs/done_goal.bend as Dn
import ../../../../Compiler/Select/proofs/ctor_open.bend as Co
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Shared/proofs/nums.bend as Nu
import ./closed.bend as Cl
import ./end_funs.bend as Fd
import ../../../../Compiler/Select/proofs/done_loop.bend as Do
import ../../../../Compiler/Select/proofs/done_put.bend as P
import ../../../../Compiler/Select/proofs/done_grow.bend as Dg
import ../../../../Compiler/Select/proofs/done_byte.bend as Dy
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ./end_put.bend as Pn
import ./end_grow.bend as Gw
import ./end_open.bend as Op
import ./end_byte.bend as By9
import ./low_kept.bend as Lo
import ./low_here.bend as Lh
import ../../../../Compiler/Select/proofs/strict_fields.bend as Sf

# the list, with the code ee for its end
def Last.code(+ee: Nt.Ins) -> Nt.Ins:
  Rt.If.ctor(Pg.Program.name.nil(), 0n, Rt.L(4n), ee, Sl.Ins.stuck())

def Read.code(+ee: Nt.Ins) -> Nt.Ins:
  Rt.If.ctor(Pg.Program.name.con(), 2n, Rt.L(4n), Do.Con.code(), Last.code(ee))

def Out.code(+ee: Nt.Ins) -> Nt.Ins:
  Rt.Ctor(Rt.L(0n), Read.code(ee))

def Found(+gs: Cl.Funs(), +ee: Nt.Ins) -> Data:
  {Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.output()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.output()}, 4n, Out.code(ee)}} : Maybe<&2, Nt.Fun>}

def out.run(+gs: Cl.Funs(), +ee: Nt.Ins, +found: Found(gs, ee), +x: Ss.Fix, +n: Nat, +h: Ss.Here, +w: Nt.Wd, +a: Nat, +c: Nat, +st1: Nt.Wd) -> {Fd.Fun(gs, x, n, Rt.Rt.output(), P.Next(w, a, c, st1), h) == Fd.Runs(gs, x, n, Out.code(ee), P.Next(w, a, c, st1), h) : Nt.Res}:
  Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.output()}, 4n, Out.code(ee), P.Next(w, a, c, st1), Ss.Here.state(h), gs, found, {==})

# What stays
# ----------

# the registers of the old space
def Regs.old(r: Gc.Regs) -> List<&2, Nt.Wd>:
  match r:
    case Gc.Regs{_, _, from, _, top, _, _, _}:
      [from, Nt.Wd.adr{top}]

# the cells of the heap h are in the heap k, and the old space is the same
def Still(h: Ss.Here, k: Ss.Here) -> Data:
  match h k:
    case Ss.Here{+m, +r, _, +new, +old} Ss.Here{+m2, +r2, _, +new2, +old2}:
      Gc.And(Ah.Keeps(m, new, old, m2, new2, old2), {Regs.old(r2) == Regs.old(r) : List<&2, Nt.Wd>})

def still.refl(h: Ss.Here) -> Still(h, h):
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      (Ah.keeps.refl(m, new, old), {==})

def still.trans(h: Ss.Here, k: Ss.Here, j: Ss.Here, one: Still(h, k), two: Still(k, j)) -> Still(h, j):
  match h k j one two:
    case Ss.Here{+m, +r, _, +new, +old} Ss.Here{+m2, +r2, _, +new2, +old2} Ss.Here{+m3, +r3, _, +new3, +old3} Tuple{a, e} Tuple{b, f}:
      (Ah.keeps.trans(m, new, old, m2, new2, old2, m3, new3, old3, a, b), Equal.trans(List<&2, Nt.Wd>, Regs.old(r3), Regs.old(r2), Regs.old(r), f, e))

def old.ended(r: Gc.Regs, +e: Nat) -> {Regs.old(Hp.Regs.ended(r, e)) == Regs.old(r) : List<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def old.keep(r: Gc.Regs, +w: Nt.Wd) -> {Regs.old(Hp.Regs.keep(r, w)) == Regs.old(r) : List<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def still.of(h: Ss.Here, +k: Ss.Here, later: Dl.Later(h, k)) -> Still(h, k):
  match h later:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{+n, Tuple{+e, Tuple{+i, Tuple{ek, +keep}}}}:
      %Equal.sym(Ss.Here, k, Ss.Here{n, Hp.Regs.ended(r, e), i, new, old}, ek) : Still(Ss.Here{m, r, g, new, old}, _)
      (keep, old.ended(r, e))

# a word holds the same tree
def still.holds(h: Ss.Here, k: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, still: Still(h, k), one: Ss.Here.holds(h, z, w)) -> Ss.Here.holds(k, z, w):
  match h k still:
    case Ss.Here{+m, _, _, +new, +old} Ss.Here{+m2, _, _, +new2, +old2} Tuple{keep, _}:
      Ah.keep(z, m, new, old, m2, new2, old2, keep, w, one)

def still.later(+z: Ss.Here, +h: Ss.Here, +k: Ss.Here, later: Dl.Later(h, k), one: Still(z, h)) -> Still(z, k):
  still.trans(z, h, k, one, still.of(h, k, later))

def still.with(+z: Ss.Here, +h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat, keeps: Ds.Here.keeps(h, m, a, k), one: Still(z, h)) -> Still(z, Ds.Here.with(h, m)):
  still.later(z, h, Ds.Here.with(h, m), Dl.later.same(h, m, a, k, keeps), one)

def Rdy(+hz: Ss.Here, +x: Ss.Fix, +h: Ss.Here, +a: Nat, +z: Maybe<&2, Gc.Tree>, +bs: List<&2, Word(8n)>) -> Data:
  Gc.And(Dn.Ready(x, h, a, z, bs), Still(hz, h))

# Goals
# -----

# the run r0 is the code ee for the end of the list with q steps, in the heap k, which has the bytes bs from the address a on
def Reach(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +a: Nat, +x: Ss.Fix, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nat, +w: Nt.Wd, +w4: Nt.Wd, +k: Ss.Here, +r0: Nt.Res, +bs: List<&2, Word(8n)>) -> Data:
  Gc.And({r0 == Fd.Runs(gs, x, q, ee, Dz.Args(w, a, By.len(bs), st1, w4), k) : Nt.Res}, Rdy(hz, x, k, a, z, bs))

# the run r0 of n steps comes to the end of the list after at most b of them, with the bytes bs and out, or there is no list
def Out(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +a: Nat, +b: Nat, +n: Nat, +x: Ss.Fix, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, out: Maybe<&2, List<&2, Word(8n)>>, +r0: Nt.Res) -> Data:
  match out:
    case Some{+cs}:
      Hp.Ex(Ss.Here, k => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.Wd, w4 => Hp.Ex(Nat, q => Gc.And(Reach(gs, ee, hz, a, x, z, st1, q, w, w4, k, r0, List.append(&2, Word(8n), bs, cs)), Gc.Le(n, Nat.add(q, b)))))))
    case None{}:
      Hp.Ex(Nt.State, s => {r0 == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})

def Goal(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +a: Nat, +x: Ss.Fix, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +n: Nat, +r0: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Nat.add(Ds.Val.size(v), Nat.add(Nu.n255(), Gc.Steps(Ss.Fix.max(x)))), n, r0), Gc.Alt(Ds.Ends.full(x, r0), Out(gs, ee, hz, a, Ds.Val.size(v), n, x, z, st1, bs, Fs.Val.bytes(v), r0)))

# the bytes of the rest come after the byte b
def out.up(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +a: Nat, o: Maybe<&2, List<&2, Word(8n)>>, +x: Ss.Fix, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +b: Word(8n), +p: Nat, +s1: Nat, +s: Nat, +r0: Nt.Res, +less: Gc.Le(1n+s1, s), h: Out(gs, ee, hz, a, s1, p, x, z, st1, Db.snoc(bs, b), o, r0)) ->
  Out(gs, ee, hz, a, s, 1n+p, x, z, st1, bs, Pg.Program.unbytes.con(True{}, Some{b}, o), r0):
  match o h:
    case Some{+cs} Tuple{+k, Tuple{+w, Tuple{+w4, Tuple{+q, Tuple{rc, le}}}}}:
      (k, (w, (w4, (q, ((%K.app.assoc(Word(8n), bs, [b], cs) : Reach(gs, ee, hz, a, x, z, st1, q, w, w4, k, r0, _); rc),
        L.lin([p, q, s1, s], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.V{3n}}, [L.F{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}], (le, (less, Unit{})), {==}))))))
    case None{} h0:
      h0

def goal.up(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +a: Nat, +x: Ss.Fix, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +b: Word(8n), +v: Fl.Val, +f1: Fl.Val, +p: Nat, +r0: Nt.Res, +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>},
  h: Goal(gs, ee, hz, a, x, z, st1, Db.snoc(bs, b), f1, p, r0)) -> Goal(gs, ee, hz, a, x, z, st1, bs, v, 1n+p, r0):
  match h:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Do.lt.next(p, Ds.Val.size(f1), Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt, less))}
    case Inr{Inl{full}}:
      Inr{Inl{full}}
    case Inr{Inr{out}}:
      Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)), eb) : Out(gs, ee, hz, a, Ds.Val.size(v), 1n+p, x, z, st1, bs, _, r0); out.up(gs, ee, hz, a, Fs.Val.bytes(f1), x, z, st1, bs, b, p, Ds.Val.size(f1), Ds.Val.size(v), r0, less, out))}}

# the end of the list
def nil.goal(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +x: Ss.Fix, +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +h: Ss.Here, +eb: {Fs.Val.bytes(v) == Some{Nil{}} : Maybe<&2, List<&2, Word(8n)>>}, +ready: Rdy(hz, x, h, a, z, bs)) ->
  Goal(gs, ee, hz, a, x, z, st1, bs, v, n, Fd.Runs(gs, x, n, ee, Dz.Args(w, a, By.len(bs), st1, w4), h)):
  +r0 = Fd.Runs(gs, x, n, ee, Dz.Args(w, a, By.len(bs), st1, w4), h)
  Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Some{Nil{}}, eb) : Out(gs, ee, hz, a, Ds.Val.size(v), n, x, z, st1, bs, _, r0);
    (h, (w, (w4, (n, ((%Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), bs, Nil{}), bs, K.app.nil(Word(8n), bs)) : Reach(gs, ee, hz, a, x, z, st1, n, w, w4, h, r0, _); ({==}, ready)), K.le.add(n, Ds.Val.size(v))))))))}}

def safe.zero(x: Ss.Fix, fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h)) -> Lo.Safe(0n, Lh.Here.mem(h), Ss.Here.state(h)):
  match x fine:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _}:
      Lh.safe(Ss.Fix{y, q, max, st, ps}, h, live, 0n, Sf.start.low(y, layout))

# The rounds
# ----------

# a test of the local 4
def step.if(+gs: Cl.Funs(), +ee: Nt.Ins, +x: Ss.Fix, +n: Nat, +b: Bool, +k: List<&2, Word(8n)>, +c: Nat, +i: Nt.Ins, +j: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +u: Fl.Val, +w4: Nt.Wd, get: {Nt.Wds.get(ls, 4n) == Some{w4} : Maybe<&2, Nt.Wd>}, +nn: {Sl.Tree.named(k) == Sl.Tree.none{} : Sl.Tree}, opn: Co.Opened(h, u, w4), e: {Co.Is.exact(Fl.Val.view(u), k, c) == b : Bool}) ->
  {Fd.Runs(gs, x, n, Rt.If.ctor(k, c, Rt.L(4n), i, j), ls, h) == Fd.Runs(gs, x, n, Sr.Pick(b, i, j), ls, h) : Nt.Res}:
  St.run.one(n, b, Nt.Test.exact{k, c}, Rt.L(4n), i, j, ls, h, gs, w4, Rk.exp.loc(h, 4n, ls, w4, get), (%e : {Nt.Test.run(Nt.Test.exact{k, c}, w4, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Co.open.exact(u, h, w4, k, c, nn, opn)))

# the field f of the local 4 in a new local
def Loads(+gs: Cl.Funs(), +ee: Nt.Ins, +x: Ss.Fix, +n: Nat, +i: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +f: Fl.Val) -> Data:
  Hp.Ex(Nt.Wd, w5 => Gc.And({Fd.Runs(gs, x, n, Nt.Ins.let{Nt.Exp.field{Pg.Program.name.con(), Rt.L(4n), i}, d}, ls, h) == Fd.Runs(gs, x, n, d, Nt.Wds.snoc(ls, w5), h) : Nt.Res}, Ss.Here.holds(h, Re.Tree.of(f), w5)))

def loads.of(+gs: Cl.Funs(), +ee: Nt.Ins, +x: Ss.Fix, +n: Nat, +i: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +f: Fl.Val, s: Sm.Field(h, ls, Rt.L(4n), Pg.Program.name.con(), i, f)) -> Loads(gs, ee, x, n, i, d, ls, h, f):
  match s:
    case Tuple{+w5, Tuple{e, holds}}:
      (w5, (Sr.run.let(n, Nt.Exp.field{Pg.Program.name.con(), Rt.L(4n), i}, d, ls, Ss.Here.state(h), gs, w5, e), holds))

# the byte b, in any heap
def put.here(+gs: Cl.Funs(), +ee: Nt.Ins, +n: Nat, x: Ss.Fix, +ag: Fd.Same(x, gs), h: Ss.Here, +a: Nat, +z: Maybe<&2, Gc.Tree>, +bs: List<&2, Word(8n)>, fine: Ss.Fix.fine(x), ready: Dn.Ready(x, h, a, z, bs), need: Dg.Need(Ss.Fix.q(x), 1n+By.len(bs)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) ->
  Gw.Puts(gs, x, h, a, bs, b, n, w6, st1, Fd.Runs(gs, x, n, Dg.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), h)):
  match x h fine ready:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+layout, _} Tuple{+live, Tuple{Tuple{_, Tuple{_, Tuple{+free, _}}}, Tuple{+ws, bound}}}:
      Gw.put.goes(gs, n, y, layout, q, max, st, ps, ag, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live), a, free, bs, ws, bound, need, w, st1, w4, w5, w6, b)

# Rt.output with n steps, for any list and any bytes before it
def Loop(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +n: Nat) -> Type:
  @+h: Ss.Here -> @+v: Fl.Val -> @+w: Nt.Wd -> @+bs: List<&2, Word(8n)> -> @+good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})) -> @+holds: Ss.Here.holds(h, Re.Tree.of(v), w) -> @+ready: Rdy(hz, x, h, a, z, bs) -> @+need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))) ->
    Goal(gs, ee, hz, a, x, z, st1, bs, v, n, Fd.Fun(gs, x, n, Rt.Rt.output(), P.Next(w, a, By.len(bs), st1), h))

# the rounds after one with n steps
def Prev(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+(+p):
      Loop(gs, ee, hz, x, a, z, st1, p)

def round.goal(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, n: Nat, +x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +b: Word(8n), +v: Fl.Val, +f1: Fl.Val, +w6: Nt.Wd, +k: Ss.Here, +good1: Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), +holds: Ss.Here.holds(k, Re.Tree.of(f1), w6), +ready: Rdy(hz, x, k, a, z, Db.snoc(bs, b)),
  +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}, +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(Db.snoc(bs, b)), Gc.Tree.words(Re.Tree.of(f1)))), prev: Prev(gs, ee, hz, x, a, z, st1, n)) ->
  Goal(gs, ee, hz, a, x, z, st1, bs, v, n, Pn.Round(gs, x, n, P.Next(w6, a, 1n+By.len(bs), st1), k)):
  match n:
    case 0n:
      Inl{({==}, Do.lt.grow(0n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), {==}))}
    case 1n+(+p):
      goal.up(gs, ee, hz, a, x, z, st1, bs, b, v, f1, p, Fd.Fun(gs, x, p, Rt.Rt.output(), P.Next(w6, a, 1n+By.len(bs), st1), k), less, eb,
        (%Db.snoc.len(bs, b) : Goal(gs, ee, hz, a, x, z, st1, Db.snoc(bs, b), f1, p, Fd.Fun(gs, x, p, Rt.Rt.output(), P.Next(w6, a, _, st1), k)); prev(k, f1, w6, Db.snoc(bs, b), good1, holds, ready, need)))

# after the write of the byte b in the heap h
def puts.goal(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +n: Nat, +x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +b: Word(8n), +v: Fl.Val, +f1: Fl.Val, +w6: Nt.Wd, +h: Ss.Here, +good1: Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), +holds: Ss.Here.holds(h, Re.Tree.of(f1), w6), +frame: Dl.Frame(x, h, a, z), +still: Still(hz, h),
  +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}, +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(Db.snoc(bs, b)), Gc.Tree.words(Re.Tree.of(f1)))), prev: Prev(gs, ee, hz, x, a, z, st1, n), +r0: Nt.Res, p: Gw.Puts(gs, x, h, a, bs, b, n, w6, st1, r0)) ->
  Goal(gs, ee, hz, a, x, z, st1, bs, v, n, r0):
  match p:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Do.lt.grow(n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt))}
    case Inr{Inl{full}}:
      Inr{Inl{full}}
    case Inr{Inr{Tuple{+k, Tuple{e, Tuple{live, Tuple{+later, bytes}}}}}}:
      %Equal.sym(Nt.Res, r0, Pn.Round(gs, x, n, P.Next(w6, a, 1n+By.len(bs), st1), k), e) : Goal(gs, ee, hz, a, x, z, st1, bs, v, n, _)
      round.goal(gs, ee, hz, n, x, a, z, st1, bs, b, v, f1, w6, k, good1, Dl.later.holds(h, k, Re.Tree.of(f1), w6, later, holds), ((live, (Dl.later.frame(x, h, k, a, z, later, frame), bytes)), still.later(hz, h, k, later, still)), less, eb, need, prev)

# o: the byte that the first field f0 is
def then.goal(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, o: Maybe<&2, Word(8n)>, +x: Ss.Fix, +ag: Fd.Same(x, gs), +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w5: Nt.Wd, +w6: Nt.Wd, +h: Ss.Here, +ready: Rdy(hz, x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +eo: {Ds.Val.byte(f0) == o : Maybe<&2, Word(8n)>}, +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>},
  +good1: Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +fewer: Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), +holds: Ss.Here.holds(h, Re.Tree.of(f1), w6), prev: Prev(gs, ee, hz, x, a, z, st1, n), +r0: Nt.Res, t: By9.Then(gs, o, x, n, Dg.Put.code(), Do.Seven(w, a, By.len(bs), st1, w4, w5, w6), h, r0)) -> Goal(gs, ee, hz, a, x, z, st1, bs, v, n, r0):
  match o:
    case Some{+b}:
      %Equal.sym(Nt.Res, r0, Fd.Runs(gs, x, n, Dg.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), h), t) : Goal(gs, ee, hz, a, x, z, st1, bs, v, n, _)
      puts.goal(gs, ee, hz, n, x, a, z, st1, bs, b, v, f1, w6, h, good1, holds, L.fst(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs), L.snd(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), L.fst(Dn.Ready(x, h, a, z, bs), Still(hz, h), ready))), L.snd(Dn.Ready(x, h, a, z, bs), Still(hz, h), ready), less,
        (%eo : {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, _, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}; eb),
        Do.need.less(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))), Nat.add(By.len(Db.snoc(bs, b)), Gc.Tree.words(Re.Tree.of(f1))), Do.need.rest(bs, b, Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(f1)), fewer), need), prev, Fd.Runs(gs, x, n, Dg.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), h),
        put.here(gs, ee, n, x, ag, h, a, z, bs, fine, L.fst(Dn.Ready(x, h, a, z, bs), Still(hz, h), ready), Do.need.less(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))), 1n+By.len(bs), Do.need.byte(By.len(bs), Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(f1)), fewer), need), w, st1, w4, w5, w6, b))
    case None{}:
      +no = {(%eo : {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, _, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}; eb) : {Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}}
      Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), None{}, no) : Out(gs, ee, hz, a, Ds.Val.size(v), n, x, z, st1, bs, _, r0); (Ss.Here.state(h), t))}}

def byte.goal(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +x: Ss.Fix, +ag: Fd.Same(x, gs), +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w5: Nt.Wd, +w6: Nt.Wd, +h: Ss.Here, +ready: Rdy(hz, x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>},
  +good1: Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +fewer: Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), +holds: Ss.Here.holds(h, Re.Tree.of(f1), w6), prev: Prev(gs, ee, hz, x, a, z, st1, n), +r0: Nt.Res, g: By9.Goes(gs, x, h, a, Nt.Byte.words(By.len(bs)), n, Dg.Put.code(), Do.Seven(w, a, By.len(bs), st1, w4, w5, w6), f0, r0)) -> Goal(gs, ee, hz, a, x, z, st1, bs, v, n, r0):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Do.lt.far(n, 1n+Ds.Byte.steps(x), Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt, L.lin([Ss.Far(x)], L.P{L.C{Nu.n129()}, L.V{0n}}, L.P{L.C{Nu.n255()}, L.P{L.C{Nu.n64()}, L.V{0n}}}, Nil{}, Unit{}, {==})))}
    case Inr{Tuple{+m, Tuple{+keeps, t}}}:
      then.goal(gs, ee, hz, Ds.Val.byte(f0), x, ag, fine, n, a, z, st1, bs, v, w, w4, f0, f1, w5, w6, Ds.Here.with(h, m), (Do.ready.with(x, h, m, a, z, bs, keeps, L.fst(Dn.Ready(x, h, a, z, bs), Still(hz, h), ready)), still.with(hz, h, m, a, Nt.Byte.words(By.len(bs)), keeps, L.snd(Dn.Ready(x, h, a, z, bs), Still(hz, h), ready))), need, {==}, eb, good1, less, fewer, Do.holds.with(h, m, a, Nt.Byte.words(By.len(bs)), Re.Tree.of(f1), w6, keeps, holds), prev, r0, t)

# the two fields f0 and f1 of Con
def rest.goal(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +x: Ss.Fix, +ag: Fd.Same(x, gs), +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w5: Nt.Wd, +h: Ss.Here, +ready: Rdy(hz, x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}, +field0: Dp.Field(f0, v), +field1: Dp.Field(f1, v), +one: Ss.Here.holds(h, Re.Tree.of(f0), w5),
  prev: Prev(gs, ee, hz, x, a, z, st1, n), s: Loads(gs, ee, x, n, 1n, Dy.Byte.ins(Dg.Put.code()), Do.Six(w, a, By.len(bs), st1, w4, w5), h, f1)) -> Goal(gs, ee, hz, a, x, z, st1, bs, v, n, Fd.Runs(gs, x, n, Do.Rest.code(), Do.Six(w, a, By.len(bs), st1, w4, w5), h)):
  match s:
    case Tuple{+w6, Tuple{e, +two}}:
      %Equal.sym(Nt.Res, Fd.Runs(gs, x, n, Do.Rest.code(), Do.Six(w, a, By.len(bs), st1, w4, w5), h), Fd.Runs(gs, x, n, Dy.Byte.ins(Dg.Put.code()), Do.Seven(w, a, By.len(bs), st1, w4, w5, w6), h), e) : Goal(gs, ee, hz, a, x, z, st1, bs, v, n, _)
      +good0 = L.fst(Ss.T(Fl.Val.is_term(f0) && Re.Val.is_good(f0, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f0), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f0)), Gc.Tree.words(Re.Tree.of(v)))), field0)
      +good1 = L.fst(Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v)))), field1)
      +bounds = L.snd(Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v)))), field1)
      +live = L.fst(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), L.fst(Dn.Ready(x, h, a, z, bs), Still(hz, h), ready))
      +frame = L.fst(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs), L.snd(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), L.fst(Dn.Ready(x, h, a, z, bs), Still(hz, h), ready)))
      byte.goal(gs, ee, hz, x, ag, fine, n, a, z, st1, bs, v, w, w4, f0, f1, w5, w6, h, ready, need, eb, good1, L.fst(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), bounds), L.snd(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), bounds), two, prev,
        Fd.Runs(gs, x, n, Dy.Byte.ins(Dg.Put.code()), Do.Seven(w, a, By.len(bs), st1, w4, w5, w6), h),
        By9.goes(gs, x, ag, fine, h, live, Dl.frame.spare(x, h, a, z, frame), f0, Sg.and.l(Fl.Val.is_term(f0), Re.Val.is_good(f0, Re.Place.value{}), good0), Sg.and.r(Fl.Val.is_term(f0), Re.Val.is_good(f0, Re.Place.value{}), good0), a, Dl.frame.past(x, h, a, z, frame),
          Nt.Byte.words(By.len(bs)), n, Dg.Put.code(), Do.Seven(w, a, By.len(bs), st1, w4, w5, w6), w5, one, Rk.exp.loc(h, 5n, Do.Seven(w, a, By.len(bs), st1, w4, w5, w6), w5, {==}), Sv.tree.word(Re.Tree.of(f0), h, w5, Sp.tree.value(f0), one)))

def first.goal(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +x: Ss.Fix, +ag: Fd.Same(x, gs), +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +h: Ss.Here, +ready: Rdy(hz, x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}, +field0: Dp.Field(f0, v), +field1: Dp.Field(f1, v), +opn: Co.Opened(h, Dr.Val.read(v), w4),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(Dr.Val.read(v))), Pg.Program.name.con())), +at1: {Fl.Val.at(Sm.Val.fields(Dr.Val.read(v)), 1n) == Some{f1} : Maybe<&2, Fl.Val>}, prev: Prev(gs, ee, hz, x, a, z, st1, n), s: Loads(gs, ee, x, n, 0n, Do.Rest.code(), Dz.Args(w, a, By.len(bs), st1, w4), h, f0)) -> Goal(gs, ee, hz, a, x, z, st1, bs, v, n, Fd.Runs(gs, x, n, Do.Con.code(), Dz.Args(w, a, By.len(bs), st1, w4), h)):
  match s:
    case Tuple{+w5, Tuple{e, +one}}:
      %Equal.sym(Nt.Res, Fd.Runs(gs, x, n, Do.Con.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), Fd.Runs(gs, x, n, Do.Rest.code(), Do.Six(w, a, By.len(bs), st1, w4, w5), h), e) : Goal(gs, ee, hz, a, x, z, st1, bs, v, n, _)
      +live = L.fst(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), L.fst(Dn.Ready(x, h, a, z, bs), Still(hz, h), ready))
      rest.goal(gs, ee, hz, x, ag, fine, n, a, z, st1, bs, v, w, w4, f0, f1, w5, h, ready, need, eb, field0, field1, one, prev,
        loads.of(gs, ee, x, n, 1n, Dy.Byte.ins(Dg.Put.code()), Do.Six(w, a, By.len(bs), st1, w4, w5), h, f1, Co.open.field(Dr.Val.read(v), 1n, x, fine, h, live, Do.Six(w, a, By.len(bs), st1, w4, w5), Rt.L(4n), Pg.Program.name.con(), f1, w4, Rk.exp.loc(h, 4n, Do.Six(w, a, By.len(bs), st1, w4, w5), w4, {==}), label, at1, {==}, opn)))

def con.goal(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +x: Ss.Fix, +ag: Fd.Same(x, gs), +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +ready: Rdy(hz, x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +opn: Co.Opened(h, Dr.Val.read(v), w4), prev: Prev(gs, ee, hz, x, a, z, st1, n)) -> Goal(gs, ee, hz, a, x, z, st1, bs, v, n, Fd.Runs(gs, x, n, Read.code(ee), Dz.Args(w, a, By.len(bs), st1, w4), h)):
  +u = Dr.Val.read(v)
  +exact = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Co.Is.exact(_, Pg.Program.name.con(), 2n) == True{} : Bool}; Dc.two.exact(k, Pg.Program.name.con(), f0, f1, ek)) : {Co.Is.exact(Fl.Val.view(u), Pg.Program.name.con(), 2n) == True{} : Bool}}
  +label = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : Ss.T(Nt.Label.is(Sv.View.label(_), Pg.Program.name.con())); ek) : Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), Pg.Program.name.con()))}
  +at0 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 0n) == Some{f0} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u), 0n) == Some{f0} : Maybe<&2, Fl.Val>}}
  +at1 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 1n) == Some{f1} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u), 1n) == Some{f1} : Maybe<&2, Fl.Val>}}
  +eb = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)), Dr.bytes.read(v),
    (%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Dr.List.of(_) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}; Dc.con.bytes(k, f0, f1, ek)))
  +both = Do.fields.at(v, Sg.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), k, f0, f1, ec, Do.con.known(k, ek))
  +live = L.fst(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), L.fst(Dn.Ready(x, h, a, z, bs), Still(hz, h), ready))
  %Equal.sym(Nt.Res, Fd.Runs(gs, x, n, Read.code(ee), Dz.Args(w, a, By.len(bs), st1, w4), h), Fd.Runs(gs, x, n, Do.Con.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(gs, ee, x, n, True{}, Pg.Program.name.con(), 2n, Do.Con.code(), Last.code(ee), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, exact)) : Goal(gs, ee, hz, a, x, z, st1, bs, v, n, _)
  first.goal(gs, ee, hz, x, ag, fine, n, a, z, st1, bs, v, w, w4, f0, f1, h, ready, need, eb, L.fst(Dp.Field(f0, v), Dp.Field(f1, v), both), L.snd(Dp.Field(f0, v), Dp.Field(f1, v), both), opn, label, at1, prev,
    loads.of(gs, ee, x, n, 0n, Do.Rest.code(), Dz.Args(w, a, By.len(bs), st1, w4), h, f0, Co.open.field(u, 0n, x, fine, h, live, Dz.Args(w, a, By.len(bs), st1, w4), Rt.L(4n), Pg.Program.name.con(), f0, w4, Rk.exp.loc(h, 4n, Dz.Args(w, a, By.len(bs), st1, w4), w4, {==}), label, at0, {==}, opn)))

def read.goal(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +x: Ss.Fix, +ag: Fd.Same(x, gs), +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +ready: Rdy(hz, x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +opn: Co.Opened(h, Dr.Val.read(v), w4), prev: Prev(gs, ee, hz, x, a, z, st1, n), c: Dc.List.case(Dr.Read(v))) -> Goal(gs, ee, hz, a, x, z, st1, bs, v, n, Fd.Runs(gs, x, n, Read.code(ee), Dz.Args(w, a, By.len(bs), st1, w4), h)):
  match c:
    case Inl{Tuple{+k, Tuple{+f0, Tuple{+f1, Tuple{+ec, ek}}}}}:
      con.goal(gs, ee, hz, x, ag, fine, n, a, z, st1, bs, v, w, w4, k, f0, f1, ec, ek, good, h, ready, need, opn, prev)
    case Inr{Tuple{+no, Inl{Tuple{+yes, eb}}}}:
      +u = Dr.Val.read(v)
      %Equal.sym(Nt.Res, Fd.Runs(gs, x, n, Read.code(ee), Dz.Args(w, a, By.len(bs), st1, w4), h), Fd.Runs(gs, x, n, Last.code(ee), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(gs, ee, x, n, False{}, Pg.Program.name.con(), 2n, Do.Con.code(), Last.code(ee), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, no)) : Goal(gs, ee, hz, a, x, z, st1, bs, v, n, _)
      %Equal.sym(Nt.Res, Fd.Runs(gs, x, n, Last.code(ee), Dz.Args(w, a, By.len(bs), st1, w4), h), Fd.Runs(gs, x, n, ee, Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(gs, ee, x, n, True{}, Pg.Program.name.nil(), 0n, ee, Sl.Ins.stuck(), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, yes)) : Goal(gs, ee, hz, a, x, z, st1, bs, v, n, _)
      nil.goal(gs, ee, hz, x, n, a, z, st1, bs, v, w, w4, h, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), Some{Nil{}}, Dr.bytes.read(v), eb), ready)
    case Inr{Tuple{+no, Inr{Tuple{+not, eb}}}}:
      +u = Dr.Val.read(v)
      %Equal.sym(Nt.Res, Fd.Runs(gs, x, n, Read.code(ee), Dz.Args(w, a, By.len(bs), st1, w4), h), Fd.Runs(gs, x, n, Last.code(ee), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(gs, ee, x, n, False{}, Pg.Program.name.con(), 2n, Do.Con.code(), Last.code(ee), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, no)) : Goal(gs, ee, hz, a, x, z, st1, bs, v, n, _)
      %Equal.sym(Nt.Res, Fd.Runs(gs, x, n, Last.code(ee), Dz.Args(w, a, By.len(bs), st1, w4), h), Fd.Runs(gs, x, n, Sl.Ins.stuck(), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(gs, ee, x, n, False{}, Pg.Program.name.nil(), 0n, ee, Sl.Ins.stuck(), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, not)) : Goal(gs, ee, hz, a, x, z, st1, bs, v, n, _)
      Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), None{}, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), None{}, Dr.bytes.read(v), eb)) : Out(gs, ee, hz, a, Ds.Val.size(v), n, x, z, st1, bs, _, Fd.Runs(gs, x, n, Sl.Ins.stuck(), Dz.Args(w, a, By.len(bs), st1, w4), h)); (Ss.Here.state(h), St.stuck.run(n, Dz.Args(w, a, By.len(bs), st1, w4), h, gs)))}}

def open.goal(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +x: Ss.Fix, +ag: Fd.Same(x, gs), +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +ready: Rdy(hz, x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), prev: Prev(gs, ee, hz, x, a, z, st1, n), +r0: Nt.Res,
  g: Op.Goes(gs, 0n, Lh.Here.mem(h), x, h, a, Nt.Byte.words(By.len(bs)), n, Read.code(ee), P.Next(w, a, By.len(bs), st1), Dr.Val.read(v), r0)) -> Goal(gs, ee, hz, a, x, z, st1, bs, v, n, r0):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Do.lt.far(n, 1n+Ss.Helper.steps(x), Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt, L.lin([Ss.Far(x)], L.P{L.C{Nu.n65()}, L.V{0n}}, L.P{L.C{Nu.n255()}, L.P{L.C{Nu.n64()}, L.V{0n}}}, Nil{}, Unit{}, {==})))}
    case Inr{Tuple{+m, Tuple{+w4, Tuple{e, Tuple{+keeps, Tuple{opn, _}}}}}}:
      %Equal.sym(Nt.Res, r0, Fd.Runs(gs, x, n, Read.code(ee), Dz.Args(w, a, By.len(bs), st1, w4), Ds.Here.with(h, m)), e) : Goal(gs, ee, hz, a, x, z, st1, bs, v, n, _)
      read.goal(gs, ee, hz, x, ag, fine, n, a, z, st1, bs, v, w, w4, good, Ds.Here.with(h, m), (Do.ready.with(x, h, m, a, z, bs, keeps, L.fst(Dn.Ready(x, h, a, z, bs), Still(hz, h), ready)), still.with(hz, h, m, a, Nt.Byte.words(By.len(bs)), keeps, L.snd(Dn.Ready(x, h, a, z, bs), Still(hz, h), ready))), need, opn, prev, Dc.list.case(Dr.Read(v), Dc.read.good(v, Sg.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good))))

# LEMMA: one round
def round(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +found: Found(gs, ee), +x: Ss.Fix, +ag: Fd.Same(x, gs), +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, prev: Prev(gs, ee, hz, x, a, z, st1, n), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +bs: List<&2, Word(8n)>, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +ready: Rdy(hz, x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))))) -> Goal(gs, ee, hz, a, x, z, st1, bs, v, n, Fd.Fun(gs, x, n, Rt.Rt.output(), P.Next(w, a, By.len(bs), st1), h)):
  +live = L.fst(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), L.fst(Dn.Ready(x, h, a, z, bs), Still(hz, h), ready))
  +frame = L.fst(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs), L.snd(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), L.fst(Dn.Ready(x, h, a, z, bs), Still(hz, h), ready)))
  %Equal.sym(Nt.Res, Fd.Fun(gs, x, n, Rt.Rt.output(), P.Next(w, a, By.len(bs), st1), h), Fd.Runs(gs, x, n, Out.code(ee), P.Next(w, a, By.len(bs), st1), h), out.run(gs, ee, found, x, n, h, w, a, By.len(bs), st1)) : Goal(gs, ee, hz, a, x, z, st1, bs, v, n, _)
  open.goal(gs, ee, hz, x, ag, fine, n, a, z, st1, bs, v, w, good, h, ready, need, prev, Fd.Runs(gs, x, n, Out.code(ee), P.Next(w, a, By.len(bs), st1), h),
    Op.open.run(gs, 0n, Lh.Here.mem(h), x, ag, fine, h, live, safe.zero(x, fine, h, live), Dl.frame.spare(x, h, a, z, frame), v, Sg.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), Sg.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), w, holds, a, Dl.frame.past(x, h, a, z, frame),
      Nt.Byte.words(By.len(bs)), n, Rt.L(0n), Read.code(ee), P.Next(w, a, By.len(bs), st1), Rk.exp.loc(h, 0n, P.Next(w, a, By.len(bs), st1), w, {==})))

def loop(+gs: Cl.Funs(), +ee: Nt.Ins, +hz: Ss.Here, +found: Found(gs, ee), n: Nat, +x: Ss.Fix, +ag: Fd.Same(x, gs), +fine: Ss.Fix.fine(x), +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd) -> Loop(gs, ee, hz, x, a, z, st1, n):
  match n:
    case 0n:
      +h => +v => +w => +bs => +good => +holds => +ready => +need => round(gs, ee, hz, found, x, ag, fine, 0n, a, z, st1, Unit{}, h, v, w, bs, good, holds, ready, need)
    case 1n+(+p):
      +h => +v => +w => +bs => +good => +holds => +ready => +need => round(gs, ee, hz, found, x, ag, fine, 1n+p, a, z, st1, loop(gs, ee, hz, found, p, x, ag, fine, a, z, st1), h, v, w, bs, good, holds, ready, need)

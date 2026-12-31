# The rounds of Rt.output, in a main
# ==================================
#
# done_loop.bend for the functions gs of a main, up to the end of the list, where a main has other code (q). LEMMA loop: the bytes are there
# then, and the words l stay

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Program/impl.bend as Pg
import ../../../../Session/impl.bend as Sn
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/sim_test.bend as St
import ../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../Compiler/Select/proofs/sim_arm.bend as Sm
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/rt_fields.bend as Rf
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/done_read.bend as Dr
import ../../../../Compiler/Select/proofs/done_parts.bend as Dp
import ../../../../Compiler/Select/proofs/done_cases.bend as Dc
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../../Compiler/Select/proofs/done_byte.bend as Dy
import ../../../../Compiler/Select/proofs/done_later.bend as Dl
import ../../../../Compiler/Select/proofs/done_put.bend as P
import ../../../../Compiler/Select/proofs/done_grow.bend as Dg
import ../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../../../../Compiler/Select/proofs/done_goal.bend as Dn
import ../../../../Compiler/Select/proofs/ctor_open.bend as Co
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Select/proofs/done_loop.bend as Own
import ./closed.bend as Cl
import ./any/sim_spec.bend as Ss9
import ./main_run.bend as Mr
import ./main_put.bend as P2
import ./main_grow.bend as Dg2
import ./main_byte.bend as Dy2
import ./main_ctor.bend as Co2

# The code
# --------

# Rt.output, but q is the code for the end of the list
def Last(+q: Nt.Ins) -> Nt.Ins:
  Rt.If.ctor(Pg.Program.name.nil(), 0n, Rt.L(4n), q, Sl.Ins.stuck())

def Read(+q: Nt.Ins) -> Nt.Ins:
  Rt.If.ctor(Pg.Program.name.con(), 2n, Rt.L(4n), Own.Con.code(), Last(q))

def Out(+q: Nt.Ins) -> Nt.Ins:
  Rt.Ctor(Rt.L(0n), Read(q))

def Found(+gs: Cl.Funs(), +q: Nt.Ins) -> Data:
  {Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.output()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.output()}, 4n, Out(q)}} : Maybe<&2, Nt.Fun>}

# What it does
# ------------

# the run r0 of n steps gets to the code q with p steps left, at most s fewer. The bytes ds, at most t, are there from the address a on, in
# the heap k
def Reached(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +l: Mr.Lw, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +ds: List<&2, Word(8n)>, +s: Nat, +t: Nat, +n: Nat, +r0: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, k => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.Wd, w4 => Hp.Ex(Nat, p => Gc.And({r0 == Mr.Runs(gs, p, q, Dz.Args(w, a, By.len(ds), st1, w4), k) : Nt.Res}, Gc.And(Gc.And(Gc.Le(p, n), Gc.And(Gc.Le(n, Nat.add(s, p)), Gc.Le(By.len(ds), t))), Gc.And(Dn.Ready(x, k, a, z, ds), Mr.Later(h, k, l))))))))

# out: the bytes of the list, after the bytes bs
def Ends(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +l: Mr.Lw, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +bs: List<&2, Word(8n)>, out: Maybe<&2, List<&2, Word(8n)>>, +s: Nat, +t: Nat, +n: Nat, +r0: Nt.Res) -> Data:
  match out:
    case Some{+cs}:
      Reached(gs, x, h, l, a, z, st1, q, List.append(&2, Word(8n), bs, cs), s, t, n, r0)
    case None{}:
      Hp.Ex(Nt.State, u => {r0 == Nt.Res.ret{Nt.Status.none(), u} : Nt.Res})

def Goal(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +l: Mr.Lw, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +bs: List<&2, Word(8n)>, +v: Fl.Val, +n: Nat, +r0: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Nat.add(Ds.Val.size(v), Nat.add(255n, Gc.Steps(Ss.Fix.max(x)))), n, r0), Gc.Alt(Ds.Ends.full(x, r0), Ends(gs, x, h, l, a, z, st1, q, bs, Fs.Val.bytes(v), Ds.Val.size(v), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))), n, r0)))

# from a later heap i
def ends.later(o: Maybe<&2, List<&2, Word(8n)>>, +gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, +l: Mr.Lw, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +bs: List<&2, Word(8n)>, +s: Nat, +t: Nat, +n: Nat, +r0: Nt.Res, +later: Mr.Later(h, i, l), e: Ends(gs, x, i, l, a, z, st1, q, bs, o, s, t, n, r0)) -> Ends(gs, x, h, l, a, z, st1, q, bs, o, s, t, n, r0):
  match o e:
    case Some{+cs} Tuple{+k, Tuple{+w, Tuple{+w4, Tuple{+p, Tuple{er, Tuple{steps, Tuple{ready, two}}}}}}}:
      (k, (w, (w4, (p, (er, (steps, (ready, Mr.later.trans(h, i, k, l, later, two))))))))
    case None{} e0:
      e0

def goal.later(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, +l: Mr.Lw, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +bs: List<&2, Word(8n)>, +v: Fl.Val, +n: Nat, +r0: Nt.Res, +later: Mr.Later(h, i, l), g: Goal(gs, x, i, l, a, z, st1, q, bs, v, n, r0)) -> Goal(gs, x, h, l, a, z, st1, q, bs, v, n, r0):
  match g:
    case Inl{more}:
      Inl{more}
    case Inr{Inl{full}}:
      Inr{Inl{full}}
    case Inr{Inr{e}}:
      Inr{Inr{ends.later(Fs.Val.bytes(v), gs, x, h, i, l, a, z, st1, q, bs, Ds.Val.size(v), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))), n, r0, later, e)}}

# one step more, for the byte b
def ends.up(o: Maybe<&2, List<&2, Word(8n)>>, +gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +l: Mr.Lw, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +bs: List<&2, Word(8n)>, +b: Word(8n), +s1: Nat, +s: Nat, +t1: Nat, +t: Nat, +n: Nat, +r0: Nt.Res, +less: Gc.Le(1n+s1, s), +tt: Gc.Le(t1, t), e: Ends(gs, x, h, l, a, z, st1, q, Db.snoc(bs, b), o, s1, t1, n, r0)) -> Ends(gs, x, h, l, a, z, st1, q, bs, Pg.Program.unbytes.con(True{}, Some{b}, o), s, t, 1n+n, r0):
  match o e:
    case Some{+cs} Tuple{+k, Tuple{+w, Tuple{+w4, Tuple{+p, Tuple{er, Tuple{Tuple{+l1, Tuple{+l2, +l3}}, rest}}}}}}:
      +ds = List.append(&2, Word(8n), Db.snoc(bs, b), cs)
      %K.app.assoc(Word(8n), bs, [b], cs) : Reached(gs, x, h, l, a, z, st1, q, _, s, t, 1n+n, r0)
      (k, (w, (w4, (p, (er, ((K.le.trans(p, n, 1n+n, l1, L.le.up(1n, n)), (L.lin([n, p, s1, s], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{3n}, L.V{1n}}, [L.F{L.V{0n}, L.P{L.V{2n}, L.V{1n}}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}], (l2, (less, Unit{})), {==}), K.le.trans(By.len(ds), t1, t, l3, tt))), rest))))))
    case None{} e0:
      e0

def goal.up(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +l: Mr.Lw, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +bs: List<&2, Word(8n)>, +b: Word(8n), +v: Fl.Val, +f1: Fl.Val, +p: Nat, +r0: Nt.Res, +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +fewer: Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>},
  g: Goal(gs, x, h, l, a, z, st1, q, Db.snoc(bs, b), f1, p, r0)) -> Goal(gs, x, h, l, a, z, st1, q, bs, v, 1n+p, r0):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Own.lt.next(p, Ds.Val.size(f1), Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt, less))}
    case Inr{Inl{full}}:
      Inr{Inl{full}}
    case Inr{Inr{e}}:
      Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)), eb) : Ends(gs, x, h, l, a, z, st1, q, bs, _, Ds.Val.size(v), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))), 1n+p, r0); ends.up(Fs.Val.bytes(f1), gs, x, h, l, a, z, st1, q, bs, b, Ds.Val.size(f1), Ds.Val.size(v), Nat.add(By.len(Db.snoc(bs, b)), Gc.Tree.words(Re.Tree.of(f1))), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))), p, r0, less, Own.need.rest(bs, b, Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(f1)), fewer), e))}}

# The rounds
# ----------

def out.run(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +h: Ss.Here, +w: Nt.Wd, +a: Nat, +c: Nat, +st1: Nt.Wd, +q: Nt.Ins, +fd: Found(gs, q)) -> {Ss9.Helper.run(gs, x, n, Rt.Rt.output(), P.Next(w, a, c, st1), h) == Mr.Runs(gs, n, Out(q), P.Next(w, a, c, st1), h) : Nt.Res}:
  Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.output()}, 4n, Out(q), P.Next(w, a, c, st1), Ss.Here.state(h), gs, fd, {==})

# a test of the local 4
def step.if(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +b: Bool, +k: List<&2, Word(8n)>, +c: Nat, +i: Nt.Ins, +j: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +u: Fl.Val, +w4: Nt.Wd, get: {Nt.Wds.get(ls, 4n) == Some{w4} : Maybe<&2, Nt.Wd>}, +nn: {Sl.Tree.named(k) == Sl.Tree.none{} : Sl.Tree}, opn: Co.Opened(h, u, w4), e: {Co.Is.exact(Fl.Val.view(u), k, c) == b : Bool}) ->
  {Mr.Runs(gs, n, Rt.If.ctor(k, c, Rt.L(4n), i, j), ls, h) == Mr.Runs(gs, n, Sr.Pick(b, i, j), ls, h) : Nt.Res}:
  St.run.one(n, b, Nt.Test.exact{k, c}, Rt.L(4n), i, j, ls, h, gs, w4, Rk.exp.loc(h, 4n, ls, w4, get), (%e : {Nt.Test.run(Nt.Test.exact{k, c}, w4, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Co.open.exact(u, h, w4, k, c, nn, opn)))

# the field f of the local 4 in a new local
def Loads(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +i: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +f: Fl.Val) -> Data:
  Hp.Ex(Nt.Wd, w5 => Gc.And({Mr.Runs(gs, n, Nt.Ins.let{Nt.Exp.field{Pg.Program.name.con(), Rt.L(4n), i}, d}, ls, h) == Mr.Runs(gs, n, d, Nt.Wds.snoc(ls, w5), h) : Nt.Res}, Ss.Here.holds(h, Re.Tree.of(f), w5)))

def loads.of(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +i: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +f: Fl.Val, s: Sm.Field(h, ls, Rt.L(4n), Pg.Program.name.con(), i, f)) -> Loads(gs, x, n, i, d, ls, h, f):
  match s:
    case Tuple{+w5, Tuple{e, holds}}:
      (w5, (Sr.run.let(n, Nt.Exp.field{Pg.Program.name.con(), Rt.L(4n), i}, d, ls, Ss.Here.state(h), gs, w5, e), holds))

# the byte b, in any heap
def put.here(+gs: Cl.Funs(), +n: Nat, x: Ss.Fix, h: Ss.Here, +a: Nat, +z: Maybe<&2, Gc.Tree>, +bs: List<&2, Word(8n)>, fine: Ss.Fix.fine(x), ready: Dn.Ready(x, h, a, z, bs), +l: Mr.Lw, +bl: Mr.Below(h, l), +ag: Mr.Same.funs(gs, x), need: Dg.Need(Ss.Fix.q(x), 1n+By.len(bs)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) ->
  Dg2.Puts(gs, x, h, a, l, bs, b, n, w6, st1, Mr.Runs(gs, n, Dg.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), h)):
  match x h fine ready:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+layout, _} Tuple{+live, Tuple{Tuple{_, Tuple{past, Tuple{+free, _}}}, Tuple{+ws, bound}}}:
      Dg2.put.goes(gs, n, y, layout, q, max, st, ps, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live), a, free, l, Mr.below.under(Ss.Here{m, r, g, new, old}, l, a, past, bl), ag, bs, ws, bound, need, w, st1, w4, w5, w6, b)

# Rt.output with n steps, for any list and any bytes before it
def Loop(+gs: Cl.Funs(), +x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +l: Mr.Lw, +n: Nat) -> Type:
  @+h: Ss.Here -> @+bl: Mr.Below(h, l) -> @+v: Fl.Val -> @+w: Nt.Wd -> @+bs: List<&2, Word(8n)> -> @+good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})) -> @+holds: Ss.Here.holds(h, Re.Tree.of(v), w) -> @+ready: Dn.Ready(x, h, a, z, bs) -> @+need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))) ->
    Goal(gs, x, h, l, a, z, st1, q, bs, v, n, Ss9.Helper.run(gs, x, n, Rt.Rt.output(), P.Next(w, a, By.len(bs), st1), h))

# the rounds after one with n steps
def Prev(+gs: Cl.Funs(), +x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +l: Mr.Lw, n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+(+p):
      Loop(gs, x, a, z, st1, q, l, p)

def round.goal(+gs: Cl.Funs(), n: Nat, +x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +bs: List<&2, Word(8n)>, +b: Word(8n), +v: Fl.Val, +f1: Fl.Val, +w6: Nt.Wd, +k: Ss.Here, +bl: Mr.Below(k, l), +good1: Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), +holds: Ss.Here.holds(k, Re.Tree.of(f1), w6), +ready: Dn.Ready(x, k, a, z, Db.snoc(bs, b)),
  +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +fewer: Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}, +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(Db.snoc(bs, b)), Gc.Tree.words(Re.Tree.of(f1)))), prev: Prev(gs, x, a, z, st1, q, l, n)) ->
  Goal(gs, x, k, l, a, z, st1, q, bs, v, n, P2.Round(gs, x, n, P.Next(w6, a, 1n+By.len(bs), st1), k)):
  match n:
    case 0n:
      Inl{({==}, Own.lt.grow(0n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), {==}))}
    case 1n+(+p):
      goal.up(gs, x, k, l, a, z, st1, q, bs, b, v, f1, p, Ss9.Helper.run(gs, x, p, Rt.Rt.output(), P.Next(w6, a, 1n+By.len(bs), st1), k), less, fewer, eb,
        (%Db.snoc.len(bs, b) : Goal(gs, x, k, l, a, z, st1, q, Db.snoc(bs, b), f1, p, Ss9.Helper.run(gs, x, p, Rt.Rt.output(), P.Next(w6, a, _, st1), k)); prev(k, bl, f1, w6, Db.snoc(bs, b), good1, holds, ready, need)))

# after the write of the byte b in the heap h
def puts.goal(+gs: Cl.Funs(), +n: Nat, +x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +bs: List<&2, Word(8n)>, +b: Word(8n), +v: Fl.Val, +f1: Fl.Val, +w6: Nt.Wd, +h: Ss.Here, +bl: Mr.Below(h, l), +good1: Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), +holds: Ss.Here.holds(h, Re.Tree.of(f1), w6), +frame: Dl.Frame(x, h, a, z),
  +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +fewer: Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}, +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(Db.snoc(bs, b)), Gc.Tree.words(Re.Tree.of(f1)))), prev: Prev(gs, x, a, z, st1, q, l, n), +r0: Nt.Res, p: Dg2.Puts(gs, x, h, a, l, bs, b, n, w6, st1, r0)) ->
  Goal(gs, x, h, l, a, z, st1, q, bs, v, n, r0):
  match p:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Own.lt.grow(n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt))}
    case Inr{Inl{full}}:
      Inr{Inl{full}}
    case Inr{Inr{Tuple{+k, Tuple{e, Tuple{live, Tuple{+later, bytes}}}}}}:
      %Equal.sym(Nt.Res, r0, P2.Round(gs, x, n, P.Next(w6, a, 1n+By.len(bs), st1), k), e) : Goal(gs, x, h, l, a, z, st1, q, bs, v, n, _)
      +cells = L.fst(Dl.Later(h, k), Mr.Stay(h, k, l), later)
      goal.later(gs, x, h, k, l, a, z, st1, q, bs, v, n, P2.Round(gs, x, n, P.Next(w6, a, 1n+By.len(bs), st1), k), later,
        round.goal(gs, n, x, a, z, st1, q, l, ag, bs, b, v, f1, w6, k, Mr.below.later(h, k, l, cells, bl), good1, Dl.later.holds(h, k, Re.Tree.of(f1), w6, cells, holds), (live, (Dl.later.frame(x, h, k, a, z, cells, frame), bytes)), less, fewer, eb, need, prev))

# o: the byte that the first field f0 is
def then.goal(+gs: Cl.Funs(), o: Maybe<&2, Word(8n)>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w5: Nt.Wd, +w6: Nt.Wd, +h: Ss.Here, +bl: Mr.Below(h, l), +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +eo: {Ds.Val.byte(f0) == o : Maybe<&2, Word(8n)>}, +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>},
  +good1: Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +fewer: Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), +holds: Ss.Here.holds(h, Re.Tree.of(f1), w6), prev: Prev(gs, x, a, z, st1, q, l, n), +r0: Nt.Res, t: Dy2.Then(gs, o, x, n, Dg.Put.code(), Own.Seven(w, a, By.len(bs), st1, w4, w5, w6), h, r0)) -> Goal(gs, x, h, l, a, z, st1, q, bs, v, n, r0):
  match o:
    case Some{+b}:
      %Equal.sym(Nt.Res, r0, Mr.Runs(gs, n, Dg.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), h), t) : Goal(gs, x, h, l, a, z, st1, q, bs, v, n, _)
      puts.goal(gs, n, x, a, z, st1, q, l, ag, bs, b, v, f1, w6, h, bl, good1, holds, L.fst(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs), L.snd(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)), less, fewer,
        (%eo : {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, _, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}; eb),
        Own.need.less(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))), Nat.add(By.len(Db.snoc(bs, b)), Gc.Tree.words(Re.Tree.of(f1))), Own.need.rest(bs, b, Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(f1)), fewer), need), prev, Mr.Runs(gs, n, Dg.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), h),
        put.here(gs, n, x, h, a, z, bs, fine, ready, l, bl, ag, Own.need.less(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))), 1n+By.len(bs), Own.need.byte(By.len(bs), Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(f1)), fewer), need), w, st1, w4, w5, w6, b))
    case None{}:
      +no = {(%eo : {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, _, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}; eb) : {Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}}
      Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), None{}, no) : Ends(gs, x, h, l, a, z, st1, q, bs, _, Ds.Val.size(v), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))), n, r0); (Ss.Here.state(h), t))}}

def byte.goal(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w5: Nt.Wd, +w6: Nt.Wd, +h: Ss.Here, +bl: Mr.Below(h, l), +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>},
  +good1: Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +fewer: Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), +holds: Ss.Here.holds(h, Re.Tree.of(f1), w6), prev: Prev(gs, x, a, z, st1, q, l, n), +r0: Nt.Res, g: Dy2.Goes(gs, x, h, a, Nt.Byte.words(By.len(bs)), l, n, Dg.Put.code(), Own.Seven(w, a, By.len(bs), st1, w4, w5, w6), f0, r0)) -> Goal(gs, x, h, l, a, z, st1, q, bs, v, n, r0):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Own.lt.far(n, 1n+Ds.Byte.steps(x), Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt, L.lin([Ss.Far(x)], L.P{L.C{Nu.n129()}, L.V{0n}}, L.P{L.C{Nu.n255()}, L.P{L.C{Nu.n64()}, L.V{0n}}}, Nil{}, Unit{}, {==})))}
    case Inr{Tuple{+m, Tuple{+both, t}}}:
      +keeps = L.fst(Ds.Here.keeps(h, m, a, Nt.Byte.words(By.len(bs))), Mr.Stay(h, Ds.Here.with(h, m), l), both)
      +later = Mr.later.with(h, m, a, Nt.Byte.words(By.len(bs)), l, both)
      +bl2 = Mr.below.later(h, Ds.Here.with(h, m), l, Dl.later.same(h, m, a, Nt.Byte.words(By.len(bs)), keeps), bl)
      goal.later(gs, x, h, Ds.Here.with(h, m), l, a, z, st1, q, bs, v, n, r0, later,
        then.goal(gs, Ds.Val.byte(f0), x, fine, n, a, z, st1, q, l, ag, bs, v, w, w4, f0, f1, w5, w6, Ds.Here.with(h, m), bl2, Own.ready.with(x, h, m, a, z, bs, keeps, ready), need, {==}, eb, good1, less, fewer, Own.holds.with(h, m, a, Nt.Byte.words(By.len(bs)), Re.Tree.of(f1), w6, keeps, holds), prev, r0, t))

# the two fields f0 and f1 of Con
def rest.goal(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w5: Nt.Wd, +h: Ss.Here, +bl: Mr.Below(h, l), +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}, +field0: Dp.Field(f0, v), +field1: Dp.Field(f1, v), +one: Ss.Here.holds(h, Re.Tree.of(f0), w5),
  prev: Prev(gs, x, a, z, st1, q, l, n), s: Loads(gs, x, n, 1n, Dy.Byte.ins(Dg.Put.code()), Own.Six(w, a, By.len(bs), st1, w4, w5), h, f1)) -> Goal(gs, x, h, l, a, z, st1, q, bs, v, n, Mr.Runs(gs, n, Own.Rest.code(), Own.Six(w, a, By.len(bs), st1, w4, w5), h)):
  match s:
    case Tuple{+w6, Tuple{e, +two}}:
      %Equal.sym(Nt.Res, Mr.Runs(gs, n, Own.Rest.code(), Own.Six(w, a, By.len(bs), st1, w4, w5), h), Mr.Runs(gs, n, Dy.Byte.ins(Dg.Put.code()), Own.Seven(w, a, By.len(bs), st1, w4, w5, w6), h), e) : Goal(gs, x, h, l, a, z, st1, q, bs, v, n, _)
      +good0 = L.fst(Ss.T(Fl.Val.is_term(f0) && Re.Val.is_good(f0, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f0), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f0)), Gc.Tree.words(Re.Tree.of(v)))), field0)
      +good1 = L.fst(Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v)))), field1)
      +bounds = L.snd(Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v)))), field1)
      +live = L.fst(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)
      +frame = L.fst(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs), L.snd(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready))
      byte.goal(gs, x, fine, n, a, z, st1, q, l, ag, bs, v, w, w4, f0, f1, w5, w6, h, bl, ready, need, eb, good1, L.fst(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), bounds), L.snd(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), bounds), two, prev,
        Mr.Runs(gs, n, Dy.Byte.ins(Dg.Put.code()), Own.Seven(w, a, By.len(bs), st1, w4, w5, w6), h),
        Dy2.goes(gs, x, fine, h, live, Dl.frame.spare(x, h, a, z, frame), f0, Sg.and.l(Fl.Val.is_term(f0), Re.Val.is_good(f0, Re.Place.value{}), good0), Sg.and.r(Fl.Val.is_term(f0), Re.Val.is_good(f0, Re.Place.value{}), good0), a, Nt.Byte.words(By.len(bs)), Ds.past.apart(h, a, Nt.Byte.words(By.len(bs)), Dl.frame.past(x, h, a, z, frame)), l, bl, ag,
          n, Dg.Put.code(), Own.Seven(w, a, By.len(bs), st1, w4, w5, w6), w5, one, Rk.exp.loc(h, 5n, Own.Seven(w, a, By.len(bs), st1, w4, w5, w6), w5, {==}), Sv.tree.word(Re.Tree.of(f0), h, w5, Sp.tree.value(f0), one)))

def first.goal(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +h: Ss.Here, +bl: Mr.Below(h, l), +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}, +field0: Dp.Field(f0, v), +field1: Dp.Field(f1, v), +opn: Co.Opened(h, Dr.Val.read(v), w4),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(Dr.Val.read(v))), Pg.Program.name.con())), +at1: {Fl.Val.at(Sm.Val.fields(Dr.Val.read(v)), 1n) == Some{f1} : Maybe<&2, Fl.Val>}, prev: Prev(gs, x, a, z, st1, q, l, n), s: Loads(gs, x, n, 0n, Own.Rest.code(), Dz.Args(w, a, By.len(bs), st1, w4), h, f0)) -> Goal(gs, x, h, l, a, z, st1, q, bs, v, n, Mr.Runs(gs, n, Own.Con.code(), Dz.Args(w, a, By.len(bs), st1, w4), h)):
  match s:
    case Tuple{+w5, Tuple{e, +one}}:
      %Equal.sym(Nt.Res, Mr.Runs(gs, n, Own.Con.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), Mr.Runs(gs, n, Own.Rest.code(), Own.Six(w, a, By.len(bs), st1, w4, w5), h), e) : Goal(gs, x, h, l, a, z, st1, q, bs, v, n, _)
      +live = L.fst(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)
      rest.goal(gs, x, fine, n, a, z, st1, q, l, ag, bs, v, w, w4, f0, f1, w5, h, bl, ready, need, eb, field0, field1, one, prev,
        loads.of(gs, x, n, 1n, Dy.Byte.ins(Dg.Put.code()), Own.Six(w, a, By.len(bs), st1, w4, w5), h, f1, Co.open.field(Dr.Val.read(v), 1n, x, fine, h, live, Own.Six(w, a, By.len(bs), st1, w4, w5), Rt.L(4n), Pg.Program.name.con(), f1, w4, Rk.exp.loc(h, 4n, Own.Six(w, a, By.len(bs), st1, w4, w5), w4, {==}), label, at1, {==}, opn)))

def con.goal(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +bl: Mr.Below(h, l), +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +opn: Co.Opened(h, Dr.Val.read(v), w4), prev: Prev(gs, x, a, z, st1, q, l, n)) -> Goal(gs, x, h, l, a, z, st1, q, bs, v, n, Mr.Runs(gs, n, Read(q), Dz.Args(w, a, By.len(bs), st1, w4), h)):
  +u = Dr.Val.read(v)
  +exact = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Co.Is.exact(_, Pg.Program.name.con(), 2n) == True{} : Bool}; Dc.two.exact(k, Pg.Program.name.con(), f0, f1, ek)) : {Co.Is.exact(Fl.Val.view(u), Pg.Program.name.con(), 2n) == True{} : Bool}}
  +label = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : Ss.T(Nt.Label.is(Sv.View.label(_), Pg.Program.name.con())); ek) : Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), Pg.Program.name.con()))}
  +at0 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 0n) == Some{f0} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u), 0n) == Some{f0} : Maybe<&2, Fl.Val>}}
  +at1 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 1n) == Some{f1} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u), 1n) == Some{f1} : Maybe<&2, Fl.Val>}}
  +eb = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)), Dr.bytes.read(v),
    (%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Dr.List.of(_) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}; Dc.con.bytes(k, f0, f1, ek)))
  +both = Own.fields.at(v, Sg.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), k, f0, f1, ec, Own.con.known(k, ek))
  +live = L.fst(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)
  %Equal.sym(Nt.Res, Mr.Runs(gs, n, Read(q), Dz.Args(w, a, By.len(bs), st1, w4), h), Mr.Runs(gs, n, Own.Con.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(gs, x, n, True{}, Pg.Program.name.con(), 2n, Own.Con.code(), Last(q), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, exact)) : Goal(gs, x, h, l, a, z, st1, q, bs, v, n, _)
  first.goal(gs, x, fine, n, a, z, st1, q, l, ag, bs, v, w, w4, f0, f1, h, bl, ready, need, eb, L.fst(Dp.Field(f0, v), Dp.Field(f1, v), both), L.snd(Dp.Field(f0, v), Dp.Field(f1, v), both), opn, label, at1, prev,
    loads.of(gs, x, n, 0n, Own.Rest.code(), Dz.Args(w, a, By.len(bs), st1, w4), h, f0, Co.open.field(u, 0n, x, fine, h, live, Dz.Args(w, a, By.len(bs), st1, w4), Rt.L(4n), Pg.Program.name.con(), f0, w4, Rk.exp.loc(h, 4n, Dz.Args(w, a, By.len(bs), st1, w4), w4, {==}), label, at0, {==}, opn)))

def read.goal(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +bl: Mr.Below(h, l), +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +opn: Co.Opened(h, Dr.Val.read(v), w4), prev: Prev(gs, x, a, z, st1, q, l, n), c: Dc.List.case(Dr.Read(v))) -> Goal(gs, x, h, l, a, z, st1, q, bs, v, n, Mr.Runs(gs, n, Read(q), Dz.Args(w, a, By.len(bs), st1, w4), h)):
  match c:
    case Inl{Tuple{+k, Tuple{+f0, Tuple{+f1, Tuple{+ec, ek}}}}}:
      con.goal(gs, x, fine, n, a, z, st1, q, l, ag, bs, v, w, w4, k, f0, f1, ec, ek, good, h, bl, ready, need, opn, prev)
    case Inr{Tuple{+no, Inl{Tuple{+yes, eb}}}}:
      +u = Dr.Val.read(v)
      %Equal.sym(Nt.Res, Mr.Runs(gs, n, Read(q), Dz.Args(w, a, By.len(bs), st1, w4), h), Mr.Runs(gs, n, Last(q), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(gs, x, n, False{}, Pg.Program.name.con(), 2n, Own.Con.code(), Last(q), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, no)) : Goal(gs, x, h, l, a, z, st1, q, bs, v, n, _)
      %Equal.sym(Nt.Res, Mr.Runs(gs, n, Last(q), Dz.Args(w, a, By.len(bs), st1, w4), h), Mr.Runs(gs, n, q, Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(gs, x, n, True{}, Pg.Program.name.nil(), 0n, q, Sl.Ins.stuck(), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, yes)) : Goal(gs, x, h, l, a, z, st1, q, bs, v, n, _)
      Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Some{Nil{}}, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), Some{Nil{}}, Dr.bytes.read(v), eb)) : Ends(gs, x, h, l, a, z, st1, q, bs, _, Ds.Val.size(v), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))), n, Mr.Runs(gs, n, q, Dz.Args(w, a, By.len(bs), st1, w4), h));
        (%Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), bs, Nil{}), bs, K.app.nil(Word(8n), bs)) : Reached(gs, x, h, l, a, z, st1, q, _, Ds.Val.size(v), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))), n, Mr.Runs(gs, n, q, Dz.Args(w, a, By.len(bs), st1, w4), h));
          (h, (w, (w4, (n, ({==}, ((K.le.refl(n), (L.le.up(Ds.Val.size(v), n), K.le.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))))), (ready, Mr.later.refl(h, l))))))))))}}
    case Inr{Tuple{+no, Inr{Tuple{+not, eb}}}}:
      +u = Dr.Val.read(v)
      %Equal.sym(Nt.Res, Mr.Runs(gs, n, Read(q), Dz.Args(w, a, By.len(bs), st1, w4), h), Mr.Runs(gs, n, Last(q), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(gs, x, n, False{}, Pg.Program.name.con(), 2n, Own.Con.code(), Last(q), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, no)) : Goal(gs, x, h, l, a, z, st1, q, bs, v, n, _)
      %Equal.sym(Nt.Res, Mr.Runs(gs, n, Last(q), Dz.Args(w, a, By.len(bs), st1, w4), h), Mr.Runs(gs, n, Sl.Ins.stuck(), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(gs, x, n, False{}, Pg.Program.name.nil(), 0n, q, Sl.Ins.stuck(), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, not)) : Goal(gs, x, h, l, a, z, st1, q, bs, v, n, _)
      Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), None{}, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), None{}, Dr.bytes.read(v), eb)) : Ends(gs, x, h, l, a, z, st1, q, bs, _, Ds.Val.size(v), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))), n, Mr.Runs(gs, n, Sl.Ins.stuck(), Dz.Args(w, a, By.len(bs), st1, w4), h)); (Ss.Here.state(h), St.stuck.run(n, Dz.Args(w, a, By.len(bs), st1, w4), h, gs)))}}

def open.goal(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +bl: Mr.Below(h, l), +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), prev: Prev(gs, x, a, z, st1, q, l, n), +r0: Nt.Res,
  g: Co2.Goes(gs, x, h, a, Nt.Byte.words(By.len(bs)), l, n, Read(q), P.Next(w, a, By.len(bs), st1), Dr.Val.read(v), r0)) -> Goal(gs, x, h, l, a, z, st1, q, bs, v, n, r0):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Own.lt.far(n, 1n+Ss.Helper.steps(x), Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt, L.lin([Ss.Far(x)], L.P{L.C{Nu.n65()}, L.V{0n}}, L.P{L.C{Nu.n255()}, L.P{L.C{Nu.n64()}, L.V{0n}}}, Nil{}, Unit{}, {==})))}
    case Inr{Tuple{+m, Tuple{+w4, Tuple{e, Tuple{+both, opn}}}}}:
      %Equal.sym(Nt.Res, r0, Mr.Runs(gs, n, Read(q), Dz.Args(w, a, By.len(bs), st1, w4), Ds.Here.with(h, m)), e) : Goal(gs, x, h, l, a, z, st1, q, bs, v, n, _)
      +keeps = L.fst(Ds.Here.keeps(h, m, a, Nt.Byte.words(By.len(bs))), Mr.Stay(h, Ds.Here.with(h, m), l), both)
      +later = Mr.later.with(h, m, a, Nt.Byte.words(By.len(bs)), l, both)
      +bl2 = Mr.below.later(h, Ds.Here.with(h, m), l, Dl.later.same(h, m, a, Nt.Byte.words(By.len(bs)), keeps), bl)
      goal.later(gs, x, h, Ds.Here.with(h, m), l, a, z, st1, q, bs, v, n, Mr.Runs(gs, n, Read(q), Dz.Args(w, a, By.len(bs), st1, w4), Ds.Here.with(h, m)), later,
        read.goal(gs, x, fine, n, a, z, st1, q, l, ag, bs, v, w, w4, good, Ds.Here.with(h, m), bl2, Own.ready.with(x, h, m, a, z, bs, keeps, ready), need, opn, prev, Dc.list.case(Dr.Read(v), Dc.read.good(v, Sg.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good)))))

# LEMMA: one round
def round(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +fd: Found(gs, q), prev: Prev(gs, x, a, z, st1, q, l, n), +h: Ss.Here, +bl: Mr.Below(h, l), +v: Fl.Val, +w: Nt.Wd, +bs: List<&2, Word(8n)>, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))))) -> Goal(gs, x, h, l, a, z, st1, q, bs, v, n, Ss9.Helper.run(gs, x, n, Rt.Rt.output(), P.Next(w, a, By.len(bs), st1), h)):
  +live = L.fst(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)
  +frame = L.fst(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs), L.snd(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready))
  %Equal.sym(Nt.Res, Ss9.Helper.run(gs, x, n, Rt.Rt.output(), P.Next(w, a, By.len(bs), st1), h), Mr.Runs(gs, n, Out(q), P.Next(w, a, By.len(bs), st1), h), out.run(gs, x, n, h, w, a, By.len(bs), st1, q, fd)) : Goal(gs, x, h, l, a, z, st1, q, bs, v, n, _)
  open.goal(gs, x, fine, n, a, z, st1, q, l, ag, bs, v, w, good, h, bl, ready, need, prev, Mr.Runs(gs, n, Out(q), P.Next(w, a, By.len(bs), st1), h),
    Co2.open.run(gs, x, fine, h, live, Dl.frame.spare(x, h, a, z, frame), v, Sg.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), Sg.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), w, holds, a, Nt.Byte.words(By.len(bs)), Ds.past.apart(h, a, Nt.Byte.words(By.len(bs)), Dl.frame.past(x, h, a, z, frame)), l, bl, ag,
      n, Rt.L(0n), Read(q), P.Next(w, a, By.len(bs), st1), Rk.exp.loc(h, 0n, P.Next(w, a, By.len(bs), st1), w, {==})))

def loop(+gs: Cl.Funs(), n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +fd: Found(gs, q)) -> Loop(gs, x, a, z, st1, q, l, n):
  match n:
    case 0n:
      +h => +bl => +v => +w => +bs => +good => +holds => +ready => +need => round(gs, x, fine, 0n, a, z, st1, q, l, ag, fd, Unit{}, h, bl, v, w, bs, good, holds, ready, need)
    case 1n+(+p):
      +h => +bl => +v => +w => +bs => +good => +holds => +ready => +need => round(gs, x, fine, 1n+p, a, z, st1, q, l, ag, fd, loop(gs, p, x, fine, a, z, st1, q, l, ag, fd), h, bl, v, w, bs, good, holds, ready, need)

# LEMMA: the list of the value v, from its first byte on
def output(+gs: Cl.Funs(), +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +q: Nt.Ins, +l: Mr.Lw, +ag: Mr.Same.funs(gs, x), +fd: Found(gs, q), +h: Ss.Here, +bl: Mr.Below(h, l), +v: Fl.Val, +w: Nt.Wd, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +ready: Dn.Ready(x, h, a, z, Nil{}), +need: Dg.Need(Ss.Fix.q(x), Gc.Tree.words(Re.Tree.of(v)))) ->
  Goal(gs, x, h, l, a, z, st1, q, Nil{}, v, n, Ss9.Helper.run(gs, x, n, Rt.Rt.output(), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, st1], h)):
  loop(gs, n, x, fine, a, z, st1, q, l, ag, fd)(h, bl, v, w, Nil{}, good, holds, ready, need)

# selection: the loop of Rt.output
# ================================
#
# Each round reads the list as a constructor, puts one byte past the cells, and calls Rt.output
# for the rest. The proof is by induction on the steps, for any bytes that are there already.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_mem.bend as M
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_good.bend as Sg
import ./sim_run.bend as Sr
import ./sim_test.bend as St
import ./sim_val.bend as Sv
import ./sim_pt.bend as Sp
import ./sim_arm.bend as Sm
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf
import ./turn_bytes.bend as By
import ./done_spec.bend as Ds
import ./done_read.bend as Dr
import ./done_parts.bend as Dp
import ./done_cases.bend as Dc
import ./done_bytes.bend as Db
import ./done_byte.bend as Dy
import ./done_later.bend as Dl
import ./done_put.bend as P
import ./done_grow.bend as Dg
import ./done_slot.bend as Dz
import ./done_goal.bend as Dn
import ./ctor_open.bend as Co
import ./sim_heap.bend as Sh
import ../../../Shared/proofs/nums.bend as Nu

# The code
# --------

def Last.code() -> Nt.Ins:
  Rt.If.ctor(Pg.Program.name.nil(), 0n, Rt.L(4n), Dz.Nil.code(), Sl.Ins.stuck())

def Rest.code() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.field{Pg.Program.name.con(), Rt.L(4n), 1n}, Dy.Byte.ins(Dg.Put.code())}

def Con.code() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.field{Pg.Program.name.con(), Rt.L(4n), 0n}, Rest.code()}

def Read.code() -> Nt.Ins:
  Rt.If.ctor(Pg.Program.name.con(), 2n, Rt.L(4n), Con.code(), Last.code())

def Out.code() -> Nt.Ins:
  Rt.Ctor(Rt.L(0n), Read.code())

def out.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Rt.Rt.output()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.output()}, 4n, Out.code()}} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

def out.run(+x: Ss.Fix, +n: Nat, +h: Ss.Here, +w: Nt.Wd, +a: Nat, +c: Nat, +st1: Nt.Wd) -> {Ss.Helper.run(x, n, Rt.Rt.output(), P.Next(w, a, c, st1), h) == Rf.Runs(x, n, Out.code(), P.Next(w, a, c, st1), h) : Nt.Res}:
  Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.output()}, 4n, Out.code(), P.Next(w, a, c, st1), Ss.Here.state(h), Ss.Fix.fs(x), out.found(x), {==})

# the locals with the two fields
def Six(+w: Nt.Wd, +a: Nat, +c: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.adr{a}, Nt.Wd.num{c}, st1, w4, w5]

def Seven(+w: Nt.Wd, +a: Nat, +c: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.adr{a}, Nt.Wd.num{c}, st1, w4, w5, w6]

# a test of the local 4
def step.if(+x: Ss.Fix, +n: Nat, +b: Bool, +k: List<&2, Word(8n)>, +c: Nat, +i: Nt.Ins, +j: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +u: Fl.Val, +w4: Nt.Wd, get: {Nt.Wds.get(ls, 4n) == Some{w4} : Maybe<&2, Nt.Wd>}, +nn: {Sl.Tree.named(k) == Sl.Tree.none{} : Sl.Tree}, opn: Co.Opened(h, u, w4), e: {Co.Is.exact(Fl.Val.view(u), k, c) == b : Bool}) ->
  {Rf.Runs(x, n, Rt.If.ctor(k, c, Rt.L(4n), i, j), ls, h) == Rf.Runs(x, n, Sr.Pick(b, i, j), ls, h) : Nt.Res}:
  St.run.one(n, b, Nt.Test.exact{k, c}, Rt.L(4n), i, j, ls, h, Ss.Fix.fs(x), w4, Rk.exp.loc(h, 4n, ls, w4, get), (%e : {Nt.Test.run(Nt.Test.exact{k, c}, w4, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Co.open.exact(u, h, w4, k, c, nn, opn)))

# the field f of the local 4 in a new local
def Loads(+x: Ss.Fix, +n: Nat, +i: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +f: Fl.Val) -> Data:
  Hp.Ex(Nt.Wd, w5 => Gc.And({Rf.Runs(x, n, Nt.Ins.let{Nt.Exp.field{Pg.Program.name.con(), Rt.L(4n), i}, d}, ls, h) == Rf.Runs(x, n, d, Nt.Wds.snoc(ls, w5), h) : Nt.Res}, Ss.Here.holds(h, Re.Tree.of(f), w5)))

def loads.of(+x: Ss.Fix, +n: Nat, +i: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +f: Fl.Val, s: Sm.Field(h, ls, Rt.L(4n), Pg.Program.name.con(), i, f)) -> Loads(x, n, i, d, ls, h, f):
  match s:
    case Tuple{+w5, Tuple{e, holds}}:
      (w5, (Sr.run.let(n, Nt.Exp.field{Pg.Program.name.con(), Rt.L(4n), i}, d, ls, Ss.Here.state(h), Ss.Fix.fs(x), w5, e), holds))

# Steps
# -----

def lt.far(+n: Nat, +k: Nat, +s: Nat, +t: Nat, lt: Gc.Lt(n, k), few: Gc.Le(k, Nat.add(Nu.n255(), t))) -> Gc.Lt(n, Nat.add(s, Nat.add(Nu.n255(), t))):
  M.lt.of(n, Nat.add(s, Nat.add(Nu.n255(), t)), L.lin([n, k, s, t], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{2n}, L.P{L.C{Nu.n255()}, L.V{3n}}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.P{L.C{Nu.n255()}, L.V{3n}}}], (M.lt.to(n, k, lt), (few, Unit{})), {==}))

def lt.grow(+n: Nat, +s: Nat, +t: Nat, lt: Gc.Lt(n, Nat.add(2n, t))) -> Gc.Lt(n, Nat.add(s, Nat.add(Nu.n255(), t))):
  M.lt.of(n, Nat.add(s, Nat.add(Nu.n255(), t)), L.lin([n, s, t], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{Nu.n255()}, L.V{2n}}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{2n}}}], (M.lt.to(n, Nat.add(2n, t), lt), Unit{}), {==}))

def lt.next(+n: Nat, +s1: Nat, +s: Nat, +t: Nat, lt: Gc.Lt(n, Nat.add(s1, Nat.add(Nu.n255(), t))), less: Gc.Le(1n+s1, s)) -> Gc.Lt(1n+n, Nat.add(s, Nat.add(Nu.n255(), t))):
  M.lt.of(1n+n, Nat.add(s, Nat.add(Nu.n255(), t)), L.lin([n, s1, s, t], L.P{L.C{2n}, L.V{0n}}, L.P{L.V{2n}, L.P{L.C{Nu.n255()}, L.V{3n}}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{Nu.n255()}, L.V{3n}}}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}], (M.lt.to(n, Nat.add(s1, Nat.add(Nu.n255(), t)), lt), (less, Unit{})), {==}))

# Memory
# ------

def need.less(q: Gc.Lim, +a: Nat, +b: Nat, +le: Gc.Le(b, a), need: Dg.Need(q, a)) -> Dg.Need(q, b):
  match q:
    case Gc.Lim.none{}:
      Unit{}
    case Gc.Lim.most{+l, _}:
      K.le.trans(b, a, l, le, need)

# there are words for one byte more
def need.byte(+n: Nat, +wv: Nat, +w1: Nat, less: Gc.Le(1n+w1, wv)) -> Gc.Le(1n+n, Nat.add(n, wv)):
  L.lin([n, wv, w1], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.P{L.C{1n}, L.V{2n}}, L.V{1n}}], (less, Unit{}), {==})

# and for it with the rest of the list
def need.rest(+bs: List<&2, Word(8n)>, +b: Word(8n), +wv: Nat, +w1: Nat, +less: Gc.Le(1n+w1, wv)) -> Gc.Le(Nat.add(By.len(Db.snoc(bs, b)), w1), Nat.add(By.len(bs), wv)):
  %Equal.sym(Nat, By.len(Db.snoc(bs, b)), 1n+By.len(bs), Db.snoc.len(bs, b)) : Gc.Le(Nat.add(_, w1), Nat.add(By.len(bs), wv))
  L.lin([By.len(bs), wv, w1], L.P{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.P{L.C{1n}, L.V{2n}}, L.V{1n}}], (less, Unit{}), {==})

# the heap after a run that changes only the words of Rt.strict
def ready.with(+x: Ss.Fix, +h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +z: Maybe<&2, Gc.Tree>, +bs: List<&2, Word(8n)>, +keeps: Ds.Here.keeps(h, m, a, Nt.Byte.words(By.len(bs))), ready: Dn.Ready(x, h, a, z, bs)) -> Dn.Ready(x, Ds.Here.with(h, m), a, z, bs):
  match ready:
    case Tuple{live, Tuple{frame, bytes}}:
      (Dl.live.with(x, h, m, a, Nt.Byte.words(By.len(bs)), keeps, live), (Dl.later.frame(x, h, Ds.Here.with(h, m), a, z, Dl.later.same(h, m, a, Nt.Byte.words(By.len(bs)), keeps), frame), Dl.bytes.with(h, m, a, bs, keeps, bytes)))

def holds.with(+h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat, +t: Gc.Tree, +w: Nt.Wd, keeps: Ds.Here.keeps(h, m, a, k), +holds: Ss.Here.holds(h, t, w)) -> Ss.Here.holds(Ds.Here.with(h, m), t, w):
  Dl.later.holds(h, Ds.Here.with(h, m), t, w, Dl.later.same(h, m, a, k, keeps), holds)

# the byte b, in any heap
def put.here(+n: Nat, x: Ss.Fix, h: Ss.Here, +a: Nat, +z: Maybe<&2, Gc.Tree>, +bs: List<&2, Word(8n)>, fine: Ss.Fix.fine(x), ready: Dn.Ready(x, h, a, z, bs), need: Dg.Need(Ss.Fix.q(x), 1n+By.len(bs)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) ->
  Dg.Puts(x, h, a, bs, b, n, w6, st1, Rf.Runs(x, n, Dg.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), h)):
  match x h fine ready:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+layout, _} Tuple{+live, Tuple{Tuple{_, Tuple{_, Tuple{+free, _}}}, Tuple{+ws, bound}}}:
      Dg.put.goes(n, y, layout, q, max, st, ps, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live), a, free, bs, ws, bound, need, w, st1, w4, w5, w6, b)

# the end of the list, in any heap
def nil.here(+n: Nat, x: Ss.Fix, h: Ss.Here, +a: Nat, +z: Maybe<&2, Gc.Tree>, +bs: List<&2, Word(8n)>, fine: Ss.Fix.fine(x), ready: Dn.Ready(x, h, a, z, bs), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd) ->
  Hp.Ex(Ss.Here, k => Gc.And({Rf.Runs(x, n, Dz.Nil.code(), Dz.Args(w, a, By.len(bs), st1, w4), h) == Nt.Res.ret{st1, Ss.Here.state(k)} : Nt.Res}, Gc.And({Nt.State.read(Ss.Here.state(k)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}, Gc.And(Ss.Here.live(x, k), Dl.Here.next(k, z))))):
  match x h fine ready:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+layout, _} Tuple{+live, Tuple{Tuple{_, Tuple{_, Tuple{+free, next}}}, Tuple{+ws, bound}}}:
      Dz.nil.goes(n, y, layout, q, max, st, ps, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live), a, free, bs, ws, bound, z, next, w, st1, w4)

# Goals
# -----

# the bytes of the rest come after the byte b
def out.up(o: Maybe<&2, List<&2, Word(8n)>>, +x: Ss.Fix, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +b: Word(8n), +r0: Nt.Res, h: Dn.Out(x, z, st1, Db.snoc(bs, b), o, r0)) -> Dn.Out(x, z, st1, bs, Pg.Program.unbytes.con(True{}, Some{b}, o), r0):
  match o h:
    case Some{+cs} Tuple{+k, Tuple{e, Tuple{read, rest}}}:
      (k, (e, ((%K.app.assoc(Word(8n), bs, [b], cs) : {Nt.State.read(Ss.Here.state(k)) == Some{_} : Maybe<&2, List<&2, Word(8n)>>}; read), rest)))
    case None{} h0:
      h0

def goal.up(+x: Ss.Fix, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +b: Word(8n), +v: Fl.Val, +f1: Fl.Val, +p: Nat, +r0: Nt.Res, +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>},
  h: Dn.Goal(x, z, st1, Db.snoc(bs, b), f1, p, r0)) -> Dn.Goal(x, z, st1, bs, v, 1n+p, r0):
  match h:
    case Inl{Tuple{e, lt}}:
      Inl{(e, lt.next(p, Ds.Val.size(f1), Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt, less))}
    case Inr{Inl{full}}:
      Inr{Inl{full}}
    case Inr{Inr{out}}:
      Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)), eb) : Dn.Out(x, z, st1, bs, _, r0); out.up(Fs.Val.bytes(f1), x, z, st1, bs, b, r0, out))}}

# The rounds
# ----------

# Rt.output with n steps, for any list and any bytes before it
def Loop(+x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +n: Nat) -> Type:
  @+h: Ss.Here -> @+v: Fl.Val -> @+w: Nt.Wd -> @+bs: List<&2, Word(8n)> -> @+good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})) -> @+holds: Ss.Here.holds(h, Re.Tree.of(v), w) -> @+ready: Dn.Ready(x, h, a, z, bs) -> @+need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))) ->
    Dn.Goal(x, z, st1, bs, v, n, Ss.Helper.run(x, n, Rt.Rt.output(), P.Next(w, a, By.len(bs), st1), h))

# the rounds after one with n steps
def Prev(+x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+(+p):
      Loop(x, a, z, st1, p)

def round.goal(n: Nat, +x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +b: Word(8n), +v: Fl.Val, +f1: Fl.Val, +w6: Nt.Wd, +k: Ss.Here, +good1: Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), +holds: Ss.Here.holds(k, Re.Tree.of(f1), w6), +ready: Dn.Ready(x, k, a, z, Db.snoc(bs, b)),
  +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}, +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(Db.snoc(bs, b)), Gc.Tree.words(Re.Tree.of(f1)))), prev: Prev(x, a, z, st1, n)) ->
  Dn.Goal(x, z, st1, bs, v, n, P.Round(x, n, P.Next(w6, a, 1n+By.len(bs), st1), k)):
  match n:
    case 0n:
      Inl{({==}, lt.grow(0n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), {==}))}
    case 1n+(+p):
      goal.up(x, z, st1, bs, b, v, f1, p, Ss.Helper.run(x, p, Rt.Rt.output(), P.Next(w6, a, 1n+By.len(bs), st1), k), less, eb,
        (%Db.snoc.len(bs, b) : Dn.Goal(x, z, st1, Db.snoc(bs, b), f1, p, Ss.Helper.run(x, p, Rt.Rt.output(), P.Next(w6, a, _, st1), k)); prev(k, f1, w6, Db.snoc(bs, b), good1, holds, ready, need)))

# after the write of the byte b in the heap h
def puts.goal(+n: Nat, +x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +b: Word(8n), +v: Fl.Val, +f1: Fl.Val, +w6: Nt.Wd, +h: Ss.Here, +good1: Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), +holds: Ss.Here.holds(h, Re.Tree.of(f1), w6), +frame: Dl.Frame(x, h, a, z),
  +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}, +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(Db.snoc(bs, b)), Gc.Tree.words(Re.Tree.of(f1)))), prev: Prev(x, a, z, st1, n), +r0: Nt.Res, p: Dg.Puts(x, h, a, bs, b, n, w6, st1, r0)) ->
  Dn.Goal(x, z, st1, bs, v, n, r0):
  match p:
    case Inl{Tuple{e, lt}}:
      Inl{(e, lt.grow(n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt))}
    case Inr{Inl{full}}:
      Inr{Inl{full}}
    case Inr{Inr{Tuple{+k, Tuple{e, Tuple{live, Tuple{+later, bytes}}}}}}:
      %Equal.sym(Nt.Res, r0, P.Round(x, n, P.Next(w6, a, 1n+By.len(bs), st1), k), e) : Dn.Goal(x, z, st1, bs, v, n, _)
      round.goal(n, x, a, z, st1, bs, b, v, f1, w6, k, good1, Dl.later.holds(h, k, Re.Tree.of(f1), w6, later, holds), (live, (Dl.later.frame(x, h, k, a, z, later, frame), bytes)), less, eb, need, prev)

# o: the byte that the first field f0 is
def then.goal(o: Maybe<&2, Word(8n)>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w5: Nt.Wd, +w6: Nt.Wd, +h: Ss.Here, +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +eo: {Ds.Val.byte(f0) == o : Maybe<&2, Word(8n)>}, +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>},
  +good1: Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +fewer: Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), +holds: Ss.Here.holds(h, Re.Tree.of(f1), w6), prev: Prev(x, a, z, st1, n), +r0: Nt.Res, t: Dy.Then(o, x, n, Dg.Put.code(), Seven(w, a, By.len(bs), st1, w4, w5, w6), h, r0)) -> Dn.Goal(x, z, st1, bs, v, n, r0):
  match o:
    case Some{+b}:
      %Equal.sym(Nt.Res, r0, Rf.Runs(x, n, Dg.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), h), t) : Dn.Goal(x, z, st1, bs, v, n, _)
      puts.goal(n, x, a, z, st1, bs, b, v, f1, w6, h, good1, holds, L.fst(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs), L.snd(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)), less,
        (%eo : {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, _, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}; eb),
        need.less(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))), Nat.add(By.len(Db.snoc(bs, b)), Gc.Tree.words(Re.Tree.of(f1))), need.rest(bs, b, Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(f1)), fewer), need), prev, Rf.Runs(x, n, Dg.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), h),
        put.here(n, x, h, a, z, bs, fine, ready, need.less(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))), 1n+By.len(bs), need.byte(By.len(bs), Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(f1)), fewer), need), w, st1, w4, w5, w6, b))
    case None{}:
      +no = {(%eo : {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, _, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}; eb) : {Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}}
      Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), None{}, no) : Dn.Out(x, z, st1, bs, _, r0); (Ss.Here.state(h), t))}}

def byte.goal(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w5: Nt.Wd, +w6: Nt.Wd, +h: Ss.Here, +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>},
  +good1: Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +fewer: Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), +holds: Ss.Here.holds(h, Re.Tree.of(f1), w6), prev: Prev(x, a, z, st1, n), +r0: Nt.Res, g: Dy.Goes(x, h, a, Nt.Byte.words(By.len(bs)), n, Dg.Put.code(), Seven(w, a, By.len(bs), st1, w4, w5, w6), f0, r0)) -> Dn.Goal(x, z, st1, bs, v, n, r0):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, lt.far(n, 1n+Ds.Byte.steps(x), Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt, L.lin([Ss.Far(x)], L.P{L.C{Nu.n129()}, L.V{0n}}, L.P{L.C{Nu.n255()}, L.P{L.C{Nu.n64()}, L.V{0n}}}, Nil{}, Unit{}, {==})))}
    case Inr{Tuple{+m, Tuple{+keeps, t}}}:
      then.goal(Ds.Val.byte(f0), x, fine, n, a, z, st1, bs, v, w, w4, f0, f1, w5, w6, Ds.Here.with(h, m), ready.with(x, h, m, a, z, bs, keeps, ready), need, {==}, eb, good1, less, fewer, holds.with(h, m, a, Nt.Byte.words(By.len(bs)), Re.Tree.of(f1), w6, keeps, holds), prev, r0, t)

# the two fields f0 and f1 of Con
def rest.goal(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w5: Nt.Wd, +h: Ss.Here, +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}, +field0: Dp.Field(f0, v), +field1: Dp.Field(f1, v), +one: Ss.Here.holds(h, Re.Tree.of(f0), w5),
  prev: Prev(x, a, z, st1, n), s: Loads(x, n, 1n, Dy.Byte.ins(Dg.Put.code()), Six(w, a, By.len(bs), st1, w4, w5), h, f1)) -> Dn.Goal(x, z, st1, bs, v, n, Rf.Runs(x, n, Rest.code(), Six(w, a, By.len(bs), st1, w4, w5), h)):
  match s:
    case Tuple{+w6, Tuple{e, +two}}:
      %Equal.sym(Nt.Res, Rf.Runs(x, n, Rest.code(), Six(w, a, By.len(bs), st1, w4, w5), h), Rf.Runs(x, n, Dy.Byte.ins(Dg.Put.code()), Seven(w, a, By.len(bs), st1, w4, w5, w6), h), e) : Dn.Goal(x, z, st1, bs, v, n, _)
      +good0 = L.fst(Ss.T(Fl.Val.is_term(f0) && Re.Val.is_good(f0, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f0), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f0)), Gc.Tree.words(Re.Tree.of(v)))), field0)
      +good1 = L.fst(Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v)))), field1)
      +bounds = L.snd(Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v)))), field1)
      +live = L.fst(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)
      +frame = L.fst(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs), L.snd(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready))
      byte.goal(x, fine, n, a, z, st1, bs, v, w, w4, f0, f1, w5, w6, h, ready, need, eb, good1, L.fst(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), bounds), L.snd(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), bounds), two, prev,
        Rf.Runs(x, n, Dy.Byte.ins(Dg.Put.code()), Seven(w, a, By.len(bs), st1, w4, w5, w6), h),
        Dy.goes(x, fine, h, live, Dl.frame.spare(x, h, a, z, frame), f0, Sg.and.l(Fl.Val.is_term(f0), Re.Val.is_good(f0, Re.Place.value{}), good0), Sg.and.r(Fl.Val.is_term(f0), Re.Val.is_good(f0, Re.Place.value{}), good0), a, Nt.Byte.words(By.len(bs)), Ds.past.apart(h, a, Nt.Byte.words(By.len(bs)), Dl.frame.past(x, h, a, z, frame)),
          n, Dg.Put.code(), Seven(w, a, By.len(bs), st1, w4, w5, w6), w5, one, Rk.exp.loc(h, 5n, Seven(w, a, By.len(bs), st1, w4, w5, w6), w5, {==}), Sv.tree.word(Re.Tree.of(f0), h, w5, Sp.tree.value(f0), one)))

def first.goal(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +h: Ss.Here, +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}, +field0: Dp.Field(f0, v), +field1: Dp.Field(f1, v), +opn: Co.Opened(h, Dr.Val.read(v), w4),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(Dr.Val.read(v))), Pg.Program.name.con())), +at1: {Fl.Val.at(Sm.Val.fields(Dr.Val.read(v)), 1n) == Some{f1} : Maybe<&2, Fl.Val>}, prev: Prev(x, a, z, st1, n), s: Loads(x, n, 0n, Rest.code(), Dz.Args(w, a, By.len(bs), st1, w4), h, f0)) -> Dn.Goal(x, z, st1, bs, v, n, Rf.Runs(x, n, Con.code(), Dz.Args(w, a, By.len(bs), st1, w4), h)):
  match s:
    case Tuple{+w5, Tuple{e, +one}}:
      %Equal.sym(Nt.Res, Rf.Runs(x, n, Con.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), Rf.Runs(x, n, Rest.code(), Six(w, a, By.len(bs), st1, w4, w5), h), e) : Dn.Goal(x, z, st1, bs, v, n, _)
      +live = L.fst(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)
      rest.goal(x, fine, n, a, z, st1, bs, v, w, w4, f0, f1, w5, h, ready, need, eb, field0, field1, one, prev,
        loads.of(x, n, 1n, Dy.Byte.ins(Dg.Put.code()), Six(w, a, By.len(bs), st1, w4, w5), h, f1, Co.open.field(Dr.Val.read(v), 1n, x, fine, h, live, Six(w, a, By.len(bs), st1, w4, w5), Rt.L(4n), Pg.Program.name.con(), f1, w4, Rk.exp.loc(h, 4n, Six(w, a, By.len(bs), st1, w4, w5), w4, {==}), label, at1, {==}, opn)))

# the fields of a list are fields of v
def fields.at(+v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +known: {Dp.Is.known(k) == True{} : Bool}) -> Gc.And(Dp.Field(f0, v), Dp.Field(f1, v)):
  +h = {(%ec : Dp.Read.fields(_, v); Dp.read.fields(v, good)) : Dp.Fields.of(Dp.Is.known(k), Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}, v)}
  (%known : Dp.Fields.of(_, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}, v); h)

def con.known(+k: List<&2, Word(8n)>, +ek: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}) -> {Dp.Is.known(k) == True{} : Bool}:
  %Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.con()), True{}, ek) : {Bool.or(_, Sd.Name.is_eq(k, Sn.Session.name.do())) == True{} : Bool}
  {==}

def con.goal(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +opn: Co.Opened(h, Dr.Val.read(v), w4), prev: Prev(x, a, z, st1, n)) -> Dn.Goal(x, z, st1, bs, v, n, Rf.Runs(x, n, Read.code(), Dz.Args(w, a, By.len(bs), st1, w4), h)):
  +u = Dr.Val.read(v)
  +exact = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Co.Is.exact(_, Pg.Program.name.con(), 2n) == True{} : Bool}; Dc.two.exact(k, Pg.Program.name.con(), f0, f1, ek)) : {Co.Is.exact(Fl.Val.view(u), Pg.Program.name.con(), 2n) == True{} : Bool}}
  +label = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : Ss.T(Nt.Label.is(Sv.View.label(_), Pg.Program.name.con())); ek) : Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), Pg.Program.name.con()))}
  +at0 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 0n) == Some{f0} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u), 0n) == Some{f0} : Maybe<&2, Fl.Val>}}
  +at1 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 1n) == Some{f1} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u), 1n) == Some{f1} : Maybe<&2, Fl.Val>}}
  +eb = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)), Dr.bytes.read(v),
    (%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Dr.List.of(_) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}; Dc.con.bytes(k, f0, f1, ek)))
  +both = fields.at(v, Sg.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), k, f0, f1, ec, con.known(k, ek))
  +live = L.fst(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)
  %Equal.sym(Nt.Res, Rf.Runs(x, n, Read.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), Rf.Runs(x, n, Con.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(x, n, True{}, Pg.Program.name.con(), 2n, Con.code(), Last.code(), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, exact)) : Dn.Goal(x, z, st1, bs, v, n, _)
  first.goal(x, fine, n, a, z, st1, bs, v, w, w4, f0, f1, h, ready, need, eb, L.fst(Dp.Field(f0, v), Dp.Field(f1, v), both), L.snd(Dp.Field(f0, v), Dp.Field(f1, v), both), opn, label, at1, prev,
    loads.of(x, n, 0n, Rest.code(), Dz.Args(w, a, By.len(bs), st1, w4), h, f0, Co.open.field(u, 0n, x, fine, h, live, Dz.Args(w, a, By.len(bs), st1, w4), Rt.L(4n), Pg.Program.name.con(), f0, w4, Rk.exp.loc(h, 4n, Dz.Args(w, a, By.len(bs), st1, w4), w4, {==}), label, at0, {==}, opn)))

# the end of the list
def nil.goal(+x: Ss.Fix, +n: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +eb: {Fs.Val.bytes(v) == Some{Nil{}} : Maybe<&2, List<&2, Word(8n)>>}, +r0: Nt.Res, s: Hp.Ex(Ss.Here, k => Gc.And({r0 == Nt.Res.ret{st1, Ss.Here.state(k)} : Nt.Res}, Gc.And({Nt.State.read(Ss.Here.state(k)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}, Gc.And(Ss.Here.live(x, k), Dl.Here.next(k, z)))))) -> Dn.Goal(x, z, st1, bs, v, n, r0):
  match s:
    case Tuple{+k, Tuple{e, Tuple{read, rest}}}:
      Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Some{Nil{}}, eb) : Dn.Out(x, z, st1, bs, _, r0);
        (k, (e, ((%Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), bs, Nil{}), bs, K.app.nil(Word(8n), bs)) : {Nt.State.read(Ss.Here.state(k)) == Some{_} : Maybe<&2, List<&2, Word(8n)>>}; read), rest))))}}

def read.goal(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +opn: Co.Opened(h, Dr.Val.read(v), w4), prev: Prev(x, a, z, st1, n), c: Dc.List.case(Dr.Read(v))) -> Dn.Goal(x, z, st1, bs, v, n, Rf.Runs(x, n, Read.code(), Dz.Args(w, a, By.len(bs), st1, w4), h)):
  match c:
    case Inl{Tuple{+k, Tuple{+f0, Tuple{+f1, Tuple{+ec, ek}}}}}:
      con.goal(x, fine, n, a, z, st1, bs, v, w, w4, k, f0, f1, ec, ek, good, h, ready, need, opn, prev)
    case Inr{Tuple{+no, Inl{Tuple{+yes, eb}}}}:
      +u = Dr.Val.read(v)
      %Equal.sym(Nt.Res, Rf.Runs(x, n, Read.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), Rf.Runs(x, n, Last.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(x, n, False{}, Pg.Program.name.con(), 2n, Con.code(), Last.code(), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, no)) : Dn.Goal(x, z, st1, bs, v, n, _)
      %Equal.sym(Nt.Res, Rf.Runs(x, n, Last.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), Rf.Runs(x, n, Dz.Nil.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(x, n, True{}, Pg.Program.name.nil(), 0n, Dz.Nil.code(), Sl.Ins.stuck(), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, yes)) : Dn.Goal(x, z, st1, bs, v, n, _)
      nil.goal(x, n, z, st1, bs, v, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), Some{Nil{}}, Dr.bytes.read(v), eb), Rf.Runs(x, n, Dz.Nil.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), nil.here(n, x, h, a, z, bs, fine, ready, w, st1, w4))
    case Inr{Tuple{+no, Inr{Tuple{+not, eb}}}}:
      +u = Dr.Val.read(v)
      %Equal.sym(Nt.Res, Rf.Runs(x, n, Read.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), Rf.Runs(x, n, Last.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(x, n, False{}, Pg.Program.name.con(), 2n, Con.code(), Last.code(), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, no)) : Dn.Goal(x, z, st1, bs, v, n, _)
      %Equal.sym(Nt.Res, Rf.Runs(x, n, Last.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), Rf.Runs(x, n, Sl.Ins.stuck(), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(x, n, False{}, Pg.Program.name.nil(), 0n, Dz.Nil.code(), Sl.Ins.stuck(), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, not)) : Dn.Goal(x, z, st1, bs, v, n, _)
      Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), None{}, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), None{}, Dr.bytes.read(v), eb)) : Dn.Out(x, z, st1, bs, _, Rf.Runs(x, n, Sl.Ins.stuck(), Dz.Args(w, a, By.len(bs), st1, w4), h)); (Ss.Here.state(h), St.stuck.run(n, Dz.Args(w, a, By.len(bs), st1, w4), h, Ss.Fix.fs(x))))}}

def open.goal(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), prev: Prev(x, a, z, st1, n), +r0: Nt.Res,
  g: Co.Goes(x, h, a, Nt.Byte.words(By.len(bs)), n, Read.code(), P.Next(w, a, By.len(bs), st1), Dr.Val.read(v), r0)) -> Dn.Goal(x, z, st1, bs, v, n, r0):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, lt.far(n, 1n+Ss.Helper.steps(x), Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt, L.lin([Ss.Far(x)], L.P{L.C{Nu.n65()}, L.V{0n}}, L.P{L.C{Nu.n255()}, L.P{L.C{Nu.n64()}, L.V{0n}}}, Nil{}, Unit{}, {==})))}
    case Inr{Tuple{+m, Tuple{+w4, Tuple{e, Tuple{+keeps, opn}}}}}:
      %Equal.sym(Nt.Res, r0, Rf.Runs(x, n, Read.code(), Dz.Args(w, a, By.len(bs), st1, w4), Ds.Here.with(h, m)), e) : Dn.Goal(x, z, st1, bs, v, n, _)
      read.goal(x, fine, n, a, z, st1, bs, v, w, w4, good, Ds.Here.with(h, m), ready.with(x, h, m, a, z, bs, keeps, ready), need, opn, prev, Dc.list.case(Dr.Read(v), Dc.read.good(v, Sg.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good))))

# LEMMA: one round
def round(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, prev: Prev(x, a, z, st1, n), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +bs: List<&2, Word(8n)>, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))))) -> Dn.Goal(x, z, st1, bs, v, n, Ss.Helper.run(x, n, Rt.Rt.output(), P.Next(w, a, By.len(bs), st1), h)):
  +live = L.fst(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)
  +frame = L.fst(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs), L.snd(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready))
  %Equal.sym(Nt.Res, Ss.Helper.run(x, n, Rt.Rt.output(), P.Next(w, a, By.len(bs), st1), h), Rf.Runs(x, n, Out.code(), P.Next(w, a, By.len(bs), st1), h), out.run(x, n, h, w, a, By.len(bs), st1)) : Dn.Goal(x, z, st1, bs, v, n, _)
  open.goal(x, fine, n, a, z, st1, bs, v, w, good, h, ready, need, prev, Rf.Runs(x, n, Out.code(), P.Next(w, a, By.len(bs), st1), h),
    Co.open.run(x, fine, h, live, Dl.frame.spare(x, h, a, z, frame), v, Sg.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), Sg.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), w, holds, a, Nt.Byte.words(By.len(bs)), Ds.past.apart(h, a, Nt.Byte.words(By.len(bs)), Dl.frame.past(x, h, a, z, frame)),
      n, Rt.L(0n), Read.code(), P.Next(w, a, By.len(bs), st1), Rk.exp.loc(h, 0n, P.Next(w, a, By.len(bs), st1), w, {==})))

def loop(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd) -> Loop(x, a, z, st1, n):
  match n:
    case 0n:
      +h => +v => +w => +bs => +good => +holds => +ready => +need => round(x, fine, 0n, a, z, st1, Unit{}, h, v, w, bs, good, holds, ready, need)
    case 1n+(+p):
      +h => +v => +w => +bs => +good => +holds => +ready => +need => round(x, fine, 1n+p, a, z, st1, loop(p, x, fine, a, z, st1), h, v, w, bs, good, holds, ready, need)

def Dn.output(x, fine, a, z, st1, h, ready, v, good, w, holds, need, n):
  loop(n, x, fine, a, z, st1)(h, v, w, Nil{}, good, holds, ready, need)

# done_loop.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ./sim_spec.bend as SsQ
import ./rt_fields.bend as RfQ
import ../done_loop.bend as Me9
import ../../../Runtime/impl.bend as Rt
import ../sim_spec.bend as Ss
import ../done_put.bend as P
import ../rt_kit.bend as Rk
import ../../../Native/impl.bend as Nt
import ./last.bend as Ls
import ./own_ctor_open.bend as CoN
import ./sim_test.bend as StQ
import ./rt_kit.bend as RkQ
import ../../../Flow/impl.bend as Fl
import ../ctor_open.bend as Co
import ../../impl.bend as Sl
import ../sim_run.bend as Sr
import ../../../../Program/impl.bend as Pg
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../rel.bend as Re
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ./sim_arm.bend as SmQ
import ./own_done_spec.bend as DsN
import ./own_done_goal.bend as DnN
import ./own_done_later.bend as DlN
import ../turn_bytes.bend as By
import ../done_spec.bend as Ds
import ./own_done_grow.bend as DgN
import ../done_grow.bend as Dg
import ./own_done_slot.bend as DzN
import ../done_slot.bend as Dz
import ../../../../Shared/proofs/kit.bend as K
import ../done_bytes.bend as Db
import ../../../Flow/spec.bend as Fs
import ./own_done_put.bend as PN
import ./own_done_byte.bend as DyN
import ../../../Runtime/proofs/gc_lin.bend as L
import ../done_later.bend as Dl
import ../../../../Shared/proofs/nums.bend as Nu
import ./sim_val.bend as SvQ
import ../done_byte.bend as Dy
import ../sim_good.bend as Sg
import ../done_parts.bend as Dp
import ../sim_pt.bend as Sp
import ./last_read.bend as Lr
import ../sim_val.bend as Sv
import ../sim_arm.bend as Sm
import ../done_read.bend as Dr
import ../done_cases.bend as Dc
import ../../../../Shared/shared.bend as Sd

def out.run(+own9: Ls.Lane(), +x: Ss.Fix, +n: Nat, +h: Ss.Here, +w: Nt.Wd, +a: Nat, +c: Nat, +st1: Nt.Wd) -> {SsQ.Helper.run(Ls.own(own9), x, n, Rt.Rt.output(), P.Next(w, a, c, st1), h) == RfQ.Runs(Ls.own(own9), x, n, Me9.Out.code(), P.Next(w, a, c, st1), h) : Nt.Res}:
  Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.output()}, 4n, Me9.Out.code(), P.Next(w, a, c, st1), SsQ.Here.state(Ls.own(own9), h), Ss.Fix.fs(x), Me9.out.found(x), {==})

def step.if(+own9: Ls.Lane(), +x: Ss.Fix, +n: Nat, +b: Bool, +k: List<&2, Word(8n)>, +c: Nat, +i: Nt.Ins, +j: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +u: Fl.Val, +w4: Nt.Wd, get: {Nt.Wds.get(ls, 4n) == Some{w4} : Maybe<&2, Nt.Wd>}, +nn: {Sl.Tree.named(k) == Sl.Tree.none{} : Sl.Tree}, opn: CoN.Opened(Ls.deep(own9), h, u, w4), e: {Co.Is.exact(Fl.Val.view(u), k, c) == b : Bool}) ->
  {RfQ.Runs(Ls.own(own9), x, n, Rt.If.ctor(k, c, Rt.L(4n), i, j), ls, h) == RfQ.Runs(Ls.own(own9), x, n, Sr.Pick(b, i, j), ls, h) : Nt.Res}:
  StQ.run.one(Ls.own(own9), n, b, Nt.Test.exact{k, c}, Rt.L(4n), i, j, ls, h, Ss.Fix.fs(x), w4, RkQ.exp.loc(Ls.own(own9), h, 4n, ls, w4, get), (%e : {Nt.Test.run(Nt.Test.exact{k, c}, w4, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; CoN.open.exact(Ls.deep(own9), u, h, w4, k, c, nn, opn)))

def Loads(+own9: Ls.Lane(), +x: Ss.Fix, +n: Nat, +i: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +f: Fl.Val) -> Data:
  Hp.Ex(Nt.Wd, w5 => Gc.And({RfQ.Runs(Ls.own(own9), x, n, Nt.Ins.let{Nt.Exp.field{Pg.Program.name.con(), Rt.L(4n), i}, d}, ls, h) == RfQ.Runs(Ls.own(own9), x, n, d, Nt.Wds.snoc(ls, w5), h) : Nt.Res}, SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(f), w5)))

def loads.of(+own9: Ls.Lane(), +x: Ss.Fix, +n: Nat, +i: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +f: Fl.Val, s: SmQ.Field(Ls.own(own9), h, ls, Rt.L(4n), Pg.Program.name.con(), i, f)) -> Loads(own9, x, n, i, d, ls, h, f):
  match s:
    case Tuple{+w5, Tuple{e, holds}}:
      (w5, (Sr.run.let(n, Nt.Exp.field{Pg.Program.name.con(), Rt.L(4n), i}, d, ls, SsQ.Here.state(Ls.own(own9), h), Ss.Fix.fs(x), w5, e), holds))

def ready.with(+own9: Ls.Lane(), +x: Ss.Fix, +h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +z: Maybe<&2, Gc.Tree>, +bs: List<&2, Word(8n)>, +keeps: DsN.Here.keeps(Ls.deep(own9), h, m, a, Nt.Byte.words(By.len(bs))), ready: DnN.Ready(own9, x, h, a, z, bs)) -> DnN.Ready(own9, x, Ds.Here.with(h, m), a, z, bs):
  match ready:
    case Tuple{live, Tuple{frame, bytes}}:
      (DlN.live.with(own9, x, h, m, a, Nt.Byte.words(By.len(bs)), keeps, live), (DlN.later.frame(own9, x, h, Ds.Here.with(h, m), a, z, DlN.later.same(own9, h, m, a, Nt.Byte.words(By.len(bs)), keeps), frame), DlN.bytes.with(own9, h, m, a, bs, keeps, bytes)))

def holds.with(+own9: Ls.Lane(), +h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat, +t: Gc.Tree, +w: Nt.Wd, keeps: DsN.Here.keeps(Ls.deep(own9), h, m, a, k), +holds: SsQ.Here.holds(Ls.own(own9), h, t, w)) -> SsQ.Here.holds(Ls.own(own9), Ds.Here.with(h, m), t, w):
  DlN.later.holds(own9, h, Ds.Here.with(h, m), t, w, DlN.later.same(own9, h, m, a, k, keeps), holds)

def put.here(+own9: Ls.Lane(), +n: Nat, x: Ss.Fix, h: Ss.Here, +a: Nat, +z: Maybe<&2, Gc.Tree>, +bs: List<&2, Word(8n)>, fine: SsQ.Fix.fine(Ls.own(own9), x), ready: DnN.Ready(own9, x, h, a, z, bs), need: Ls.Need(x, a, 1n+By.len(bs)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) ->
  DgN.Puts(own9, x, h, a, bs, b, n, w6, st1, RfQ.Runs(Ls.own(own9), x, n, Dg.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), h)):
  match x h fine ready:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+layout, _} Tuple{+live, Tuple{Tuple{_, Tuple{_, Tuple{+free, _}}}, Tuple{+ws, bound}}}:
      DgN.put.goes(own9, n, y, layout, q, max, st, ps, m, r, g, new, old, Ls.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), Ls.live.flats(own9, y, q, max, st, ps, m, r, g, new, old, live), a, free, bs, ws, bound, need, w, st1, w4, w5, w6, b)

def nil.here(+own9: Ls.Lane(), +n: Nat, x: Ss.Fix, h: Ss.Here, +a: Nat, +z: Maybe<&2, Gc.Tree>, +bs: List<&2, Word(8n)>, fine: SsQ.Fix.fine(Ls.own(own9), x), ready: DnN.Ready(own9, x, h, a, z, bs), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd) ->
  Hp.Ex(Ss.Here, k => Gc.And({RfQ.Runs(Ls.own(own9), x, n, Dz.Nil.code(), Dz.Args(w, a, By.len(bs), st1, w4), h) == Nt.Res.ret{st1, SsQ.Here.state(Ls.own(own9), k)} : Nt.Res}, Gc.And({Nt.State.read(SsQ.Here.state(Ls.own(own9), k)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}, Gc.And(Ls.Here.live(own9, x, k), DlN.Here.next(own9, k, z))))):
  match x h fine ready:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+layout, _} Tuple{+live, Tuple{Tuple{_, Tuple{_, Tuple{+free, next}}}, Tuple{+ws, bound}}}:
      DzN.nil.goes(own9, n, y, layout, q, max, st, ps, m, r, g, new, old, Ls.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), Ls.live.flats(own9, y, q, max, st, ps, m, r, g, new, old, live), a, free, bs, ws, bound, z, next, w, st1, w4)

def out.up(+own9: Ls.Lane(), o: Maybe<&2, List<&2, Word(8n)>>, +x: Ss.Fix, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +b: Word(8n), +r0: Nt.Res, h: DnN.Out(own9, x, z, st1, Db.snoc(bs, b), o, r0)) -> DnN.Out(own9, x, z, st1, bs, Pg.Program.unbytes.con(True{}, Some{b}, o), r0):
  match o h:
    case Some{+cs} Tuple{+k, Tuple{e, Tuple{read, rest}}}:
      (k, (e, ((%K.app.assoc(Word(8n), bs, [b], cs) : {Nt.State.read(SsQ.Here.state(Ls.own(own9), k)) == Some{_} : Maybe<&2, List<&2, Word(8n)>>}; read), rest)))
    case None{} h0:
      h0

def goal.up(+own9: Ls.Lane(), +x: Ss.Fix, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +b: Word(8n), +v: Fl.Val, +f1: Fl.Val, +p: Nat, +r0: Nt.Res, +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>},
  h: DnN.Goal(own9, x, z, st1, Db.snoc(bs, b), f1, p, r0)) -> DnN.Goal(own9, x, z, st1, bs, v, 1n+p, r0):
  match h:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Me9.lt.next(p, Ds.Val.size(f1), Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt, less))}
    case Inr{Inl{full}}:
      Inr{Inl{full}}
    case Inr{Inr{out}}:
      Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)), eb) : DnN.Out(own9, x, z, st1, bs, _, r0); out.up(own9, Fs.Val.bytes(f1), x, z, st1, bs, b, r0, out))}}

def Loop(+own9: Ls.Lane(), +x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +n: Nat) -> Type:
  @+h: Ss.Here -> @+v: Fl.Val -> @+w: Nt.Wd -> @+bs: List<&2, Word(8n)> -> @+good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})) -> @+holds: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(v), w) -> @+ready: DnN.Ready(own9, x, h, a, z, bs) -> @+need: Ls.Need(x, a, Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))) ->
    DnN.Goal(own9, x, z, st1, bs, v, n, SsQ.Helper.run(Ls.own(own9), x, n, Rt.Rt.output(), P.Next(w, a, By.len(bs), st1), h))

def Prev(+own9: Ls.Lane(), +x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+(+p):
      Loop(own9, x, a, z, st1, p)

def round.goal(+own9: Ls.Lane(), n: Nat, +x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +b: Word(8n), +v: Fl.Val, +f1: Fl.Val, +w6: Nt.Wd, +k: Ss.Here, +good1: Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), +holds: SsQ.Here.holds(Ls.own(own9), k, Re.Tree.of(f1), w6), +ready: DnN.Ready(own9, x, k, a, z, Db.snoc(bs, b)),
  +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}, +need: Ls.Need(x, a, Nat.add(By.len(Db.snoc(bs, b)), Gc.Tree.words(Re.Tree.of(f1)))), prev: Prev(own9, x, a, z, st1, n)) ->
  DnN.Goal(own9, x, z, st1, bs, v, n, PN.Round(own9, x, n, P.Next(w6, a, 1n+By.len(bs), st1), k)):
  match n:
    case 0n:
      Inl{({==}, Me9.lt.grow(0n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), {==}))}
    case 1n+(+p):
      goal.up(own9, x, z, st1, bs, b, v, f1, p, SsQ.Helper.run(Ls.own(own9), x, p, Rt.Rt.output(), P.Next(w6, a, 1n+By.len(bs), st1), k), less, eb,
        (%Db.snoc.len(bs, b) : DnN.Goal(own9, x, z, st1, Db.snoc(bs, b), f1, p, SsQ.Helper.run(Ls.own(own9), x, p, Rt.Rt.output(), P.Next(w6, a, _, st1), k)); prev(k, f1, w6, Db.snoc(bs, b), good1, holds, ready, need)))

def puts.goal(+own9: Ls.Lane(), +n: Nat, +x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +b: Word(8n), +v: Fl.Val, +f1: Fl.Val, +w6: Nt.Wd, +h: Ss.Here, +good1: Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), +holds: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(f1), w6), +frame: DlN.Frame(own9, x, h, a, z),
  +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}, +need: Ls.Need(x, a, Nat.add(By.len(Db.snoc(bs, b)), Gc.Tree.words(Re.Tree.of(f1)))), prev: Prev(own9, x, a, z, st1, n), +r0: Nt.Res, p: DgN.Puts(own9, x, h, a, bs, b, n, w6, st1, r0)) ->
  DnN.Goal(own9, x, z, st1, bs, v, n, r0):
  match p:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Me9.lt.grow(n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt))}
    case Inr{Inl{full}}:
      Inr{Inl{full}}
    case Inr{Inr{Tuple{+k, Tuple{e, Tuple{live, Tuple{+later, bytes}}}}}}:
      %Equal.sym(Nt.Res, r0, PN.Round(own9, x, n, P.Next(w6, a, 1n+By.len(bs), st1), k), e) : DnN.Goal(own9, x, z, st1, bs, v, n, _)
      round.goal(own9, n, x, a, z, st1, bs, b, v, f1, w6, k, good1, DlN.later.holds(own9, h, k, Re.Tree.of(f1), w6, later, holds), (live, (DlN.later.frame(own9, x, h, k, a, z, later, frame), bytes)), less, eb, need, prev)

def then.goal(+own9: Ls.Lane(), o: Maybe<&2, Word(8n)>, +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w5: Nt.Wd, +w6: Nt.Wd, +h: Ss.Here, +ready: DnN.Ready(own9, x, h, a, z, bs), +need: Ls.Need(x, a, Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +eo: {Ds.Val.byte(f0) == o : Maybe<&2, Word(8n)>}, +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>},
  +good1: Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +fewer: Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), +holds: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(f1), w6), prev: Prev(own9, x, a, z, st1, n), +r0: Nt.Res, t: DyN.Then(Ls.deep(own9), o, x, n, Dg.Put.code(), Me9.Seven(w, a, By.len(bs), st1, w4, w5, w6), h, r0)) -> DnN.Goal(own9, x, z, st1, bs, v, n, r0):
  match o:
    case Some{+b}:
      %Equal.sym(Nt.Res, r0, RfQ.Runs(Ls.own(own9), x, n, Dg.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), h), t) : DnN.Goal(own9, x, z, st1, bs, v, n, _)
      puts.goal(own9, n, x, a, z, st1, bs, b, v, f1, w6, h, good1, holds, L.fst(DlN.Frame(own9, x, h, a, z), Dl.Here.bytes(h, a, bs), L.snd(Ls.Here.live(own9, x, h), Gc.And(DlN.Frame(own9, x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)), less,
        (%eo : {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, _, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}; eb),
        Ls.need.less(x, a, Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))), Nat.add(By.len(Db.snoc(bs, b)), Gc.Tree.words(Re.Tree.of(f1))), Me9.need.rest(bs, b, Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(f1)), fewer), need), prev, RfQ.Runs(Ls.own(own9), x, n, Dg.Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), h),
        put.here(own9, n, x, h, a, z, bs, fine, ready, Ls.need.less(x, a, Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))), 1n+By.len(bs), Me9.need.byte(By.len(bs), Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(f1)), fewer), need), w, st1, w4, w5, w6, b))
    case None{}:
      +no = {(%eo : {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, _, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}; eb) : {Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}}
      Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), None{}, no) : DnN.Out(own9, x, z, st1, bs, _, r0); (SsQ.Here.state(Ls.own(own9), h), t))}}

def byte.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w5: Nt.Wd, +w6: Nt.Wd, +h: Ss.Here, +ready: DnN.Ready(own9, x, h, a, z, bs), +need: Ls.Need(x, a, Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>},
  +good1: Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), +less: Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), +fewer: Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), +holds: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(f1), w6), prev: Prev(own9, x, a, z, st1, n), +r0: Nt.Res, g: DyN.Goes(Ls.deep(own9), x, h, a, Nt.Byte.words(By.len(bs)), n, Dg.Put.code(), Me9.Seven(w, a, By.len(bs), st1, w4, w5, w6), f0, r0)) -> DnN.Goal(own9, x, z, st1, bs, v, n, r0):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Me9.lt.far(n, 1n+Ds.Byte.steps(x), Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt, L.lin([Ss.Far(x)], L.P{L.C{Nu.n129()}, L.V{0n}}, L.P{L.C{Nu.n255()}, L.P{L.C{Nu.n64()}, L.V{0n}}}, Nil{}, Unit{}, {==})))}
    case Inr{Tuple{+m, Tuple{+keeps, t}}}:
      then.goal(own9, Ds.Val.byte(f0), x, fine, n, a, z, st1, bs, v, w, w4, f0, f1, w5, w6, Ds.Here.with(h, m), ready.with(own9, x, h, m, a, z, bs, keeps, ready), need, {==}, eb, good1, less, fewer, holds.with(own9, h, m, a, Nt.Byte.words(By.len(bs)), Re.Tree.of(f1), w6, keeps, holds), prev, r0, t)

def rest.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w5: Nt.Wd, +h: Ss.Here, +ready: DnN.Ready(own9, x, h, a, z, bs), +need: Ls.Need(x, a, Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}, +field0: Dp.Field(f0, v), +field1: Dp.Field(f1, v), +one: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(f0), w5),
  prev: Prev(own9, x, a, z, st1, n), s: Loads(own9, x, n, 1n, Dy.Byte.ins(Dg.Put.code()), Me9.Six(w, a, By.len(bs), st1, w4, w5), h, f1)) -> DnN.Goal(own9, x, z, st1, bs, v, n, RfQ.Runs(Ls.own(own9), x, n, Me9.Rest.code(), Me9.Six(w, a, By.len(bs), st1, w4, w5), h)):
  match s:
    case Tuple{+w6, Tuple{e, +two}}:
      %Equal.sym(Nt.Res, RfQ.Runs(Ls.own(own9), x, n, Me9.Rest.code(), Me9.Six(w, a, By.len(bs), st1, w4, w5), h), RfQ.Runs(Ls.own(own9), x, n, Dy.Byte.ins(Dg.Put.code()), Me9.Seven(w, a, By.len(bs), st1, w4, w5, w6), h), e) : DnN.Goal(own9, x, z, st1, bs, v, n, _)
      +good0 = L.fst(Ss.T(Fl.Val.is_term(f0) && Re.Val.is_good(f0, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f0), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f0)), Gc.Tree.words(Re.Tree.of(v)))), field0)
      +good1 = L.fst(Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v)))), field1)
      +bounds = L.snd(Ss.T(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v)))), field1)
      +live = L.fst(Ls.Here.live(own9, x, h), Gc.And(DlN.Frame(own9, x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)
      +frame = L.fst(DlN.Frame(own9, x, h, a, z), Dl.Here.bytes(h, a, bs), L.snd(Ls.Here.live(own9, x, h), Gc.And(DlN.Frame(own9, x, h, a, z), Dl.Here.bytes(h, a, bs)), ready))
      byte.goal(own9, x, fine, n, a, z, st1, bs, v, w, w4, f0, f1, w5, w6, h, ready, need, eb, good1, L.fst(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), bounds), L.snd(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), bounds), two, prev,
        RfQ.Runs(Ls.own(own9), x, n, Dy.Byte.ins(Dg.Put.code()), Me9.Seven(w, a, By.len(bs), st1, w4, w5, w6), h),
        Lr.byte.goes(own9, x, fine, h, live, DlN.frame.spare(own9, x, h, a, z, frame), f0, Sg.and.l(Fl.Val.is_term(f0), Re.Val.is_good(f0, Re.Place.value{}), good0), Sg.and.r(Fl.Val.is_term(f0), Re.Val.is_good(f0, Re.Place.value{}), good0), a, Nt.Byte.words(By.len(bs)), Ds.past.apart(h, a, Nt.Byte.words(By.len(bs)), DlN.frame.past(own9, x, h, a, z, frame)),
          n, Dg.Put.code(), Me9.Seven(w, a, By.len(bs), st1, w4, w5, w6), w5, one, RkQ.exp.loc(Ls.own(own9), h, 5n, Me9.Seven(w, a, By.len(bs), st1, w4, w5, w6), w5, {==}), SvQ.tree.word(Ls.own(own9), Re.Tree.of(f0), h, w5, Sp.tree.value(f0), one)))

def first.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +h: Ss.Here, +ready: DnN.Ready(own9, x, h, a, z, bs), +need: Ls.Need(x, a, Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +eb: {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}, +field0: Dp.Field(f0, v), +field1: Dp.Field(f1, v), +opn: CoN.Opened(Ls.deep(own9), h, Dr.Val.read(v), w4),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(Dr.Val.read(v))), Pg.Program.name.con())), +at1: {Fl.Val.at(Sm.Val.fields(Dr.Val.read(v)), 1n) == Some{f1} : Maybe<&2, Fl.Val>}, prev: Prev(own9, x, a, z, st1, n), s: Loads(own9, x, n, 0n, Me9.Rest.code(), Dz.Args(w, a, By.len(bs), st1, w4), h, f0)) -> DnN.Goal(own9, x, z, st1, bs, v, n, RfQ.Runs(Ls.own(own9), x, n, Me9.Con.code(), Dz.Args(w, a, By.len(bs), st1, w4), h)):
  match s:
    case Tuple{+w5, Tuple{e, +one}}:
      %Equal.sym(Nt.Res, RfQ.Runs(Ls.own(own9), x, n, Me9.Con.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), RfQ.Runs(Ls.own(own9), x, n, Me9.Rest.code(), Me9.Six(w, a, By.len(bs), st1, w4, w5), h), e) : DnN.Goal(own9, x, z, st1, bs, v, n, _)
      +live = L.fst(Ls.Here.live(own9, x, h), Gc.And(DlN.Frame(own9, x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)
      rest.goal(own9, x, fine, n, a, z, st1, bs, v, w, w4, f0, f1, w5, h, ready, need, eb, field0, field1, one, prev,
        loads.of(own9, x, n, 1n, Dy.Byte.ins(Dg.Put.code()), Me9.Six(w, a, By.len(bs), st1, w4, w5), h, f1, Lr.open.field(own9, Dr.Val.read(v), 1n, x, fine, h, live, Me9.Six(w, a, By.len(bs), st1, w4, w5), Rt.L(4n), Pg.Program.name.con(), f1, w4, RkQ.exp.loc(Ls.own(own9), h, 4n, Me9.Six(w, a, By.len(bs), st1, w4, w5), w4, {==}), label, at1, {==}, opn)))

def con.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +ready: DnN.Ready(own9, x, h, a, z, bs), +need: Ls.Need(x, a, Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +opn: CoN.Opened(Ls.deep(own9), h, Dr.Val.read(v), w4), prev: Prev(own9, x, a, z, st1, n)) -> DnN.Goal(own9, x, z, st1, bs, v, n, RfQ.Runs(Ls.own(own9), x, n, Me9.Read.code(), Dz.Args(w, a, By.len(bs), st1, w4), h)):
  +u = Dr.Val.read(v)
  +exact = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Co.Is.exact(_, Pg.Program.name.con(), 2n) == True{} : Bool}; Dc.two.exact(k, Pg.Program.name.con(), f0, f1, ek)) : {Co.Is.exact(Fl.Val.view(u), Pg.Program.name.con(), 2n) == True{} : Bool}}
  +label = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : Ss.T(Nt.Label.is(Sv.View.label(_), Pg.Program.name.con())); ek) : Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), Pg.Program.name.con()))}
  +at0 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 0n) == Some{f0} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u), 0n) == Some{f0} : Maybe<&2, Fl.Val>}}
  +at1 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 1n) == Some{f1} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u), 1n) == Some{f1} : Maybe<&2, Fl.Val>}}
  +eb = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)), Dr.bytes.read(v),
    (%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Dr.List.of(_) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}; Dc.con.bytes(k, f0, f1, ek)))
  +both = Me9.fields.at(v, Sg.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), k, f0, f1, ec, Me9.con.known(k, ek))
  +live = L.fst(Ls.Here.live(own9, x, h), Gc.And(DlN.Frame(own9, x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)
  %Equal.sym(Nt.Res, RfQ.Runs(Ls.own(own9), x, n, Me9.Read.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), RfQ.Runs(Ls.own(own9), x, n, Me9.Con.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(own9, x, n, True{}, Pg.Program.name.con(), 2n, Me9.Con.code(), Me9.Last.code(), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, exact)) : DnN.Goal(own9, x, z, st1, bs, v, n, _)
  first.goal(own9, x, fine, n, a, z, st1, bs, v, w, w4, f0, f1, h, ready, need, eb, L.fst(Dp.Field(f0, v), Dp.Field(f1, v), both), L.snd(Dp.Field(f0, v), Dp.Field(f1, v), both), opn, label, at1, prev,
    loads.of(own9, x, n, 0n, Me9.Rest.code(), Dz.Args(w, a, By.len(bs), st1, w4), h, f0, Lr.open.field(own9, u, 0n, x, fine, h, live, Dz.Args(w, a, By.len(bs), st1, w4), Rt.L(4n), Pg.Program.name.con(), f0, w4, RkQ.exp.loc(Ls.own(own9), h, 4n, Dz.Args(w, a, By.len(bs), st1, w4), w4, {==}), label, at0, {==}, opn)))

def nil.goal(+own9: Ls.Lane(), +x: Ss.Fix, +n: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +eb: {Fs.Val.bytes(v) == Some{Nil{}} : Maybe<&2, List<&2, Word(8n)>>}, +r0: Nt.Res, s: Hp.Ex(Ss.Here, k => Gc.And({r0 == Nt.Res.ret{st1, SsQ.Here.state(Ls.own(own9), k)} : Nt.Res}, Gc.And({Nt.State.read(SsQ.Here.state(Ls.own(own9), k)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}, Gc.And(Ls.Here.live(own9, x, k), DlN.Here.next(own9, k, z)))))) -> DnN.Goal(own9, x, z, st1, bs, v, n, r0):
  match s:
    case Tuple{+k, Tuple{e, Tuple{read, rest}}}:
      Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Some{Nil{}}, eb) : DnN.Out(own9, x, z, st1, bs, _, r0);
        (k, (e, ((%Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), bs, Nil{}), bs, K.app.nil(Word(8n), bs)) : {Nt.State.read(SsQ.Here.state(Ls.own(own9), k)) == Some{_} : Maybe<&2, List<&2, Word(8n)>>}; read), rest))))}}

def read.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +ready: DnN.Ready(own9, x, h, a, z, bs), +need: Ls.Need(x, a, Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +opn: CoN.Opened(Ls.deep(own9), h, Dr.Val.read(v), w4), prev: Prev(own9, x, a, z, st1, n), c: Dc.List.case(Dr.Read(v))) -> DnN.Goal(own9, x, z, st1, bs, v, n, RfQ.Runs(Ls.own(own9), x, n, Me9.Read.code(), Dz.Args(w, a, By.len(bs), st1, w4), h)):
  match c:
    case Inl{Tuple{+k, Tuple{+f0, Tuple{+f1, Tuple{+ec, ek}}}}}:
      con.goal(own9, x, fine, n, a, z, st1, bs, v, w, w4, k, f0, f1, ec, ek, good, h, ready, need, opn, prev)
    case Inr{Tuple{+no, Inl{Tuple{+yes, eb}}}}:
      +u = Dr.Val.read(v)
      %Equal.sym(Nt.Res, RfQ.Runs(Ls.own(own9), x, n, Me9.Read.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), RfQ.Runs(Ls.own(own9), x, n, Me9.Last.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(own9, x, n, False{}, Pg.Program.name.con(), 2n, Me9.Con.code(), Me9.Last.code(), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, no)) : DnN.Goal(own9, x, z, st1, bs, v, n, _)
      %Equal.sym(Nt.Res, RfQ.Runs(Ls.own(own9), x, n, Me9.Last.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), RfQ.Runs(Ls.own(own9), x, n, Dz.Nil.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(own9, x, n, True{}, Pg.Program.name.nil(), 0n, Dz.Nil.code(), Sl.Ins.stuck(), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, yes)) : DnN.Goal(own9, x, z, st1, bs, v, n, _)
      nil.goal(own9, x, n, z, st1, bs, v, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), Some{Nil{}}, Dr.bytes.read(v), eb), RfQ.Runs(Ls.own(own9), x, n, Dz.Nil.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), nil.here(own9, n, x, h, a, z, bs, fine, ready, w, st1, w4))
    case Inr{Tuple{+no, Inr{Tuple{+not, eb}}}}:
      +u = Dr.Val.read(v)
      %Equal.sym(Nt.Res, RfQ.Runs(Ls.own(own9), x, n, Me9.Read.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), RfQ.Runs(Ls.own(own9), x, n, Me9.Last.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(own9, x, n, False{}, Pg.Program.name.con(), 2n, Me9.Con.code(), Me9.Last.code(), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, no)) : DnN.Goal(own9, x, z, st1, bs, v, n, _)
      %Equal.sym(Nt.Res, RfQ.Runs(Ls.own(own9), x, n, Me9.Last.code(), Dz.Args(w, a, By.len(bs), st1, w4), h), RfQ.Runs(Ls.own(own9), x, n, Sl.Ins.stuck(), Dz.Args(w, a, By.len(bs), st1, w4), h), step.if(own9, x, n, False{}, Pg.Program.name.nil(), 0n, Dz.Nil.code(), Sl.Ins.stuck(), Dz.Args(w, a, By.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, not)) : DnN.Goal(own9, x, z, st1, bs, v, n, _)
      Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), None{}, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), None{}, Dr.bytes.read(v), eb)) : DnN.Out(own9, x, z, st1, bs, _, RfQ.Runs(Ls.own(own9), x, n, Sl.Ins.stuck(), Dz.Args(w, a, By.len(bs), st1, w4), h)); (SsQ.Here.state(Ls.own(own9), h), StQ.stuck.run(Ls.own(own9), n, Dz.Args(w, a, By.len(bs), st1, w4), h, Ss.Fix.fs(x))))}}

def open.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +ready: DnN.Ready(own9, x, h, a, z, bs), +need: Ls.Need(x, a, Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v)))), prev: Prev(own9, x, a, z, st1, n), +r0: Nt.Res,
  g: CoN.Goes(Ls.deep(own9), x, h, a, Nt.Byte.words(By.len(bs)), n, Me9.Read.code(), P.Next(w, a, By.len(bs), st1), Dr.Val.read(v), r0)) -> DnN.Goal(own9, x, z, st1, bs, v, n, r0):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Me9.lt.far(n, 1n+Ss.Helper.steps(x), Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt, L.lin([Ss.Far(x)], L.P{L.C{Nu.n65()}, L.V{0n}}, L.P{L.C{Nu.n255()}, L.P{L.C{Nu.n64()}, L.V{0n}}}, Nil{}, Unit{}, {==})))}
    case Inr{Tuple{+m, Tuple{+w4, Tuple{e, Tuple{+keeps, opn}}}}}:
      %Equal.sym(Nt.Res, r0, RfQ.Runs(Ls.own(own9), x, n, Me9.Read.code(), Dz.Args(w, a, By.len(bs), st1, w4), Ds.Here.with(h, m)), e) : DnN.Goal(own9, x, z, st1, bs, v, n, _)
      read.goal(own9, x, fine, n, a, z, st1, bs, v, w, w4, good, Ds.Here.with(h, m), ready.with(own9, x, h, m, a, z, bs, keeps, ready), need, opn, prev, Dc.list.case(Dr.Read(v), Dc.read.good(v, Sg.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good))))

def round(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, prev: Prev(own9, x, a, z, st1, n), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +bs: List<&2, Word(8n)>, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +holds: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(v), w), +ready: DnN.Ready(own9, x, h, a, z, bs), +need: Ls.Need(x, a, Nat.add(By.len(bs), Gc.Tree.words(Re.Tree.of(v))))) -> DnN.Goal(own9, x, z, st1, bs, v, n, SsQ.Helper.run(Ls.own(own9), x, n, Rt.Rt.output(), P.Next(w, a, By.len(bs), st1), h)):
  +live = L.fst(Ls.Here.live(own9, x, h), Gc.And(DlN.Frame(own9, x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)
  +frame = L.fst(DlN.Frame(own9, x, h, a, z), Dl.Here.bytes(h, a, bs), L.snd(Ls.Here.live(own9, x, h), Gc.And(DlN.Frame(own9, x, h, a, z), Dl.Here.bytes(h, a, bs)), ready))
  %Equal.sym(Nt.Res, SsQ.Helper.run(Ls.own(own9), x, n, Rt.Rt.output(), P.Next(w, a, By.len(bs), st1), h), RfQ.Runs(Ls.own(own9), x, n, Me9.Out.code(), P.Next(w, a, By.len(bs), st1), h), out.run(own9, x, n, h, w, a, By.len(bs), st1)) : DnN.Goal(own9, x, z, st1, bs, v, n, _)
  open.goal(own9, x, fine, n, a, z, st1, bs, v, w, good, h, ready, need, prev, RfQ.Runs(Ls.own(own9), x, n, Me9.Out.code(), P.Next(w, a, By.len(bs), st1), h),
    Lr.open.run(own9, x, fine, h, live, DlN.frame.spare(own9, x, h, a, z, frame), v, Sg.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), Sg.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), w, holds, a, Nt.Byte.words(By.len(bs)), Ds.past.apart(h, a, Nt.Byte.words(By.len(bs)), DlN.frame.past(own9, x, h, a, z, frame)),
      n, Rt.L(0n), Me9.Read.code(), P.Next(w, a, By.len(bs), st1), RkQ.exp.loc(Ls.own(own9), h, 0n, P.Next(w, a, By.len(bs), st1), w, {==})))

def loop(+own9: Ls.Lane(), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd) -> Loop(own9, x, a, z, st1, n):
  match n:
    case 0n:
      +h => +v => +w => +bs => +good => +holds => +ready => +need => round(own9, x, fine, 0n, a, z, st1, Unit{}, h, v, w, bs, good, holds, ready, need)
    case 1n+(+p):
      +h => +v => +w => +bs => +good => +holds => +ready => +need => round(own9, x, fine, 1n+p, a, z, st1, loop(own9, p, x, fine, a, z, st1), h, v, w, bs, good, holds, ready, need)

def DnN.output(own9, x, fine, a, z, st1, h, ready, v, good, w, holds, need, n):
  loop(own9, n, x, fine, a, z, st1)(h, v, w, Nil{}, good, holds, ready, need)

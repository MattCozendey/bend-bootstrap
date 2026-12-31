# The engine: a compile that goes on from the last program
# ========================================================
#
# The search proposes a program, and the engine tests it (tested). When it fails the test, the
# compile starts from nothing (turn_compile.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ../core.bend as Ec
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./turn_of.bend as Of
import ./turn_compile.bend as Co
import ./tab_laws.bend as Ta
import ./prog_search.bend as Se
import ./prog_test.bend as Te
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/turns.bend as Tu
import ./makes.bend as Mk
import ./told.bend as Tt
# the proofs of the laws that are used here

# the users of the homes that a program names, when the engine has its objects
def used(g: G.Reg(Ob.Obj), +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +l: Lk.Linked, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ss: List<&2, Nt.Home>, +os: List<&2, Nt.Home>, s: La.Stay(g, Ec.Last{l, hs, k, ss, os, Ec.Picked.empty()}, Op.run(h, n))) -> Tt.Used(g, En.Engine.users(Op.run(h, n))):
  match g:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (x, y) = s
      (_, x1) = x
      (_, x2) = x1
      (has, _) = x2
      (La.the_users(n, h, i, o, has), used(rest, n, h, l, hs, k, ss, os, y))

# what the last program la of the engine says of the next turn, whose homes the engine st has
def next.told(+t: Tn.Turn(), +us: Tn.Turns(), -la: Ec.Last<Ob.Obj, Lk.Linked>, -st: En.Engine, +n: Op.Seed<Ob.Obj>, +x: Tn.Turn(), kept: La.Kept.in(Con{t, us}, la, st, Op.Seed.runtime(Ob.Obj, n)), eo: {Tu.Turn.odd(Ob.Obj, Ob.Obj, x) == En.Last.odd(la) : List<&2, Nt.Home>}, ud: Tt.Used(Tn.Turns.homes(Con{x, Con{t, us}}), Tn.Turn.users(x))) ->
  Tt.Told(Con{x, Con{t, us}}, Op.Seed.runtime(Ob.Obj, n)):
  (_, (_, (told, (odd, _)))) = kept
  (Equal.trans(List<&2, Nt.Home>, Tu.Turn.odd(Ob.Obj, Ob.Obj, x), En.Last.odd(la), Tt.Odd(Con{t, us}, Op.Seed.runtime(Ob.Obj, n)), eo, odd), (ud, told))

def kept.linked(-t: Tn.Turn(), -us: Tn.Turns(), -la: Ec.Last<Ob.Obj, Lk.Linked>, -st: En.Engine, -rt: Ob.Obj, q: La.Kept.in(Con{t, us}, la, st, rt)) -> {En.Last.linked(la) == Tt.Linked(Con{t, us}, rt) : Lk.Linked}:
  (r, _) = q
  r

def kept.right(-t: Tn.Turn(), -us: Tn.Turns(), -la: Ec.Last<Ob.Obj, Lk.Linked>, -st: En.Engine, -rt: Ob.Obj, q: La.Kept.in(Con{t, us}, la, st, rt)) -> Tt.Right(Con{t, us}, rt):
  (_, (r, _)) = q
  r

# what turn_of.bend asks of a program that passed the test. es: its edits, x: its turn
def tested.all(+es: List<&2, Be.Edit<Ob.Obj>>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +la: Ec.Last<Ob.Obj, Lk.Linked>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +g: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +t: Tn.Turn(), +us: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +k: Nat, +l: Lk.Linked, +os: List<&2, Nt.Home>, +kept: La.Kept.in(Con{t, us}, la, Op.run(h, n), Op.Seed.runtime(Ob.Obj, n)),
  +fair: Tu.Fair(Ob.Obj, es, Tn.Turns.homes(Con{t, us})), +prog: La.Program(G.Reg.edits(Ob.Obj, es, Tn.Turns.homes(Con{t, us})), hs, Ob.Obj.homes(rt, Nil{}), Op.Seed.fuel(Ob.Obj, n), ds),
  +stay: La.Stay(G.Reg.edits(Ob.Obj, es, Tn.Turns.homes(Con{t, us})), Ec.Last{l, hs, k, Ob.Obj.homes(rt, Nil{}), os, Ec.Picked.empty()}, Op.run(g, n))) ->
  Of.Good(n, ds, Op.run(g, n), Tu.Turn{rt, es, En.Engine.users(Op.run(g, n)), En.Last.odd(la)}, Con{t, us}, hs, k, l, os):
  +x = {Tu.Turn{rt, es, En.Engine.users(Op.run(g, n)), En.Last.odd(la)} : Tn.Turn()}
  +was = Tn.Turns.homes(Con{t, us})
  +now = G.Reg.edits(Ob.Obj, es, was)
  +ss = Ob.Obj.homes(rt, Nil{})
  +f = Op.Seed.fuel(Ob.Obj, n)
  ((fair, (Mk.makes(es, was, was, Te.turns.is(Con{t, us}), fair, now, {==}, hs, ss, f, ds, Mk.reached(now, hs, ss, f, ds, prog)), Mk.own(x, Op.Seed.runtime(Ob.Obj, n), f, ds, er))), (kept.right(t, us, la, Op.run(h, n), Op.Seed.runtime(Ob.Obj, n), kept),
    (next.told(t, us, la, Op.run(h, n), n, x, kept, {==}, used(now, n, g, l, hs, k, ss, os, stay)), (prog, stay))))

def tested.good(+es: List<&2, Be.Edit<Ob.Obj>>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +la: Ec.Last<Ob.Obj, Lk.Linked>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +g: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +t: Tn.Turn(), +us: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +k: Nat, +l: Lk.Linked, +os: List<&2, Nt.Home>, +kept: La.Kept.in(Con{t, us}, la, Op.run(h, n), Op.Seed.runtime(Ob.Obj, n)),
  q: K.P2(Tu.Fair(Ob.Obj, es, Tn.Turns.homes(Con{t, us})), K.P2(La.Program(G.Reg.edits(Ob.Obj, es, Tn.Turns.homes(Con{t, us})), hs, Ob.Obj.homes(rt, Nil{}), Op.Seed.fuel(Ob.Obj, n), ds), La.Stay(G.Reg.edits(Ob.Obj, es, Tn.Turns.homes(Con{t, us})), Ec.Last{l, hs, k, Ob.Obj.homes(rt, Nil{}), os, Ec.Picked.empty()}, Op.run(g, n))))) ->
  Of.Good(n, ds, Op.run(g, n), Tu.Turn{rt, es, En.Engine.users(Op.run(g, n)), En.Last.odd(la)}, Con{t, us}, hs, k, l, os):
  (fair, r1) = q
  (prog, stay) = r1
  tested.all(es, hs, la, n, h, g, ds, t, us, rt, er, k, l, os, kept, fair, prog, stay)

# no program is there after no turns
def none.rank(-r: Nat, -p: Nat, -G: Type, a: {r == 0n : Nat}, b: {r == 1n+p : Nat}) -> G:
  K.ff(G, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 1n+p, 0n, Equal.trans(Nat, 1n+p, r, 0n, Equal.sym(Nat, r, 1n+p, b), a)))

# A program that passed the test
# ------------------------------

# st0: the engine after the search, which asked it for the homes as
def tested(b: Bool, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +same: Op.Same(Ob.Obj, Lk.Linked, ds, h), +t: Tn.Turn(), +us: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +kept: La.Kept(n, h, Con{t, us}), +as: List<&2, Nt.Home>, +js: List<&2, Nt.Home>, +ps: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat,
  +fine: {En.Homes.are_program(La.Looked(Ob.Obj, Lk.Linked, En.Engine.last(Op.run(h, n)), js), En.Homes.renew(La.Looked(Ob.Obj, Lk.Linked, En.Engine.last(Op.run(h, n)), js), ps, Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n), En.Last.homes(En.Engine.last(Op.run(h, n)))), En.Last.homes(En.Engine.last(Op.run(h, n))), En.Last.start(En.Engine.last(Op.run(h, n))), Ob.Obj.homes(rt, Nil{}), Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n)) == b : Bool}) ->
  La.Ends(La.Compiled.if(b, La.Looked(Ob.Obj, Lk.Linked, En.Engine.last(Op.run(h, n)), js), En.Homes.renew(La.Looked(Ob.Obj, Lk.Linked, En.Engine.last(Op.run(h, n)), js), ps, Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n), En.Last.homes(En.Engine.last(Op.run(h, n)))), k, Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n), En.Engine.last(Op.run(h, n)), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, Con{t, us}):
  match b:
    case True{}:
      +la = En.Engine.last(Op.run(h, n))
      +g = Op.asks(Ob.Obj, Lk.Linked, as, h)
      +js0 = La.Looked(Ob.Obj, Lk.Linked, la, js)
      +hs = En.Homes.renew(js0, ps, Op.run(g, n), En.Last.homes(la))
      +es = En.Edits.of(js0, En.Last.homes(la), hs, En.Last.changes(la), Nil{})
      +ss = Ob.Obj.homes(rt, Nil{})
      +ts = {Con{t, us} : Tn.Turns()}
      +ws = En.Engine.users(Op.run(g, n))
      Of.ends(En.Link.step(En.Last.linked(la), rt, es, ws, En.Last.odd(la)), n, h, ds, ts, g, ts, Tu.Turn{rt, es, ws, En.Last.odd(la)}, hs, k, ss, Op.run(g, n),
        Equal.cong(Lk.Linked, Be.LinkOut<Lk.Linked, Lk.Patch>, x => En.Link.step(x, rt, es, ws, En.Last.odd(la)), En.Last.linked(la), Tt.Linked(ts, Op.Seed.runtime(Ob.Obj, n)), kept.linked(t, us, la, Op.run(h, n), Op.Seed.runtime(Ob.Obj, n), kept)),
        {==}, {==}, Op.asks.book(Ob.Obj, Lk.Linked, as, h), {==}, er, (as, {==}),
        +l => +os => tested.good(es, hs, la, n, h, g, ds, t, us, rt, er, k, l, os, kept, La.a_tested_program(n, h, ds, same, t, us, kept, as, js, ps, ss, fine, l, k, os)))
    case False{}:
      Co.fresh(n, h, Op.asks(Ob.Obj, Lk.Linked, as, h), ds, Co.asks.same(Ob.Obj, Lk.Linked, as, h, ds, same), Con{t, us}, rt, er, Op.asks.book(Ob.Obj, Lk.Linked, as, h), (as, {==}))

# Both kinds of compile
# ---------------------

def reach.of(w: Wk.Walk<En.Engine, Ob.Obj>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +same: Op.Same(Ob.Obj, Lk.Linked, ds, h), +t: Tn.Turn(), +us: Tn.Turns(), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +kept: La.Kept(n, h, Con{t, us}),
  q: Sigma<&2, &2, List<&2, Nt.Home>, as => {La.Walk.state(Ob.Obj, En.Engine, w) == Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n) : En.Engine}>) -> La.Ends(La.Compiled.reach(w, En.Engine.last(Op.run(h, n)), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, Con{t, us}):
  match w:
    case Wk.Walk{+xs, +ps, +k, +js, +st}:
      (+as, e) = q
      %Equal.sym(En.Engine, st, Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n), e) : La.Ends(La.Compiled.reach(Wk.Walk{xs, ps, k, js, _}, En.Engine.last(Op.run(h, n)), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, Con{t, us})
      tested(En.Homes.are_program(La.Looked(Ob.Obj, Lk.Linked, En.Engine.last(Op.run(h, n)), js), En.Homes.renew(La.Looked(Ob.Obj, Lk.Linked, En.Engine.last(Op.run(h, n)), js), ps, Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n), En.Last.homes(En.Engine.last(Op.run(h, n)))), En.Last.homes(En.Engine.last(Op.run(h, n))), En.Last.start(En.Engine.last(Op.run(h, n))), Ob.Obj.homes(rt, Nil{}), Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n)),
        n, h, ds, same, t, us, rt, er, kept, as, js, ps, k, {==})

# r: the rank of the last program
def start(r: Nat, ts: Tn.Turns(), +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +same: Op.Same(Ob.Obj, Lk.Linked, ds, h), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +kept: La.Kept(n, h, ts), e: {En.Last.rank(En.Engine.last(Op.run(h, n))) == r : Nat}) ->
  La.Ends(La.Compiled.start(r, Op.run(h, n), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts):
  match r ts:
    case 0n +us:
      Co.fresh(n, h, h, ds, same, us, rt, er, {==}, (Nil{}, {==}))
    case 1n++p Nil{}:
      none.rank(En.Last.rank(En.Engine.last(Op.run(h, n))), p, La.Ends(La.Compiled.start(1n+p, Op.run(h, n), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, Nil{}), kept, e)
    case 1n+_ Con{+t, +us}:
      reach.of(En.Engine.reach(Op.run(h, n), Ob.Obj.homes(rt, Nil{})), n, h, ds, same, t, us, rt, er, kept, La.the_search_only_asks(n, h, Ob.Obj.homes(rt, Nil{})))

def La.a_compile_is_a_turn(n, h, ds, same, ts, kept):
  +st = Op.run(h, n)
  +sm = {same : Op.Same(Ob.Obj, Lk.Linked, ds, h)}
  start(En.Last.rank(En.Engine.last(st)), ts, n, h, ds, sm, Lk.Runtime.with(En.Engine.runtime(st), Bd.Start.funs(En.Engine.known(st))), La.the_start(n, h, ds, sm), kept, {==})

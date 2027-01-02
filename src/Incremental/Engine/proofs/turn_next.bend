# The engine: a compile that goes on from the last program
# ========================================================
#
# The search proposes a program, and the engine tests it (tested). When it fails the test, the
# compile starts from nothing (turn_compile.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./turn_of.bend as Of
import ./turn_compile.bend as Co
# the proofs of the laws that are used here
import ./tab_laws.bend as Ta
import ./prog_search.bend as Se
import ./prog_test.bend as Te
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By

# the users of the homes that a program names, when the engine has its objects
def used(g: G.Reg(), +n: Op.Seed, +h: Op.Ops(), +l: Lk.Linked, +hs: Lk.Homes<Bui.Seen>, +k: Nat, +ss: List<&2, Nt.Home>, +os: List<&2, Nt.Home>, s: La.Stay(g, En.Last{l, hs, k, ss, os, En.Picked.empty()}, Op.run(h, n))) -> Tn.Used(g, En.Engine.users(Op.run(h, n))):
  match g:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+i, +o}, +rest}:
      (x, y) = s
      (_, x1) = x
      (_, x2) = x1
      (has, _) = x2
      (La.the_users(n, h, i, o, has), used(rest, n, h, l, hs, k, ss, os, y))

# r: the rank of the last program
def start(r: Nat, ts: Tn.Turns(), +n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +same: Op.Same(ds, h), +rt: Ob.Obj, +er: {rt == La.Start(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : Ob.Obj}, +kept: La.Kept(n, h, ts), e: {En.Last.rank(En.Engine.last(Op.run(h, n))) == r : Nat}) ->
  La.Ends(En.Compiled.start(r, Op.run(h, n), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, ts):
  match r ts:
    case 0n +us:
      Co.fresh(n, h, h, ds, same, us, rt, er, {==}, (Nil{}, {==}))
    case 1n++p Nil{}:
      K.ff(La.Ends(En.Compiled.start(1n+p, Op.run(h, n), rt, Ob.Obj.homes(rt, ts)), n, h, ds, ts), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 1n+p, 0n, Equal.trans(Nat, 1n+p, En.Last.rank(En.Engine.last(Op.run(h, n))), 0n, Equal.sym(Nat, En.Last.rank(En.Engine.last(Op.run(h, n))), 1n+p, e), kept)))
    case 1n+_ Con{+t, +us}:
      {\{Bui.Walk: +xs => +ps => +k => +js => +st => \{Tuple: +as => e2 => (%Equal.sym(En.Engine, st, Op.run(Op.asks(as, h), n), e2) : La.Ends(En.Compiled.reach(Bui.Walk{xs, ps, k, js, _}, En.Engine.last(Op.run(h, n)), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, Con{t, us}); By.bool.of(En.Homes.are_program(La.Looked(En.Engine.last(Op.run(h, n)), js), En.Homes.renew(La.Looked(En.Engine.last(Op.run(h, n)), js), ps, Op.run(Op.asks(as, h), n), En.Last.homes(En.Engine.last(Op.run(h, n)))), En.Last.homes(En.Engine.last(Op.run(h, n))), En.Last.start(En.Engine.last(Op.run(h, n))), Ob.Obj.homes(rt, Nil{}), Op.run(Op.asks(as, h), n)), b => La.Ends(En.Compiled.if(b, La.Looked(En.Engine.last(Op.run(h, n)), js), En.Homes.renew(La.Looked(En.Engine.last(Op.run(h, n)), js), ps, Op.run(Op.asks(as, h), n), En.Last.homes(En.Engine.last(Op.run(h, n)))), k, Op.run(Op.asks(as, h), n), En.Engine.last(Op.run(h, n)), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, Con{t, us}), +fine => (+la = En.Engine.last(Op.run(h, n)); +g = Op.asks(as, h); +js0 = La.Looked(la, js); +hs = En.Homes.renew(js0, ps, Op.run(g, n), En.Last.homes(la)); +es = En.Edits.of(js0, En.Last.homes(la), hs, En.Last.changes(la), Nil{}); +os = En.Edits.odd(es, En.Last.odd(la)); +ss = Ob.Obj.homes(rt, Nil{}); +ts2 = {Con{t, us} : Tn.Turns()}; (g, (En.Last{Lk.Step.linked(Lk.Linked.step(En.Last.linked(la), rt, es)), hs, k, ss, os, En.Picked.empty()}, (Tn.Turn{rt, es, En.Engine.users(Op.run(g, n)), os}, (ts2, Of.out(n, h, ds, ts2, g, ts2, En.Last.linked(la), rt, es, os, hs, k, ss, Op.run(g, n), {\{Tuple: r3 => _ => r3; \{}} : @q2: La.Kept.in(Con{t, us}, la, Op.run(h, n)) -> {En.Last.linked(la) == Tn.Turns.linked(Con{t, us}) : Lk.Linked}}(kept), {==}, {==}, Op.asks.book(as, h), {==}, er, (as, {==}), {\{Tuple: fair => \{Tuple: prog => \{Tuple: +odd => +stay => (fair, ((used(Of.Homes(En.Edits.of(js0, En.Last.homes(la), hs, En.Last.changes(la), Nil{}), Con{t, us}), n, g, Lk.Step.linked(Of.Step(rt, En.Edits.of(js0, En.Last.homes(la), hs, En.Last.changes(la), Nil{}), Con{t, us})), hs, k, Ob.Obj.homes(rt, Nil{}), En.Edits.odd(En.Edits.of(js0, En.Last.homes(la), hs, En.Last.changes(la), Nil{}), En.Last.odd(la)), stay), odd), ({\{Tuple: _ => \{Tuple: r2 => _ => r2; \{}}; \{}} : @q3: La.Kept.in(Con{t, us}, la, Op.run(h, n)) -> Tn.Right(Con{t, us})}(kept), (prog, (odd, stay))))); \{}}; \{}}; \{}} : @q4: La.Tested(js0, hs, Ob.Obj.homes(rt, Nil{}), la, Op.run(g, n), Con{t, us}, Op.Seed.fuel(n), ds, Lk.Step.linked(Of.Step(rt, En.Edits.of(js0, En.Last.homes(la), hs, En.Last.changes(la), Nil{}), Con{t, us})), k, En.Edits.odd(En.Edits.of(js0, En.Last.homes(la), hs, En.Last.changes(la), Nil{}), En.Last.odd(la))) -> Of.Good(n, ds, Op.run(g, n), rt, En.Edits.of(js0, En.Last.homes(la), hs, En.Last.changes(la), Nil{}), En.Edits.odd(En.Edits.of(js0, En.Last.homes(la), hs, En.Last.changes(la), Nil{}), En.Last.odd(la)), hs, k, Con{t, us})}(La.a_tested_program(n, h, ds, same, t, us, kept, as, js, ps, ss, fine, Lk.Step.linked(Of.Step(rt, es, ts2)), k, os)))))))), +fine => Co.fresh(n, h, Op.asks(as, h), ds, Co.asks.same(as, h, ds, same), Con{t, us}, rt, er, Op.asks.book(as, h), (as, {==})))); \{}}; \{}} : @w2: Bui.Walk<En.Engine> -> @q5: Sigma<&2, &2, List<&2, Nt.Home>, as2 => {La.Walk.state(En.Engine, w2) == Op.run(Op.asks(as2, h), n) : En.Engine}> -> La.Ends(En.Compiled.reach(w2, En.Engine.last(Op.run(h, n)), rt, Ob.Obj.homes(rt, Nil{})), n, h, ds, Con{t, us})}(En.Engine.reach(Op.run(h, n), Ob.Obj.homes(rt, Nil{})), La.the_search_only_asks(n, h, Ob.Obj.homes(rt, Nil{})))

def La.a_compile_is_a_turn(n, h, ds, same, ts, kept):
  +st = Op.run(h, n)
  +sm = {same : Op.Same(ds, h)}
  start(En.Last.rank(En.Engine.last(st)), ts, n, h, ds, sm, Lk.Runtime.with(En.Engine.runtime(st), Bd.Start.funs(En.Engine.known(st))), La.the_start(n, h, ds, sm), kept, {==})

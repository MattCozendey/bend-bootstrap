# The engine: a compile ends as one turn
# ======================================
#
# Both kinds of compile end with En.Compiled.of: a step of the linker to a new program. of:
# when this is the program of the book, the compile is one turn more (La.Ends).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/Wasm/Link/proofs/num_reg.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ../core.bend as Co
import ./sets.bend as St
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./prog_one.bend as Po
import ./turn_plain.bend as Pl
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/parts.bend as Pt
# the proofs of the laws that are used here

# The engine after a compile
# --------------------------

# st with the last program la
def After(-R: Data, -O: Data, -L: Data, +st: Co.Engine<R, O, L>, +la: Co.Last<O, L>) -> Co.Engine<R, O, L>:
  Co.Engine.linked(R, O, L, Co.Engine.with(R, O, L, st, la), False{})

def after.last(-R: Data, -O: Data, -L: Data, st: Co.Engine<R, O, L>, -la: Co.Last<O, L>) -> {Co.Engine.last(R, O, L, After(R, O, L, st, la)) == la : Co.Last<O, L>}:
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def after.defs(-R: Data, -O: Data, -L: Data, st: Co.Engine<R, O, L>, -la: Co.Last<O, L>) -> {Co.Engine.defs(R, O, L, After(R, O, L, st, la)) == Co.Engine.defs(R, O, L, st) : Nm.Trie<Bk.Def>}:
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def after.object(h: Nt.Home, st: En.Engine, -la: Co.Last<Ob.Obj, Lk.Linked>) -> {En.Engine.object(h, After(Ob.Obj, Ob.Obj, Lk.Linked, st, la)) == En.Engine.object(h, st) : G.Obj()}:
  match h st:
    case Nt.Home.def{_, _} Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}
    case Nt.Home.rt{} Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

# what La.Stays says, when the engine has the object m for the home and the defs es
def Stays(+i: Nt.Home, +o: Ob.Obj, +lb: Co.Last<Ob.Obj, Lk.Linked>, m: G.Obj(), +es: Nm.Trie<Bk.Def>) -> Data:
  K.P2({Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, En.Last.homes(lb))) == Some{o} : G.Obj()}, K.P2({En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, En.Last.homes(lb)), i, En.Last.homes(lb), En.Last.start(lb)) == True{} : Bool},
    La.Unless(Co.Picked.has(En.Last.changes(lb), Be.Home.name(i)), K.P2({m == Some{o} : G.Obj()}, {En.Homes.are_there(Ob.Obj.homes(o, Nil{}), En.Last.homes(lb), es) == True{} : Bool}))))

def stays.after(+i: Nt.Home, +o: Ob.Obj, +lb: Co.Last<Ob.Obj, Lk.Linked>, +st: En.Engine, +la: Co.Last<Ob.Obj, Lk.Linked>, s: La.Stays(i, o, lb, st)) -> La.Stays(i, o, lb, After(Ob.Obj, Ob.Obj, Lk.Linked, st, la)):
  %Equal.sym(G.Obj(), En.Engine.object(i, After(Ob.Obj, Ob.Obj, Lk.Linked, st, la)), En.Engine.object(i, st), after.object(i, st, la)) : Stays(i, o, lb, _, En.Engine.defs(After(Ob.Obj, Ob.Obj, Lk.Linked, st, la)))
  %Equal.sym(Nm.Trie<Bk.Def>, En.Engine.defs(After(Ob.Obj, Ob.Obj, Lk.Linked, st, la)), En.Engine.defs(st), after.defs(Ob.Obj, Ob.Obj, Lk.Linked, st, la)) : Stays(i, o, lb, En.Engine.object(i, st), _)
  s

def stay.after(g: G.Reg(), +lb: Co.Last<Ob.Obj, Lk.Linked>, +st: En.Engine, +la: Co.Last<Ob.Obj, Lk.Linked>, s: La.Stay(g, lb, st)) -> La.Stay(g, lb, After(Ob.Obj, Ob.Obj, Lk.Linked, st, la)):
  match g:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (x, y) = s
      (stays.after(i, o, lb, st, la, x), stay.after(rest, lb, st, la, y))

# The turn
# --------

# the step from the program of the turns us
def Step(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +us: Tn.Turns()) -> Lk.Step:
  Lk.Linked.step(Tn.Turns.linked(us), rt, es)

def The(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +st: En.Engine, +os: List<&2, Nt.Home>) -> Tn.Turn:
  Tn.Turn{rt, es, En.Engine.users(st), os}

# the program after it
def Homes(+es: List<&2, Be.Edit<Ob.Obj>>, +us: Tn.Turns()) -> G.Reg():
  G.Reg.edits(es, Tn.Turns.homes(us))

def Last(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +os: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +us: Tn.Turns()) -> Co.Last<Ob.Obj, Lk.Linked>:
  Co.Last{Lk.Step.linked(Step(rt, es, us)), hs, k, Ob.Obj.homes(rt, Nil{}), os, Co.Picked.empty()}

def linked.is(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +st: En.Engine, +os: List<&2, Nt.Home>, +us: Tn.Turns()) -> {Lk.Step.linked(Step(rt, es, us)) == Tn.Turns.linked(Con{The(rt, es, st, os), us}) : Lk.Linked}:
  {==}

def patches.is(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +st: En.Engine, +os: List<&2, Nt.Home>, +us: Tn.Turns()) -> {Lk.Step.patches(Step(rt, es, us), En.Step.homes(Step(rt, es, us), En.Engine.users(st), os)) == Tn.Turn.patches(The(rt, es, st, os), us) : List<&2, Lk.Patch>}:
  {==}

# what the new program is of the book, and what the engine st has of it
def Good(+n: Op.Seed<Ob.Obj>, +ds: List<&2, Bk.Def>, +st: En.Engine, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +os: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +us: Tn.Turns()) -> Data:
  K.P2(E.Fair(es, Tn.Turns.homes(us)), K.P2(Tn.Chosen(The(rt, es, st, os), us), K.P2(Tn.Right(us), K.P2(La.Program(Homes(es, us), hs, Ob.Obj.homes(rt, Nil{}), Op.Seed.fuel(Ob.Obj, n), ds),
    K.P2(Tn.Odd(Homes(es, us), os), La.Stay(Homes(es, us), Last(rt, es, os, hs, k, us), st))))))

def good.fair(-n: Op.Seed<Ob.Obj>, -ds: List<&2, Bk.Def>, -st: En.Engine, -rt: Ob.Obj, -es: List<&2, Be.Edit<Ob.Obj>>, -os: List<&2, Nt.Home>, -hs: Hm.Homes<Wk.Seen<Ob.Obj>>, -k: Nat, -us: Tn.Turns(), q: Good(n, ds, st, rt, es, os, hs, k, us)) -> E.Fair(es, Tn.Turns.homes(us)):
  (r, _) = q
  r

def good.chosen(-n: Op.Seed<Ob.Obj>, -ds: List<&2, Bk.Def>, -st: En.Engine, -rt: Ob.Obj, -es: List<&2, Be.Edit<Ob.Obj>>, -os: List<&2, Nt.Home>, -hs: Hm.Homes<Wk.Seen<Ob.Obj>>, -k: Nat, -us: Tn.Turns(), q: Good(n, ds, st, rt, es, os, hs, k, us)) -> Tn.Chosen(The(rt, es, st, os), us):
  (_, q1) = q
  (r, _) = q1
  r

def good.right(-n: Op.Seed<Ob.Obj>, -ds: List<&2, Bk.Def>, -st: En.Engine, -rt: Ob.Obj, -es: List<&2, Be.Edit<Ob.Obj>>, -os: List<&2, Nt.Home>, -hs: Hm.Homes<Wk.Seen<Ob.Obj>>, -k: Nat, -us: Tn.Turns(), q: Good(n, ds, st, rt, es, os, hs, k, us)) -> Tn.Right(us):
  (_, q1) = q
  (_, q2) = q1
  (r, _) = q2
  r

def good.program(-n: Op.Seed<Ob.Obj>, -ds: List<&2, Bk.Def>, -st: En.Engine, -rt: Ob.Obj, -es: List<&2, Be.Edit<Ob.Obj>>, -os: List<&2, Nt.Home>, -hs: Hm.Homes<Wk.Seen<Ob.Obj>>, -k: Nat, -us: Tn.Turns(), q: Good(n, ds, st, rt, es, os, hs, k, us)) -> La.Program(Homes(es, us), hs, Ob.Obj.homes(rt, Nil{}), Op.Seed.fuel(Ob.Obj, n), ds):
  (_, q1) = q
  (_, q2) = q1
  (_, q3) = q2
  (r, _) = q3
  r

def kept.in(+n: Op.Seed<Ob.Obj>, +ds: List<&2, Bk.Def>, +st: En.Engine, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +os: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +us: Tn.Turns(), g: Good(n, ds, st, rt, es, os, hs, k, us), fits: {Lk.Linked.fits(Lk.Step.linked(Step(rt, es, us))) == True{} : Bool}) ->
  La.Kept.in(Con{The(rt, es, st, os), us}, Last(rt, es, os, hs, k, us), After(Ob.Obj, Ob.Obj, Lk.Linked, st, Last(rt, es, os, hs, k, us))):
  (fair, r1) = g
  (chosen, r2) = r1
  (right, r3) = r2
  (prog, r4) = r3
  (_, p1) = prog
  (table, _) = p1
  (odd, st2) = r4
  +t = The(rt, es, st, os)
  +la = Last(rt, es, os, hs, k, us)
  (linked.is(rt, es, st, os, us), ((fair, ((%linked.is(rt, es, st, os, us) : {Lk.Linked.fits(_) == True{} : Bool}; fits), (chosen, right))), (odd, ({==}, (St.good.empty(), (table, stay.after(Homes(es, us), la, st, la, st2)))))))

def kept(+n: Op.Seed<Ob.Obj>, +ds: List<&2, Bk.Def>, +g: Op.Ops(Ob.Obj, Lk.Linked), +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +os: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +us: Tn.Turns(), q: Good(n, ds, Op.run(g, n), rt, es, os, hs, k, us), fits: {Lk.Linked.fits(Lk.Step.linked(Step(rt, es, us))) == True{} : Bool}) ->
  La.Kept(n, Con{Op.Op.last{False{}, Last(rt, es, os, hs, k, us)}, g}, Con{The(rt, es, Op.run(g, n), os), us}):
  +st = Op.run(g, n)
  +la = Last(rt, es, os, hs, k, us)
  %Equal.sym(Co.Last<Ob.Obj, Lk.Linked>, En.Engine.last(After(Ob.Obj, Ob.Obj, Lk.Linked, st, la)), la, after.last(Ob.Obj, Ob.Obj, Lk.Linked, st, la)) : La.Kept.in(Con{The(rt, es, st, os), us}, _, After(Ob.Obj, Ob.Obj, Lk.Linked, st, la))
  kept.in(n, ds, st, rt, es, os, hs, k, us, q, fits)

def unless.kept(b: Bool, +n: Op.Seed<Ob.Obj>, +ds: List<&2, Bk.Def>, +g: Op.Ops(Ob.Obj, Lk.Linked), +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +os: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +us: Tn.Turns(), q: Good(n, ds, Op.run(g, n), rt, es, os, hs, k, us), e: {Lk.Linked.fits(Lk.Step.linked(Step(rt, es, us))) == b : Bool}) ->
  La.Unless(Bool.not(b), La.Kept(n, Con{Op.Op.last{False{}, Last(rt, es, os, hs, k, us)}, g}, Con{The(rt, es, Op.run(g, n), os), us})):
  match b:
    case True{}:
      kept(n, ds, g, rt, es, os, hs, k, us, q, e)
    case False{}:
      Unit{}

# the homes of the new program are those of a fresh compile
def fresh(+n: Op.Seed<Ob.Obj>, +ds: List<&2, Bk.Def>, +g: G.Reg(), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +rt: Ob.Obj, +e: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, p: La.Program(g, hs, Ob.Obj.homes(rt, Nil{}), Op.Seed.fuel(Ob.Obj, n), ds)) ->
  {g == La.Fresh.homes(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : G.Reg()}:
  +r0 = Op.Seed.runtime(Ob.Obj, n)
  +f = Op.Seed.fuel(Ob.Obj, n)
  La.one_program(f, ds, Ob.Obj.homes(La.Start(r0, f, ds), Nil{}), g, hs, La.Fresh.homes(r0, f, ds), La.Walk.table(Ob.Obj, Bd.Book, La.Fresh.walk(r0, f, ds)), (%e : La.Program(g, hs, Ob.Obj.homes(_, Nil{}), f, ds); p), La.the_fresh_program(r0, f, ds))

def good.stay(-n: Op.Seed<Ob.Obj>, -ds: List<&2, Bk.Def>, -st: En.Engine, -rt: Ob.Obj, -es: List<&2, Be.Edit<Ob.Obj>>, -os: List<&2, Nt.Home>, -hs: Hm.Homes<Wk.Seen<Ob.Obj>>, -k: Nat, -us: Tn.Turns(), q: Good(n, ds, st, rt, es, os, hs, k, us)) -> La.Stay(Homes(es, us), Last(rt, es, os, hs, k, us), st):
  (_, q1) = q
  (_, q2) = q1
  (_, q3) = q2
  (_, q4) = q3
  (_, r) = q4
  r

def quiet.has(-ob: Data, -b: Bool, -p: Data, e: {b == False{} : Bool}, u: La.Unless(b, K.P2(ob, p))) -> ob:
  K.p2.fst(ob, p, (%e : La.Unless(_, K.P2(ob, p)); u))

# a program without changes: the engine has each of its objects
def had.of(g: G.Reg(), +la: Co.Last<Ob.Obj, Lk.Linked>, +st: En.Engine, +e: {En.Last.changes(la) == Co.Picked.empty() : Co.Picked}, s: La.Stay(g, la, st)) -> La.Had(g, st):
  match g:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (a, b) = s
      (_, c) = a
      (_, d) = c
      (quiet.has({En.Engine.object(i, st) == Some{o} : G.Obj()}, Co.Picked.has(En.Last.changes(la), Be.Home.name(i)), {En.Homes.are_there(Ob.Obj.homes(o, Nil{}), En.Last.homes(la), En.Engine.defs(st)) == True{} : Bool},
        (%Equal.sym(Co.Picked, En.Last.changes(la), Co.Picked.empty(), e) : {Co.Picked.has(_, Be.Home.name(i)) == False{} : Bool}; {==}), d), had.of(rest, la, st, e, b))

# the operations g are h and requests for objects
def Asks(-O: Data, -L: Data, +g: Op.Ops(O, L), +h: Op.Ops(O, L)) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, as => {g == Op.asks(O, L, as, h) : Op.Ops(O, L)}>

# FACT: such a compile is one turn more
def turned(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), +g: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(), +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +os: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +eb: {Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, +ea: La.After(us, ts),
  +er: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +ew: Asks(Ob.Obj, Lk.Linked, g, h), +q: Good(n, ds, Op.run(g, n), rt, es, os, hs, k, us)) ->
  La.Turned(Lk.Step.patches(Step(rt, es, us), En.Step.homes(Step(rt, es, us), En.Engine.users(Op.run(g, n)), os)), En.Engine.with(Op.run(g, n), Last(rt, es, os, hs, k, us)), Lk.Linked.fits(Lk.Step.linked(Step(rt, es, us))), n, h, ds, ts, g, Last(rt, es, os, hs, k, us), The(rt, es, Op.run(g, n), os), us):
  +st = Op.run(g, n)
  +l = Lk.Step.linked(Step(rt, es, us))
  +a11 = unless.kept(Lk.Linked.fits(l), n, ds, g, rt, es, os, hs, k, us, q, {==})
  +a10 = fresh(n, ds, Homes(es, us), hs, rt, er, good.program(n, ds, st, rt, es, os, hs, k, us, q))
  +a8 = good.right(n, ds, st, rt, es, os, hs, k, us, q)
  +a7 = good.chosen(n, ds, st, rt, es, os, hs, k, us, q)
  +a6 = good.fair(n, ds, st, rt, es, os, hs, k, us, q)
  +a5 = Equal.cong(Lk.Linked, Bool, x => Lk.Linked.fits(x), l, Tn.Turns.linked(Con{The(rt, es, st, os), us}), linked.is(rt, es, st, os, us))
  +a4 = patches.is(rt, es, st, os, us)
  +aw = {(%a10 : La.Had(_, st); had.of(Homes(es, us), Last(rt, es, os, hs, k, us), st, {==}, good.stay(n, ds, st, rt, es, os, hs, k, us, q))) : La.Had(La.Fresh.homes(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), st)}
  ({==}, (eb, (ea, (a4, (a5, (a6, (a7, (a8, (er, (a10, ((ew, aw), a11)))))))))))

# What En.Compiled.of makes, from the program l0 with the engine st. Bend goes through the
# linker when it compares two steps from a program that it knows, but not when they are
# written the same. So a proof about a compile gives this for the parts as they are written.
# The kernel in Lean goes through the linker also when a step has a name on one side only: so
# each name of this file is exchanged alone
def step.is(+l0: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +us: Tn.Turns(), el: {l0 == Tn.Turns.linked(us) : Lk.Linked}) -> {Step(rt, es, us) == Lk.Linked.step(l0, rt, es) : Lk.Step}:
  %Equal.sym(Lk.Linked, l0, Tn.Turns.linked(us), el) : {Step(rt, es, us) == Lk.Linked.step(_, rt, es) : Lk.Step}
  {==}

def last.is(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +os: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ss: List<&2, Nt.Home>, +us: Tn.Turns(), eh: {ss == Ob.Obj.homes(rt, Nil{}) : List<&2, Nt.Home>}) ->
  {Last(rt, es, os, hs, k, us) == Co.Last{Lk.Step.linked(Step(rt, es, us)), hs, k, ss, os, Co.Picked.empty()} : Co.Last<Ob.Obj, Lk.Linked>}:
  %Equal.sym(List<&2, Nt.Home>, ss, Ob.Obj.homes(rt, Nil{}), eh) : {Last(rt, es, os, hs, k, us) == Co.Last{Lk.Step.linked(Step(rt, es, us)), hs, k, _, os, Co.Picked.empty()} : Co.Last<Ob.Obj, Lk.Linked>}
  {==}

def the.is(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +st: En.Engine, +os: List<&2, Nt.Home>) -> {The(rt, es, st, os) == Tn.Turn{rt, es, En.Engine.users(st), os} : Tn.Turn}:
  {==}

def out(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), +g: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(), +l0: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +os: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ss: List<&2, Nt.Home>, +st: En.Engine,
  +el: {l0 == Tn.Turns.linked(us) : Lk.Linked}, +eh: {ss == Ob.Obj.homes(rt, Nil{}) : List<&2, Nt.Home>}, +e: {st == Op.run(g, n) : En.Engine}, +eb: {Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, +ea: La.After(us, ts),
  +er: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +ew: Asks(Ob.Obj, Lk.Linked, g, h), +q: Good(n, ds, Op.run(g, n), rt, es, os, hs, k, us)) ->
  La.Turned(Lk.Step.patches(Lk.Linked.step(l0, rt, es), En.Step.homes(Lk.Linked.step(l0, rt, es), En.Engine.users(st), os)), En.Engine.with(st, Co.Last{Lk.Step.linked(Lk.Linked.step(l0, rt, es)), hs, k, ss, os, Co.Picked.empty()}), Lk.Linked.fits(Lk.Step.linked(Lk.Linked.step(l0, rt, es))), n, h, ds, ts, g,
    Co.Last{Lk.Step.linked(Lk.Linked.step(l0, rt, es)), hs, k, ss, os, Co.Picked.empty()}, Tn.Turn{rt, es, En.Engine.users(st), os}, us):
  %Equal.sym(En.Engine, st, Op.run(g, n), e) :
    La.Turned(Lk.Step.patches(Lk.Linked.step(l0, rt, es), En.Step.homes(Lk.Linked.step(l0, rt, es), En.Engine.users(_), os)), En.Engine.with(_, Co.Last{Lk.Step.linked(Lk.Linked.step(l0, rt, es)), hs, k, ss, os, Co.Picked.empty()}), Lk.Linked.fits(Lk.Step.linked(Lk.Linked.step(l0, rt, es))), n, h, ds, ts, g,
      Co.Last{Lk.Step.linked(Lk.Linked.step(l0, rt, es)), hs, k, ss, os, Co.Picked.empty()}, Tn.Turn{rt, es, En.Engine.users(_), os}, us)
  %step.is(l0, rt, es, us, el) :
    La.Turned(Lk.Step.patches(_, En.Step.homes(_, En.Engine.users(Op.run(g, n)), os)), En.Engine.with(Op.run(g, n), Co.Last{Lk.Step.linked(_), hs, k, ss, os, Co.Picked.empty()}), Lk.Linked.fits(Lk.Step.linked(_)), n, h, ds, ts, g,
      Co.Last{Lk.Step.linked(_), hs, k, ss, os, Co.Picked.empty()}, Tn.Turn{rt, es, En.Engine.users(Op.run(g, n)), os}, us)
  %last.is(rt, es, os, hs, k, ss, us, eh) :
    La.Turned(Lk.Step.patches(Step(rt, es, us), En.Step.homes(Step(rt, es, us), En.Engine.users(Op.run(g, n)), os)), En.Engine.with(Op.run(g, n), _), Lk.Linked.fits(Lk.Step.linked(Step(rt, es, us))), n, h, ds, ts, g, _, Tn.Turn{rt, es, En.Engine.users(Op.run(g, n)), os}, us)
  %the.is(rt, es, Op.run(g, n), os) :
    La.Turned(Lk.Step.patches(Step(rt, es, us), En.Step.homes(Step(rt, es, us), En.Engine.users(Op.run(g, n)), os)), En.Engine.with(Op.run(g, n), Last(rt, es, os, hs, k, us)), Lk.Linked.fits(Lk.Step.linked(Step(rt, es, us))), n, h, ds, ts, g, Last(rt, es, os, hs, k, us), _, us)
  turned(n, h, ds, ts, g, us, rt, es, os, hs, k, eb, ea, er, ew, q)

# the compile that takes this step
def ends(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), +g: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(), +l0: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +os0: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ss: List<&2, Nt.Home>, +st: En.Engine,
  +el: {l0 == Tn.Turns.linked(us) : Lk.Linked}, +eh: {ss == Ob.Obj.homes(rt, Nil{}) : List<&2, Nt.Home>}, +e: {st == Op.run(g, n) : En.Engine}, +eb: {Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, +ea: La.After(us, ts),
  +er: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +ew: Asks(Ob.Obj, Lk.Linked, g, h), +q: Good(n, ds, Op.run(g, n), rt, es, En.Edits.odd(es, os0), hs, k, us)) ->
  La.Ends(Co.Compiled.of(Ob.Obj, Ob.Obj, Lk.Linked, Lk.Patch, En.Link.step(l0, rt, es, En.Engine.users(st), os0), hs, k, ss, st), n, h, ds, ts):
  (g, (Co.Last{Lk.Step.linked(Lk.Linked.step(l0, rt, es)), hs, k, ss, En.Edits.odd(es, os0), Co.Picked.empty()}, (Tn.Turn{rt, es, En.Engine.users(st), En.Edits.odd(es, os0)}, (us,
    out(n, h, ds, ts, g, us, l0, rt, es, En.Edits.odd(es, os0), hs, k, ss, st, el, eh, e, eb, ea, er, ew, q)))))

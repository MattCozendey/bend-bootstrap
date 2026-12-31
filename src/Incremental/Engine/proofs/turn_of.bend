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
import ../../../Targets/shared/proofs/registry.bend as G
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
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/proofs/turns.bend as Tu
import ./told.bend as Tt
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

def after.object(h: Nt.Home, st: En.Engine, -la: Co.Last<Ob.Obj, Lk.Linked>) -> {En.Engine.object(h, After(Ob.Obj, Ob.Obj, Lk.Linked, st, la)) == En.Engine.object(h, st) : Maybe<&2, Ob.Obj>}:
  match h st:
    case Nt.Home.def{_, _} Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}
    case Nt.Home.rt{} Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

# what La.Stays says, when the engine has the object m for the home and the defs es
def Stays(+i: Nt.Home, +o: Ob.Obj, +lb: Co.Last<Ob.Obj, Lk.Linked>, m: Maybe<&2, Ob.Obj>, +es: Nm.Trie<Bk.Def>) -> Data:
  K.P2({Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, En.Last.homes(lb))) == Some{o} : Maybe<&2, Ob.Obj>}, K.P2({En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, En.Last.homes(lb)), i, En.Last.homes(lb), En.Last.start(lb)) == True{} : Bool},
    La.Unless(Co.Picked.has(En.Last.changes(lb), Be.Home.name(i)), K.P2({m == Some{o} : Maybe<&2, Ob.Obj>}, {En.Homes.are_there(Ob.Obj.homes(o, Nil{}), En.Last.homes(lb), es) == True{} : Bool}))))

def stays.after(+i: Nt.Home, +o: Ob.Obj, +lb: Co.Last<Ob.Obj, Lk.Linked>, +st: En.Engine, +la: Co.Last<Ob.Obj, Lk.Linked>, s: La.Stays(i, o, lb, st)) -> La.Stays(i, o, lb, After(Ob.Obj, Ob.Obj, Lk.Linked, st, la)):
  %Equal.sym(Maybe<&2, Ob.Obj>, En.Engine.object(i, After(Ob.Obj, Ob.Obj, Lk.Linked, st, la)), En.Engine.object(i, st), after.object(i, st, la)) : Stays(i, o, lb, _, En.Engine.defs(After(Ob.Obj, Ob.Obj, Lk.Linked, st, la)))
  %Equal.sym(Nm.Trie<Bk.Def>, En.Engine.defs(After(Ob.Obj, Ob.Obj, Lk.Linked, st, la)), En.Engine.defs(st), after.defs(Ob.Obj, Ob.Obj, Lk.Linked, st, la)) : Stays(i, o, lb, En.Engine.object(i, st), _)
  s

def stay.after(g: G.Reg(Ob.Obj), +lb: Co.Last<Ob.Obj, Lk.Linked>, +st: En.Engine, +la: Co.Last<Ob.Obj, Lk.Linked>, s: La.Stay(g, lb, st)) -> La.Stay(g, lb, After(Ob.Obj, Ob.Obj, Lk.Linked, st, la)):
  match g:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (x, y) = s
      (stays.after(i, o, lb, st, la, x), stay.after(rest, lb, st, la, y))

# The turn
# --------

def Last(+l: Lk.Linked, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +rt: Ob.Obj, +os: List<&2, Nt.Home>) -> Co.Last<Ob.Obj, Lk.Linked>:
  Co.Last{l, hs, k, Ob.Obj.homes(rt, Nil{}), os, Co.Picked.empty()}

# what is known of the turn t after the turns us, when the engine st has the objects of its program and the linker gave l and os
def Good(+n: Op.Seed<Ob.Obj>, +ds: List<&2, Bk.Def>, +st: En.Engine, +t: Tn.Turn(), +us: Tn.Turns(), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +l: Lk.Linked, +os: List<&2, Nt.Home>) -> Data:
  K.P2(Tt.Asked(t, us, Op.Seed.runtime(Ob.Obj, n)), K.P2(Tt.Right(us, Op.Seed.runtime(Ob.Obj, n)), K.P2(Tt.Told(Con{t, us}, Op.Seed.runtime(Ob.Obj, n)),
    K.P2(La.Program(Tn.Turns.homes(Con{t, us}), hs, Ob.Obj.homes(Tn.Turn.runtime(t), Nil{}), Op.Seed.fuel(Ob.Obj, n), ds), La.Stay(Tn.Turns.homes(Con{t, us}), Last(l, hs, k, Tn.Turn.runtime(t), os), st)))))

def kept.in(+n: Op.Seed<Ob.Obj>, +ds: List<&2, Bk.Def>, +st: En.Engine, +t: Tn.Turn(), +us: Tn.Turns(), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ps: List<&2, Lk.Patch>, +l: Lk.Linked, +os: List<&2, Nt.Home>,
  +el: {Be.LinkOut{ps, l, os, True{}} == Tt.Out(t, us, Op.Seed.runtime(Ob.Obj, n)) : Be.LinkOut<Lk.Linked, Lk.Patch>}, q: Good(n, ds, st, t, us, hs, k, l, os)) ->
  La.Kept.in(Con{t, us}, Last(l, hs, k, Tn.Turn.runtime(t), os), After(Ob.Obj, Ob.Obj, Lk.Linked, st, Last(l, hs, k, Tn.Turn.runtime(t), os)), Op.Seed.runtime(Ob.Obj, n)):
  (asked, (right, (told, (prog, st2)))) = q
  (_, (table, _)) = prog
  (Equal.cong(Be.LinkOut<Lk.Linked, Lk.Patch>, Lk.Linked, o => Tu.Out.linked(Lk.Linked, Lk.Patch, o), Be.LinkOut{ps, l, os, True{}}, Tt.Out(t, us, Op.Seed.runtime(Ob.Obj, n)), el),
    ((asked, (Equal.sym(Bool, True{}, Tu.Out.fits(Lk.Linked, Lk.Patch, Tt.Out(t, us, Op.Seed.runtime(Ob.Obj, n))), Equal.cong(Be.LinkOut<Lk.Linked, Lk.Patch>, Bool, o => Tu.Out.fits(Lk.Linked, Lk.Patch, o), Be.LinkOut{ps, l, os, True{}}, Tt.Out(t, us, Op.Seed.runtime(Ob.Obj, n)), el)), right)), (told,
      (Equal.cong(Be.LinkOut<Lk.Linked, Lk.Patch>, List<&2, Nt.Home>, o => Tu.Out.odd(Lk.Linked, Lk.Patch, o), Be.LinkOut{ps, l, os, True{}}, Tt.Out(t, us, Op.Seed.runtime(Ob.Obj, n)), el),
        ({==}, (St.good.empty(), (table, stay.after(Tn.Turns.homes(Con{t, us}), Last(l, hs, k, Tn.Turn.runtime(t), os), st, Last(l, hs, k, Tn.Turn.runtime(t), os), st2))))))))

def unless.kept(ok: Bool, +n: Op.Seed<Ob.Obj>, +ds: List<&2, Bk.Def>, +g: Op.Ops(Ob.Obj, Lk.Linked), +t: Tn.Turn(), +us: Tn.Turns(), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ps: List<&2, Lk.Patch>, +l: Lk.Linked, +os: List<&2, Nt.Home>,
  +el: {Be.LinkOut{ps, l, os, ok} == Tt.Out(t, us, Op.Seed.runtime(Ob.Obj, n)) : Be.LinkOut<Lk.Linked, Lk.Patch>}, q: Good(n, ds, Op.run(g, n), t, us, hs, k, l, os)) ->
  La.Unless(Bool.not(ok), La.Kept(n, Con{Op.Op.last{False{}, Last(l, hs, k, Tn.Turn.runtime(t), os)}, g}, Con{t, us})):
  match ok:
    case True{}:
      %Equal.sym(Co.Last<Ob.Obj, Lk.Linked>, En.Engine.last(After(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(g, n), Last(l, hs, k, Tn.Turn.runtime(t), os))), Last(l, hs, k, Tn.Turn.runtime(t), os), after.last(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(g, n), Last(l, hs, k, Tn.Turn.runtime(t), os))) :
        La.Kept.in(Con{t, us}, _, After(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(g, n), Last(l, hs, k, Tn.Turn.runtime(t), os)), Op.Seed.runtime(Ob.Obj, n))
      kept.in(n, ds, Op.run(g, n), t, us, hs, k, ps, l, os, el, q)
    case False{}:
      Unit{}

def quiet.has(-ob: Data, -b: Bool, -p: Data, e: {b == False{} : Bool}, u: La.Unless(b, K.P2(ob, p))) -> ob:
  K.p2.fst(ob, p, (%e : La.Unless(_, K.P2(ob, p)); u))

# a program without changes: the engine has each of its objects
def had.of(g: G.Reg(Ob.Obj), +la: Co.Last<Ob.Obj, Lk.Linked>, +st: En.Engine, +e: {En.Last.changes(la) == Co.Picked.empty() : Co.Picked}, s: La.Stay(g, la, st)) -> La.Had(g, st):
  match g:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (a, b) = s
      (_, c) = a
      (_, d) = c
      (quiet.has({En.Engine.object(i, st) == Some{o} : Maybe<&2, Ob.Obj>}, Co.Picked.has(En.Last.changes(la), Be.Home.name(i)), {En.Homes.are_there(Ob.Obj.homes(o, Nil{}), En.Last.homes(la), En.Engine.defs(st)) == True{} : Bool},
        (%Equal.sym(Co.Picked, En.Last.changes(la), Co.Picked.empty(), e) : {Co.Picked.has(_, Be.Home.name(i)) == False{} : Bool}; {==}), d), had.of(rest, la, st, e, b))

# the operations g are h and requests for objects
def Asks(-O: Data, -L: Data, +g: Op.Ops(O, L), +h: Op.Ops(O, L)) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, as => {g == Op.asks(O, L, as, h) : Op.Ops(O, L)}>

# the homes of the new program are those of a fresh compile
def fresh(+n: Op.Seed<Ob.Obj>, +ds: List<&2, Bk.Def>, +g: G.Reg(Ob.Obj), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +rt: Ob.Obj, +e: {rt == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, p: La.Program(g, hs, Ob.Obj.homes(rt, Nil{}), Op.Seed.fuel(Ob.Obj, n), ds)) ->
  {g == La.Fresh.homes(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : G.Reg(Ob.Obj)}:
  +r0 = Op.Seed.runtime(Ob.Obj, n)
  +f = Op.Seed.fuel(Ob.Obj, n)
  La.one_program(f, ds, Ob.Obj.homes(La.Start(r0, f, ds), Nil{}), g, hs, La.Fresh.homes(r0, f, ds), La.Walk.table(Ob.Obj, Bd.Book, La.Fresh.walk(r0, f, ds)), (%e : La.Program(g, hs, Ob.Obj.homes(_, Nil{}), f, ds); p), La.the_fresh_program(r0, f, ds))

# the same, with the parts that the linker gave
def turned(+ps: List<&2, Lk.Patch>, +l: Lk.Linked, +os: List<&2, Nt.Home>, +ok: Bool, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), +g: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(), +t: Tn.Turn(), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ss: List<&2, Nt.Home>, +st: En.Engine,
  +el: {Be.LinkOut{ps, l, os, ok} == Tt.Out(t, us, Op.Seed.runtime(Ob.Obj, n)) : Be.LinkOut<Lk.Linked, Lk.Patch>}, +eh: {ss == Ob.Obj.homes(Tn.Turn.runtime(t), Nil{}) : List<&2, Nt.Home>}, +e: {st == Op.run(g, n) : En.Engine}, +eb: {Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, +ea: La.After(us, ts),
  +er: {Tn.Turn.runtime(t) == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +ew: Asks(Ob.Obj, Lk.Linked, g, h), +q: Good(n, ds, Op.run(g, n), t, us, hs, k, l, os)) ->
  La.Ends(Co.Compiled{ps, En.Engine.with(st, Co.Last{l, hs, k, ss, os, Co.Picked.empty()}), ok}, n, h, ds, ts):
  (+asked, (+right, (+told, (+prog, +stay)))) = q
  +rt = Op.Seed.runtime(Ob.Obj, n)
  +eg = {fresh(n, ds, Tn.Turns.homes(Con{t, us}), hs, Tn.Turn.runtime(t), er, prog) : {Tn.Turns.homes(Con{t, us}) == La.Fresh.homes(rt, Op.Seed.fuel(Ob.Obj, n), ds) : G.Reg(Ob.Obj)}}
  (g, (Co.Last{l, hs, k, ss, os, Co.Picked.empty()}, (t, (us,
    (%Equal.sym(En.Engine, st, Op.run(g, n), e) : La.Turned(ps, En.Engine.with(_, Co.Last{l, hs, k, ss, os, Co.Picked.empty()}), ok, n, h, ds, ts, g, Co.Last{l, hs, k, ss, os, Co.Picked.empty()}, t, us);
     %Equal.sym(List<&2, Nt.Home>, ss, Ob.Obj.homes(Tn.Turn.runtime(t), Nil{}), eh) : La.Turned(ps, En.Engine.with(Op.run(g, n), Co.Last{l, hs, k, _, os, Co.Picked.empty()}), ok, n, h, ds, ts, g, Co.Last{l, hs, k, _, os, Co.Picked.empty()}, t, us);
     ({==}, (eb, (ea, (Equal.cong(Be.LinkOut<Lk.Linked, Lk.Patch>, List<&2, Lk.Patch>, o => Tu.Out.patches(Lk.Linked, Lk.Patch, o), Be.LinkOut{ps, l, os, ok}, Tt.Out(t, us, rt), el),
       (Equal.cong(Be.LinkOut<Lk.Linked, Lk.Patch>, Bool, o => Tu.Out.fits(Lk.Linked, Lk.Patch, o), Be.LinkOut{ps, l, os, ok}, Tt.Out(t, us, rt), el), (asked, (right, (told, (er, (eg,
         ((ew, (%eg : La.Had(_, Op.run(g, n)); had.of(Tn.Turns.homes(Con{t, us}), Last(l, hs, k, Tn.Turn.runtime(t), os), Op.run(g, n), {==}, stay))), unless.kept(ok, n, ds, g, t, us, hs, k, ps, l, os, el, q)))))))))))))))))

# FACT: a compile that takes this step is one turn more
def ends(lo: Be.LinkOut<Lk.Linked, Lk.Patch>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), +g: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(), +t: Tn.Turn(), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ss: List<&2, Nt.Home>, +st: En.Engine,
  +el: {lo == Tt.Out(t, us, Op.Seed.runtime(Ob.Obj, n)) : Be.LinkOut<Lk.Linked, Lk.Patch>}, +eh: {ss == Ob.Obj.homes(Tn.Turn.runtime(t), Nil{}) : List<&2, Nt.Home>}, +e: {st == Op.run(g, n) : En.Engine}, +eb: {Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, +ea: La.After(us, ts),
  +er: {Tn.Turn.runtime(t) == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +ew: Asks(Ob.Obj, Lk.Linked, g, h), q: @+l: Lk.Linked -> @+os: List<&2, Nt.Home> -> Good(n, ds, Op.run(g, n), t, us, hs, k, l, os)) ->
  La.Ends(Co.Compiled.of(Ob.Obj, Ob.Obj, Lk.Linked, Lk.Patch, lo, hs, k, ss, st), n, h, ds, ts):
  match lo:
    case Be.LinkOut{+ps, +l, +os, +ok}:
      turned(ps, l, os, ok, n, h, ds, ts, g, us, t, hs, k, ss, st, el, eh, e, eb, ea, er, ew, q(l, os))

# The engine: a compile ends as one turn
# ======================================
#
# Both kinds of compile end with En.Compiled.of: a step of the linker to a new program. of:
# when this is the program of the book, the compile is one turn more (La.Ends).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../core.bend as Co
import ./sets.bend as St
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/proofs/turns.bend as Tu
import ./told.bend as Tt
import ../../../Compiler/shared.bend as Cfg
import ./prog_one.bend as Pf
import ./turn_plain.bend as Pf2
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

def after.object(-TR: Data, -TO: Data, -TL: Data, h: Nt.Home, st: Co.Engine<TR, TO, TL>, -la: Co.Last<TO, TL>) -> {Co.Engine.object(TR, TO, TL, h, After(TR, TO, TL, st, la)) == Co.Engine.object(TR, TO, TL, h, st) : Maybe<&2, TO>}:
  match h st:
    case Nt.Home.def{_, _} Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}
    case Nt.Home.rt{} Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

# what La.Stays says, when the engine has the object m for the home and the defs es
def Stays(~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, +i: Nt.Home, +o: TO, +lb: Co.Last<TO, TL>, m: Maybe<&2, TO>, +es: Nm.Trie<Bk.Def>) -> Data:
  K.P2({Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, Co.Last.homes(TO, TL, lb))) == Some{o} : Maybe<&2, TO>}, K.P2({Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, Co.Last.homes(TO, TL, lb)), i, Co.Last.homes(TO, TL, lb), Co.Last.start(TO, TL, lb)) == True{} : Bool}, La.Unless(Co.Picked.has(Co.Last.changes(TO, TL, lb), Be.Home.name(i)), K.P2({m == Some{o} : Maybe<&2, TO>}, {Co.Homes.are_there(TO, hom(o), Co.Last.homes(TO, TL, lb), es) == True{} : Bool}))))

def stays.after(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, +i: Nt.Home, +o: TO, +lb: Co.Last<TO, TL>, +st: Co.Engine<TR, TO, TL>, +la: Co.Last<TO, TL>, s: La.Stays(~TR, ~TO, ~TL, ~hom, ~nam, i, o, lb, st)) -> La.Stays(~TR, ~TO, ~TL, ~hom, ~nam, i, o, lb, After(TR, TO, TL, st, la)):
  %Equal.sym(Maybe<&2, TO>, Co.Engine.object(TR, TO, TL, i, After(TR, TO, TL, st, la)), Co.Engine.object(TR, TO, TL, i, st), after.object(TR, TO, TL, i, st, la)) : Stays(~TO, ~TL, ~hom, ~nam, i, o, lb, _, Co.Engine.defs(TR, TO, TL, After(TR, TO, TL, st, la)))
  %Equal.sym(Nm.Trie<Bk.Def>, Co.Engine.defs(TR, TO, TL, After(TR, TO, TL, st, la)), Co.Engine.defs(TR, TO, TL, st), after.defs(TR, TO, TL, st, la)) : Stays(~TO, ~TL, ~hom, ~nam, i, o, lb, Co.Engine.object(TR, TO, TL, i, st), _)
  s

def stay.after(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, g: G.Reg(TO), +lb: Co.Last<TO, TL>, +st: Co.Engine<TR, TO, TL>, +la: Co.Last<TO, TL>, s: La.Stay(~TR, ~TO, ~TL, ~hom, ~nam, g, lb, st)) -> La.Stay(~TR, ~TO, ~TL, ~hom, ~nam, g, lb, After(TR, TO, TL, st, la)):
  match g:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (x, y) = s
      (stays.after(~TR, ~TO, ~TL, ~hom, ~nam, i, o, lb, st, la, x), stay.after(~TR, ~TO, ~TL, ~hom, ~nam, rest, lb, st, la, y))

# The turn
# --------

def Last(~TR: Data, ~TO: Data, ~TL: Data, ~sth: TR -> List<&2, Nt.Home>, +l: TL, +hs: Hm.Homes<Wk.Seen<TO>>, +k: Nat, +rt: TR, +os: List<&2, Nt.Home>) -> Co.Last<TO, TL>:
  Co.Last{l, hs, k, sth(rt), os, Co.Picked.empty()}

# what is known of the turn t after the turns us, when the engine st has the objects of its program and the linker gave l and os
def Good(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, +n: Op.Seed<TR>, +ds: List<&2, Bk.Def>, +st: Co.Engine<TR, TO, TL>, +t: Tn.Turn(TR, TO), +us: Tn.Turns(TR, TO), +hs: Hm.Homes<Wk.Seen<TO>>, +k: Nat, +l: TL, +os: List<&2, Nt.Home>) -> Data:
  K.P2(Tt.Asked(~TR, ~TO, ~mk, ~str, t, us, Op.Seed.runtime(TR, n)), K.P2(Tt.Right(~TR, ~TO, ~TL, ~P, ~mk, ~str, ~emp, ~lnk, us, Op.Seed.runtime(TR, n)), K.P2(Tt.Told(~TR, ~TO, ~TL, ~P, ~hom, ~emp, ~lnk, Con{t, us}, Op.Seed.runtime(TR, n)), K.P2(La.Program(~lim, ~TO, ~mk, ~hom, ~nam, Tn.Turns.homes(TR, TO, Con{t, us}), hs, sth(Tn.Turn.runtime(TR, TO, t)), Op.Seed.fuel(TR, n), ds), La.Stay(~TR, ~TO, ~TL, ~hom, ~nam, Tn.Turns.homes(TR, TO, Con{t, us}), Last(~TR, ~TO, ~TL, ~sth, l, hs, k, Tn.Turn.runtime(TR, TO, t), os), st)))))

def kept.in(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, +n: Op.Seed<TR>, +ds: List<&2, Bk.Def>, +st: Co.Engine<TR, TO, TL>, +t: Tn.Turn(TR, TO), +us: Tn.Turns(TR, TO), +hs: Hm.Homes<Wk.Seen<TO>>, +k: Nat, +ps: List<&2, P>, +l: TL, +os: List<&2, Nt.Home>,
  +el: {Be.LinkOut{ps, l, os, True{}} == Tt.Out(~TR, ~TO, ~TL, ~P, ~emp, ~lnk, t, us, Op.Seed.runtime(TR, n)) : Be.LinkOut<TL, P>}, q: Good(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, ds, st, t, us, hs, k, l, os)) ->
  La.Kept.in(~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Con{t, us}, Last(~TR, ~TO, ~TL, ~sth, l, hs, k, Tn.Turn.runtime(TR, TO, t), os), After(TR, TO, TL, st, Last(~TR, ~TO, ~TL, ~sth, l, hs, k, Tn.Turn.runtime(TR, TO, t), os)), Op.Seed.runtime(TR, n)):
  (asked, (right, (told, (prog, st2)))) = q
  (_, (table, _)) = prog
  (Equal.cong(Be.LinkOut<TL, P>, TL, o => Tu.Out.linked(TL, P, o), Be.LinkOut{ps, l, os, True{}}, Tt.Out(~TR, ~TO, ~TL, ~P, ~emp, ~lnk, t, us, Op.Seed.runtime(TR, n)), el),
    ((asked, (Equal.sym(Bool, True{}, Tu.Out.fits(TL, P, Tt.Out(~TR, ~TO, ~TL, ~P, ~emp, ~lnk, t, us, Op.Seed.runtime(TR, n))), Equal.cong(Be.LinkOut<TL, P>, Bool, o => Tu.Out.fits(TL, P, o), Be.LinkOut{ps, l, os, True{}}, Tt.Out(~TR, ~TO, ~TL, ~P, ~emp, ~lnk, t, us, Op.Seed.runtime(TR, n)), el)), right)), (told,
      (Equal.cong(Be.LinkOut<TL, P>, List<&2, Nt.Home>, o => Tu.Out.odd(TL, P, o), Be.LinkOut{ps, l, os, True{}}, Tt.Out(~TR, ~TO, ~TL, ~P, ~emp, ~lnk, t, us, Op.Seed.runtime(TR, n)), el),
        ({==}, (St.good.empty(), (table, stay.after(~TR, ~TO, ~TL, ~hom, ~nam, Tn.Turns.homes(TR, TO, Con{t, us}), Last(~TR, ~TO, ~TL, ~sth, l, hs, k, Tn.Turn.runtime(TR, TO, t), os), st, Last(~TR, ~TO, ~TL, ~sth, l, hs, k, Tn.Turn.runtime(TR, TO, t), os), st2))))))))

def unless.kept(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, ok: Bool, +n: Op.Seed<TR>, +ds: List<&2, Bk.Def>, +g: Op.Ops(TO, TL), +t: Tn.Turn(TR, TO), +us: Tn.Turns(TR, TO), +hs: Hm.Homes<Wk.Seen<TO>>, +k: Nat, +ps: List<&2, P>, +l: TL, +os: List<&2, Nt.Home>,
  +el: {Be.LinkOut{ps, l, os, ok} == Tt.Out(~TR, ~TO, ~TL, ~P, ~emp, ~lnk, t, us, Op.Seed.runtime(TR, n)) : Be.LinkOut<TL, P>}, q: Good(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, ds, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), t, us, hs, k, l, os)) ->
  La.Unless(Bool.not(ok), La.Kept(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, Con{Op.Op.last{False{}, Last(~TR, ~TO, ~TL, ~sth, l, hs, k, Tn.Turn.runtime(TR, TO, t), os)}, g}, Con{t, us})):
  match ok:
    case True{}:
      %Equal.sym(Co.Last<TO, TL>, Co.Engine.last(TR, TO, TL, After(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), Last(~TR, ~TO, ~TL, ~sth, l, hs, k, Tn.Turn.runtime(TR, TO, t), os))), Last(~TR, ~TO, ~TL, ~sth, l, hs, k, Tn.Turn.runtime(TR, TO, t), os), after.last(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), Last(~TR, ~TO, ~TL, ~sth, l, hs, k, Tn.Turn.runtime(TR, TO, t), os))) :
        La.Kept.in(~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Con{t, us}, _, After(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), Last(~TR, ~TO, ~TL, ~sth, l, hs, k, Tn.Turn.runtime(TR, TO, t), os)), Op.Seed.runtime(TR, n))
      kept.in(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, ds, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), t, us, hs, k, ps, l, os, el, q)
    case False{}:
      Unit{}

def quiet.has(-ob: Data, -b: Bool, -p: Data, e: {b == False{} : Bool}, u: La.Unless(b, K.P2(ob, p))) -> ob:
  K.p2.fst(ob, p, (%e : La.Unless(_, K.P2(ob, p)); u))

# a program without changes: the engine has each of its objects
def had.of(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, g: G.Reg(TO), +la: Co.Last<TO, TL>, +st: Co.Engine<TR, TO, TL>, +e: {Co.Last.changes(TO, TL, la) == Co.Picked.empty() : Co.Picked}, s: La.Stay(~TR, ~TO, ~TL, ~hom, ~nam, g, la, st)) -> La.Had(TR, TO, TL, g, st):
  match g:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (a, b) = s
      (_, c) = a
      (_, d) = c
      (quiet.has({Co.Engine.object(TR, TO, TL, i, st) == Some{o} : Maybe<&2, TO>}, Co.Picked.has(Co.Last.changes(TO, TL, la), Be.Home.name(i)), {Co.Homes.are_there(TO, hom(o), Co.Last.homes(TO, TL, la), Co.Engine.defs(TR, TO, TL, st)) == True{} : Bool}, (%Equal.sym(Co.Picked, Co.Last.changes(TO, TL, la), Co.Picked.empty(), e) : {Co.Picked.has(_, Be.Home.name(i)) == False{} : Bool}; {==}), d), had.of(~TR, ~TO, ~TL, ~hom, ~nam, rest, la, st, e, b))

# the operations g are h and requests for objects
def Asks(-O: Data, -L: Data, +g: Op.Ops(O, L), +h: Op.Ops(O, L)) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, as => {g == Op.asks(O, L, as, h) : Op.Ops(O, L)}>

# the homes of the new program are those of a fresh compile
def fresh(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, +n: Op.Seed<TR>, +ds: List<&2, Bk.Def>, +g: G.Reg(TO), +hs: Hm.Homes<Wk.Seen<TO>>, +rt: TR, +e: {rt == La.Start(~lim, ~TR, ~TO, ~str, Op.Seed.runtime(TR, n), Op.Seed.fuel(TR, n), ds) : TR}, p: La.Program(~lim, ~TO, ~mk, ~hom, ~nam, g, hs, sth(rt), Op.Seed.fuel(TR, n), ds)) ->
  {g == La.Fresh.homes(~lim, ~TR, ~TO, ~mk, ~hom, ~sth, ~str, Op.Seed.runtime(TR, n), Op.Seed.fuel(TR, n), ds) : G.Reg(TO)}:
  +r0 = Op.Seed.runtime(TR, n)
  +f = Op.Seed.fuel(TR, n)
  La.one_program(~lim, ~TO, ~mk, ~hom, ~nam, ~namin, f, ds, sth(La.Start(~lim, ~TR, ~TO, ~str, r0, f, ds)), g, hs, La.Fresh.homes(~lim, ~TR, ~TO, ~mk, ~hom, ~sth, ~str, r0, f, ds), La.Walk.table(TO, Bd.Book, La.Fresh.walk(~lim, ~TR, ~TO, ~mk, ~hom, ~sth, ~str, r0, f, ds)), (%e : La.Program(~lim, ~TO, ~mk, ~hom, ~nam, g, hs, sth(_), f, ds); p), La.the_fresh_program(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~namof, r0, f, ds))

# the same, with the parts that the linker gave
def turned(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, +ps: List<&2, P>, +l: TL, +os: List<&2, Nt.Home>, +ok: Bool, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(TR, TO), +g: Op.Ops(TO, TL), +us: Tn.Turns(TR, TO), +t: Tn.Turn(TR, TO), +hs: Hm.Homes<Wk.Seen<TO>>, +k: Nat, +ss: List<&2, Nt.Home>, +st: Co.Engine<TR, TO, TL>,
  +el: {Be.LinkOut{ps, l, os, ok} == Tt.Out(~TR, ~TO, ~TL, ~P, ~emp, ~lnk, t, us, Op.Seed.runtime(TR, n)) : Be.LinkOut<TL, P>}, +eh: {ss == sth(Tn.Turn.runtime(TR, TO, t)) : List<&2, Nt.Home>}, +e: {st == Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n) : Co.Engine<TR, TO, TL>}, +eb: {Op.book(TO, TL, g) == Op.book(TO, TL, h) : List<&2, Bk.Def>}, +ea: La.After(TR, TO, us, ts),
  +er: {Tn.Turn.runtime(TR, TO, t) == La.Start(~lim, ~TR, ~TO, ~str, Op.Seed.runtime(TR, n), Op.Seed.fuel(TR, n), ds) : TR}, +ew: Asks(TO, TL, g, h), +q: Good(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, ds, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), t, us, hs, k, l, os)) ->
  La.Ends(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Co.Compiled{ps, Co.Engine.with(TR, TO, TL, st, Co.Last{l, hs, k, ss, os, Co.Picked.empty()}), ok}, n, h, ds, ts):
  (+asked, (+right, (+told, (+prog, +stay)))) = q
  +rt = Op.Seed.runtime(TR, n)
  +eg = {fresh(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~namin, ~namof, n, ds, Tn.Turns.homes(TR, TO, Con{t, us}), hs, Tn.Turn.runtime(TR, TO, t), er, prog) : {Tn.Turns.homes(TR, TO, Con{t, us}) == La.Fresh.homes(~lim, ~TR, ~TO, ~mk, ~hom, ~sth, ~str, rt, Op.Seed.fuel(TR, n), ds) : G.Reg(TO)}}
  (g, (Co.Last{l, hs, k, ss, os, Co.Picked.empty()}, (t, (us,
    (%Equal.sym(Co.Engine<TR, TO, TL>, st, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), e) : La.Turned(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ps, Co.Engine.with(TR, TO, TL, _, Co.Last{l, hs, k, ss, os, Co.Picked.empty()}), ok, n, h, ds, ts, g, Co.Last{l, hs, k, ss, os, Co.Picked.empty()}, t, us);
     %Equal.sym(List<&2, Nt.Home>, ss, sth(Tn.Turn.runtime(TR, TO, t)), eh) : La.Turned(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ps, Co.Engine.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), Co.Last{l, hs, k, _, os, Co.Picked.empty()}), ok, n, h, ds, ts, g, Co.Last{l, hs, k, _, os, Co.Picked.empty()}, t, us);
     ({==}, (eb, (ea, (Equal.cong(Be.LinkOut<TL, P>, List<&2, P>, o => Tu.Out.patches(TL, P, o), Be.LinkOut{ps, l, os, ok}, Tt.Out(~TR, ~TO, ~TL, ~P, ~emp, ~lnk, t, us, rt), el),
       (Equal.cong(Be.LinkOut<TL, P>, Bool, o => Tu.Out.fits(TL, P, o), Be.LinkOut{ps, l, os, ok}, Tt.Out(~TR, ~TO, ~TL, ~P, ~emp, ~lnk, t, us, rt), el), (asked, (right, (told, (er, (eg,
         ((ew, (%eg : La.Had(TR, TO, TL, _, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n)); had.of(~TR, ~TO, ~TL, ~hom, ~nam, Tn.Turns.homes(TR, TO, Con{t, us}), Last(~TR, ~TO, ~TL, ~sth, l, hs, k, Tn.Turn.runtime(TR, TO, t), os), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), {==}, stay))), unless.kept(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ok, n, ds, g, t, us, hs, k, ps, l, os, el, q)))))))))))))))))

# FACT: a compile that takes this step is one turn more
def ends(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, lo: Be.LinkOut<TL, P>, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(TR, TO), +g: Op.Ops(TO, TL), +us: Tn.Turns(TR, TO), +t: Tn.Turn(TR, TO), +hs: Hm.Homes<Wk.Seen<TO>>, +k: Nat, +ss: List<&2, Nt.Home>, +st: Co.Engine<TR, TO, TL>,
  +el: {lo == Tt.Out(~TR, ~TO, ~TL, ~P, ~emp, ~lnk, t, us, Op.Seed.runtime(TR, n)) : Be.LinkOut<TL, P>}, +eh: {ss == sth(Tn.Turn.runtime(TR, TO, t)) : List<&2, Nt.Home>}, +e: {st == Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n) : Co.Engine<TR, TO, TL>}, +eb: {Op.book(TO, TL, g) == Op.book(TO, TL, h) : List<&2, Bk.Def>}, +ea: La.After(TR, TO, us, ts),
  +er: {Tn.Turn.runtime(TR, TO, t) == La.Start(~lim, ~TR, ~TO, ~str, Op.Seed.runtime(TR, n), Op.Seed.fuel(TR, n), ds) : TR}, +ew: Asks(TO, TL, g, h), q: @+l: TL -> @+os: List<&2, Nt.Home> -> Good(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, ds, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), t, us, hs, k, l, os)) ->
  La.Ends(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Co.Compiled.of(TR, TO, TL, P, lo, hs, k, ss, st), n, h, ds, ts):
  match lo:
    case Be.LinkOut{+ps, +l, +os, +ok}:
      turned(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~namof, ps, l, os, ok, n, h, ds, ts, g, us, t, hs, k, ss, st, el, eh, e, eb, ea, er, ew, q(l, os))

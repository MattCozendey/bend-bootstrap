# The engine: what a compile asks the optimizer for
# =================================================
#
# A compile only adds objects (compile.after). It puts each side that it makes into a list, and
# a side that the engine has already is not made (in that list there is no such side: the proof
# is in Session/Server, where the law is).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/shared/proofs/home_order.bend as O
import ../../../Shared/proofs/kit.bend as K
import ../core.bend as Co
import ./sets.bend as St
import ./moves.bend as Mv
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./again.bend as Ag
import ./tab_history.bend as Hi
import ./group.bend as Gr
import ./group_move.bend as Gm
import ./session.bend as Se
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/homes.bend as Hm
import ../../../Compiler/shared.bend as Cfg
import ../../../Targets/shared/backend.bend as Be
import ../../../Compiler/Names/impl.bend as Nm
import ./owed.bend as Ow
import ./turn_next.bend as Pf

# Sides that are there
# --------------------

# the engine st has an object for the side s of the def k
def Present(-TR: Data, -TO: Data, -TL: Data, +st: Co.Engine<TR, TO, TL>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, TO, o => {Co.Engine.object(TR, TO, TL, Nt.Home.def{s, k}, st) == Some{o} : Maybe<&2, TO>}>

def present.made(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +as: List<&2, Nt.Home>, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +r: Nt.Side, +j: List<&2, Word(8n)>, +s: Nt.Side, +k: List<&2, Word(8n)>, p: Present(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n), s, k)) -> Present(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, Con{Nt.Home.def{r, j}, as}, h), n), s, k):
  (+o, e) = p
  (o, La.an_object_stays(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, Op.asks(TO, TL, as, h), r, j, Nt.Home.def{s, k}, o, e))

# requests for objects keep it
def present.asks(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, as: List<&2, Nt.Home>, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +s: Nt.Side, +k: List<&2, Word(8n)>, p: Present(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k)) -> Present(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n), s, k):
  match as:
    case Nil{}:
      p
    case Con{Nt.Home.rt{}, +rest}:
      present.asks(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, h, n, s, k, p)
    case Con{Nt.Home.def{+r, +j}, +rest}:
      present.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, h, n, r, j, s, k, present.asks(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, h, n, s, k, p))

def map.some(-TO: Data, x: Maybe<&2, Wk.Out<TO>>, -y: Maybe<&2, Wk.Out<TO>>, +ob: TO, ex: {y == x : Maybe<&2, Wk.Out<TO>>}, e: {Maybe.map(&2, Wk.Out<TO>, TO, o => Wk.Out.obj(TO, o), x) == Some{ob} : Maybe<&2, TO>}) -> Sigma<&2, &2, Wk.Out<TO>, o => {y == Some{o} : Maybe<&2, Wk.Out<TO>>}>:
  match x:
    case Some{+o}:
      (o, ex)
    case None{}:
      K.none.some(TO, Sigma<&2, &2, Wk.Out<TO>, o => {y == Some{o} : Maybe<&2, Wk.Out<TO>>}>, ob, e)

def move.with(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +m: Mv.Move, +ks: List<&2, List<&2, Word(8n)>>, +cl: Gr.Closed(ks, ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), +u: Gm.Stay(ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), +sq: {Ag.Same(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)) == True{} : Bool}, +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, +ob: TO,
  +e: {Co.Engine.object(TR, TO, TL, Nt.Home.def{s, k}, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)) == Some{ob} : Maybe<&2, TO>}, q: Sigma<&2, &2, Wk.Out<TO>, o => {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s) == Some{o} : Maybe<&2, Wk.Out<TO>>}>) -> Present(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), s, k):
  (+o, +eo) = q
  (ob, (%Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Gm.entry.stays(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, m, ks, cl, u, sq, k, i, s, o, eo)) : {Maybe.map(&2, Wk.Out<TO>, TO, x => Wk.Out.obj(TO, x), Co.Entry.out(TO, _, s)) == Some{ob} : Maybe<&2, TO>}; e))

# FACT: and so does a move that leaves its group as it is, and what our solver says
def present.move(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +m: Mv.Move, +ks: List<&2, List<&2, Word(8n)>>, +cl: Gr.Closed(ks, ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), +u: Gm.Stay(ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), +sq: {Ag.Same(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)) == True{} : Bool}, +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, p: Present(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k)) ->
  Present(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), s, k):
  (+ob, +e) = p
  move.with(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, m, ks, cl, u, sq, k, i, s, ob, e, map.some(TO, Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s), Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s), ob, {==}, e))

# a side without an entry is not there
def absent(-TR: Data, -TO: Data, -TL: Data, -G: Type, +st: Co.Engine<TR, TO, TL>, +s: Nt.Side, +k: List<&2, Word(8n)>, e: {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, st, k), s) == None{} : Maybe<&2, Wk.Out<TO>>}, p: Present(TR, TO, TL, st, s, k)) -> G:
  (+o, f) = p
  K.none.some(TO, G, o, (%e : {Maybe.map(&2, Wk.Out<TO>, TO, x => Wk.Out.obj(TO, x), _) == Some{o} : Maybe<&2, TO>}; f))

# The end of a compile
# --------------------

def Ended(-R: Data, -TO: Data, -L: Data, +st: Co.Engine<R, TO, L>, +la: Co.Last<TO, L>, pl: Bool) -> Co.Engine<R, TO, L>:
  Co.Engine.linked(R, TO, L, Co.Engine.with(R, TO, L, st, la), pl)

def object.ended(-TR: Data, -TO: Data, -TL: Data, i: Nt.Home, st: Co.Engine<TR, TO, TL>, -la: Co.Last<TO, TL>, -pl: Bool) -> {Co.Engine.object(TR, TO, TL, i, Ended(TR, TO, TL, st, la, pl)) == Co.Engine.object(TR, TO, TL, i, st) : Maybe<&2, TO>}:
  match i st:
    case Nt.Home.def{_, _} Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}
    case Nt.Home.rt{} Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def present.ended(-TR: Data, -TO: Data, -TL: Data, +st: Co.Engine<TR, TO, TL>, +la: Co.Last<TO, TL>, +pl: Bool, +s: Nt.Side, +k: List<&2, Word(8n)>, p: Present(TR, TO, TL, st, s, k)) -> Present(TR, TO, TL, Ended(TR, TO, TL, st, la, pl), s, k):
  (+o, e) = p
  (o, Equal.trans(Maybe<&2, TO>, Co.Engine.object(TR, TO, TL, Nt.Home.def{s, k}, Ended(TR, TO, TL, st, la, pl)), Co.Engine.object(TR, TO, TL, Nt.Home.def{s, k}, st), Some{o}, object.ended(TR, TO, TL, Nt.Home.def{s, k}, st, la, pl), e))

def had.ended(-TR: Data, -TO: Data, -TL: Data, g: G.Reg(TO), +st: Co.Engine<TR, TO, TL>, +la: Co.Last<TO, TL>, +pl: Bool, h: La.Had(TR, TO, TL, g, st)) -> La.Had(TR, TO, TL, g, Ended(TR, TO, TL, st, la, pl)):
  match g:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (a, b) = h
      (Equal.trans(Maybe<&2, TO>, Co.Engine.object(TR, TO, TL, i, Ended(TR, TO, TL, st, la, pl)), Co.Engine.object(TR, TO, TL, i, st), Some{o}, object.ended(TR, TO, TL, i, st, la, pl), a), had.ended(TR, TO, TL, rest, st, la, pl, b))

# the engine st1 after a compile of the engine of the operations h, whose book is ds
def After(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, +st1: Co.Engine<TR, TO, TL>, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, as => Sigma<&2, &2, Co.Last<TO, TL>, la => Sigma<&2, &2, Bool, pl =>
    K.P2({st1 == Ended(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n), la, pl) : Co.Engine<TR, TO, TL>}, La.Had(TR, TO, TL, La.Fresh.homes(~lim, ~TR, ~TO, ~mk, ~hom, ~sth, ~str, Op.Seed.runtime(TR, n), Op.Seed.fuel(TR, n), ds), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n)))>>>

# the engine st after a compile whose program fits, ok, or does not. A program that does not fit goes out without the optimizer
def Final(~TR: Data, ~TO: Data, ~TL: Data, ~emp: TR -> TL, ok: Bool, +st: Co.Engine<TR, TO, TL>) -> Co.Engine<TR, TO, TL>:
  match ok:
    case True{}:
      Co.Engine.linked(TR, TO, TL, st, False{})
    case False{}:
      Co.Engine.linked(TR, TO, TL, Co.Engine.with(TR, TO, TL, st, Co.Last.none(TO, TL, emp(Co.Engine.runtime(TR, TO, TL, st)))), True{})

def Tried.final(~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~emp: TR -> TL, c: La.Tried(TR, TO, TL, P)) -> Co.Engine<TR, TO, TL>:
  match c:
    case Co.Compiled{_, st, ok}:
      Final(~TR, ~TO, ~TL, ~emp, ok, st)

def after.if(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ok: Bool, +st: Co.Engine<TR, TO, TL>, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +g: Op.Ops(TO, TL), +la: Co.Last<TO, TL>, +e1: {st == Co.Engine.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), la) : Co.Engine<TR, TO, TL>}, a: La.Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~sth, ~str, ~emp, n, h, ds, g)) -> After(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~sth, ~str, ~emp, Final(~TR, ~TO, ~TL, ~emp, ok, st), n, h, ds):
  match ok:
    case True{}:
      (q, d) = a
      (+as, eg0) = q
      +eg = {eg0 : {g == Op.asks(TO, TL, as, h) : Op.Ops(TO, TL)}}
      %Equal.sym(Co.Engine<TR, TO, TL>, st, Co.Engine.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), la), e1) : After(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~sth, ~str, ~emp, Co.Engine.linked(TR, TO, TL, _, False{}), n, h, ds)
      (as, (la, (False{}, ((%eg : {Ended(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), la, False{}) == Ended(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, _, n), la, False{}) : Co.Engine<TR, TO, TL>}; {==}), (%eg : La.Had(TR, TO, TL, La.Fresh.homes(~lim, ~TR, ~TO, ~mk, ~hom, ~sth, ~str, Op.Seed.runtime(TR, n), Op.Seed.fuel(TR, n), ds), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, _, n)); d)))))
    case False{}:
      (q, d) = a
      (+as, eg0) = q
      +eg = {eg0 : {g == Op.asks(TO, TL, as, h) : Op.Ops(TO, TL)}}
      +no = Co.Last.none(TO, TL, emp(Co.Engine.runtime(TR, TO, TL, st)))
      %Equal.sym(Co.Engine<TR, TO, TL>, Co.Engine.with(TR, TO, TL, st, no), Co.Engine.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), no), (%Equal.sym(Co.Engine<TR, TO, TL>, st, Co.Engine.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), la), e1) : {Co.Engine.with(TR, TO, TL, _, no) == Co.Engine.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), no) : Co.Engine<TR, TO, TL>}; Se.with.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), la, no))) : After(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~sth, ~str, ~emp, Co.Engine.linked(TR, TO, TL, _, True{}), n, h, ds)
      (as, (no, (True{}, ((%eg : {Ended(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), no, True{}) == Ended(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, _, n), no, True{}) : Co.Engine<TR, TO, TL>}; {==}), (%eg : La.Had(TR, TO, TL, La.Fresh.homes(~lim, ~TR, ~TO, ~mk, ~hom, ~sth, ~str, Op.Seed.runtime(TR, n), Op.Seed.fuel(TR, n), ds), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, _, n)); d)))))

def after.ends(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, c: La.Tried(TR, TO, TL, P), +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(TR, TO), e: La.Ends(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, n, h, ds, ts)) -> After(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~sth, ~str, ~emp, Tried.final(~TR, ~TO, ~TL, ~P, ~emp, c), n, h, ds):
  match c:
    case Co.Compiled{_, +st, +ok}:
      (+g, x1) = e
      (+la, x2) = x1
      (_, x3) = x2
      (_, x4) = x3
      (+e1, y1) = x4
      (_, y2) = y1
      (_, y3) = y2
      (_, y4) = y3
      (_, y5) = y4
      (_, y6) = y5
      (_, y7) = y6
      (_, y8) = y7
      (_, y9) = y8
      (_, z0) = y9
      (a, _) = z0
      after.if(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~sth, ~str, ~emp, ok, st, n, h, ds, g, la, e1, a)

# FACT: a compile asks for objects, and ends with those of the whole program
def try.after(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, ~hdefs: @o: TO -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, ~none0: @r: TR -> @-fs: List<&2, Nt.Fun> -> {emp(str(r, fs)) == emp(r) : TL}, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(TR, TO), +same: Op.Same(TO, TL, ds, h), kept: La.Kept(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, h, ts)) -> After(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~sth, ~str, ~emp, Tried.final(~TR, ~TO, ~TL, ~P, ~emp, Co.Engine.try(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~str, ~sth, ~emp, ~lnk, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), n, h, ds):
  after.ends(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Co.Engine.try(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~str, ~sth, ~emp, ~lnk, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), n, h, ds, ts, La.a_compile_is_a_turn(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~hdefs, ~namof, ~none0, n, h, ds, same, ts, kept))

# The engine goes on
# ------------------

# the engine st went through some operations, whose book is ds, and its last program has turns
def Goes(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, +st: Co.Engine<TR, TO, TL>, +n: Op.Seed<TR>, +ds: List<&2, Bk.Def>) -> Data:
  Sigma<&2, &2, Op.Ops(TO, TL), h => Sigma<&2, &2, Tn.Turns(TR, TO), us =>
    K.P2({st == Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n) : Co.Engine<TR, TO, TL>}, K.P2(La.Kept(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, h, us), {Op.book(TO, TL, h) == ds : List<&2, Bk.Def>}))>>

# an engine without a last program has no turns
def none.kept(-TR: Data, -TO: Data, -TL: Data, st: Co.Engine<TR, TO, TL>, -l: TL) -> {Co.Last.rank(TO, TL, Co.Engine.last(TR, TO, TL, Co.Engine.linked(TR, TO, TL, Co.Engine.with(TR, TO, TL, st, Co.Last.none(TO, TL, l)), True{}))) == 0n : Nat}:
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def goes.if(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, ok: Bool, +st: Co.Engine<TR, TO, TL>, +n: Op.Seed<TR>, +ds: List<&2, Bk.Def>, +g: Op.Ops(TO, TL), +la: Co.Last<TO, TL>, +ts: Tn.Turns(TR, TO), +e1: {st == Co.Engine.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), la) : Co.Engine<TR, TO, TL>}, +eb: {Op.book(TO, TL, g) == ds : List<&2, Bk.Def>},
  k: La.Unless(Bool.not(ok), La.Kept(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, Con{Op.Op.last{False{}, la}, g}, ts))) -> Goes(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Final(~TR, ~TO, ~TL, ~emp, ok, st), n, ds):
  match ok:
    case True{}:
      (Con{Op.Op.last{False{}, la}, g}, (ts, (Equal.cong(Co.Engine<TR, TO, TL>, Co.Engine<TR, TO, TL>, x => Co.Engine.linked(TR, TO, TL, x, False{}), st, Co.Engine.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), la), e1), (k, eb))))
    case False{}:
      +no = Co.Last.none(TO, TL, emp(Co.Engine.runtime(TR, TO, TL, st)))
      (Con{Op.Op.last{True{}, no}, g}, (Nil{}, (Equal.cong(Co.Engine<TR, TO, TL>, Co.Engine<TR, TO, TL>, x => Co.Engine.linked(TR, TO, TL, x, True{}), Co.Engine.with(TR, TO, TL, st, no), Co.Engine.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), no),
        (%Equal.sym(Co.Engine<TR, TO, TL>, st, Co.Engine.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), la), e1) : {Co.Engine.with(TR, TO, TL, _, no) == Co.Engine.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), no) : Co.Engine<TR, TO, TL>}; Se.with.with(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), la, no))), (none.kept(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, n), emp(Co.Engine.runtime(TR, TO, TL, st))), eb))))

def goes.ends(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, c: La.Tried(TR, TO, TL, P), +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(TR, TO), e: La.Ends(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, n, h, ds, ts)) -> Goes(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Tried.final(~TR, ~TO, ~TL, ~P, ~emp, c), n, Op.book(TO, TL, h)):
  match c:
    case Co.Compiled{_, +st, +ok}:
      (+g, (+la, (+t, (+us, (+e1, (+eb, (_, (_, (_, (_, (_, (_, (_, (_, (_, k))))))))))))))) = e
      goes.if(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ok, st, n, Op.book(TO, TL, h), g, la, Con{t, us}, e1, eb, k)

# FACT: and so does an engine after a compile
def try.goes(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: TR -> List<&2, Nt.Home>, ~str: TR -> List<&2, Nt.Fun> -> TR, ~emp: TR -> TL, ~lnk: TL -> TR -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, ~hdefs: @o: TO -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, ~none0: @r: TR -> @-fs: List<&2, Nt.Fun> -> {emp(str(r, fs)) == emp(r) : TL}, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(TR, TO), +same: Op.Same(TO, TL, ds, h), kept: La.Kept(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, h, ts)) -> Goes(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Tried.final(~TR, ~TO, ~TL, ~P, ~emp, Co.Engine.try(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~str, ~sth, ~emp, ~lnk, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), n, Op.book(TO, TL, h)):
  goes.ends(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Co.Engine.try(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~str, ~sth, ~emp, ~lnk, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), n, h, ds, ts, La.a_compile_is_a_turn(~lim, ~TR, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~hdefs, ~namof, ~none0, n, h, ds, same, ts, kept))

# Programs
# --------

def had.if(-TR: Data, -TO: Data, -TL: Data, c: Cmp, +h: Nt.Home, +i: Nt.Home, +q: TO, +o: TO, -m: Maybe<&2, Nb.Part>, +st: Co.Engine<TR, TO, TL>, ec: {Hm.Home.cmp(h, i) == c : Cmp}, e: {G.Its(TO, Lb.Sorted.find.if(Nb.Part, c, Pt.Part{i, q}, u => m)) == Some{o} : Maybe<&2, TO>}, a: {Co.Engine.object(TR, TO, TL, i, st) == Some{q} : Maybe<&2, TO>},
  more: ({G.Its(TO, m) == Some{o} : Maybe<&2, TO>} -> {Co.Engine.object(TR, TO, TL, h, st) == Some{o} : Maybe<&2, TO>})) -> {Co.Engine.object(TR, TO, TL, h, st) == Some{o} : Maybe<&2, TO>}:
  match c:
    case LT{}:
      K.none.some(TO, {Co.Engine.object(TR, TO, TL, h, st) == Some{o} : Maybe<&2, TO>}, o, e)
    case EQ{}:
      %K.some.inj(TO, q, o, e) : {Co.Engine.object(TR, TO, TL, h, st) == Some{_} : Maybe<&2, TO>}
      %Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : {Co.Engine.object(TR, TO, TL, _, st) == Some{q} : Maybe<&2, TO>}
      a
    case GT{}:
      more(e)

# FACT: an engine that has the objects of a program has the one of each of its homes
def had.at(-TR: Data, -TO: Data, -TL: Data, gs: G.Reg(TO), +h: Nt.Home, +o: TO, e: {G.Get(TO, gs, h) == Some{o} : Maybe<&2, TO>}, +st: Co.Engine<TR, TO, TL>, d: La.Had(TR, TO, TL, gs, st)) -> {Co.Engine.object(TR, TO, TL, h, st) == Some{o} : Maybe<&2, TO>}:
  match gs:
    case Nil{}:
      K.none.some(TO, {Co.Engine.object(TR, TO, TL, h, st) == Some{o} : Maybe<&2, TO>}, o, e)
    case Con{Pt.Part{+i, +q}, +rest}:
      (a, b) = d
      had.if(TR, TO, TL, Hm.Home.cmp(h, i), h, i, q, o, G.Find(TO, rest, h), st, {==}, e, a, x => had.at(TR, TO, TL, rest, h, o, x, st, b))

# The sides that are made
# -----------------------

def Notes.now(nt: Co.Notes) -> List<&2, Nt.Home>:
  match nt:
    case Co.Notes{_, _, now, _}:
      now

def Now(-R: Data, -TO: Data, -L: Data, st: Co.Engine<R, TO, L>) -> List<&2, Nt.Home>:
  Notes.now(Co.Engine.notes(R, TO, L, st))

def Was(-R: Data, -TO: Data, -L: Data, st: Co.Engine<R, TO, L>) -> List<&2, Nt.Home>:
  Co.Notes.was(Co.Engine.notes(R, TO, L, st))

def was.ended(-R: Data, -TO: Data, -L: Data, st: Co.Engine<R, TO, L>, -la: Co.Last<TO, L>, -pl: Bool) -> {Was(R, TO, L, Ended(R, TO, L, st, la, pl)) == Now(R, TO, L, st) : List<&2, Nt.Home>}:
  match st:
    case Co.Engine{_, _, _, _, _, _, Co.Notes{_, _, _, _}, _, _}:
      {==}

def now.ended(-R: Data, -TO: Data, -L: Data, st: Co.Engine<R, TO, L>, -la: Co.Last<TO, L>, -pl: Bool) -> {Now(R, TO, L, Ended(R, TO, L, st, la, pl)) == Nil{} : List<&2, Nt.Home>}:
  match st:
    case Co.Engine{_, _, _, _, _, _, Co.Notes{_, _, _, _}, _, _}:
      {==}

def now.move(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, +m: Mv.Move, +st: Co.Engine<TR, TO, TL>) -> {Now(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st)) == Now(TR, TO, TL, st) : List<&2, Nt.Home>}:
  {==}

def notes.made(nt: Co.Notes, +w: Bool, +h: Nt.Home) -> {Notes.now(Co.Notes.made(nt, w, h)) == Con{h, Notes.now(nt)} : List<&2, Nt.Home>}:
  match nt:
    case Co.Notes{_, _, _, _}:
      {==}

# a side that is made comes into the list
def now.of(-R: Data, -TO: Data, -L: Data, +new: Co.Picked, +w: Bool, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<R, TO, L>) -> {Now(R, TO, L, Co.Engine.keep.of(R, TO, L, new, w, o, s, j, st)) == Con{Nt.Home.def{s, j}, Now(R, TO, L, st)} : List<&2, Nt.Home>}:
  notes.made(Co.Engine.notes(R, TO, L, st), w, Nt.Home.def{s, j})

def now.keep(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> {Now(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st)) == Con{Nt.Home.def{s, j}, Now(TR, TO, TL, st)} : List<&2, Nt.Home>}:
  %Equal.sym(Co.Engine<TR, TO, TL>, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), Co.Engine.keep.of(TR, TO, TL, Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st), Hi.Wide(Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), o, s, j, st), Hi.keep.is(~TR, ~TO, ~TL, ~hom, o, s, j, st)) : {Now(TR, TO, TL, _) == Con{Nt.Home.def{s, j}, Now(TR, TO, TL, st)} : List<&2, Nt.Home>}
  now.of(TR, TO, TL, Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st), Hi.Wide(Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st)), o, s, j, st)

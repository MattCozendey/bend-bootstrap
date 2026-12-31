# The engine: the program that its walk finds
# ===========================================
#
# The law the_walked_program of laws.bend. The engine only keeps the objects that the walk asks
# it for. So its state is always the one after some questions more, and it has an object for
# each home that came.
#
# tab_laws.bend is imported since it proves the laws of part D that are used here.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/proofs/same.bend as Same
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Targets/shared/proofs/walk_homes.bend as H
import ../../../Targets/shared/proofs/walk_step.bend as S
import ../../../Targets/shared/proofs/walk_go.bend as Go
import ../../../Targets/shared/proofs/walk_ok.bend as O
import ../spec.bend as Sp
import ../core.bend as Co
import ./ops.bend as Op
import ./laws.bend as La
import ./prog_items.bend as I
import ./prog_walk.bend as W
import ../../../Shared/proofs/bools.bend as Boo
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Compiler/shared.bend as Cfg
import ./tab_laws.bend as Pf
import ../../../Targets/shared/backend.bend as Be

# What the engine is asked for
# ----------------------------

# the engine st has the object of each item
def Its(-TR: Data, -TO: Data, -TL: Data, qs: List<&2, H.Item<TO>>, +st: Co.Engine<TR, TO, TL>) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, v}, rest}:
      K.P2({Co.Engine.object(TR, TO, TL, Nt.Home.def{s, k}, st) == Some{S.Seen.obj(TO, v)} : Maybe<&2, TO>}, Its(TR, TO, TL, rest, st))

# st is the engine after the operations h, and then it was asked for some homes
def Asked(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +st: Co.Engine<TR, TO, TL>, +qs: List<&2, H.Item<TO>>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, as => K.P2({st == Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n) : Co.Engine<TR, TO, TL>}, Its(TR, TO, TL, qs, st))>

def its.keep(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, qs: List<&2, H.Item<TO>>, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +s: Nt.Side, +k: List<&2, Word(8n)>, i: Its(TR, TO, TL, qs, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) -> Its(TR, TO, TL, qs, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Con{Op.Op.made{s, k}, h}, n)):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+t, +j, +v}, +rest}:
      (a, b) = i
      (La.an_object_stays(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, s, k, Nt.Home.def{t, j}, S.Seen.obj(TO, v), a), its.keep(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, h, s, k, b))

def got.right(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, g: Wk.Got<Co.Engine<TR, TO, TL>, TO>, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +as: List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, +p: Maybe<&2, Nt.Home>, +qs: List<&2, H.Item<TO>>,
  eo: {La.Got.obj(TO, Co.Engine<TR, TO, TL>, g) == La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, n), ds, Nt.Home.def{s, k}) : Maybe<&2, TO>}, +es: {Op.Got.state(TR, TO, TL, g) == Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Con{Op.Op.made{s, k}, Op.asks(TO, TL, as, h)}, n) : Co.Engine<TR, TO, TL>},
  new: {Co.Engine.object(TR, TO, TL, Nt.Home.def{s, k}, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Con{Op.Op.made{s, k}, Op.asks(TO, TL, as, h)}, n)) == La.Got.obj(TO, Co.Engine<TR, TO, TL>, g) : Maybe<&2, TO>}, i: Its(TR, TO, TL, qs, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Con{Op.Op.made{s, k}, Op.asks(TO, TL, as, h)}, n))) ->
  Go.Right(TO, Co.Engine<TR, TO, TL>, g, Nt.Home.def{s, k}, p, qs, a => La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, n), ds, a), y => q => Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, y, q)):
  match g:
    case Wk.Got{Some{Wk.Out{+ob, +lg, +ks}}, +st}:
      (Equal.sym(Maybe<&2, TO>, Some{ob}, La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, n), ds, Nt.Home.def{s, k}), eo), (Con{Nt.Home.def{s, k}, as}, (es,
        (%Equal.sym(Co.Engine<TR, TO, TL>, st, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Con{Op.Op.made{s, k}, Op.asks(TO, TL, as, h)}, n), es) : Its(TR, TO, TL, Con{H.Item{s, k, Wk.Seen{ob, List.length(&2, H.Item<TO>, qs), p}}, qs}, _); (new, i)))))
    case Wk.Got{None{}, +st}:
      (Equal.sym(Maybe<&2, TO>, None{}, La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, n), ds, Nt.Home.def{s, k}), eo), (Con{Nt.Home.def{s, k}, as}, (es,
        (%Equal.sym(Co.Engine<TR, TO, TL>, st, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Con{Op.Op.made{s, k}, Op.asks(TO, TL, as, h)}, n), es) : Its(TR, TO, TL, qs, _); i))))

def asks.same(-TO: Data, -L: Data, +as: List<&2, Nt.Home>, +h: Op.Ops(TO, L), +ds: List<&2, Bk.Def>, same: Op.Same(TO, L, ds, h)) -> Op.Same(TO, L, ds, Op.asks(TO, L, as, h)):
  %Equal.sym(List<&2, Bk.Def>, Op.book(TO, L, Op.asks(TO, L, as, h)), Op.book(TO, L, h), Op.asks.book(TO, L, as, h)) :
    Sp.Books.agree(Sp.Book.names(ds, Sp.Book.names(_, [])), ds, _)
  same

# Homes with an object
# --------------------

def known.if(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, m: Maybe<&2, Bk.Def>, -kn: Bd.Known, -s: Nt.Side, -b: Bd.Book, -o: TO, e: {La.Got.obj(TO, Bd.Book, Wk.Got{Wk.Known.made(~lim, ~TO, ~mk, m, kn, s), b}) == Some{o} : Maybe<&2, TO>}) -> Boo.True(Maybe.is_some(&2, Bk.Def, m)):
  match m:
    case None{}:
      Empty.absurd(Boo.True(Maybe.is_some(&2, Bk.Def, None{})), {(%e : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&2, TO> -> Type}(_); Unit{}) : Empty})
    case Some{value}:
      {==}

def known.of(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, +f: Nat, +ds: List<&2, Bk.Def>, h: Nt.Home, -o: TO, e: {La.Object(~lim, ~TO, ~mk, f, ds, h) == Some{o} : Maybe<&2, TO>}) -> Boo.True(Bp.Home.is_known(h, Bd.Defs.of(ds))):
  match h:
    case Nt.Home.def{+s, +k}:
      known.if(~lim, ~TO, ~mk, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(~lim, f, ds), s, Op.Fresh.book(~lim, f, ds), o, e)
    case Nt.Home.rt{}:
      W.no.obj(TO, Boo.True(Bp.Home.is_known(Nt.Home.rt{}, Bd.Defs.of(ds))), o, e)

def engine.known(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, same: Op.Same(TO, TL, ds, h), i: Nt.Home, k: Boo.True(Bp.Home.is_known(i, Bd.Defs.of(ds)))) -> Boo.True(Bp.Home.is_known(i, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))):
  match i:
    case Nt.Home.def{s, k1}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k1, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Nm.Trie.get(Bk.Def, k1, Bd.Defs.of(ds)), La.the_defs(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, ds, same, k1)) :
        {Maybe.is_some(&2, Bk.Def, _) == True{} : Bool}
      k
    case Nt.Home.rt{}:
      k

# Objects of the program
# ----------------------

def its.if(-TR: Data, -TO: Data, -TL: Data, hit: Bool, +i: Nt.Home, +h: Nt.Home, +u: Wk.Seen<TO>, +v: Wk.Seen<TO>, -m: Maybe<&2, Wk.Seen<TO>>, +st: Co.Engine<TR, TO, TL>, eh: {Nt.Home.is_eq(i, h) == hit : Bool}, a: {Co.Engine.object(TR, TO, TL, i, st) == Some{S.Seen.obj(TO, u)} : Maybe<&2, TO>},
  e: {H.Items.find.if(TO, hit, u, x => m) == Some{v} : Maybe<&2, Wk.Seen<TO>>}, next: {m == Some{v} : Maybe<&2, Wk.Seen<TO>>} -> {Co.Engine.object(TR, TO, TL, h, st) == Some{S.Seen.obj(TO, v)} : Maybe<&2, TO>}) -> {Co.Engine.object(TR, TO, TL, h, st) == Some{S.Seen.obj(TO, v)} : Maybe<&2, TO>}:
  match hit:
    case True{}:
      %Same.home.eq(i, h, eh) : {Co.Engine.object(TR, TO, TL, _, st) == Some{S.Seen.obj(TO, v)} : Maybe<&2, TO>}
      %W.seen.inj(TO, u, v, e) : {Co.Engine.object(TR, TO, TL, i, st) == Some{S.Seen.obj(TO, _)} : Maybe<&2, TO>}
      a
    case False{}:
      next(e)

def its.at(-TR: Data, -TO: Data, -TL: Data, qs: List<&2, H.Item<TO>>, +h: Nt.Home, +v: Wk.Seen<TO>, +st: Co.Engine<TR, TO, TL>, i: Its(TR, TO, TL, qs, st), e: {H.Items.find(TO, qs, h) == Some{v} : Maybe<&2, Wk.Seen<TO>>}) -> {Co.Engine.object(TR, TO, TL, h, st) == Some{S.Seen.obj(TO, v)} : Maybe<&2, TO>}:
  match qs:
    case Nil{}:
      S.none.some(TO, {Co.Engine.object(TR, TO, TL, h, st) == Some{S.Seen.obj(TO, v)} : Maybe<&2, TO>}, v, e)
    case Con{H.Item{+s, +k, +u}, +rest}:
      (a, b) = i
      its.if(TR, TO, TL, Nt.Home.is_eq(Nt.Home.def{s, k}, h), Nt.Home.def{s, k}, h, u, v, H.Items.find(TO, rest, h), st, {==}, a, e, x => its.at(TR, TO, TL, rest, h, v, st, b, x))

def had.one(-TR: Data, -TO: Data, -TL: Data, m: Maybe<&2, Wk.Seen<TO>>, +h: Nt.Home, +o: TO, +qs: List<&2, H.Item<TO>>, +st: Co.Engine<TR, TO, TL>, i: Its(TR, TO, TL, qs, st), em: {H.Items.find(TO, qs, h) == m : Maybe<&2, Wk.Seen<TO>>}, eo: {Wk.Seen.obj(TO, m) == Some{o} : Maybe<&2, TO>}) -> {Co.Engine.object(TR, TO, TL, h, st) == Some{o} : Maybe<&2, TO>}:
  match m:
    case Some{+v}:
      %W.obj.inj(TO, S.Seen.obj(TO, v), o, Equal.trans(Maybe<&2, TO>, Some{S.Seen.obj(TO, v)}, Wk.Seen.obj(TO, Some{v}), Some{o}, I.obj.some(TO, v), eo)) : {Co.Engine.object(TR, TO, TL, h, st) == Some{_} : Maybe<&2, TO>}
      its.at(TR, TO, TL, qs, h, v, st, i, em)
    case None{}:
      W.no.obj(TO, {Co.Engine.object(TR, TO, TL, h, st) == Some{o} : Maybe<&2, TO>}, o, eo)

def had.all(-TR: Data, -TO: Data, -TL: Data, gs: G.Reg(TO), +qs: List<&2, H.Item<TO>>, +st: Co.Engine<TR, TO, TL>, +i: Its(TR, TO, TL, qs, st), x: I.Gets(TO, gs, I.Reg(TO, qs))) -> La.Had(TR, TO, TL, gs, st):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+h, +o}, +rest}:
      (a, b) = x
      (had.one(TR, TO, TL, H.Items.find(TO, qs, h), h, o, qs, st, i, {==}, Equal.trans(Maybe<&2, TO>, Wk.Seen.obj(TO, H.Items.find(TO, qs, h)), G.Get(TO, I.Reg(TO, qs), h), Some{o}, Equal.sym(Maybe<&2, TO>, G.Get(TO, I.Reg(TO, qs), h), Wk.Seen.obj(TO, H.Items.find(TO, qs, h)), I.get(TO, qs, h)), a)),
        had.all(TR, TO, TL, rest, qs, st, i, b))

# The law
# -------

# FACT: the engine gives the object of each home, and what it keeps of it stays
def get.right(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, same: Op.Same(TO, TL, ds, h), +st: Co.Engine<TR, TO, TL>, g: Nt.Home, +p: Maybe<&2, Nt.Home>, +qs: List<&2, H.Item<TO>>, i: Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, st, qs)) ->
  Go.Right(TO, Co.Engine<TR, TO, TL>, Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, g), g, p, qs, a => La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, n), ds, a), y => q => Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, y, q)):
  match g:
    case Nt.Home.def{+s, +k}:
      (+as, (e, a)) = i
      +e0 = {e : {st == Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n) : Co.Engine<TR, TO, TL>}}
      +h1 = Op.asks(TO, TL, as, h)
      %Equal.sym(Co.Engine<TR, TO, TL>, st, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n), e0) :
        Go.Right(TO, Co.Engine<TR, TO, TL>, Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, _, Nt.Home.def{s, k}), Nt.Home.def{s, k}, p, qs, a => La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, n), ds, a), y => q => Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, y, q))
      got.right(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h1, n), Nt.Home.def{s, k}), n, h, ds, as, s, k, p, qs, La.an_object(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h1, ds, asks.same(TO, TL, as, h, ds, same), Nt.Home.def{s, k}), {==}, La.an_object_is_kept(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h1, s, k), its.keep(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, qs, n, h1, s, k, (%e0 : Its(TR, TO, TL, qs, _); a)))
    case Nt.Home.rt{}:
      ({==}, i)

# an engine after some operations, and a book that is the same as its book
def Case(-R: Data, -TO: Data, -L: Data) -> Data:
  Sigma<&2, &2, Op.Seed<R>, n => Sigma<&2, &2, Op.Ops(TO, L), h => Sigma<&2, &2, List<&2, Bk.Def>, ds => Op.Same(TO, L, ds, h)>>>

def Case.seed(-R: Data, -TO: Data, -L: Data, x: Case(R, TO, L)) -> Op.Seed<R>:
  (n, _) = x
  n

def Case.ops(-R: Data, -TO: Data, -L: Data, x: Case(R, TO, L)) -> Op.Ops(TO, L):
  (_, (h, _)) = x
  h

def Case.book(-R: Data, -TO: Data, -L: Data, x: Case(R, TO, L)) -> List<&2, Bk.Def>:
  (_, (_, (ds, _))) = x
  ds

def Case.same(-R: Data, -TO: Data, -L: Data, x: Case(R, TO, L)) -> Op.Same(TO, L, Case.book(R, TO, L, x), Case.ops(R, TO, L, x)):
  match x:
    case Tuple{fst, snd}:
      match snd:
        case Tuple{fst1, snd1}:
          match snd1:
            case Tuple{fst2, snd}:
              snd

def asked.of(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, w: Wk.Walk<Co.Engine<TR, TO, TL>, TO>, -n: Op.Seed<TR>, -h: Op.Ops(TO, TL), -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, TO>, -qs: List<&2, H.Item<TO>>, x: O.Ended(TO, hom, Co.Engine<TR, TO, TL>, w, ss, obj, y => q => Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, y, q), qs)) -> Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, La.Walk.state(TO, Co.Engine<TR, TO, TL>, w), qs):
  match w:
    case Wk.Walk{+ns, +hs, +k, +ts, +st}:
      (_, (_, (_, (a, _)))) = x
      a

def walked.with(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: TR -> TL, +w: Wk.Walk<Co.Engine<TR, TO, TL>, TO>, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>, +qs: List<&2, H.Item<TO>>, a: Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, La.Walk.state(TO, Co.Engine<TR, TO, TL>, w), qs),
  f: K.P2(Tu.Fair(TO, La.Walk.edits(TO, Co.Engine<TR, TO, TL>, w), Nil{}), K.P2({G.Reg.edits(TO, La.Walk.edits(TO, Co.Engine<TR, TO, TL>, w), Nil{}) == I.Reg(TO, qs) : G.Reg(TO)}, La.Program(~lim, ~TO, ~mk, ~hom, ~nam, I.Reg(TO, qs), La.Walk.table(TO, Co.Engine<TR, TO, TL>, w), ss, Op.Seed.fuel(TR, n), ds)))) ->
  Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, w, as, n, h, ds, ss)>:
  (+as, (e, i)) = a
  (fr, (eg, pr)) = f
  +e0 = {e : {La.Walk.state(TO, Co.Engine<TR, TO, TL>, w) == Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n) : Co.Engine<TR, TO, TL>}}
  +g0 = {eg : {G.Reg.edits(TO, La.Walk.edits(TO, Co.Engine<TR, TO, TL>, w), Nil{}) == I.Reg(TO, qs) : G.Reg(TO)}}
  (as, (e0, (fr, ((%Equal.sym(G.Reg(TO), G.Reg.edits(TO, La.Walk.edits(TO, Co.Engine<TR, TO, TL>, w), Nil{}), I.Reg(TO, qs), g0) : La.Program(~lim, ~TO, ~mk, ~hom, ~nam, _, La.Walk.table(TO, Co.Engine<TR, TO, TL>, w), ss, Op.Seed.fuel(TR, n), ds); pr),
    (%Equal.sym(G.Reg(TO), G.Reg.edits(TO, La.Walk.edits(TO, Co.Engine<TR, TO, TL>, w), Nil{}), I.Reg(TO, qs), g0) : La.Had(TR, TO, TL, _, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n)); had.all(TR, TO, TL, I.Reg(TO, qs), qs, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n), (%e0 : Its(TR, TO, TL, qs, _); i), I.gets(TO, qs)))))))

def walked.of(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: TR -> TL, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, +w: Wk.Walk<Co.Engine<TR, TO, TL>, TO>, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>, x: O.Walked(TO, hom, Co.Engine<TR, TO, TL>, w, ss, g => La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, n), ds, g), y => q => Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, y, q))) ->
  Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, w, as, n, h, ds, ss)>:
  (+qs, e) = x
  +e0 = {e : O.Ended(TO, hom, Co.Engine<TR, TO, TL>, w, ss, g => La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, n), ds, g), y => q => Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, y, q), qs)}
  walked.with(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, w, n, h, ds, ss, qs, asked.of(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, w, n, h, ss, g => La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, n), ds, g), qs, e0), W.found(~lim, ~TO, ~mk, ~hom, ~nam, ~namof, Co.Engine<TR, TO, TL>, w, ss, Op.Seed.fuel(TR, n), ds, y => q => Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, y, q), qs, e0))

# FACT: what the walk of the engine gives (walk_ok.bend)
def walk.of(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +same: Op.Same(TO, TL, ds, h), +ss: List<&2, Nt.Home>) -> O.Walked(TO, hom, Co.Engine<TR, TO, TL>, La.Engine.walk(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, ss), ss, g => La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, n), ds, g), y => q => Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, y, q)):
  O.walk.ok(~TO, ~hom, ~Case(TR, TO, TL), ~Co.Engine<TR, TO, TL>, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), ~(x => st => q => Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Case.seed(TR, TO, TL, x), Case.ops(TR, TO, TL, x), st, q)), ~(x => g => La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, Case.seed(TR, TO, TL, x)), Case.book(TR, TO, TL, x), g)), ~(x => Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Case.ops(TR, TO, TL, x), Case.seed(TR, TO, TL, x)))), ~(+x => +st => +g => +p => +qs => i => get.right(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Case.seed(TR, TO, TL, x), Case.ops(TR, TO, TL, x), Case.book(TR, TO, TL, x), Case.same(TR, TO, TL, x), st, g, p, qs, i)), ~(+x => +g => S.known.or(TO, La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, Case.seed(TR, TO, TL, x)), Case.book(TR, TO, TL, x), g), Bp.Home.is_known(g, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Case.ops(TR, TO, TL, x), Case.seed(TR, TO, TL, x)))), +o => e => engine.known(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Case.seed(TR, TO, TL, x), Case.ops(TR, TO, TL, x), Case.book(TR, TO, TL, x), Case.same(TR, TO, TL, x), g, known.of(~lim, ~TO, ~mk, Op.Seed.fuel(TR, Case.seed(TR, TO, TL, x)), Case.book(TR, TO, TL, x), g, o, e)))), (n, (h, (ds, same))), ss, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), (Nil{}, ({==}, Unit{})))

def La.the_walked_program(lim, TR, TO, TL, mk, hom, nam, emp, namof, n, h, ds, same, ss):
  walked.of(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, ~namof, La.Engine.walk(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, ss), n, h, ds, ss, walk.of(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, ds, same, ss))

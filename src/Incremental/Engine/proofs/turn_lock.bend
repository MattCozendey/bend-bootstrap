# The engine: the walk over a book that does not change
# =====================================================
#
# Two programs come from a walk that keeps nothing: the one of a fresh compile, and the one
# of an engine without the optimizer (Src). An engine that starts with the same fuel makes the
# same steps (walk). So what holds of its walk holds of these too.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/shared/homes.bend as Hm
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../core.bend as Co
import ../spec.bend as Sp
import ./moves.bend as Mv
import ./ops.bend as Op
import ./laws.bend as La
import ./tab_history.bend as Hi
# the proofs of the laws that are used here
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Compiler/shared.bend as Cfg
import ./tab_laws.bend as Pf

# The defs of an engine
# ---------------------
#
# They do not depend on what it was opened with, nor on what it was asked for.

def made.defs(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, +st: Co.Engine<TR, TO, TL>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> {Co.Engine.defs(TR, TO, TL, Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, s, k))) == Co.Engine.defs(TR, TO, TL, st) : Nm.Trie<Bk.Def>}:
  Hi.made.rest(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, rt => ds => kn => ws => {ds == Co.Engine.defs(TR, TO, TL, st) : Nm.Trie<Bk.Def>}, s, k, st, {==})

def last.defs(-R: Data, -O: Data, -L: Data, st: Co.Engine<R, O, L>, -pl: Bool, -la: Co.Last<O, L>) -> {Co.Engine.defs(R, O, L, Co.Engine.linked(R, O, L, Co.Engine.with(R, O, L, st, la), pl)) == Co.Engine.defs(R, O, L, st) : Nm.Trie<Bk.Def>}:
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def move.defs(-R: Data, -O: Data, -L: Data, m: Mv.Move, +st: Co.Engine<R, O, L>, +su: Co.Engine<R, O, L>, e: {Co.Engine.defs(R, O, L, st) == Co.Engine.defs(R, O, L, su) : Nm.Trie<Bk.Def>}) -> {Mv.Move.defs(R, O, L, m, st) == Mv.Move.defs(R, O, L, m, su) : Nm.Trie<Bk.Def>}:
  match m:
    case Mv.Move.load{_}:
      {==}
    case Mv.Move.edit{+es}:
      Equal.cong(Nm.Trie<Bk.Def>, Nm.Trie<Bk.Def>, t => Co.Defs.edit(es, t), Co.Engine.defs(R, O, L, st), Co.Engine.defs(R, O, L, su), e)

def run.defs(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, +m: Mv.Move, +st: Co.Engine<TR, TO, TL>) -> {Co.Engine.defs(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st)) == Mv.Move.defs(TR, TO, TL, m, st) : Nm.Trie<Bk.Def>}:
  {==}

# FACT: two engines with the same operations have the same defs
def defs.same(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +m: Op.Seed<TR>) -> {Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)) == Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, m)) : Nm.Trie<Bk.Def>}:
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{+mv}, +rest}:
      +a = Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)
      +b = Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, m)
      Equal.trans(Nm.Trie<Bk.Def>, Co.Engine.defs(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, mv, a)), Mv.Move.defs(TR, TO, TL, mv, a), Co.Engine.defs(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, mv, b)), run.defs(~lim, ~TR, ~TO, ~TL, mv, a),
        Equal.trans(Nm.Trie<Bk.Def>, Mv.Move.defs(TR, TO, TL, mv, a), Mv.Move.defs(TR, TO, TL, mv, b), Co.Engine.defs(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, mv, b)), move.defs(TR, TO, TL, mv, a, b, defs.same(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, m)), Equal.sym(Nm.Trie<Bk.Def>, Co.Engine.defs(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, mv, b)), Mv.Move.defs(TR, TO, TL, mv, b), run.defs(~lim, ~TR, ~TO, ~TL, mv, b))))
    case Con{Op.Op.made{+s, +k}, +rest}:
      +a = Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)
      +b = Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, m)
      Equal.trans(Nm.Trie<Bk.Def>, Co.Engine.defs(TR, TO, TL, Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, a, s, k))), Co.Engine.defs(TR, TO, TL, a), Co.Engine.defs(TR, TO, TL, Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, b, s, k))), made.defs(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, a, s, k),
        Equal.trans(Nm.Trie<Bk.Def>, Co.Engine.defs(TR, TO, TL, a), Co.Engine.defs(TR, TO, TL, b), Co.Engine.defs(TR, TO, TL, Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, b, s, k))), defs.same(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, m), Equal.sym(Nm.Trie<Bk.Def>, Co.Engine.defs(TR, TO, TL, Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, b, s, k))), Co.Engine.defs(TR, TO, TL, b), made.defs(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, b, s, k))))
    case Con{Op.Op.last{+pl, +la}, +rest}:
      +a = Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)
      +b = Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, m)
      Equal.trans(Nm.Trie<Bk.Def>, Co.Engine.defs(TR, TO, TL, Co.Engine.linked(TR, TO, TL, Co.Engine.with(TR, TO, TL, a, la), pl)), Co.Engine.defs(TR, TO, TL, a), Co.Engine.defs(TR, TO, TL, Co.Engine.linked(TR, TO, TL, Co.Engine.with(TR, TO, TL, b, la), pl)), last.defs(TR, TO, TL, a, pl, la),
        Equal.trans(Nm.Trie<Bk.Def>, Co.Engine.defs(TR, TO, TL, a), Co.Engine.defs(TR, TO, TL, b), Co.Engine.defs(TR, TO, TL, Co.Engine.linked(TR, TO, TL, Co.Engine.with(TR, TO, TL, b, la), pl)), defs.same(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, m), Equal.sym(Nm.Trie<Bk.Def>, Co.Engine.defs(TR, TO, TL, Co.Engine.linked(TR, TO, TL, Co.Engine.with(TR, TO, TL, b, la), pl)), Co.Engine.defs(TR, TO, TL, b), last.defs(TR, TO, TL, b, pl, la))))

# Books that do not change
# ------------------------

type Src<-R: Data, -O: Data, -L: Data> is Data:
  # what an engine compiles without the optimizer after the operations h
  Src.bare{n: Op.Seed<R>, h: Op.Ops(O, L)}
  # a fresh compile of the book ds
  Src.fresh{f: Nat, rt: R, ds: List<&2, Bk.Def>}

def Src.book(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, s: Src<TR, TO, TL>) -> Bd.Book:
  match s:
    case Src.bare{n, h}:
      La.Bare(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))
    case Src.fresh{f, _, ds}:
      Op.Fresh.book(~lim, f, ds)

# the engine that makes the same steps
def Src.seed(-R: Data, -O: Data, -L: Data, s: Src<R, O, L>) -> Op.Seed<R>:
  match s:
    case Src.bare{n, _}:
      Op.Seed{0n, Op.Seed.runtime(R, n)}
    case Src.fresh{f, rt, _}:
      Op.Seed{f, rt}

def Src.ops(-R: Data, -O: Data, -L: Data, s: Src<R, O, L>) -> Op.Ops(O, L):
  match s:
    case Src.bare{_, h}:
      h
    case Src.fresh{_, _, ds}:
      [Op.Op.move{Mv.Move.load{ds}}]

# ds is the book of s
def Fits(-R: Data, -O: Data, -L: Data, s: Src<R, O, L>, +ds: List<&2, Bk.Def>) -> Data:
  match s:
    case Src.bare{_, +h}:
      Op.Same(O, L, ds, h)
    case Src.fresh{_, _, es}:
      {es == ds : List<&2, Bk.Def>}

def agree.refl(ks: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>) -> Sp.Books.agree(ks, ds, ds):
  match ks:
    case Nil{}:
      Unit{}
    case Con{_, rest}:
      ({==}, agree.refl(rest, ds))

def fits.same(-R: Data, -O: Data, -L: Data, s: Src<R, O, L>, +ds: List<&2, Bk.Def>, f: Fits(R, O, L, s, ds)) -> Op.Same(O, L, ds, Src.ops(R, O, L, s)):
  match s:
    case Src.bare{_, _}:
      f
    case Src.fresh{_, _, +es}:
      %f : Sp.Books.same(_, es)
      agree.refl(Sp.Book.names(es, Sp.Book.names(es, Nil{})), es)

# the engine after it was asked for the homes as
def Src.run(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +s: Src<TR, TO, TL>, +as: List<&2, Nt.Home>) -> Co.Engine<TR, TO, TL>:
  Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, Src.ops(TR, TO, TL, s)), Src.seed(TR, TO, TL, s))

def book.defs(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, s: Src<TR, TO, TL>) -> {Co.Engine.defs(TR, TO, TL, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, Nil{})) == Bd.Book.defs(Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s)) : Nm.Trie<Bk.Def>}:
  match s:
    case Src.bare{+n, +h}:
      defs.same(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, Op.Seed{0n, Op.Seed.runtime(TR, n)}, n)
    case Src.fresh{_, _, _}:
      {==}

def book.object(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, s: Src<TR, TO, TL>, +ds: List<&2, Bk.Def>, f: Fits(TR, TO, TL, s, ds), +i: Nt.Home) -> {La.Got.obj(TO, Bd.Book, Wk.Book.get(~lim, ~TO, ~mk, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s), i)) == La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, Src.seed(TR, TO, TL, s)), ds, i) : Maybe<&2, TO>}:
  match s:
    case Src.bare{+n, +h}:
      La.a_plain_object(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h, ds, f, i)
    case Src.fresh{+u, _, +es}:
      %f : {La.Got.obj(TO, Bd.Book, Wk.Book.get(~lim, ~TO, ~mk, Op.Fresh.book(~lim, u, es), i)) == La.Object(~lim, ~TO, ~mk, u, _, i) : Maybe<&2, TO>}
      {==}

# the operations after it was asked have the same book
def asks.same(-O: Data, -L: Data, +as: List<&2, Nt.Home>, +h: Op.Ops(O, L), +ds: List<&2, Bk.Def>, e: Op.Same(O, L, ds, h)) -> Op.Same(O, L, ds, Op.asks(O, L, as, h)):
  %Equal.sym(List<&2, Bk.Def>, Op.book(O, L, Op.asks(O, L, as, h)), Op.book(O, L, h), Op.asks.book(O, L, as, h)) : Sp.Books.same(ds, _)
  e

def run.object(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +s: Src<TR, TO, TL>, +ds: List<&2, Bk.Def>, +f: Fits(TR, TO, TL, s, ds), +as: List<&2, Nt.Home>, +i: Nt.Home) -> {La.Got.obj(TO, Co.Engine<TR, TO, TL>, Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as), i)) == La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, Src.seed(TR, TO, TL, s)), ds, i) : Maybe<&2, TO>}:
  La.an_object(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Src.seed(TR, TO, TL, s), Op.asks(TO, TL, as, Src.ops(TR, TO, TL, s)), ds, asks.same(TO, TL, as, Src.ops(TR, TO, TL, s), ds, fits.same(TR, TO, TL, s, ds, f)), i)

# The same steps
# --------------

# the walk of the engine and that of the book have the same homes
def Both(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, -w: Wk.Walk<Co.Engine<TR, TO, TL>, TO>, -v: Wk.Walk<Bd.Book, TO>, +s: Src<TR, TO, TL>) -> Data:
  Sigma<&2, &2, List<&2, Bd.Want>, ns => Sigma<&2, &2, Hm.Homes<Wk.Seen<TO>>, hs => Sigma<&2, &2, Nat, k => Sigma<&2, &2, List<&2, Nt.Home>, ts => Sigma<&2, &2, List<&2, Nt.Home>, as =>
    K.P2({w == Wk.Walk{ns, hs, k, ts, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as)} : Wk.Walk<Co.Engine<TR, TO, TL>, TO>}, {v == Wk.Walk{ns, hs, k, ts, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s)} : Wk.Walk<Bd.Book, TO>})>>>>>

def Got.book(-O: Data, g: Wk.Got<Bd.Book, O>) -> Bd.Book:
  match g:
    case Wk.Got{_, b}:
      b

def got(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, g: Wk.Got<Co.Engine<TR, TO, TL>, TO>, q: Wk.Got<Bd.Book, TO>, +s: Src<TR, TO, TL>, +as: List<&2, Nt.Home>, +i: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<TO>>, +k: Nat, +ts: List<&2, Nt.Home>,
  +e: {La.Got.obj(TO, Co.Engine<TR, TO, TL>, g) == La.Got.obj(TO, Bd.Book, q) : Maybe<&2, TO>}, eg: {Op.Got.state(TR, TO, TL, g) == Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as) : Co.Engine<TR, TO, TL>}, eq: {Got.book(TO, q) == Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s) : Bd.Book}) -> Both(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Wk.Walk.got(~Co.Engine<TR, TO, TL>, ~TO, ~hom, g, i, p, ns, hs, k, ts), Wk.Walk.got(~Bd.Book, ~TO, ~hom, q, i, p, ns, hs, k, ts), s):
  match g q:
    case Wk.Got{Some{Wk.Out{+o, _, _}}, +st} Wk.Got{Some{Wk.Out{+u, _, _}}, +b}:
      +xs = Bd.Homes.wants(hom(o), Some{i}, ns)
      +t = Hm.Homes.set(Wk.Seen<TO>, i, Some{Wk.Seen{o, k, p}}, hs)
      (xs, (t, (1n+k, (Con{i, ts}, (as, (Equal.cong(Co.Engine<TR, TO, TL>, Wk.Walk<Co.Engine<TR, TO, TL>, TO>, x => Wk.Walk{xs, t, 1n+k, Con{i, ts}, x}, st, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as), eg),
        (%K.some.inj(TO, o, u, e) : {Wk.Walk{Bd.Homes.wants(hom(_), Some{i}, ns), Hm.Homes.set(Wk.Seen<TO>, i, Some{Wk.Seen{_, k, p}}, hs), 1n+k, Con{i, ts}, b} == Wk.Walk{xs, t, 1n+k, Con{i, ts}, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s)} : Wk.Walk<Bd.Book, TO>};
         Equal.cong(Bd.Book, Wk.Walk<Bd.Book, TO>, x => Wk.Walk{xs, t, 1n+k, Con{i, ts}, x}, b, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s), eq))))))))
    case Wk.Got{None{}, +st} Wk.Got{None{}, +b}:
      (ns, (hs, (k, (ts, (as, (Equal.cong(Co.Engine<TR, TO, TL>, Wk.Walk<Co.Engine<TR, TO, TL>, TO>, x => Wk.Walk{ns, hs, k, ts, x}, st, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as), eg), Equal.cong(Bd.Book, Wk.Walk<Bd.Book, TO>, x => Wk.Walk{ns, hs, k, ts, x}, b, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s), eq)))))))
    case Wk.Got{None{}, +st} Wk.Got{Some{Wk.Out{+u, +lg, +ks}}, +b}:
      K.none.some(TO, Both(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Wk.Walk.got(~Co.Engine<TR, TO, TL>, ~TO, ~hom, Wk.Got{None{}, st}, i, p, ns, hs, k, ts), Wk.Walk.got(~Bd.Book, ~TO, ~hom, Wk.Got{Some{Wk.Out{u, lg, ks}}, b}, i, p, ns, hs, k, ts), s), u, e)
    case Wk.Got{Some{Wk.Out{+o, +lg, +ks}}, +st} Wk.Got{None{}, +b}:
      K.none.some(TO, Both(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Wk.Walk.got(~Co.Engine<TR, TO, TL>, ~TO, ~hom, Wk.Got{Some{Wk.Out{o, lg, ks}}, st}, i, p, ns, hs, k, ts), Wk.Walk.got(~Bd.Book, ~TO, ~hom, Wk.Got{None{}, b}, i, p, ns, hs, k, ts), s), o, Equal.sym(Maybe<&2, TO>, Some{o}, None{}, e))

def get.state(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, i: Nt.Home, +s: Src<TR, TO, TL>, +as: List<&2, Nt.Home>) -> {Op.Got.state(TR, TO, TL, Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as), i)) == Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, Con{i, as}) : Co.Engine<TR, TO, TL>}:
  match i:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

def get.book(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, b: Bd.Book, i: Nt.Home) -> {Got.book(TO, Wk.Book.get(~lim, ~TO, ~mk, b, i)) == b : Bd.Book}:
  match b i:
    case Bd.Book{_, _} Nt.Home.def{_, _}:
      {==}
    case Bd.Book{_, _} Nt.Home.rt{}:
      {==}

def if(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, has: Bool, +s: Src<TR, TO, TL>, +ds: List<&2, Bk.Def>, +f: Fits(TR, TO, TL, s, ds), +as: List<&2, Nt.Home>, +i: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<TO>>, +k: Nat, +ts: List<&2, Nt.Home>) ->
  Both(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Wk.Walk.if(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), has, i, p, ns, hs, k, ts, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as)), Wk.Walk.if(~Bd.Book, ~TO, ~hom, ~(u0 => u1 => Wk.Book.get(~lim, ~TO, ~mk, u0, u1)), has, i, p, ns, hs, k, ts, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s)), s):
  match has:
    case True{}:
      (ns, (hs, (k, (ts, (as, ({==}, {==}))))))
    case False{}:
      +g = Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as), i)
      +q = Wk.Book.get(~lim, ~TO, ~mk, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s), i)
      got(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, g, q, s, Con{i, as}, i, p, ns, hs, k, ts, Equal.trans(Maybe<&2, TO>, La.Got.obj(TO, Co.Engine<TR, TO, TL>, g), La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, Src.seed(TR, TO, TL, s)), ds, i), La.Got.obj(TO, Bd.Book, q), run.object(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, ds, f, as, i), Equal.sym(Maybe<&2, TO>, La.Got.obj(TO, Bd.Book, q), La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(TR, Src.seed(TR, TO, TL, s)), ds, i), book.object(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, ds, f, i))), get.state(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, i, s, as), get.book(~lim, ~TO, ~mk, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s), i))

# Rounds
# ------

# after two walks with the same homes come two again
def then(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, -w: Wk.Walk<Co.Engine<TR, TO, TL>, TO>, -v: Wk.Walk<Bd.Book, TO>, +s: Src<TR, TO, TL>, -F: Wk.Walk<Co.Engine<TR, TO, TL>, TO> -> Wk.Walk<Co.Engine<TR, TO, TL>, TO>, -H: Wk.Walk<Bd.Book, TO> -> Wk.Walk<Bd.Book, TO>, q: Both(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, w, v, s),
  ih: @+ns: List<&2, Bd.Want> -> @+hs: Hm.Homes<Wk.Seen<TO>> -> @+k: Nat -> @+ts: List<&2, Nt.Home> -> @+as: List<&2, Nt.Home> -> Both(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, F(Wk.Walk{ns, hs, k, ts, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as)}), H(Wk.Walk{ns, hs, k, ts, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s)}), s)) -> Both(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, F(w), H(v), s):
  (+ns, r1) = q
  (+hs, r2) = r1
  (+k, r3) = r2
  (+ts, r4) = r3
  (+as, r5) = r4
  (e1, e2) = r5
  %Equal.sym(Wk.Walk<Co.Engine<TR, TO, TL>, TO>, w, Wk.Walk{ns, hs, k, ts, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as)}, e1) : Both(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, F(_), H(v), s)
  %Equal.sym(Wk.Walk<Bd.Book, TO>, v, Wk.Walk{ns, hs, k, ts, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s)}, e2) : Both(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, F(Wk.Walk{ns, hs, k, ts, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as)}), H(_), s)
  ih(ns, hs, k, ts, as)

def round(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, js: List<&2, Bd.Want>, +s: Src<TR, TO, TL>, +ds: List<&2, Bk.Def>, +f: Fits(TR, TO, TL, s, ds), +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<TO>>, +k: Nat, +ts: List<&2, Nt.Home>, +as: List<&2, Nt.Home>) ->
  Both(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Wk.Walk.round(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), js, Wk.Walk{ns, hs, k, ts, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as)}), Wk.Walk.round(~Bd.Book, ~TO, ~hom, ~(u0 => u1 => Wk.Book.get(~lim, ~TO, ~mk, u0, u1)), js, Wk.Walk{ns, hs, k, ts, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s)}), s):
  match js:
    case Nil{}:
      (ns, (hs, (k, (ts, (as, ({==}, {==}))))))
    case Con{Bd.Want{+i, +p}, +rest}:
      +b = Wk.Homes.has(Wk.Seen<TO>, i, hs)
      then(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Wk.Walk.if(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), b, i, p, ns, hs, k, ts, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as)), Wk.Walk.if(~Bd.Book, ~TO, ~hom, ~(u0 => u1 => Wk.Book.get(~lim, ~TO, ~mk, u0, u1)), b, i, p, ns, hs, k, ts, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s)), s, w => Wk.Walk.round(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), rest, w), v => Wk.Walk.round(~Bd.Book, ~TO, ~hom, ~(u0 => u1 => Wk.Book.get(~lim, ~TO, ~mk, u0, u1)), rest, v), if(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, b, s, ds, f, as, i, p, ns, hs, k, ts), xs => t => j => us => bs => round(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, s, ds, f, xs, t, j, us, bs))

def go(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, n: Nat, ns: List<&2, Bd.Want>, +s: Src<TR, TO, TL>, +ds: List<&2, Bk.Def>, +f: Fits(TR, TO, TL, s, ds), +hs: Hm.Homes<Wk.Seen<TO>>, +k: Nat, +ts: List<&2, Nt.Home>, +as: List<&2, Nt.Home>) ->
  Both(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Wk.Walk.go(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), n, Wk.Walk{ns, hs, k, ts, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as)}), Wk.Walk.go(~Bd.Book, ~TO, ~hom, ~(u0 => u1 => Wk.Book.get(~lim, ~TO, ~mk, u0, u1)), n, Wk.Walk{ns, hs, k, ts, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s)}), s):
  match n ns:
    case 0n +xs:
      (xs, (hs, (k, (ts, (as, ({==}, {==}))))))
    case 1n+_ Nil{}:
      (Nil{}, (hs, (k, (ts, (as, ({==}, {==}))))))
    case 1n++m Con{+x, +rest}:
      +js = {Con{x, rest} : List<&2, Bd.Want>}
      then(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Wk.Walk.round(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), js, Wk.Walk{Nil{}, hs, k, ts, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as)}), Wk.Walk.round(~Bd.Book, ~TO, ~hom, ~(u0 => u1 => Wk.Book.get(~lim, ~TO, ~mk, u0, u1)), js, Wk.Walk{Nil{}, hs, k, ts, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s)}), s, w => Wk.Walk.go(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), m, w), v => Wk.Walk.go(~Bd.Book, ~TO, ~hom, ~(u0 => u1 => Wk.Book.get(~lim, ~TO, ~mk, u0, u1)), m, v), round(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, js, s, ds, f, Nil{}, hs, k, ts, as), xs => t => j => us => bs => go(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, m, xs, s, ds, f, t, j, us, bs))

# the walk over the book of s, from the homes ss on
def Src.walk(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +s: Src<TR, TO, TL>, +ss: List<&2, Nt.Home>) -> Wk.Walk<Bd.Book, TO>:
  Wk.Program.walk(~Bd.Book, ~TO, ~hom, ~(u0 => u1 => Wk.Book.get(~lim, ~TO, ~mk, u0, u1)), Bd.Book.defs(Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s)), ss, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s))

def Src.engine(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +s: Src<TR, TO, TL>, +ss: List<&2, Nt.Home>) -> Wk.Walk<Co.Engine<TR, TO, TL>, TO>:
  La.Engine.walk(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Src.seed(TR, TO, TL, s), Src.ops(TR, TO, TL, s), ss)

# FACT: the engine makes the same steps
def walk(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +s: Src<TR, TO, TL>, +ds: List<&2, Bk.Def>, +f: Fits(TR, TO, TL, s, ds), +ss: List<&2, Nt.Home>) -> Both(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Src.engine(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, ss), Src.walk(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, ss), s):
  %book.defs(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s) : Both(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Src.engine(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, ss), Wk.Program.walk(~Bd.Book, ~TO, ~hom, ~(u0 => u1 => Wk.Book.get(~lim, ~TO, ~mk, u0, u1)), _, ss, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s)), s)
  go(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, 1n+Nat.mul(3n, Bd.Trie.size(Bk.Def, Co.Engine.defs(TR, TO, TL, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, Nil{})), 0n)), Bd.Homes.wants(ss, None{}, Nil{}), s, ds, f, Hm.Homes.none(Wk.Seen<TO>), 0n, Nil{}, Nil{})

# so it has the same edits
def both.edits(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, -w: Wk.Walk<Co.Engine<TR, TO, TL>, TO>, -v: Wk.Walk<Bd.Book, TO>, +s: Src<TR, TO, TL>, q: Both(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, w, v, s)) -> {La.Walk.edits(TO, Co.Engine<TR, TO, TL>, w) == La.Walk.edits(TO, Bd.Book, v) : List<&2, Be.Edit<TO>>}:
  (+ns, r1) = q
  (+hs, r2) = r1
  (+k, r3) = r2
  (+ts, r4) = r3
  (+as, r5) = r4
  (e1, e2) = r5
  %Equal.sym(Wk.Walk<Co.Engine<TR, TO, TL>, TO>, w, Wk.Walk{ns, hs, k, ts, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as)}, e1) : {La.Walk.edits(TO, Co.Engine<TR, TO, TL>, _) == La.Walk.edits(TO, Bd.Book, v) : List<&2, Be.Edit<TO>>}
  %Equal.sym(Wk.Walk<Bd.Book, TO>, v, Wk.Walk{ns, hs, k, ts, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s)}, e2) : {La.Walk.edits(TO, Co.Engine<TR, TO, TL>, Wk.Walk{ns, hs, k, ts, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as)}) == La.Walk.edits(TO, Bd.Book, _) : List<&2, Be.Edit<TO>>}
  {==}

def edits.same(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +s: Src<TR, TO, TL>, +ds: List<&2, Bk.Def>, +f: Fits(TR, TO, TL, s, ds), +ss: List<&2, Nt.Home>) -> {La.Walk.edits(TO, Co.Engine<TR, TO, TL>, Src.engine(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, ss)) == La.Walk.edits(TO, Bd.Book, Src.walk(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, ss)) : List<&2, Be.Edit<TO>>}:
  both.edits(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Src.engine(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, ss), Src.walk(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, ss), s, walk(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, ds, f, ss))

# and the same table
def both.table(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, -w: Wk.Walk<Co.Engine<TR, TO, TL>, TO>, -v: Wk.Walk<Bd.Book, TO>, +s: Src<TR, TO, TL>, q: Both(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, w, v, s)) -> {La.Walk.table(TO, Co.Engine<TR, TO, TL>, w) == La.Walk.table(TO, Bd.Book, v) : Hm.Homes<Wk.Seen<TO>>}:
  (+ns, r1) = q
  (+hs, r2) = r1
  (+k, r3) = r2
  (+ts, r4) = r3
  (+as, r5) = r4
  (e1, e2) = r5
  %Equal.sym(Wk.Walk<Co.Engine<TR, TO, TL>, TO>, w, Wk.Walk{ns, hs, k, ts, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as)}, e1) : {La.Walk.table(TO, Co.Engine<TR, TO, TL>, _) == La.Walk.table(TO, Bd.Book, v) : Hm.Homes<Wk.Seen<TO>>}
  %Equal.sym(Wk.Walk<Bd.Book, TO>, v, Wk.Walk{ns, hs, k, ts, Src.book(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s)}, e2) : {La.Walk.table(TO, Co.Engine<TR, TO, TL>, Wk.Walk{ns, hs, k, ts, Src.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, as)}) == La.Walk.table(TO, Bd.Book, _) : Hm.Homes<Wk.Seen<TO>>}
  {==}

def table.same(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +s: Src<TR, TO, TL>, +ds: List<&2, Bk.Def>, +f: Fits(TR, TO, TL, s, ds), +ss: List<&2, Nt.Home>) -> {La.Walk.table(TO, Co.Engine<TR, TO, TL>, Src.engine(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, ss)) == La.Walk.table(TO, Bd.Book, Src.walk(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, ss)) : Hm.Homes<Wk.Seen<TO>>}:
  both.table(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Src.engine(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, ss), Src.walk(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, ss), s, walk(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, s, ds, f, ss))

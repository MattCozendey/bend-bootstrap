# The engine: a compile is a turn
# ===============================
#
# A compile starts from nothing (fresh), or it goes on from the last program with what the
# search proposes, when this passes the test (tested). turn_of.bend says the rest.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/shared/proofs/registry.bend as G
import ../spec.bend as Sp
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./turn_new.bend as Nw
import ./turn_of.bend as Of
# the proof of a law that is used here
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/turns.bend as Tu
import ./makes.bend as Mk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/shared.bend as Cfg
import ../core.bend as Co
import ../../../Compiler/Names/impl.bend as Nm
import ./prog_laws.bend as Pf

# the operations after the engine was asked for the homes as have the same book
def asks.same(-O: Data, -L: Data, +as: List<&2, Nt.Home>, +h: Op.Ops(O, L), +ds: List<&2, Bk.Def>, e: Op.Same(O, L, ds, h)) -> Op.Same(O, L, ds, Op.asks(O, L, as, h)):
  %Equal.sym(List<&2, Bk.Def>, Op.book(O, L, Op.asks(O, L, as, h)), Op.book(O, L, h), Op.asks.book(O, L, as, h)) : Sp.Books.same(ds, _)
  e

# From nothing
# ------------

# more requests for objects
def asks.app(-O: Data, -L: Data, as: List<&2, Nt.Home>, +bs: List<&2, Nt.Home>, +h: Op.Ops(O, L)) -> {Op.asks(O, L, as, Op.asks(O, L, bs, h)) == Op.asks(O, L, List.append(&2, Nt.Home, as, bs), h) : Op.Ops(O, L)}:
  match as:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      Equal.cong(Op.Ops(O, L), Op.Ops(O, L), x => Con{Op.Op.made{s, k}, x}, Op.asks(O, L, rest, Op.asks(O, L, bs, h)), Op.asks(O, L, List.append(&2, Nt.Home, rest, bs), h), asks.app(O, L, rest, bs, h))
    case Con{Nt.Home.rt{}, +rest}:
      asks.app(O, L, rest, bs, h)

def asks.more(-O: Data, -L: Data, +as: List<&2, Nt.Home>, +c: Op.Ops(O, L), +h: Op.Ops(O, L), q: Of.Asks(O, L, c, h)) -> Of.Asks(O, L, Op.asks(O, L, as, c), h):
  (+bs, e) = q
  (List.append(&2, Nt.Home, as, bs), (%Equal.sym(Op.Ops(O, L), c, Op.asks(O, L, bs, h), e) : {Op.asks(O, L, as, _) == Op.asks(O, L, List.append(&2, Nt.Home, as, bs), h) : Op.Ops(O, L)}; asks.app(O, L, as, bs, h)))

# the start is no part of the empty program
def none.same(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~TL: Data, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> TL, ~none0: @r: R -> @-fs: List<&2, Nt.Fun> -> {emp(str(r, fs)) == emp(r) : TL}, +rt: R, +r0: R, +f: Nat, +ds: List<&2, Bk.Def>, er: {rt == La.Start(~lim, ~R, ~TO, ~str, r0, f, ds) : R}) -> {emp(rt) == emp(r0) : TL}:
  %Equal.sym(TO, rt, La.Start(~lim, ~R, ~TO, ~str, r0, f, ds), er) : {emp(_) == emp(r0) : TL}
  none0(r0, Bd.Start.funs(Op.Fresh(~lim, f, ds)))

# c: the operations of the engine; h: those before the compile, with the same book
def fresh.of(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> TL, ~lnk: TL -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, w: Wk.Walk<Co.Engine<R, TO, TL>, TO>, +l: TL, +n: Op.Seed<R>, +el: {l == emp(Op.Seed.runtime(R, n)) : TL}, +h: Op.Ops(TO, TL), +c: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +same: Op.Same(TO, TL, ds, c), +ts: Tn.Turns(R, TO), +rt: R, +er: {rt == La.Start(~lim, ~R, ~TO, ~str, Op.Seed.runtime(R, n), Op.Seed.fuel(R, n), ds) : R},
  +eb: {Op.book(TO, TL, c) == Op.book(TO, TL, h) : List<&2, Bk.Def>}, +ec: Of.Asks(TO, TL, c, h), q: Sigma<&2, &2, List<&2, Nt.Home>, as => La.Walked(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, w, as, n, c, ds, sth(rt))>) -> La.Ends(~lim, ~R, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, La.Compiled.walked(~R, ~TO, ~TL, ~P, ~lnk, w, l, rt, sth(rt)), n, h, ds, ts):
  match w:
    case Wk.Walk{_, +hs, +k, +xs, +st}:
      (+as, r1) = q
      (+e, r2) = r1
      (+fair, r3) = r2
      (+prog, had) = r3
      +es = Be.Edits.new(TO, xs, hs, Nil{})
      +us = Co.Engine.users(R, TO, TL, st)
      +t = {Tu.Turn{rt, es, us, Nil{}} : Tn.Turn(R, TO)}
      +g = Op.asks(TO, TL, as, c)
      +u = G.Reg.edits(TO, es, Nil{})
      +ss = sth(rt)
      +r = {Mk.reached(~lim, ~TO, ~mk, ~hom, ~nam, u, hs, ss, Op.Seed.fuel(R, n), ds, prog) : La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, u, u, hs, ss, Op.Seed.fuel(R, n), ds)}
      Of.ends(~lim, ~R, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~namof, lnk(l, rt, es, us, Nil{}), n, h, ds, ts, g, Nil{}, t, hs, k, ss, st, Tu.first.out(~R, ~TO, ~TL, ~P, ~emp, ~lnk, l, rt, es, us, Nil{}, Op.Seed.runtime(R, n), el), {==}, e, Equal.trans(List<&2, Bk.Def>, Op.book(TO, TL, Op.asks(TO, TL, as, c)), Op.book(TO, TL, c), Op.book(TO, TL, h), Op.asks.book(TO, TL, as, c), eb), Unit{}, er, asks.more(TO, TL, as, c, h, ec), +l1 => +os => ((fair, (Mk.makes(~lim, ~TO, ~mk, ~hom, ~nam, es, Nil{}, Nil{}, Unit{}, fair, u, {==}, hs, ss, Op.Seed.fuel(R, n), ds, r), Mk.own(~lim, ~R, ~TO, ~str, t, Op.Seed.runtime(R, n), Op.Seed.fuel(R, n), ds, er))), (Unit{}, (({==}, (Unit{}, Unit{})), (prog,
          Nw.stay(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, u, u, hs, ss, n, g, ds, asks.same(TO, TL, as, c, ds, same), l1, k, os, r, r, had))))))

def fresh(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~TL: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> TL, ~lnk: TL -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<TL, P>, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, ~none0: @r: R -> @-fs: List<&2, Nt.Fun> -> {emp(str(r, fs)) == emp(r) : TL}, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, +n: Op.Seed<R>, +h: Op.Ops(TO, TL), +c: Op.Ops(TO, TL), +ds: List<&2, Bk.Def>, +same: Op.Same(TO, TL, ds, c), +ts: Tn.Turns(R, TO), +rt: R, +er: {rt == La.Start(~lim, ~R, ~TO, ~str, Op.Seed.runtime(R, n), Op.Seed.fuel(R, n), ds) : R}, +eb: {Op.book(TO, TL, c) == Op.book(TO, TL, h) : List<&2, Bk.Def>}, +ec: Of.Asks(TO, TL, c, h)) ->
  La.Ends(~lim, ~R, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, La.Compiled.fresh(~lim, ~R, ~TO, ~TL, ~P, ~mk, ~hom, ~emp, ~lnk, Op.run(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, c, n), rt, sth(rt)), n, h, ds, ts):
  fresh.of(~lim, ~R, ~TO, ~TL, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~namof, La.Engine.walk(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~emp, n, c, sth(rt)), emp(rt), n, none.same(~lim, ~R, ~TO, ~TL, ~str, ~emp, ~none0, rt, Op.Seed.runtime(R, n), Op.Seed.fuel(R, n), ds, er), h, c, ds, same, ts, rt, er, eb, ec, La.the_walked_program(~lim, ~R, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, ~namof, n, c, ds, same, sth(rt)))

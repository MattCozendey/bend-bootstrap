# The engine: a compile that goes on from the last program
# ========================================================
#
# The search proposes a program, and the engine tests it (tested). When it fails the test, the
# compile starts from nothing (turn_compile.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../core.bend as Ec
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./turn_of.bend as Of
import ./turn_compile.bend as Co
import ./prog_test.bend as Te
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/turns.bend as Tu
import ./makes.bend as Mk
import ./told.bend as Tt
import ../../../Compiler/shared.bend as Cfg
import ./owed.bend as Ow
import ../../../Compiler/Names/impl.bend as Nm
import ./prog_search.bend as Pf
# the proofs of the laws that are used here

# the users of the homes that a program names, when the engine has its objects
def used(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~nam: O -> Nt.Home -> Bool, ~emp: R -> L, ~hdefs: @o: O -> Ow.All.defs(hom(o)), g: G.Reg(O), +n: Op.Seed<R>, +h: Op.Ops(O, L), +l: L, +hs: Hm.Homes<Wk.Seen<O>>, +k: Nat, +ss: List<&2, Nt.Home>, +os: List<&2, Nt.Home>, s: La.Stay(~R, ~O, ~L, ~hom, ~nam, g, Ec.Last{l, hs, k, ss, os, Ec.Picked.empty()}, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n))) -> Tt.Used(~O, ~hom, g, Ec.Engine.users(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n))):
  match g:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (x, y) = s
      (_, x1) = x
      (_, x2) = x1
      (has, _) = x2
      (La.the_users(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, ~hdefs, n, h, i, o, has), used(~lim, ~R, ~O, ~L, ~mk, ~hom, ~nam, ~emp, ~hdefs, rest, n, h, l, hs, k, ss, os, y))

# what the last program la of the engine says of the next turn, whose homes the engine st has
def next.told(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~nam: O -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +t: Tn.Turn(R, O), +us: Tn.Turns(R, O), -la: Ec.Last<O, L>, -st: Ec.Engine<R, O, L>, +n: Op.Seed<R>, +x: Tn.Turn(R, O), kept: La.Kept.in(~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Con{t, us}, la, st, Op.Seed.runtime(R, n)), eo: {Tu.Turn.odd(R, O, x) == Ec.Last.odd(O, L, la) : List<&2, Nt.Home>}, ud: Tt.Used(~O, ~hom, Tn.Turns.homes(R, O, Con{x, Con{t, us}}), Tn.Turn.users(R, O, x))) ->
  Tt.Told(~R, ~O, ~L, ~P, ~hom, ~emp, ~lnk, Con{x, Con{t, us}}, Op.Seed.runtime(R, n)):
  (_, (_, (told, (odd, _)))) = kept
  (Equal.trans(List<&2, Nt.Home>, Tu.Turn.odd(R, O, x), Ec.Last.odd(O, L, la), Tt.Odd(~R, ~O, ~L, ~P, ~emp, ~lnk, Con{t, us}, Op.Seed.runtime(R, n)), eo, odd), (ud, told))

def kept.linked(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~nam: O -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, -t: Tn.Turn(R, O), -us: Tn.Turns(R, O), -la: Ec.Last<O, L>, -st: Ec.Engine<R, O, L>, -rt: R, q: La.Kept.in(~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Con{t, us}, la, st, rt)) -> {Ec.Last.linked(O, L, la) == Tt.Linked(~R, ~O, ~L, ~P, ~emp, ~lnk, Con{t, us}, rt) : L}:
  (r, _) = q
  r

def kept.right(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~nam: O -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, -t: Tn.Turn(R, O), -us: Tn.Turns(R, O), -la: Ec.Last<O, L>, -st: Ec.Engine<R, O, L>, -rt: R, q: La.Kept.in(~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Con{t, us}, la, st, rt)) -> Tt.Right(~R, ~O, ~L, ~P, ~mk, ~str, ~emp, ~lnk, Con{t, us}, rt):
  (_, (r, _)) = q
  r

# what turn_of.bend asks of a program that passed the test. es: its edits, x: its turn
def tested.all(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~nam: O -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~hdefs: @o: O -> Ow.All.defs(hom(o)), +es: List<&2, Be.Edit<O>>, +hs: Hm.Homes<Wk.Seen<O>>, +la: Ec.Last<O, L>, +n: Op.Seed<R>, +h: Op.Ops(O, L), +g: Op.Ops(O, L), +ds: List<&2, Bk.Def>, +t: Tn.Turn(R, O), +us: Tn.Turns(R, O), +rt: R, +er: {rt == La.Start(~lim, ~R, ~O, ~str, Op.Seed.runtime(R, n), Op.Seed.fuel(R, n), ds) : R}, +k: Nat, +l: L, +os: List<&2, Nt.Home>, +kept: La.Kept.in(~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Con{t, us}, la, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n), Op.Seed.runtime(R, n)),
  +fair: Tu.Fair(O, es, Tn.Turns.homes(R, O, Con{t, us})), +prog: La.Program(~lim, ~O, ~mk, ~hom, ~nam, G.Reg.edits(O, es, Tn.Turns.homes(R, O, Con{t, us})), hs, sth(rt), Op.Seed.fuel(R, n), ds),
  +stay: La.Stay(~R, ~O, ~L, ~hom, ~nam, G.Reg.edits(O, es, Tn.Turns.homes(R, O, Con{t, us})), Ec.Last{l, hs, k, sth(rt), os, Ec.Picked.empty()}, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, g, n))) ->
  Of.Good(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, ds, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, g, n), Tu.Turn{rt, es, Ec.Engine.users(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, g, n)), Ec.Last.odd(O, L, la)}, Con{t, us}, hs, k, l, os):
  +x = {Tu.Turn{rt, es, Ec.Engine.users(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, g, n)), Ec.Last.odd(O, L, la)} : Tn.Turn(R, O)}
  +was = Tn.Turns.homes(R, O, Con{t, us})
  +now = G.Reg.edits(O, es, was)
  +ss = sth(rt)
  +f = Op.Seed.fuel(R, n)
  ((fair, (Mk.makes(~lim, ~O, ~mk, ~hom, ~nam, es, was, was, Te.turns.is(R, O, Con{t, us}), fair, now, {==}, hs, ss, f, ds, Mk.reached(~lim, ~O, ~mk, ~hom, ~nam, now, hs, ss, f, ds, prog)), Mk.own(~lim, ~R, ~O, ~str, x, Op.Seed.runtime(R, n), f, ds, er))), (kept.right(~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, t, us, la, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n), Op.Seed.runtime(R, n), kept),
    (next.told(~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, t, us, la, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n), n, x, kept, {==}, used(~lim, ~R, ~O, ~L, ~mk, ~hom, ~nam, ~emp, ~hdefs, now, n, g, l, hs, k, ss, os, stay)), (prog, stay))))

def tested.good(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~nam: O -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~hdefs: @o: O -> Ow.All.defs(hom(o)), +es: List<&2, Be.Edit<O>>, +hs: Hm.Homes<Wk.Seen<O>>, +la: Ec.Last<O, L>, +n: Op.Seed<R>, +h: Op.Ops(O, L), +g: Op.Ops(O, L), +ds: List<&2, Bk.Def>, +t: Tn.Turn(R, O), +us: Tn.Turns(R, O), +rt: R, +er: {rt == La.Start(~lim, ~R, ~O, ~str, Op.Seed.runtime(R, n), Op.Seed.fuel(R, n), ds) : R}, +k: Nat, +l: L, +os: List<&2, Nt.Home>, +kept: La.Kept.in(~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Con{t, us}, la, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n), Op.Seed.runtime(R, n)),
  q: K.P2(Tu.Fair(O, es, Tn.Turns.homes(R, O, Con{t, us})), K.P2(La.Program(~lim, ~O, ~mk, ~hom, ~nam, G.Reg.edits(O, es, Tn.Turns.homes(R, O, Con{t, us})), hs, sth(rt), Op.Seed.fuel(R, n), ds), La.Stay(~R, ~O, ~L, ~hom, ~nam, G.Reg.edits(O, es, Tn.Turns.homes(R, O, Con{t, us})), Ec.Last{l, hs, k, sth(rt), os, Ec.Picked.empty()}, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, g, n))))) ->
  Of.Good(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, ds, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, g, n), Tu.Turn{rt, es, Ec.Engine.users(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, g, n)), Ec.Last.odd(O, L, la)}, Con{t, us}, hs, k, l, os):
  (fair, r1) = q
  (prog, stay) = r1
  tested.all(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~hdefs, es, hs, la, n, h, g, ds, t, us, rt, er, k, l, os, kept, fair, prog, stay)

# no program is there after no turns
def none.rank(-r: Nat, -p: Nat, -G: Type, a: {r == 0n : Nat}, b: {r == 1n+p : Nat}) -> G:
  K.ff(G, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 1n+p, 0n, Equal.trans(Nat, 1n+p, r, 0n, Equal.sym(Nat, r, 1n+p, b), a)))

# A program that passed the test
# ------------------------------

# st0: the engine after the search, which asked it for the homes as
def tested(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~nam: O -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~namin: @o: O -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, ~hdefs: @o: O -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, ~none0: @r: R -> @-fs: List<&2, Nt.Fun> -> {emp(str(r, fs)) == emp(r) : L}, b: Bool, +n: Op.Seed<R>, +h: Op.Ops(O, L), +ds: List<&2, Bk.Def>, +same: Op.Same(O, L, ds, h), +t: Tn.Turn(R, O), +us: Tn.Turns(R, O), +rt: R, +er: {rt == La.Start(~lim, ~R, ~O, ~str, Op.Seed.runtime(R, n), Op.Seed.fuel(R, n), ds) : R}, +kept: La.Kept(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, h, Con{t, us}), +as: List<&2, Nt.Home>, +js: List<&2, Nt.Home>, +ps: Hm.Homes<Wk.Seen<O>>, +k: Nat,
  +fine: {Ec.Homes.are_program(~O, ~hom, ~nam, ~Nt.Home.is_eq, La.Looked(O, L, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)), js), Ec.Homes.renew(~Ec.Engine<R, O, L>, ~O, ~(h => s => Ec.Engine.object(R, O, L, h, s)), La.Looked(O, L, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)), js), ps, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, Op.asks(O, L, as, h), n), Ec.Last.homes(O, L, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)))), Ec.Last.homes(O, L, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n))), Ec.Last.start(O, L, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n))), sth(rt), Ec.Engine.defs(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, Op.asks(O, L, as, h), n)), Ec.Engine.users(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, Op.asks(O, L, as, h), n))) == b : Bool}) ->
  La.Ends(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, La.Compiled.if(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~emp, ~lnk, b, La.Looked(O, L, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)), js), Ec.Homes.renew(~Ec.Engine<R, O, L>, ~O, ~(h => s => Ec.Engine.object(R, O, L, h, s)), La.Looked(O, L, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)), js), ps, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, Op.asks(O, L, as, h), n), Ec.Last.homes(O, L, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)))), k, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, Op.asks(O, L, as, h), n), Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)), rt, sth(rt)), n, h, ds, Con{t, us}):
  match b:
    case True{}:
      +la = Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n))
      +g = Op.asks(O, L, as, h)
      +js0 = La.Looked(O, L, la, js)
      +hs = Ec.Homes.renew(~Ec.Engine<R, O, L>, ~O, ~(h => s => Ec.Engine.object(R, O, L, h, s)), js0, ps, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, g, n), Ec.Last.homes(O, L, la))
      +es = Be.Edits.of(~O, ~Ec.Picked, ~Ec.Picked.has, js0, Ec.Last.homes(O, L, la), hs, Ec.Last.changes(O, L, la), Nil{})
      +ss = sth(rt)
      +ts = {Con{t, us} : Tn.Turns(R, O)}
      +ws = Ec.Engine.users(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, g, n))
      Of.ends(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~namof, lnk(Ec.Last.linked(O, L, la), rt, es, ws, Ec.Last.odd(O, L, la)), n, h, ds, ts, g, ts, Tu.Turn{rt, es, ws, Ec.Last.odd(O, L, la)}, hs, k, ss, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, g, n), Equal.cong(L, Be.LinkOut<L, P>, x => lnk(x, rt, es, ws, Ec.Last.odd(O, L, la)), Ec.Last.linked(O, L, la), Tt.Linked(~R, ~O, ~L, ~P, ~emp, ~lnk, ts, Op.Seed.runtime(R, n)), kept.linked(~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, t, us, la, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n), Op.Seed.runtime(R, n), kept)), {==}, {==}, Op.asks.book(O, L, as, h), {==}, er, (as, {==}), +l => +os => tested.good(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~hdefs, es, hs, la, n, h, g, ds, t, us, rt, er, k, l, os, kept, La.a_tested_program(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~hdefs, ~namof, n, h, ds, same, t, us, kept, as, js, ps, ss, fine, l, k, os)))
    case False{}:
      Co.fresh(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~none0, ~namof, n, h, Op.asks(O, L, as, h), ds, Co.asks.same(O, L, as, h, ds, same), Con{t, us}, rt, er, Op.asks.book(O, L, as, h), (as, {==}))

# Both kinds of compile
# ---------------------

def reach.of(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~nam: O -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~namin: @o: O -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, ~hdefs: @o: O -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, ~none0: @r: R -> @-fs: List<&2, Nt.Fun> -> {emp(str(r, fs)) == emp(r) : L}, w: Wk.Walk<Ec.Engine<R, O, L>, O>, +n: Op.Seed<R>, +h: Op.Ops(O, L), +ds: List<&2, Bk.Def>, +same: Op.Same(O, L, ds, h), +t: Tn.Turn(R, O), +us: Tn.Turns(R, O), +rt: R, +er: {rt == La.Start(~lim, ~R, ~O, ~str, Op.Seed.runtime(R, n), Op.Seed.fuel(R, n), ds) : R}, +kept: La.Kept(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, h, Con{t, us}),
  q: Sigma<&2, &2, List<&2, Nt.Home>, as => {La.Walk.state(O, Ec.Engine<R, O, L>, w) == Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, Op.asks(O, L, as, h), n) : Ec.Engine<R, O, L>}>) -> La.Ends(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, La.Compiled.reach(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~emp, ~lnk, w, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)), rt, sth(rt)), n, h, ds, Con{t, us}):
  match w:
    case Wk.Walk{+xs, +ps, +k, +js, +st}:
      (+as, e) = q
      %Equal.sym(Ec.Engine<R, O, L>, st, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, Op.asks(O, L, as, h), n), e) : La.Ends(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, La.Compiled.reach(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~emp, ~lnk, Wk.Walk{xs, ps, k, js, _}, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)), rt, sth(rt)), n, h, ds, Con{t, us})
      tested(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~hdefs, ~namof, ~none0, Ec.Homes.are_program(~O, ~hom, ~nam, ~Nt.Home.is_eq, La.Looked(O, L, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)), js), Ec.Homes.renew(~Ec.Engine<R, O, L>, ~O, ~(h => s => Ec.Engine.object(R, O, L, h, s)), La.Looked(O, L, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)), js), ps, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, Op.asks(O, L, as, h), n), Ec.Last.homes(O, L, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)))), Ec.Last.homes(O, L, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n))), Ec.Last.start(O, L, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n))), sth(rt), Ec.Engine.defs(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, Op.asks(O, L, as, h), n)), Ec.Engine.users(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, Op.asks(O, L, as, h), n))), n, h, ds, same, t, us, rt, er, kept, as, js, ps, k, {==})

# r: the rank of the last program
def start(~lim: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> O, ~hom: O -> List<&2, Nt.Home>, ~nam: O -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~namin: @o: O -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, ~hdefs: @o: O -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, ~none0: @r: R -> @-fs: List<&2, Nt.Fun> -> {emp(str(r, fs)) == emp(r) : L}, r: Nat, ts: Tn.Turns(R, O), +n: Op.Seed<R>, +h: Op.Ops(O, L), +ds: List<&2, Bk.Def>, +same: Op.Same(O, L, ds, h), +rt: R, +er: {rt == La.Start(~lim, ~R, ~O, ~str, Op.Seed.runtime(R, n), Op.Seed.fuel(R, n), ds) : R}, +kept: La.Kept(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, h, ts), e: {Ec.Last.rank(O, L, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n))) == r : Nat}) ->
  La.Ends(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, La.Compiled.start(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~emp, ~lnk, r, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n), rt, sth(rt)), n, h, ds, ts):
  match r ts:
    case 0n +us:
      Co.fresh(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~none0, ~namof, n, h, h, ds, same, us, rt, er, {==}, (Nil{}, {==}))
    case 1n++p Nil{}:
      none.rank(Ec.Last.rank(O, L, Ec.Engine.last(R, O, L, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n))), p, La.Ends(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, La.Compiled.start(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~emp, ~lnk, 1n+p, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n), rt, sth(rt)), n, h, ds, Nil{}), kept, e)
    case 1n+_ Con{+t, +us}:
      reach.of(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~hdefs, ~namof, ~none0, Ec.Engine.reach(~lim, ~R, ~O, ~L, ~mk, ~hom, ~nam, Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n), sth(rt)), n, h, ds, same, t, us, rt, er, kept, La.the_search_only_asks(~lim, ~R, ~O, ~L, ~mk, ~hom, ~nam, ~emp, n, h, sth(rt)))

def La.a_compile_is_a_turn(lim, R, O, L, P, mk, hom, nam, sth, str, emp, lnk, namin, hdefs, namof, none0, n, h, ds, same, ts, kept):
  +st = Op.run(~lim, ~R, ~O, ~L, ~mk, ~hom, ~emp, h, n)
  +sm = {same : Op.Same(O, L, ds, h)}
  start(~lim, ~R, ~O, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~hdefs, ~namof, ~none0, Ec.Last.rank(O, L, Ec.Engine.last(R, O, L, st)), ts, n, h, ds, sm, str(Ec.Engine.runtime(R, O, L, st), Bd.Start.funs(Ec.Engine.known(R, O, L, st))), La.the_start(~lim, ~R, ~O, ~L, ~mk, ~hom, ~str, ~emp, n, h, ds, sm), kept, {==})

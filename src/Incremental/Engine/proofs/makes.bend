# The engine: the objects of its programs are made
# ================================================
#
# Each object of a program comes from the functions of its home (Targets/shared/proofs/made.bend).
# So does each new object of the edits that give the program, and so does the start.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/label_sorted.bend as S
import ../../../Targets/shared/proofs/home_order.bend as O
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/shared/proofs/made.bend as Md
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./prog_one.bend as Po
import ./tab_laws.bend as Ta
import ../../../Compiler/shared.bend as Cfg

# kn: what is known of the book, and b: the book as it is compiled. Both are variables, so that a
# checker need not compute them
def side.made(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, m: Maybe<&2, Bk.Def>, +kn: Bd.Known, +b: Bd.Book, +f: Nat, +ds: List<&2, Bk.Def>, ek: {Bd.Known.of(~lim, f, ds) == kn : Bd.Known}, +s: Nt.Side, +k: List<&2, Word(8n)>, +o: TO, em: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}, e: {La.Got.obj(TO, Bd.Book, Wk.Got{Wk.Known.made(~lim, ~TO, ~mk, m, kn, s), b}) == Some{o} : Maybe<&2, TO>}) ->
  Tu.Made(~TO, ~mk, o, Nt.Home.def{s, k}, 0n):
  match m:
    case Some{+d}:
      %K.some.inj(TO, Wk.Out.obj(TO, Wk.Known.out(~lim, ~TO, ~mk, kn, s, d)), o, Equal.trans(Maybe<&2, TO>, Some{Wk.Out.obj(TO, Wk.Known.out(~lim, ~TO, ~mk, kn, s, d))}, La.Got.obj(TO, Bd.Book, Wk.Got{Some{Wk.Known.out(~lim, ~TO, ~mk, kn, s, d)}, b}), Some{o},
        Equal.sym(Maybe<&2, TO>, La.Got.obj(TO, Bd.Book, Wk.Got{Some{Wk.Known.out(~lim, ~TO, ~mk, kn, s, d)}, b}), Some{Wk.Out.obj(TO, Wk.Known.out(~lim, ~TO, ~mk, kn, s, d))}, Ta.got.of(TO, Bd.Book, Some{Wk.Known.out(~lim, ~TO, ~mk, kn, s, d)}, b)), e)) :
        Tu.Made(~TO, ~mk, _, Nt.Home.def{s, k}, 0n)
      Md.object.made(~lim, ~TO, ~mk, kn, f, ds, ek, s, k, d, em)
    case None{}:
      K.none.some(TO, Tu.Made(~TO, ~mk, o, Nt.Home.def{s, k}, 0n), o, e)

def known.is(~lim: Cfg.Limits, +f: Nat, +ds: List<&2, Bk.Def>) -> {Bd.Known.of(~lim, f, ds) == Op.Fresh(~lim, f, ds) : Bd.Known}:
  {==}

# FACT: an object that a compile of ds gives for a home is made for it
def object.made(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, +f: Nat, +ds: List<&2, Bk.Def>, h: Nt.Home, +o: TO, e: {La.Object(~lim, ~TO, ~mk, f, ds, h) == Some{o} : Maybe<&2, TO>}) -> Tu.Made(~TO, ~mk, o, h, 0n):
  match h:
    case Nt.Home.def{+s, +k}:
      side.made(~lim, ~TO, ~mk, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(~lim, f, ds), Op.Fresh.book(~lim, f, ds), f, ds, known.is(~lim, f, ds), s, k, o, {==}, e)
    case Nt.Home.rt{}:
      K.none.some(TO, Tu.Made(~TO, ~mk, o, Nt.Home.rt{}, 0n), o, e)

def made.if(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, x: Maybe<&2, TO>, +h: Nt.Home, +p: G.Reg(TO), +hs: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, +u: Nat, +ds: List<&2, Bk.Def>, r: La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, p, p, hs, ss, u, ds), e: {G.Get(TO, p, h) == x : Maybe<&2, TO>}) -> Tu.Made.if(~TO, ~mk, x, h):
  match x:
    case None{}:
      Unit{}
    case Some{+o}:
      object.made(~lim, ~TO, ~mk, u, ds, h, o, Po.home.made(~lim, ~TO, ~mk, ~hom, ~nam, h, o, p, hs, ss, u, ds, Po.reached.at(~lim, ~TO, ~mk, ~hom, ~nam, p, h, o, e, p, hs, ss, u, ds, r)))

# the home h after its edit, when no later one is of h
def now(-TO: Data, +rest: List<&2, Be.Edit<TO>>, +g: G.Reg(TO), +ig: G.Is(TO, g), +h: Nt.Home, +x: Maybe<&2, TO>, n: {Tu.Edited(TO, rest, h) == None{} : Maybe<&2, Be.Edit<TO>>}) ->
  {G.Get(TO, G.Reg.edits(TO, rest, G.Reg.put(TO, g, h, x)), h) == x : Maybe<&2, TO>}:
  +g1 = G.Reg.put(TO, g, h, x)
  Equal.trans(Maybe<&2, TO>, G.Get(TO, G.Reg.edits(TO, rest, g1), h), G.After(TO, rest, h, G.Get(TO, g1, h)), x, G.edits.get(TO, rest, g1, h, G.put.is(TO, x, g, h, ig)),
    Equal.trans(Maybe<&2, TO>, G.After(TO, rest, h, G.Get(TO, g1, h)), G.Get(TO, g1, h), x, Tu.after.quiet(TO, rest, h, G.Get(TO, g1, h), n),
      Equal.trans(Maybe<&2, TO>, G.Get(TO, g1, h), S.At(TO, Hm.Home.cmp(h, h), x, G.Get(TO, g, h)), x, G.get.put(TO, x, g, h, h, ig),
        (%Equal.sym(Cmp, Hm.Home.cmp(h, h), EQ{}, O.home.refl(h)) : {S.At(TO, _, x, G.Get(TO, g, h)) == x : Maybe<&2, TO>}; {==}))))

# FACT: fair edits that give the program p of the book ds have made objects
def makes(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, es: List<&2, Be.Edit<TO>>, -f: G.Reg(TO), +g: G.Reg(TO), +ig: G.Is(TO, g), fair: Tu.Fair(TO, es, f), +p: G.Reg(TO), +eq: {G.Reg.edits(TO, es, g) == p : G.Reg(TO)}, +hs: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, +u: Nat, +ds: List<&2, Bk.Def>, +r: La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, p, p, hs, ss, u, ds)) ->
  Tu.Makes(~TO, ~mk, es):
  match es:
    case Nil{}:
      Unit{}
    case Con{Be.Edit{+h, +o, +x}, +rest}:
      (_, (_, (+n, more))) = fair
      (made.if(~lim, ~TO, ~mk, ~hom, ~nam, x, h, p, hs, ss, u, ds, r, (%eq : {G.Get(TO, _, h) == x : Maybe<&2, TO>}; now(TO, rest, g, ig, h, x, n))),
        makes(~lim, ~TO, ~mk, ~hom, ~nam, rest, f, G.Reg.put(TO, g, h, x), G.put.is(TO, x, g, h, ig), more, p, eq, hs, ss, u, ds, r))

def reached(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, -g: G.Reg(TO), -hs: Hm.Homes<Wk.Seen<TO>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: List<&2, Bk.Def>, p: La.Program(~lim, ~TO, ~mk, ~hom, ~nam, g, hs, ss, f, ds)) -> La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, g, g, hs, ss, f, ds):
  (_, (_, (_, r))) = p
  r

# FACT: the runtime of a turn is that of the engine, with the functions that start the book ds
def own(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~str: R -> List<&2, Nt.Fun> -> R, +t: Tn.Turn(R, TO), +rt: R, +f: Nat, +ds: List<&2, Bk.Def>, er: {Tn.Turn.runtime(R, TO, t) == La.Start(~lim, ~R, ~TO, ~str, rt, f, ds) : R}) -> Tu.Own(~R, ~TO, ~str, t, rt):
  (Bd.Start.funs(Op.Fresh(~lim, f, ds)), (er, Md.start.named(Op.Fresh(~lim, f, ds))))

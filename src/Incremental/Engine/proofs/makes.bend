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
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/kit.bend as K
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/label_sorted.bend as S
import ../../../Targets/shared/proofs/home_order.bend as O
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/shared/proofs/made.bend as Md
import ../impl.bend as En
import ../core.bend as Co
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./prog_one.bend as Po
import ./tab_laws.bend as Ta

# kn: what is known of the book, and b: the book as it is compiled. Both are variables, so that a
# checker need not compute them
def side.made(m: Maybe<&2, Bk.Def>, +kn: Bd.Known, +b: Bd.Book, +f: Nat, +ds: List<&2, Bk.Def>, ek: {Bd.Known.of(~Tune.limits(), f, ds) == kn : Bd.Known}, +s: Nt.Side, +k: List<&2, Word(8n)>, +o: Ob.Obj, em: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}, e: {La.Got.obj(Bd.Book, Wk.Got{Bui.Known.made(m, kn, s), b}) == Some{o} : Maybe<&2, Ob.Obj>}) ->
  Tu.Made(~Ob.Obj, ~Ob.Obj.of, o, Nt.Home.def{s, k}, 0n):
  match m:
    case Some{+d}:
      %K.some.inj(Ob.Obj, Wk.Out.obj(Ob.Obj, Bui.Known.out(kn, s, d)), o, Equal.trans(Maybe<&2, Ob.Obj>, Some{Wk.Out.obj(Ob.Obj, Bui.Known.out(kn, s, d))}, La.Got.obj(Bd.Book, Wk.Got{Some{Bui.Known.out(kn, s, d)}, b}), Some{o},
        Equal.sym(Maybe<&2, Ob.Obj>, La.Got.obj(Bd.Book, Wk.Got{Some{Bui.Known.out(kn, s, d)}, b}), Some{Wk.Out.obj(Ob.Obj, Bui.Known.out(kn, s, d))}, Ta.got.of(Bd.Book, Some{Bui.Known.out(kn, s, d)}, b)), e)) :
        Tu.Made(~Ob.Obj, ~Ob.Obj.of, _, Nt.Home.def{s, k}, 0n)
      Md.object.made(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, kn, f, ds, ek, s, k, d, em)
    case None{}:
      K.none.some(Ob.Obj, Tu.Made(~Ob.Obj, ~Ob.Obj.of, o, Nt.Home.def{s, k}, 0n), o, e)

def known.is(+f: Nat, +ds: List<&2, Bk.Def>) -> {Bd.Known.of(~Tune.limits(), f, ds) == Op.Fresh(f, ds) : Bd.Known}:
  {==}

# FACT: an object that a compile of ds gives for a home is made for it
def object.made(+f: Nat, +ds: List<&2, Bk.Def>, h: Nt.Home, +o: Ob.Obj, e: {La.Object(f, ds, h) == Some{o} : Maybe<&2, Ob.Obj>}) -> Tu.Made(~Ob.Obj, ~Ob.Obj.of, o, h, 0n):
  match h:
    case Nt.Home.def{+s, +k}:
      side.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(f, ds), Op.Fresh.book(f, ds), f, ds, known.is(f, ds), s, k, o, {==}, e)
    case Nt.Home.rt{}:
      K.none.some(Ob.Obj, Tu.Made(~Ob.Obj, ~Ob.Obj.of, o, Nt.Home.rt{}, 0n), o, e)

def made.if(x: Maybe<&2, Ob.Obj>, +h: Nt.Home, +p: G.Reg(Ob.Obj), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +u: Nat, +ds: List<&2, Bk.Def>, r: La.Reached(p, p, hs, ss, u, ds), e: {G.Get(Ob.Obj, p, h) == x : Maybe<&2, Ob.Obj>}) -> Tu.Made.if(~Ob.Obj, ~Ob.Obj.of, x, h):
  match x:
    case None{}:
      Unit{}
    case Some{+o}:
      object.made(u, ds, h, o, Po.home.made(h, o, p, hs, ss, u, ds, Po.reached.at(p, h, o, e, p, hs, ss, u, ds, r)))

# the home h after its edit, when no later one is of h
def now(+rest: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +ig: G.Is(Ob.Obj, g), +h: Nt.Home, +x: Maybe<&2, Ob.Obj>, n: {Tu.Edited(Ob.Obj, rest, h) == None{} : Maybe<&2, Be.Edit<Ob.Obj>>}) ->
  {G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, rest, G.Reg.put(Ob.Obj, g, h, x)), h) == x : Maybe<&2, Ob.Obj>}:
  +g1 = G.Reg.put(Ob.Obj, g, h, x)
  Equal.trans(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, rest, g1), h), G.After(Ob.Obj, rest, h, G.Get(Ob.Obj, g1, h)), x, G.edits.get(Ob.Obj, rest, g1, h, G.put.is(Ob.Obj, x, g, h, ig)),
    Equal.trans(Maybe<&2, Ob.Obj>, G.After(Ob.Obj, rest, h, G.Get(Ob.Obj, g1, h)), G.Get(Ob.Obj, g1, h), x, Tu.after.quiet(Ob.Obj, rest, h, G.Get(Ob.Obj, g1, h), n),
      Equal.trans(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, g1, h), S.At(Ob.Obj, Hm.Home.cmp(h, h), x, G.Get(Ob.Obj, g, h)), x, G.get.put(Ob.Obj, x, g, h, h, ig),
        (%Equal.sym(Cmp, Hm.Home.cmp(h, h), EQ{}, O.home.refl(h)) : {S.At(Ob.Obj, _, x, G.Get(Ob.Obj, g, h)) == x : Maybe<&2, Ob.Obj>}; {==}))))

# FACT: fair edits that give the program p of the book ds have made objects
def makes(es: List<&2, Be.Edit<Ob.Obj>>, -f: G.Reg(Ob.Obj), +g: G.Reg(Ob.Obj), +ig: G.Is(Ob.Obj, g), fair: Tu.Fair(Ob.Obj, es, f), +p: G.Reg(Ob.Obj), +eq: {G.Reg.edits(Ob.Obj, es, g) == p : G.Reg(Ob.Obj)}, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +u: Nat, +ds: List<&2, Bk.Def>, +r: La.Reached(p, p, hs, ss, u, ds)) ->
  Tu.Makes(~Ob.Obj, ~Ob.Obj.of, es):
  match es:
    case Nil{}:
      Unit{}
    case Con{Be.Edit{+h, +o, +x}, +rest}:
      (_, (_, (+n, more))) = fair
      (made.if(x, h, p, hs, ss, u, ds, r, (%eq : {G.Get(Ob.Obj, _, h) == x : Maybe<&2, Ob.Obj>}; now(rest, g, ig, h, x, n))),
        makes(rest, f, G.Reg.put(Ob.Obj, g, h, x), G.put.is(Ob.Obj, x, g, h, ig), more, p, eq, hs, ss, u, ds, r))

def reached(-g: G.Reg(Ob.Obj), -hs: Hm.Homes<Wk.Seen<Ob.Obj>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: List<&2, Bk.Def>, p: La.Program(g, hs, ss, f, ds)) -> La.Reached(g, g, hs, ss, f, ds):
  (_, (_, (_, r))) = p
  r

# FACT: the runtime of a turn is that of the engine, with the functions that start the book ds
def own(+t: Tn.Turn(), +rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>, er: {Tn.Turn.runtime(t) == La.Start(rt, f, ds) : Ob.Obj}) -> Tu.Own(~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, t, rt):
  (Bd.Start.funs(Op.Fresh(f, ds)), (er, Md.start.named(Op.Fresh(f, ds))))

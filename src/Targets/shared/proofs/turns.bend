# The turns of a linker
# =====================
#
# A turn is what one compile asks of the linker of a target. The turns since the last program
# from nothing say all of its program: Turns.linked, with the homes Turns.homes. R is the
# runtime of a target, O its objects, L its linked program, P its patches. The engine proves
# that its compiles are such turns; a linker proves what its program is after them.

import Base
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Shared/proofs/kit.bend as K
import ../backend.bend as Be
import ../homes.bend as Hm
import ../parts.bend as Pt
import ./registry.bend as G
import ./label_sorted.bend as S
import ./home_order.bend as Or
import ../../../Shared/proofs/word.bend as Wo

def Users() -> Data:
  Nm.Trie<List<&2, List<&2, Word(8n)>>>

# rt: the runtime of the program, with its start; es: its homes that are not what they were;
# us: the users of each name; os: the homes that the turn before asked to look at again
type Turn<-R: Data, -O: Data> is Data:
  Turn{rt: R, es: List<&2, Be.Edit<O>>, us: Users(), os: List<&2, Nt.Home>}

def Turn.runtime(-R: Data, -O: Data, t: Turn<R, O>) -> R:
  match t:
    case Turn{rt, _, _, _}:
      rt

def Turn.edits(-R: Data, -O: Data, t: Turn<R, O>) -> List<&2, Be.Edit<O>>:
  match t:
    case Turn{_, es, _, _}:
      es

def Turn.users(-R: Data, -O: Data, t: Turn<R, O>) -> Users():
  match t:
    case Turn{_, _, us, _}:
      us

def Turn.odd(-R: Data, -O: Data, t: Turn<R, O>) -> List<&2, Nt.Home>:
  match t:
    case Turn{_, _, _, os}:
      os

# the last turn first
def Turns(-R: Data, -O: Data) -> Data:
  List<&2, Turn<R, O>>

# the homes with their objects after the turns, in their order
def Turns.homes(-R: Data, -O: Data, ts: Turns(R, O)) -> G.Reg(O):
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      G.Reg.edits(O, Turn.edits(R, O, t), Turns.homes(R, O, rest))

def Out.linked(-L: Data, -P: Data, o: Be.LinkOut<L, P>) -> L:
  match o:
    case Be.LinkOut{_, l, _, _}:
      l

def Out.patches(-L: Data, -P: Data, o: Be.LinkOut<L, P>) -> List<&2, P>:
  match o:
    case Be.LinkOut{ps, _, _, _}:
      ps

def Out.odd(-L: Data, -P: Data, o: Be.LinkOut<L, P>) -> List<&2, Nt.Home>:
  match o:
    case Be.LinkOut{_, _, os, _}:
      os

def Out.fits(-L: Data, -P: Data, o: Be.LinkOut<L, P>) -> Bool:
  match o:
    case Be.LinkOut{_, _, _, ok}:
      ok

# what the linker makes of the turn t, when its program was l
def Turn.out(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~link: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  t: Turn<R, O>, l: L) -> Be.LinkOut<L, P>:
  match t:
    case Turn{rt, es, us, os}:
      link(l, rt, es, us, os)

# the program after the turns, from the empty one for the runtime rt
def Turns.linked(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~empty: R -> L, ~link: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  ts: Turns(R, O), rt: R) -> L:
  match ts:
    case Nil{}:
      empty(rt)
    case Con{t, rest}:
      Out.linked(L, P, Turn.out(~R, ~O, ~L, ~P, ~link, t, Turns.linked(~R, ~O, ~L, ~P, ~empty, ~link, rest, rt)))

# the turn t after the turns us
def Turns.out(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~empty: R -> L, ~link: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  t: Turn<R, O>, us: Turns(R, O), rt: R) -> Be.LinkOut<L, P>:
  Turn.out(~R, ~O, ~L, ~P, ~link, t, Turns.linked(~R, ~O, ~L, ~P, ~empty, ~link, us, rt))

# the first turn, when the program l before it is the empty one. Turns.linked is written out, so that a
# checker compares equal spellings and need not compute what the linker does
def first.out(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~empty: R -> L, ~link: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  +l: L, +rt: R, +es: List<&2, Be.Edit<O>>, +us: Users(), +os: List<&2, Nt.Home>, +r0: R, el: {l == empty(r0) : L}) -> {link(l, rt, es, us, os) == Turns.out(~R, ~O, ~L, ~P, ~empty, ~link, Turn{rt, es, us, os}, Nil{}, r0) : Be.LinkOut<L, P>}:
  Equal.cong(L, Be.LinkOut<L, P>, x => link(x, rt, es, us, os), l, Turns.linked(~R, ~O, ~L, ~P, ~empty, ~link, Nil{}, r0), el)

# Edits that are fair
# -------------------

def Home.is_def(h: Nt.Home) -> Bool:
  match h:
    case Nt.Home.def{_, _}:
      True{}
    case Nt.Home.rt{}:
      False{}

def Edited.if(-O: Data, here: Bool, e: Be.Edit<O>, rest: Maybe<&2, Be.Edit<O>>) -> Maybe<&2, Be.Edit<O>>:
  match here:
    case True{}:
      Some{e}
    case False{}:
      rest

def Edit.home(-O: Data, e: Be.Edit<O>) -> Nt.Home:
  match e:
    case Be.Edit{h, _, _}:
      h

# the first edit of the home h
def Edited(-O: Data, es: List<&2, Be.Edit<O>>, +h: Nt.Home) -> Maybe<&2, Be.Edit<O>>:
  match es:
    case Nil{}:
      None{}
    case Con{+e, rest}:
      Edited.if(O, Cmp.is_eq(Hm.Home.cmp(h, Edit.home(O, e))), e, Edited(O, rest, h))

# the edits es are edits of the program g: each home is there once, with the object that it had
def Fair(-O: Data, es: List<&2, Be.Edit<O>>, -g: G.Reg(O)) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Be.Edit{+h, o, _}, +rest}:
      K.P2({Home.is_def(h) == True{} : Bool}, K.P2({G.Get(O, g, h) == o : Maybe<&2, O>},
        K.P2({Edited(O, rest, h) == None{} : Maybe<&2, Be.Edit<O>>}, Fair(O, rest, g))))

# What the edits say of a home
# ---------------------------

def none.l(-O: Data, b: Bool, -e: Be.Edit<O>, -r: Maybe<&2, Be.Edit<O>>, h: {Edited.if(O, b, e, r) == None{} : Maybe<&2, Be.Edit<O>>}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.none.some(Be.Edit<O>, {True{} == False{} : Bool}, e, Equal.sym(Maybe<&2, Be.Edit<O>>, Some{e}, None{}, h))
    case False{}:
      {==}

def none.r(-O: Data, b: Bool, -e: Be.Edit<O>, -r: Maybe<&2, Be.Edit<O>>, h: {Edited.if(O, b, e, r) == None{} : Maybe<&2, Be.Edit<O>>}) -> {r == None{} : Maybe<&2, Be.Edit<O>>}:
  match b:
    case True{}:
      K.none.some(Be.Edit<O>, {r == None{} : Maybe<&2, Be.Edit<O>>}, e, Equal.sym(Maybe<&2, Be.Edit<O>>, Some{e}, None{}, h))
    case False{}:
      h

# the object after the edits, when only the first one is of h
def after.quiet(-O: Data, es: List<&2, Be.Edit<O>>, +h: Nt.Home, +m: Maybe<&2, O>, e: {Edited(O, es, h) == None{} : Maybe<&2, Be.Edit<O>>}) -> {G.After(O, es, h, m) == m : Maybe<&2, O>}:
  match es:
    case Nil{}:
      {==}
    case Con{Be.Edit{+i, +o, +p}, +rest}:
      +f = e
      %Equal.sym(Maybe<&2, O>, S.At(O, Hm.Home.cmp(h, i), p, m), m, G.at.no(O, Hm.Home.cmp(h, i), p, m, none.l(O, Cmp.is_eq(Hm.Home.cmp(h, i)), Be.Edit{i, o, p}, Edited(O, rest, h), f))) : {G.After(O, rest, h, _) == m : Maybe<&2, O>}
      after.quiet(O, rest, h, m, none.r(O, Cmp.is_eq(Hm.Home.cmp(h, i)), Be.Edit{i, o, p}, Edited(O, rest, h), f))

def after.here(-O: Data, +rest: List<&2, Be.Edit<O>>, +g: G.Reg(O), +h: Nt.Home, +p: Maybe<&2, O>, e: {Edited(O, rest, h) == None{} : Maybe<&2, Be.Edit<O>>}) -> {G.After(O, rest, h, S.At(O, Hm.Home.cmp(h, h), p, G.Get(O, g, h))) == p : Maybe<&2, O>}:
  %Equal.sym(Cmp, Hm.Home.cmp(h, h), EQ{}, Or.home.refl(h)) : {G.After(O, rest, h, S.At(O, _, p, G.Get(O, g, h))) == p : Maybe<&2, O>}
  after.quiet(O, rest, h, p, e)

# x: the object of a home after some edits, m: before them. e: the edit of this home
def Said(-O: Data, -x: Maybe<&2, O>, -m: Maybe<&2, O>, e: Maybe<&2, Be.Edit<O>>) -> Data:
  match e:
    case None{}:
      {x == m : Maybe<&2, O>}
    case Some{Be.Edit{_, _, p}}:
      {x == p : Maybe<&2, O>}

def said.if(-O: Data, b: Bool, +h: Nt.Home, +i: Nt.Home, +o: Maybe<&2, O>, +p: Maybe<&2, O>, +rest: List<&2, Be.Edit<O>>, +m: Maybe<&2, O>, +eb: {Cmp.is_eq(Hm.Home.cmp(h, i)) == b : Bool}, n: {Edited(O, rest, i) == None{} : Maybe<&2, Be.Edit<O>>},
  ih: Said(O, G.After(O, rest, h, S.At(O, Hm.Home.cmp(h, i), p, m)), S.At(O, Hm.Home.cmp(h, i), p, m), Edited(O, rest, h))) -> Said(O, G.After(O, rest, h, S.At(O, Hm.Home.cmp(h, i), p, m)), m, Edited.if(O, b, Be.Edit{i, o, p}, Edited(O, rest, h))):
  match b:
    case True{}:
      +c = {Wo.is_eq.cmp(Hm.Home.cmp(h, i), eb) : {Hm.Home.cmp(h, i) == EQ{} : Cmp}}
      %Equal.sym(Cmp, Hm.Home.cmp(h, i), EQ{}, c) : {G.After(O, rest, h, S.At(O, _, p, m)) == p : Maybe<&2, O>}
      after.quiet(O, rest, h, p, (%Equal.sym(Nt.Home, h, i, Or.home.eq(h, i, c)) : {Edited(O, rest, _) == None{} : Maybe<&2, Be.Edit<O>>}; n))
    case False{}:
      %G.at.no(O, Hm.Home.cmp(h, i), p, m, eb) : Said(O, G.After(O, rest, h, S.At(O, Hm.Home.cmp(h, i), p, m)), _, Edited(O, rest, h))
      ih

# FACT: fair edits leave a home without an edit as it was, and give the others their new object
def said(-O: Data, es: List<&2, Be.Edit<O>>, -g: G.Reg(O), +h: Nt.Home, +m: Maybe<&2, O>, fair: Fair(O, es, g)) -> Said(O, G.After(O, es, h, m), m, Edited(O, es, h)):
  match es:
    case Nil{}:
      {==}
    case Con{Be.Edit{+i, +o, +p}, +rest}:
      (_, (_, (n, more))) = fair
      said.if(O, Cmp.is_eq(Hm.Home.cmp(h, i)), h, i, o, p, rest, m, {==}, n, said(O, rest, g, h, S.At(O, Hm.Home.cmp(h, i), p, m), more))

# Turns that are right
# --------------------

# o is the object of the functions of the home h: they have its names, from the number u on
def Made(~O: Data, ~obj_of: List<&2, Nt.Fun> -> O, +o: O, +h: Nt.Home, +u: Nat) -> Data:
  Sigma<&2, &2, List<&2, Nt.Fun>, fs => Sigma<&2, &2, {o == obj_of(fs) : O}, _ => {Nt.Fun.are_of(fs, h, u) == True{} : Bool}>>

def Made.if(~O: Data, ~obj_of: List<&2, Nt.Fun> -> O, m: Maybe<&2, O>, +h: Nt.Home) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+o}:
      Made(~O, ~obj_of, o, h, 0n)

# each new object of the edits es is one that the compiler makes for its home
def Makes(~O: Data, ~obj_of: List<&2, Nt.Fun> -> O, es: List<&2, Be.Edit<O>>) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Be.Edit{+h, _, p}, rest}:
      K.P2(Made.if(~O, ~obj_of, p, h), Makes(~O, ~obj_of, rest))

# the runtime of the turn t is that of the engine, rt, with a start of its own
def Own(~R: Data, ~O: Data, ~with: R -> List<&2, Nt.Fun> -> R, t: Turn<R, O>, +rt: R) -> Data:
  Sigma<&2, &2, List<&2, Nt.Fun>, fs => Sigma<&2, &2, {Turn.runtime(R, O, t) == with(rt, fs) : R}, _ => {Nt.Fun.are_of(fs, Nt.Home.rt{}, Fs.Prog.start()) == True{} : Bool}>>

# what the engine promises of a new turn t after the turns us, before the linker has made it
def Asked(~R: Data, ~O: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~with: R -> List<&2, Nt.Fun> -> R, +t: Turn<R, O>, us: Turns(R, O), +rt: R) -> Data:
  K.P2(Fair(O, Turn.edits(R, O, t), Turns.homes(R, O, us)), K.P2(Makes(~O, ~obj_of, Turn.edits(R, O, t)), Own(~R, ~O, ~with, t, rt)))

# and of all turns before it: each one was asked in this way, and its program fits
def Right(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~with: R -> List<&2, Nt.Fun> -> R, ~empty: R -> L, ~link: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  ts: Turns(R, O), +rt: R) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, +us}:
      K.P2(Asked(~R, ~O, ~obj_of, ~with, t, us, rt), K.P2({Out.fits(L, P, Turns.out(~R, ~O, ~L, ~P, ~empty, ~link, t, us, rt)) == True{} : Bool},
        Right(~R, ~O, ~L, ~P, ~obj_of, ~with, ~empty, ~link, us, rt)))

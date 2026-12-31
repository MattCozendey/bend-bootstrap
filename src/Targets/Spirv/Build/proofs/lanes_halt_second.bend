# The end of a stop: the run of Collected
# =======================================
#
# After the collection of a stop the first lane goes on in Collected of ../../Machine/group.bend: the nursery is there, the mode is none, and the word 127 says how the turn goes on. 0: with new pieces, or as one lane. 1: the
# last stop has collected all, and no checkpoint is left. 2: the first of two last stops, so the lane stops again in the same turn (Goes and Wish), and now all is collected.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/word.bend as W
import ../../../shared/proofs/word.bend as Wd
import ../../Machine/proofs/wait.bend as Wa
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/halt_text.bend as Y
import ./lanes_make_words.bend as Mw

type Way is Data:
  More{}
  Last{}
  Twice{}

# the word 127 before
def La(w: Way) -> U32:
  match w:
    case More{}:
      0
    case Last{}:
      1
    case Twice{}:
      2

# and after it
def La.next(w: Way) -> U32:
  match w:
    case More{}:
      0
    case Last{}:
      0
    case Twice{}:
      2

def Gd.next(w: Way, +gd: U32) -> U32:
  match w:
    case More{}:
      gd
    case Last{}:
      0
    case Twice{}:
      gd

def Told(w: Way, us: V.Facts()) -> V.Facts():
  match w:
    case More{}:
      us
    case Last{}:
      Con{V.Fact{G.Early.var(), Ar.Num{0}}, us}
    case Twice{}:
      Con{V.Fact{G.Goes(), Ar.Num{1}}, Con{V.Fact{G.Wish(), Ar.Num{2}}, us}}

# The words. en: the entries that the collection has kept. The others are as in ../../Machine/proofs/halt_text.bend
def Words(+la: U32, +gd: U32, +ho: U32, +fu: U32, +md: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32) -> V.Cells():
  [V.Cell{0n, G.Reg.base(), Ar.Ptr{2n, 1920}}, V.Cell{2n, 0, Ar.Num{en}}, V.Cell{1n, G.At.last(), Ar.Num{la}}, V.Cell{1n, G.At.ground(), Ar.Num{gd}}, V.Cell{1n, G.At.hole(), Ar.Num{ho}}, V.Cell{1n, G.At.full(), Ar.Num{fu}}, V.Cell{1n, G.At.mode(), Ar.Num{md}}, V.Cell{1n, G.At.class(), Ar.Num{cl}},
    V.Cell{0n, 16, Ar.Num{r16}}, V.Cell{0n, 18, Ar.Num{r18}}, V.Cell{0n, G.Reg.start(), Ar.Num{sa}}, V.Cell{0n, G.Reg.lim(), Ar.Num{li}}, V.Cell{0n, G.Reg.old(), Ar.Num{ol}}]

# 0 the machine; 1 the links; 2 the list of what the lane watches
def Areas(+links: Nat, +a: Nat) -> Ar.Areas():
  [Ar.Area{True{}, 0n, 128}, Ar.Area{True{}, links, 128}, Ar.Area{False{}, a, 1920}]

# ri: how many entries may be offered. on: whether there are lanes. fl: whether there are arrays. wd: how many lanes take part
def Facts(+ri: U32, +on: U32, +fl: U32, +wd: U32) -> V.Facts():
  [V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{0}}, V.Fact{G.Me(), Ar.Num{0}}, V.Fact{G.Mode(), Ar.Num{G.Mode.stop()}}, V.Fact{G.Ripe(), Ar.Num{ri}}, V.Fact{G.On(), Ar.Num{on}}, V.Fact{G.Flat(), Ar.Num{fl}}, V.Fact{G.Vars(), Ar.Num{wd}}]

# whether there are pieces again at once
def Makes(+ri: U32, +on: U32, +fl: U32, +wd: U32, +en: U32, +lm: U32) -> U32:
  U32.and(U32.and(Me.Bit(U32.is_lt(ri, en)), U32.and(1, U32.and(on, Me.Bit(U32.is_lt(1, wd))))), U32.and(Me.Bit(U32.is_eq(fl, 0)), Me.Bit(U32.is_eq(lm, lm))))

# whether the nursery is too small. g: where it starts
def Tight(+on: U32, +fl: U32, +cl: U32, +lm: U32, +g: U32) -> U32:
  U32.and(U32.and(on, Me.Bit(U32.is_eq(fl, 0))), U32.and(Me.Bit(U32.is_eq(lm, lm)), Me.Bit(U32.is_lt(U32.sub(U32.add(lm, 512), g), U32.add(O.Right(Y.Nursery(0, cl), 2n), 512)))))

# The code in parts
def Counts() -> Sh.Code:
  G.When(Ma.Ne(G.V(G.Mode()), G.K(G.Mode.stop())), Sh.Code.if{G.V(G.Me()), G.Hold(G.K(G.At.count()), Ma.Add(G.M(G.K(G.At.count())), G.K(1)), Ma.End()), G.Bump(G.Host.own(), G.K(1), Ma.End()), Ma.End()})

def Ends() -> Sh.Code:
  G.When(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.stop())), Ma.Put(0, G.K(G.Reg.start()), G.Ground(), Ma.Put(0, G.K(16), G.Ground(), Ma.Put(0, G.K(18), Ma.Sub(G.Reg(G.Reg.old()), G.K(512)), Ma.Put(0, G.K(G.Reg.lim()), Ma.Sub(G.Reg(G.Reg.old()), G.K(512)), G.Hold(G.K(G.At.hole()), G.K(0), G.Hold(G.K(G.At.full()), G.K(0), G.Mode.put(G.Mode.none(),
    Sh.Code.if{Ma.Eq(G.M(G.K(G.At.last())), G.K(1)), G.Hold(G.K(G.At.last()), G.K(0), G.Hold(G.K(G.At.ground()), G.K(0), Ma.Let(G.Early.var(), G.K(0), Ma.End()))), G.When(G.M(G.K(G.At.last())), Ma.Let(G.Wish(), G.K(2), Ma.Let(G.Goes(), G.K(1), Ma.End()))), Ma.End()}))))))))

def Makes.ask() -> Sh.Exp:
  Ma.And(Ma.And(Ma.Lt(G.V(G.Ripe()), G.V(G.Ent())), G.Bare()), Ma.And(Ma.Eq(G.V(G.Flat()), G.K(0)), Ma.Eq(G.Reg(18), G.Reg(G.Reg.lim()))))

def Tight.ask() -> Sh.Exp:
  Ma.And(Ma.And(G.V(G.On()), Ma.Eq(G.V(G.Flat()), G.K(0))), Ma.And(Ma.Eq(G.Reg(18), G.Reg(G.Reg.lim())), G.Cramped(G.Reg(G.Reg.start()))))

def Settles() -> Sh.Code:
  Sh.Code.if{G.Nursery.fits(), G.Nursery.next(), G.Seq(G.Short(), G.When(G.V(G.Me()), G.GiveUp())), Ma.End()}

def Tail() -> Sh.Code:
  G.Seq(G.When(Makes.ask(), G.Pieces.make()), G.Seq(G.When(Tight.ask(), Settles()), G.Tops()))

def First.of(c: Sh.Code) -> Sh.Code:
  Ma.Let(G.Ent(), Sh.Exp.at{1, Ma.Sub(Ma.Shr(G.Reg(G.Reg.base()), 2), G.K(1920))}, c)

def parts() -> {G.Collected() == First.of(G.Seq(Counts(), G.Seq(Ends(), Tail()))) : Sh.Code}:
  {==}

# the nursery, and what the word 127 says
def ends(+w: Way, +links: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32) -> {R.Go(Ends(), [V.Fact{G.Ent(), Ar.Num{en}}], Facts(ri, on, fl, wd), Words(La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), Areas(links, a)) == Some{R.State{Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(w), Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(w)), U32.sub(ol, 512), Y.Base(gd, La(w)), U32.sub(ol, 512), ol)}} : Maybe<&2, R.State>}:
  match w:
    case More{}:
      {==}
    case Last{}:
      {==}
    case Twice{}:
      {==}

def settles(+w: Way, +links: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +ht: {U32.is_ne(Tight(on, fl, cl, U32.sub(ol, 512), Y.Base(gd, La(w))), 0) == False{} : Bool}) -> {R.Go(G.Seq(G.When(Tight.ask(), Settles()), G.Tops()), Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Facts(ri, on, fl, wd), Words(La.next(w), Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(w)), U32.sub(ol, 512), Y.Base(gd, La(w)), U32.sub(ol, 512), ol), Areas(links, a)) == Some{R.State{Con{V.Fact{G.Again(), Ar.Num{1}}, Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Words(La.next(w), Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(w)), U32.sub(ol, 512), Y.Base(gd, La(w)), U32.sub(ol, 512), ol)}} : Maybe<&2, R.State>}:
  match w:
    case More{}:
      T.go.if(True{}, G.K(1), G.When(Tight.ask(), Settles()), Ma.End(), G.Tops(), Told(More{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Facts(ri, on, fl, wd), Words(La.next(More{}), Gd.next(More{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(More{})), U32.sub(ol, 512), Y.Base(gd, La(More{})), U32.sub(ol, 512), ol), Areas(links, a), Ar.Num{1}, R.State{Told(More{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(More{}), Gd.next(More{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(More{})), U32.sub(ol, 512), Y.Base(gd, La(More{})), U32.sub(ol, 512), ol)}, R.State{Con{V.Fact{G.Again(), Ar.Num{1}}, Told(More{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Words(La.next(More{}), Gd.next(More{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(More{})), U32.sub(ol, 512), Y.Base(gd, La(More{})), U32.sub(ol, 512), ol)}, {==}, {==}, T.go.if(False{}, Tight.ask(), Settles(), Ma.End(), Ma.End(), Told(More{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Facts(ri, on, fl, wd), Words(La.next(More{}), Gd.next(More{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(More{})), U32.sub(ol, 512), Y.Base(gd, La(More{})), U32.sub(ol, 512), ol), Areas(links, a), Ar.Num{Tight(on, fl, cl, U32.sub(ol, 512), Y.Base(gd, La(More{})))}, R.State{Told(More{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(More{}), Gd.next(More{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(More{})), U32.sub(ol, 512), Y.Base(gd, La(More{})), U32.sub(ol, 512), ol)}, R.State{Told(More{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(More{}), Gd.next(More{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(More{})), U32.sub(ol, 512), Y.Base(gd, La(More{})), U32.sub(ol, 512), ol)}, {==}, ht, {==}, {==}), {==})
    case Last{}:
      T.go.if(True{}, G.K(1), G.When(Tight.ask(), Settles()), Ma.End(), G.Tops(), Told(Last{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Facts(ri, on, fl, wd), Words(La.next(Last{}), Gd.next(Last{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Last{})), U32.sub(ol, 512), Y.Base(gd, La(Last{})), U32.sub(ol, 512), ol), Areas(links, a), Ar.Num{1}, R.State{Told(Last{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(Last{}), Gd.next(Last{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Last{})), U32.sub(ol, 512), Y.Base(gd, La(Last{})), U32.sub(ol, 512), ol)}, R.State{Con{V.Fact{G.Again(), Ar.Num{1}}, Told(Last{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Words(La.next(Last{}), Gd.next(Last{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Last{})), U32.sub(ol, 512), Y.Base(gd, La(Last{})), U32.sub(ol, 512), ol)}, {==}, {==}, T.go.if(False{}, Tight.ask(), Settles(), Ma.End(), Ma.End(), Told(Last{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Facts(ri, on, fl, wd), Words(La.next(Last{}), Gd.next(Last{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Last{})), U32.sub(ol, 512), Y.Base(gd, La(Last{})), U32.sub(ol, 512), ol), Areas(links, a), Ar.Num{Tight(on, fl, cl, U32.sub(ol, 512), Y.Base(gd, La(Last{})))}, R.State{Told(Last{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(Last{}), Gd.next(Last{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Last{})), U32.sub(ol, 512), Y.Base(gd, La(Last{})), U32.sub(ol, 512), ol)}, R.State{Told(Last{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(Last{}), Gd.next(Last{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Last{})), U32.sub(ol, 512), Y.Base(gd, La(Last{})), U32.sub(ol, 512), ol)}, {==}, ht, {==}, {==}), {==})
    case Twice{}:
      T.go.if(True{}, G.K(1), G.When(Tight.ask(), Settles()), Ma.End(), G.Tops(), Told(Twice{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Facts(ri, on, fl, wd), Words(La.next(Twice{}), Gd.next(Twice{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Twice{})), U32.sub(ol, 512), Y.Base(gd, La(Twice{})), U32.sub(ol, 512), ol), Areas(links, a), Ar.Num{1}, R.State{Told(Twice{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(Twice{}), Gd.next(Twice{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Twice{})), U32.sub(ol, 512), Y.Base(gd, La(Twice{})), U32.sub(ol, 512), ol)}, R.State{Con{V.Fact{G.Again(), Ar.Num{1}}, Told(Twice{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Words(La.next(Twice{}), Gd.next(Twice{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Twice{})), U32.sub(ol, 512), Y.Base(gd, La(Twice{})), U32.sub(ol, 512), ol)}, {==}, {==}, T.go.if(False{}, Tight.ask(), Settles(), Ma.End(), Ma.End(), Told(Twice{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Facts(ri, on, fl, wd), Words(La.next(Twice{}), Gd.next(Twice{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Twice{})), U32.sub(ol, 512), Y.Base(gd, La(Twice{})), U32.sub(ol, 512), ol), Areas(links, a), Ar.Num{Tight(on, fl, cl, U32.sub(ol, 512), Y.Base(gd, La(Twice{})))}, R.State{Told(Twice{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(Twice{}), Gd.next(Twice{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Twice{})), U32.sub(ol, 512), Y.Base(gd, La(Twice{})), U32.sub(ol, 512), ol)}, R.State{Told(Twice{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(Twice{}), Gd.next(Twice{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Twice{})), U32.sub(ol, 512), Y.Base(gd, La(Twice{})), U32.sub(ol, 512), ol)}, {==}, ht, {==}, {==}), {==})

def tail(+w: Way, +links: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +hm: {U32.is_ne(Makes(ri, on, fl, wd, en, U32.sub(ol, 512)), 0) == False{} : Bool}, +ht: {U32.is_ne(Tight(on, fl, cl, U32.sub(ol, 512), Y.Base(gd, La(w))), 0) == False{} : Bool}) -> {R.Go(Tail(), Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Facts(ri, on, fl, wd), Words(La.next(w), Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(w)), U32.sub(ol, 512), Y.Base(gd, La(w)), U32.sub(ol, 512), ol), Areas(links, a)) == Some{R.State{Con{V.Fact{G.Again(), Ar.Num{1}}, Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Words(La.next(w), Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(w)), U32.sub(ol, 512), Y.Base(gd, La(w)), U32.sub(ol, 512), ol)}} : Maybe<&2, R.State>}:
  match w:
    case More{}:
      T.go.if(True{}, G.K(1), G.When(Makes.ask(), G.Pieces.make()), Ma.End(), G.Seq(G.When(Tight.ask(), Settles()), G.Tops()), Told(More{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Facts(ri, on, fl, wd), Words(La.next(More{}), Gd.next(More{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(More{})), U32.sub(ol, 512), Y.Base(gd, La(More{})), U32.sub(ol, 512), ol), Areas(links, a), Ar.Num{1}, R.State{Told(More{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(More{}), Gd.next(More{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(More{})), U32.sub(ol, 512), Y.Base(gd, La(More{})), U32.sub(ol, 512), ol)}, R.State{Con{V.Fact{G.Again(), Ar.Num{1}}, Told(More{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Words(La.next(More{}), Gd.next(More{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(More{})), U32.sub(ol, 512), Y.Base(gd, La(More{})), U32.sub(ol, 512), ol)}, {==}, {==}, T.go.if(False{}, Makes.ask(), G.Pieces.make(), Ma.End(), Ma.End(), Told(More{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Facts(ri, on, fl, wd), Words(La.next(More{}), Gd.next(More{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(More{})), U32.sub(ol, 512), Y.Base(gd, La(More{})), U32.sub(ol, 512), ol), Areas(links, a), Ar.Num{Makes(ri, on, fl, wd, en, U32.sub(ol, 512))}, R.State{Told(More{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(More{}), Gd.next(More{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(More{})), U32.sub(ol, 512), Y.Base(gd, La(More{})), U32.sub(ol, 512), ol)}, R.State{Told(More{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(More{}), Gd.next(More{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(More{})), U32.sub(ol, 512), Y.Base(gd, La(More{})), U32.sub(ol, 512), ol)}, {==}, hm, {==}, {==}), settles(More{}, links, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, ht))
    case Last{}:
      T.go.if(True{}, G.K(1), G.When(Makes.ask(), G.Pieces.make()), Ma.End(), G.Seq(G.When(Tight.ask(), Settles()), G.Tops()), Told(Last{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Facts(ri, on, fl, wd), Words(La.next(Last{}), Gd.next(Last{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Last{})), U32.sub(ol, 512), Y.Base(gd, La(Last{})), U32.sub(ol, 512), ol), Areas(links, a), Ar.Num{1}, R.State{Told(Last{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(Last{}), Gd.next(Last{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Last{})), U32.sub(ol, 512), Y.Base(gd, La(Last{})), U32.sub(ol, 512), ol)}, R.State{Con{V.Fact{G.Again(), Ar.Num{1}}, Told(Last{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Words(La.next(Last{}), Gd.next(Last{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Last{})), U32.sub(ol, 512), Y.Base(gd, La(Last{})), U32.sub(ol, 512), ol)}, {==}, {==}, T.go.if(False{}, Makes.ask(), G.Pieces.make(), Ma.End(), Ma.End(), Told(Last{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Facts(ri, on, fl, wd), Words(La.next(Last{}), Gd.next(Last{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Last{})), U32.sub(ol, 512), Y.Base(gd, La(Last{})), U32.sub(ol, 512), ol), Areas(links, a), Ar.Num{Makes(ri, on, fl, wd, en, U32.sub(ol, 512))}, R.State{Told(Last{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(Last{}), Gd.next(Last{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Last{})), U32.sub(ol, 512), Y.Base(gd, La(Last{})), U32.sub(ol, 512), ol)}, R.State{Told(Last{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(Last{}), Gd.next(Last{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Last{})), U32.sub(ol, 512), Y.Base(gd, La(Last{})), U32.sub(ol, 512), ol)}, {==}, hm, {==}, {==}), settles(Last{}, links, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, ht))
    case Twice{}:
      T.go.if(True{}, G.K(1), G.When(Makes.ask(), G.Pieces.make()), Ma.End(), G.Seq(G.When(Tight.ask(), Settles()), G.Tops()), Told(Twice{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Facts(ri, on, fl, wd), Words(La.next(Twice{}), Gd.next(Twice{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Twice{})), U32.sub(ol, 512), Y.Base(gd, La(Twice{})), U32.sub(ol, 512), ol), Areas(links, a), Ar.Num{1}, R.State{Told(Twice{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(Twice{}), Gd.next(Twice{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Twice{})), U32.sub(ol, 512), Y.Base(gd, La(Twice{})), U32.sub(ol, 512), ol)}, R.State{Con{V.Fact{G.Again(), Ar.Num{1}}, Told(Twice{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Words(La.next(Twice{}), Gd.next(Twice{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Twice{})), U32.sub(ol, 512), Y.Base(gd, La(Twice{})), U32.sub(ol, 512), ol)}, {==}, {==}, T.go.if(False{}, Makes.ask(), G.Pieces.make(), Ma.End(), Ma.End(), Told(Twice{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Facts(ri, on, fl, wd), Words(La.next(Twice{}), Gd.next(Twice{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Twice{})), U32.sub(ol, 512), Y.Base(gd, La(Twice{})), U32.sub(ol, 512), ol), Areas(links, a), Ar.Num{Makes(ri, on, fl, wd, en, U32.sub(ol, 512))}, R.State{Told(Twice{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(Twice{}), Gd.next(Twice{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Twice{})), U32.sub(ol, 512), Y.Base(gd, La(Twice{})), U32.sub(ol, 512), ol)}, R.State{Told(Twice{}, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(Twice{}), Gd.next(Twice{}, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(Twice{})), U32.sub(ol, 512), Y.Base(gd, La(Twice{})), U32.sub(ol, 512), ol)}, {==}, hm, {==}, {==}), settles(Twice{}, links, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, ht))

def rest(+w: Way, +links: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +hm: {U32.is_ne(Makes(ri, on, fl, wd, en, U32.sub(ol, 512)), 0) == False{} : Bool}, +ht: {U32.is_ne(Tight(on, fl, cl, U32.sub(ol, 512), Y.Base(gd, La(w))), 0) == False{} : Bool}) -> {R.Go(G.Seq(Ends(), Tail()), [V.Fact{G.Ent(), Ar.Num{en}}], Facts(ri, on, fl, wd), Words(La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), Areas(links, a)) == Some{R.State{Con{V.Fact{G.Again(), Ar.Num{1}}, Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Words(La.next(w), Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(w)), U32.sub(ol, 512), Y.Base(gd, La(w)), U32.sub(ol, 512), ol)}} : Maybe<&2, R.State>}:
  T.go.if(True{}, G.K(1), Ends(), Ma.End(), Tail(), [V.Fact{G.Ent(), Ar.Num{en}}], Facts(ri, on, fl, wd), Words(La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), Areas(links, a), Ar.Num{1}, R.State{Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]}), Words(La.next(w), Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(w)), U32.sub(ol, 512), Y.Base(gd, La(w)), U32.sub(ol, 512), ol)}, R.State{Con{V.Fact{G.Again(), Ar.Num{1}}, Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Words(La.next(w), Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(w)), U32.sub(ol, 512), Y.Base(gd, La(w)), U32.sub(ol, 512), ol)}, {==}, {==}, ends(w, links, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol), tail(w, links, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, hm, ht))

# LEMMA: what Collected does in a stop, when no pieces come at once and the nursery is large enough
def goes(+w: Way, +links: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +hm: {U32.is_ne(Makes(ri, on, fl, wd, en, U32.sub(ol, 512)), 0) == False{} : Bool}, +ht: {U32.is_ne(Tight(on, fl, cl, U32.sub(ol, 512), Y.Base(gd, La(w))), 0) == False{} : Bool}) -> {R.Go(G.Collected(), Nil{}, Facts(ri, on, fl, wd), Words(La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), Areas(links, a)) == Some{R.State{Con{V.Fact{G.Again(), Ar.Num{1}}, Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Words(La.next(w), Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(w)), U32.sub(ol, 512), Y.Base(gd, La(w)), U32.sub(ol, 512), ol)}} : Maybe<&2, R.State>}:
  T.go.if(True{}, G.K(1), Counts(), Ma.End(), G.Seq(Ends(), Tail()), [V.Fact{G.Ent(), Ar.Num{en}}], Facts(ri, on, fl, wd), Words(La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), Areas(links, a), Ar.Num{1}, R.State{[V.Fact{G.Ent(), Ar.Num{en}}], Words(La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol)}, R.State{Con{V.Fact{G.Again(), Ar.Num{1}}, Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Words(La.next(w), Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(w)), U32.sub(ol, 512), Y.Base(gd, La(w)), U32.sub(ol, 512), ol)}, {==}, {==}, {==}, rest(w, links, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, hm, ht))

# the run, and each word that is none of these
def ran(+w: Way, +links: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +i: U32, +j: U32, +hm: {U32.is_ne(Makes(ri, on, fl, wd, en, U32.sub(ol, 512)), 0) == False{} : Bool}, +ht: {U32.is_ne(Tight(on, fl, cl, U32.sub(ol, 512), Y.Base(gd, La(w))), 0) == False{} : Bool}, +r: Le.Room(vs), +fi: Ar.Areas.fine(Areas(links, a)), +ha: Le.Has.all(V.Un(Facts(ri, on, fl, wd), Areas(links, a)), vs), +al: V.All(Words(La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), Areas(links, a), 0, bs), +mi: R.Miss(Words(La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), Areas(links, a), 0, i, j)) -> R.Ends(T.Code(G.Collected(), n, vs, bs), R.State{Con{V.Fact{G.Again(), Ar.Num{1}}, Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Words(La.next(w), Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(w)), U32.sub(ol, 512), Y.Base(gd, La(w)), U32.sub(ol, 512), ol)}, vs, Facts(ri, on, fl, wd), bs, Areas(links, a), 0, i, j):
  R.go(G.Collected(), n, Nil{}, vs, Facts(ri, on, fl, wd), Words(La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), bs, R.State{Con{V.Fact{G.Again(), Ar.Num{1}}, Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Words(La.next(w), Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(w)), U32.sub(ol, 512), Y.Base(gd, La(w)), U32.sub(ol, 512), ol)}, Areas(links, a), 0, i, j, r, fi, (ha, ({==}, (V.known(Facts(ri, on, fl, wd), vs, G.Base(), Ar.Num{0}, Areas(links, a), ha, {==}), al))), mi, goes(w, links, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, hm, ht))

# LEMMA: the run, and the words that it leaves
def got(+w: Way, +links: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +i: U32, +j: U32, +hm: {U32.is_ne(Makes(ri, on, fl, wd, en, U32.sub(ol, 512)), 0) == False{} : Bool}, +ht: {U32.is_ne(Tight(on, fl, cl, U32.sub(ol, 512), Y.Base(gd, La(w))), 0) == False{} : Bool}, +r: Le.Room(vs), +fi: Ar.Areas.fine(Areas(links, a)), +ha: Le.Has.all(V.Un(Facts(ri, on, fl, wd), Areas(links, a)), vs), +al: V.All(Words(La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), Areas(links, a), 0, bs), +mi: R.Miss(Words(La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), Areas(links, a), 0, i, j)) -> Sigma<&2, &2, Mm.Buffers, cs => K.P2({T.Code(G.Collected(), n, vs, bs) == Some{Me.St{Le.Puts(V.Un(Con{V.Fact{G.Again(), Ar.Num{1}}, Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Areas(links, a)), vs), cs}} : Maybe<&2, Me.St>}, V.All(Words(La.next(w), Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(w)), U32.sub(ol, 512), Y.Base(gd, La(w)), U32.sub(ol, 512), ol), Areas(links, a), 0, cs))>:
  Mw.got.of(T.Code(G.Collected(), n, vs, bs), R.State{Con{V.Fact{G.Again(), Ar.Num{1}}, Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Words(La.next(w), Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(w)), U32.sub(ol, 512), Y.Base(gd, La(w)), U32.sub(ol, 512), ol)}, vs, Facts(ri, on, fl, wd), bs, Areas(links, a), i, j, ran(w, links, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, i, j, hm, ht, r, fi, ha, al, mi))

# LEMMA: each other word stays
def kept(+w: Way, +links: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +cs: Mm.Buffers, +i: U32, +j: U32, +hm: {U32.is_ne(Makes(ri, on, fl, wd, en, U32.sub(ol, 512)), 0) == False{} : Bool}, +ht: {U32.is_ne(Tight(on, fl, cl, U32.sub(ol, 512), Y.Base(gd, La(w))), 0) == False{} : Bool}, +r: Le.Room(vs), +fi: Ar.Areas.fine(Areas(links, a)), +ha: Le.Has.all(V.Un(Facts(ri, on, fl, wd), Areas(links, a)), vs), +al: V.All(Words(La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), Areas(links, a), 0, bs), +dn: {T.Code(G.Collected(), n, vs, bs) == Some{Me.St{Le.Puts(V.Un(Con{V.Fact{G.Again(), Ar.Num{1}}, Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Areas(links, a)), vs), cs}} : Maybe<&2, Me.St>}, +mi: R.Miss(Words(La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), Areas(links, a), 0, i, j)) -> C.Kept(bs, cs, i, j):
  Mw.kept.of(T.Code(G.Collected(), n, vs, bs), R.State{Con{V.Fact{G.Again(), Ar.Num{1}}, Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Words(La.next(w), Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, La(w)), U32.sub(ol, 512), Y.Base(gd, La(w)), U32.sub(ol, 512), ol)}, vs, Facts(ri, on, fl, wd), bs, cs, Le.Puts(V.Un(Con{V.Fact{G.Again(), Ar.Num{1}}, Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Areas(links, a)), vs), Areas(links, a), i, j, dn, ran(w, links, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, i, j, hm, ht, r, fi, ha, al, mi))

# When it is so
# -------------

def and.r(x: U32) -> {U32.and(x, 0) == 0 : U32}:
  match x:
    case U32{w}:
      Equal.cong(Word(Nu.n32()), U32, z => U32{z}, Word.and(Nu.n32(), w, Word.zero(Nu.n32())), Word.zero(Nu.n32()), W.and.zero(Nu.n32(), w))

def and.l(x: U32) -> {U32.and(0, x) == 0 : U32}:
  match x:
    case U32{w}:
      Equal.cong(Word(Nu.n32()), U32, z => U32{z}, Word.and(Nu.n32(), Word.zero(Nu.n32()), w), Word.zero(Nu.n32()), Wa.and.zero.l(Nu.n32(), w))

# LEMMA: the first of two last stops has kept no entries, so there are no new pieces
def makes.none(+ri: U32, +on: U32, +fl: U32, +wd: U32, +lm: U32) -> {U32.is_ne(Makes(ri, on, fl, wd, 0, lm), 0) == False{} : Bool}:
  +p = U32.and(1, U32.and(on, Me.Bit(U32.is_lt(1, wd))))
  +z = U32.and(Me.Bit(U32.is_eq(fl, 0)), Me.Bit(U32.is_eq(lm, lm)))
  %Equal.sym(Bool, U32.is_lt(ri, 0), False{}, Wd.u32.lt.zero(ri)) : {U32.is_ne(U32.and(U32.and(Me.Bit(_), p), z), 0) == False{} : Bool}
  %Equal.sym(U32, U32.and(0, p), 0, and.l(p)) : {U32.is_ne(U32.and(_, z), 0) == False{} : Bool}
  %Equal.sym(U32, U32.and(0, z), 0, and.l(z)) : {U32.is_ne(_, 0) == False{} : Bool}
  {==}

# LEMMA: a nursery with room is not too small
def tight.none(+on: U32, +fl: U32, +cl: U32, +lm: U32, +g: U32, +h: {U32.is_lt(U32.sub(U32.add(lm, 512), g), U32.add(O.Right(Y.Nursery(0, cl), 2n), 512)) == False{} : Bool}) -> {U32.is_ne(Tight(on, fl, cl, lm, g), 0) == False{} : Bool}:
  +p = U32.and(on, Me.Bit(U32.is_eq(fl, 0)))
  +e = Me.Bit(U32.is_eq(lm, lm))
  %Equal.sym(Bool, U32.is_lt(U32.sub(U32.add(lm, 512), g), U32.add(O.Right(Y.Nursery(0, cl), 2n), 512)), False{}, h) : {U32.is_ne(U32.and(p, U32.and(e, Me.Bit(_))), 0) == False{} : Bool}
  %Equal.sym(U32, U32.and(e, 0), 0, and.r(e)) : {U32.is_ne(U32.and(p, _), 0) == False{} : Bool}
  %Equal.sym(U32, U32.and(p, 0), 0, and.r(p)) : {U32.is_ne(_, 0) == False{} : Bool}
  {==}

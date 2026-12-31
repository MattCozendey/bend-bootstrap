# The way back to the checkpoint
# ==============================
#
# When there is no more memory and other lanes are at work, the first lane goes back to the call of its checkpoint, with one lane until the end of the turn: Back.go of ../group.bend. LEMMA before:
# what this code writes, up to the last thing that it does, which is to find the place of the function. By ./spots.bend this is a computation.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group_turn.bend as Gt
import ./ks.bend as Ks
import ./lets.bend as L
import ./run.bend as R
import ./slice.bend as Sc
import ./spots.bend as Sp
import ./stores.bend as St

# the code without its last instruction
def Init.set(i: U32, e: Sh.Exp, d: Sh.Code, r: Sh.Code) -> Sh.Code:
  match d:
    case Sh.Code.end{}:
      Sh.Code.end{}
    case _:
      Sh.Code.set{i, e, r}

def Init(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.set{i, e, +d}:
      Init.set(i, e, d, Init(d))
    case Sh.Code.put{b, i, e, d}:
      Sh.Code.put{b, i, e, Init(d)}
    case Sh.Code.if{t, a, b, d}:
      Sh.Code.if{t, a, b, Init(d)}
    case c0:
      c0

def Find.place() -> Sh.Code:
  Ma.Let(Ma.Next(), Ma.Add(Sh.Exp.at{3, Ma.Add(Sh.Exp.at{3, G.K(1)}, Ma.Add(Sh.Exp.at{3, G.V(G.T())}, G.K(42)))}, G.K(1)), Ma.End())

def split() -> {G.Back.go() == Ks.Seq(Init(G.Back.go()), Find.place()) : Sh.Code}:
  {==}

# what the lane knows before it. fl: whether there may be arrays; e: the epoch; s: how many stops there were; b0 to b5: the checkpoint
def Known(+rel: U32, +two: U32, +fl: U32) -> L.Sets():
  [L.Known{G.Rel(), rel}, L.Known{Ma.Two(), two}, L.Known{G.Flat(), fl}]

def Words(+e: U32, +s: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32) -> Sp.Facts():
  [Sp.Fact{0, Sp.Spot.link{G.At.epoch()}, e}, Sp.Fact{0, Sp.Spot.at{G.Host.stops()}, s}, Sp.Fact{0, Sp.Spot.link{G.At.back()}, b0}, Sp.Fact{0, Sp.Spot.link{U32.add(G.At.back(), 1)}, b1}, Sp.Fact{0, Sp.Spot.link{U32.add(G.At.back(), 2)}, b2},
    Sp.Fact{0, Sp.Spot.link{U32.add(G.At.back(), 3)}, b3}, Sp.Fact{0, Sp.Spot.link{U32.add(G.At.back(), 4)}, b4}, Sp.Fact{0, Sp.Spot.link{U32.add(G.At.back(), 5)}, b5}]

def Done(+rel: U32, +two: U32, +fl: U32, +vs: List<&2, U32>, +ks: Sp.Facts()) -> Sp.Env:
  Maybe.default(&2, Sp.Env, Sp.Row(Init(G.Back.go()), 0, Known(rel, two, fl), vs, Nil{}, ks), Sp.Env{Nil{}, Nil{}})

def ok() -> L.Yes(Sp.Row.ok(Init(G.Back.go()))):
  {==}

# it has a meaning with arrays (1) and without (0)
def means.no(+rel: U32, +two: U32, +vs: List<&2, U32>, +e: U32, +s: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32) ->
  {Sp.Row(Init(G.Back.go()), 0, Known(rel, two, 0), vs, Nil{}, Words(e, s, b0, b1, b2, b3, b4, b5)) == Some{Done(rel, two, 0, vs, Words(e, s, b0, b1, b2, b3, b4, b5))} : Sp.ME()}:
  {==}

def means.yes(+rel: U32, +two: U32, +vs: List<&2, U32>, +e: U32, +s: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32) ->
  {Sp.Row(Init(G.Back.go()), 0, Known(rel, two, 1), vs, Nil{}, Words(e, s, b0, b1, b2, b3, b4, b5)) == Some{Done(rel, two, 1, vs, Words(e, s, b0, b1, b2, b3, b4, b5))} : Sp.ME()}:
  {==}

# What is written
# ---------------

def Rest(n: Nat, fs: Sp.Facts()) -> Sp.Facts():
  match n fs:
    case 0n fs0:
      fs0
    case 1n+p Con{_, rest}:
      Rest(p, rest)
    case 1n+_ Nil{}:
      Nil{}

# all writes but the last four, which are the words of the call
def Regs(+rel: U32, +two: U32, +fl: U32, +vs: List<&2, U32>, +ks: Sp.Facts()) -> Sp.Facts():
  Rest(4n, Sp.Env.ws(Done(rel, two, fl, vs, ks)))

# the first word of the frame that the call gets, as the code finds it
def Frame.at(+two: U32) -> U32:
  Maybe.default(&2, U32, Sp.E(Ma.Shl(Ma.Deep(G.K(1)), 1), 0, [L.Known{Ma.Two(), two}], Nil{}, Nil{}, Nil{}), 0)

# the words of the call: b0 points to its values, and b1 is its function
def Call.words(+two: U32, +b0: U32, +b1: U32) -> Sp.Facts():
  +f = Frame.at(two)
  [Sp.Fact{0, Sp.Spot.at{U32.add(f, 3)}, 1920}, Sp.Fact{0, Sp.Spot.at{U32.add(f, 2)}, b1}, Sp.Fact{0, Sp.Spot.at{U32.add(f, 1)}, 0}, Sp.Fact{0, Sp.Spot.at{f}, b0}]

def words.are(+rel: U32, +two: U32, +vs: List<&2, U32>, +e: U32, +s: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32) ->
  {Sp.Env.ws(Done(rel, two, 0, vs, Words(e, s, b0, b1, b2, b3, b4, b5))) == List.append(&2, Sp.Fact, Call.words(two, b0, b1), Regs(rel, two, 0, vs, Words(e, s, b0, b1, b2, b3, b4, b5))) : Sp.Facts()}:
  {==}

# each of the words xs is the last one that ws and ks have at its place
def Says(xs: Sp.Facts(), +ws: Sp.Facts(), +ks: Sp.Facts()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Sp.Fact{b, p, x}, rest}:
      K.P2({Sp.Get(ws, ks, b, p) == Some{x} : Maybe<&2, U32>}, Says(rest, ws, ks))

# the memory of the checkpoint, with an empty nursery; one lane; and the next epoch
def After(+e: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32) -> Sp.Facts():
  [Sp.Fact{0, Sp.Spot.at{G.Reg.start()}, G.Start.bytes()}, Sp.Fact{0, Sp.Spot.at{G.Reg.lim()}, G.Lim.bytes()}, Sp.Fact{0, Sp.Spot.at{16}, G.Start.bytes()}, Sp.Fact{0, Sp.Spot.at{18}, G.Lim.bytes()}, Sp.Fact{0, Sp.Spot.at{G.Reg.old()}, G.Old.bytes()},
    Sp.Fact{0, Sp.Spot.at{G.Reg.slide()}, G.Old.bytes()}, Sp.Fact{0, Sp.Spot.at{G.Reg.gaps()}, 0}, Sp.Fact{0, Sp.Spot.at{20}, b2}, Sp.Fact{0, Sp.Spot.at{22}, b3}, Sp.Fact{0, Sp.Spot.at{24}, b4}, Sp.Fact{0, Sp.Spot.at{26}, b5},
    Sp.Fact{0, Sp.Spot.link{G.At.epoch()}, U32.add(e, 1)}, Sp.Fact{0, Sp.Spot.link{G.At.mode()}, G.Mode.off()}, Sp.Fact{0, Sp.Spot.link{G.At.park()}, 0}, Sp.Fact{0, Sp.Spot.link{17}, 0}, Sp.Fact{0, Sp.Spot.link{G.At.echo()}, 0},
    Sp.Fact{0, Sp.Spot.link{G.At.ground()}, 0}, Sp.Fact{0, Sp.Spot.link{G.At.hole()}, 0}]

# LEMMA: without arrays
def after.no(+rel: U32, +two: U32, +vs: List<&2, U32>, +e: U32, +s: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32) -> Says(After(e, b2, b3, b4, b5), Regs(rel, two, 0, vs, Words(e, s, b0, b1, b2, b3, b4, b5)), Words(e, s, b0, b1, b2, b3, b4, b5)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))

# LEMMA: with arrays
def after.yes(+rel: U32, +two: U32, +vs: List<&2, U32>, +e: U32, +s: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32) -> Says(After(e, b2, b3, b4, b5), Regs(rel, two, 1, vs, Words(e, s, b0, b1, b2, b3, b4, b5)), Words(e, s, b0, b1, b2, b3, b4, b5)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))

# THE CODE
# --------

def Read(+v: Mm.Buffers, +b: U32, +i: U32, +x: U32) -> Data:
  {Me.Read(v, b, i) == Some{x} : Maybe<&2, U32>}

def line() -> Sc.Yes(Gt.Code.is_line(Init(G.Back.go()))):
  {==}

# LEMMA before: what Back.go does, but for its last instruction
def before(+vs: List<&2, U32>, +bs: Mm.Buffers, +rel: U32, +two: U32, +fl: U32, +ks: Sp.Facts(), +r: L.Room(vs), +f: Sp.Far(128n, 0, rel), +k: Sp.Table(ks, rel, bs), +t: Sp.There(Sp.Env.ws(Done(rel, two, fl, vs, ks)), rel, bs),
  h: {Sp.Row(Init(G.Back.go()), 0, Known(rel, two, fl), vs, Nil{}, ks) == Some{Done(rel, two, fl, vs, ks)} : Sp.ME()}) ->
  {R.Run(Init(G.Back.go()), 0, 0, L.Puts(Known(rel, two, fl), vs), bs) == Some{Sp.State(Done(rel, two, fl, vs, ks), vs, rel, bs)} : R.End()}:
  Sp.run(Init(G.Back.go()), 0, Known(rel, two, fl), vs, Nil{}, ks, rel, bs, Done(rel, two, fl, vs, ks), r, f, k, ({==}, {==}), ok(), t, h)

# LEMMA back: and with it. nx: where the function of the call starts
def back(+vs: List<&2, U32>, +bs: Mm.Buffers, +rel: U32, +two: U32, +fl: U32, +ks: Sp.Facts(), +nx: U32, +r: L.Room(vs), +f: Sp.Far(128n, 0, rel), +k: Sp.Table(ks, rel, bs), +t: Sp.There(Sp.Env.ws(Done(rel, two, fl, vs, ks)), rel, bs),
  h: {Sp.Row(Init(G.Back.go()), 0, Known(rel, two, fl), vs, Nil{}, ks) == Some{Done(rel, two, fl, vs, ks)} : Sp.ME()}, +us: List<&2, U32>, +u: Mm.Buffers, +e: {Sp.State(Done(rel, two, fl, vs, ks), vs, rel, bs) == Me.St{us, u} : Me.St},
  n: R.Is(Ma.Add(Sh.Exp.at{3, Ma.Add(Sh.Exp.at{3, G.K(1)}, Ma.Add(Sh.Exp.at{3, G.V(G.T())}, G.K(42)))}, G.K(1)), us, u, nx)) ->
  {R.Run(G.Back.go(), 0, 0, L.Puts(Known(rel, two, fl), vs), bs) == Some{Me.St{Me.With(U32, us, Ma.Next(), 0, nx), u}} : R.End()}:
  +xs = L.Puts(Known(rel, two, fl), vs)
  +c = Init(G.Back.go())
  %Equal.sym(Sh.Code, G.Back.go(), Ks.Seq(c, Find.place()), split()) : {R.Run(_, 0, 0, xs, bs) == Some{Me.St{Me.With(U32, us, Ma.Next(), 0, nx), u}} : R.End()}
  Equal.trans(R.End(), R.Run(Ks.Seq(c, Find.place()), 0, 0, xs, bs), R.Then(R.Run(c, 0, 0, xs, bs), Find.place(), 0, 0), Some{Me.St{Me.With(U32, us, Ma.Next(), 0, nx), u}}, Gt.seq(c, Find.place(), 0, 0, xs, bs, line()),
    R.then(q => {q == Some{Me.St{Me.With(U32, us, Ma.Next(), 0, nx), u}} : R.End()}, R.Run(c, 0, 0, xs, bs), Find.place(), 0, 0, us, u,
      (%e : {R.Run(c, 0, 0, xs, bs) == Some{_} : R.End()}; before(vs, bs, rel, two, fl, ks, r, f, k, t, h)),
      R.set(q => {q == Some{Me.St{Me.With(U32, us, Ma.Next(), 0, nx), u}} : R.End()}, Ma.Next(), Ma.Add(Sh.Exp.at{3, Ma.Add(Sh.Exp.at{3, G.K(1)}, Ma.Add(Sh.Exp.at{3, G.V(G.T())}, G.K(42)))}, G.K(1)), Ma.End(), 0, 0, us, u, nx, n, {==})))

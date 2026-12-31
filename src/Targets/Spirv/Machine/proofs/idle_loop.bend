import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./board_text.bend as Bt
import ./decide_text.bend as D
import ./decides_text.bend as Dt
import ./takes_text.bend as X
import ./work_start_text.bend as W
import ./reads.bend as Re
import ./idle_pass.bend as Ip
import ./width.bend as Wi

# The loop of a lane without work, once it decides
# ================================================
#
# The loop of the shader ends after that pass (./idle_pass.bend), and then the last code runs on what the pass left.

# the loop from the variables vs on, and the last code of the shader
def Close() -> Sh.Code:
  G.When(Ma.Lt(Sh.Exp.lane{}, G.Width()), G.Group.slice(G.Group.end()))

def Finish(+k: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.St.then(Lo.Loop.run(k, Ma.V(Ma.Run()), Re.Loop(), n, vs, bs), ws => cs => Me.Code.run(Close(), n, 0, 0, ws, cs))

# what its variables say: as Decides of ./idle_pass.bend, and that it runs and decides next
def Runs(+s: U32, +me: U32, +b: Bool, +pc: U32, +en: U32, +rd: U32, +lt: U32) -> V.Facts():
  Con{V.Fact{Ma.Run(), A.Num{1}}, Con{V.Fact{G.Stage(), A.Num{9}}, Ip.Decides(s, me, b, pc, en, rd, lt)}}

# STATEMENT. wd: how many lanes take part. ws: the variables after the first part of Work.start
def Loops() -> Type:
  @+k: Nat -> @+wd: U32 -> @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+ws: List<&2, U32> -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+me: U32 -> @+sa: U32 -> @+b: Bool -> @+pc: U32 -> @+en: U32 -> @+rd: U32 -> @+lt: U32 -> @+f: U32 -> @+p: U32 -> @+r0: U32 -> @+p0: U32 -> @+r1: U32 -> @+p1: U32 -> @+r2: U32 -> @+p2: U32 -> @+r3: U32 -> @+p3: U32 -> @+r4: U32 -> @+p4: U32 -> @+r5: U32 -> @+p5: U32 -> @+r6: U32 -> @+p6: U32 -> @+r7: U32 -> @+p7: U32 ->
    {U32.is_ne(me, 0) == True{} : Bool} -> {Me.Read(bs, 0, Dt.Said(links, G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>} -> {Me.Read(bs, 0, Dt.Said(links, G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>} -> A.Areas.fine(W.Areas(links)) -> L.Room(vs) ->
      L.Has.all(V.Un(Runs(s, me, b, pc, en, rd, lt), W.Areas(links)), vs) -> V.All(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), W.Areas(links), s, bs) -> V.All(Ip.Words(sa), W.Areas(links), s, bs) ->
        {T.Code(X.First(), n, Ip.Decided(vs, me, pc, en, rd, f, p), bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>} -> L.Room(ws) -> L.Has.all(V.Un(Ip.Facts(s, me), W.Areas(links)), ws) -> Bt.Vars.has(ws, G.Vars(), wd) -> {U32.is_lt(n, wd) == True{} : Bool} ->
          {Finish(1n+k, n, vs, bs) == T.Code(G.Group.end(), n, Me.With(U32, ws, Ma.Run(), 0, 0), bs) : Maybe<&2, Me.St>}

# Proof
# -----

# at another stage
def Other() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(12)), G.Learn.pass(), G.Park.pass(), Ma.End()}

def Inner() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(9)), G.Group.decide(), Other(), Ma.End()}

def Outer() -> Sh.Code:
  Sh.Code.if{Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Inner(), Ma.End()}

def pass.is() -> {G.Group.pass() == Sh.Code.if{G.V(G.Stage()), Outer(), G.Group.turn(), Ma.End()} : Sh.Code}:
  {==}

# the pass of a lane at the stage 9 is Group.decide
def decides(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +n: U32, +fi: A.Areas.fine(W.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un([V.Fact{G.Stage(), A.Num{9}}, V.Fact{G.Base(), A.Num{s}}], W.Areas(links)), vs)) -> {T.Code(G.Group.pass(), n, vs, bs) == T.Code(G.Group.decide(), n, vs, bs) : Maybe<&2, Me.St>}:
  +fs = {[V.Fact{G.Stage(), A.Num{9}}, V.Fact{G.Base(), A.Num{s}}] : V.Facts()}
  +su = {(ha, ({==}, (V.known(fs, vs, G.Base(), A.Num{s}, W.Areas(links), ha, {==}), Unit{}))) : R.Sure(Nil{}, vs, fs, Nil{}, bs, W.Areas(links), s)}
  %Equal.sym(Sh.Code, G.Group.pass(), Sh.Code.if{G.V(G.Stage()), Outer(), G.Group.turn(), Ma.End()}, pass.is()) : {T.Code(_, n, vs, bs) == T.Code(G.Group.decide(), n, vs, bs) : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, T.Code(Sh.Code.if{G.V(G.Stage()), Outer(), G.Group.turn(), Ma.End()}, n, vs, bs), T.Code(Outer(), n, vs, bs), T.Code(G.Group.decide(), n, vs, bs), T.ask(G.V(G.Stage()), Outer(), G.Group.turn(), n, Nil{}, vs, fs, Nil{}, bs, W.Areas(links), s, A.Num{9}, r, fi, su, {==}),
    Equal.trans(Maybe<&2, Me.St>, T.Code(Outer(), n, vs, bs), T.Code(Inner(), n, vs, bs), T.Code(G.Group.decide(), n, vs, bs), T.ask(Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Inner(), n, Nil{}, vs, fs, Nil{}, bs, W.Areas(links), s, A.Num{0}, r, fi, su, {==}),
      T.ask(Ma.Eq(G.V(G.Stage()), G.K(9)), G.Group.decide(), Other(), n, Nil{}, vs, fs, Nil{}, bs, W.Areas(links), s, A.Num{1}, r, fi, su, {==})))

def halts.on(+p: Nat, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +h: Bt.Vars.has(vs, Ma.Run(), 0)) -> {Lo.Loop.run(1n+p, Ma.V(Ma.Run()), b, n, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{0}, h) : {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, bs), us => ds => Lo.Loop.run(p, Ma.V(Ma.Run()), b, n, us, ds)), Some{Me.St{vs, bs}})) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}
  {==}

# the loop stops when Run is 0
def halts(k: Nat, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +h: Bt.Vars.has(vs, Ma.Run(), 0)) -> {Lo.Loop.run(k, Ma.V(Ma.Run()), b, n, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}:
  match k:
    case 0n:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{0}, h) : {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, bs}})) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}
      {==}
    case 1n+p:
      halts.on(p, b, n, vs, bs, h)

# the last code of a lane that takes part
def closes(+vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +wd: U32, +h: Bt.Vars.has(vs, G.Vars(), wd), +lt: {U32.is_lt(n, wd) == True{} : Bool}) -> {Me.Code.run(Close(), n, 0, 0, vs, bs) == T.Code(G.Group.end(), n, vs, bs) : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Close(), n, 0, 0, vs, bs), Bool.pick(Maybe<&2, Me.St>, True{}, T.Code(G.Group.end(), n, vs, bs), Some{Me.St{vs, bs}}), T.Code(G.Group.end(), n, vs, bs),
    Wi.when(Ma.Lt(Sh.Exp.lane{}, G.Width()), G.Group.slice(G.Group.end()), n, vs, bs, True{}, Wi.op(Sh.Bin.lt{}, Sh.Exp.lane{}, G.Width(), n, vs, bs, n, wd, 1, {==}, h, Equal.cong(Bool, Maybe<&2, U32>, b => Some{Me.Bit(b)}, U32.is_lt(n, wd), True{}, lt))), {==})

def run.is(+vs: List<&2, U32>, +r: L.Room(vs)) -> Bt.Vars.has(Me.With(U32, vs, Ma.Run(), 0, 0), Ma.Run(), 0):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts([L.Known{Ma.Run(), 0}], vs), Ma.Run(), 0), L.Look([L.Known{Ma.Run(), 0}], vs, Ma.Run()), Some{0}, L.look([L.Known{Ma.Run(), 0}], vs, Ma.Run(), r, {==}), {==})

def width.is(+vs: List<&2, U32>, +wd: U32, +r: L.Room(vs), +h: Bt.Vars.has(vs, G.Vars(), wd)) -> Bt.Vars.has(Me.With(U32, vs, Ma.Run(), 0, 0), G.Vars(), wd):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts([L.Known{Ma.Run(), 0}], vs), G.Vars(), 0), L.Look([L.Known{Ma.Run(), 0}], vs, G.Vars()), Some{wd}, L.look([L.Known{Ma.Run(), 0}], vs, G.Vars(), r, {==}), h)

def loops() -> Loops():
  +k => +wd => +vs => +bs => +ws => +links => +s => +n => +me => +sa => +b => +pc => +en => +rd => +lt => +f => +p => +r0 => +p0 => +r1 => +p1 => +r2 => +p2 => +r3 => +p3 => +r4 => +p4 => +r5 => +p5 => +r6 => +p6 => +r7 => +p7 => +hm => +hp => +hf => +fi => +r => +ha => +al => +aw => +e => +rw => +hw => +hd => +lt2 =>
    +us = Me.With(U32, ws, Ma.Run(), 0, 0)
    +ks = Runs(s, me, b, pc, en, rd, lt)
    Equal.trans(Maybe<&2, Me.St>, Finish(1n+k, n, vs, bs), Me.Code.run(Close(), n, 0, 0, us, bs), T.Code(G.Group.end(), n, us, bs),
      Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => Me.St.then(m, ws => cs => Me.Code.run(Close(), n, 0, 0, ws, cs)), Lo.Loop.run(1n+k, Ma.V(Ma.Run()), Re.Loop(), n, vs, bs), Some{Me.St{us, bs}},
        Equal.trans(Maybe<&2, Me.St>, Lo.Loop.run(1n+k, Ma.V(Ma.Run()), Re.Loop(), n, vs, bs), Lo.Loop.run(k, Ma.V(Ma.Run()), Re.Loop(), n, us, bs), Some{Me.St{us, bs}},
          Re.loop.step(k, Re.Loop(), n, vs, bs, us, bs, V.known(ks, vs, Ma.Run(), A.Num{1}, W.Areas(links), ha, {==}),
            Equal.trans(Maybe<&2, Me.St>, T.Code(G.Group.pass(), n, vs, bs), T.Code(G.Group.decide(), n, vs, bs), Some{Me.St{us, bs}}, decides(vs, bs, links, s, n, fi, r, (V.known(ks, vs, G.Stage(), A.Num{9}, W.Areas(links), ha, {==}), (V.known(ks, vs, G.Base(), A.Num{s}, W.Areas(links), ha, {==}), Unit{}))),
              Ip.passes()(vs)(bs)(ws)(links)(s)(n)(me)(sa)(b)(pc)(en)(rd)(lt)(f)(p)(r0)(p0)(r1)(p1)(r2)(p2)(r3)(p3)(r4)(p4)(r5)(p5)(r6)(p6)(r7)(p7)(hm)(hp)(hf)(fi)(r)(K.p2.snd(Bt.Vars.has(vs, G.Stage(), 9), L.Has.all(V.Un(Ip.Decides(s, me, b, pc, en, rd, lt), W.Areas(links)), vs), K.p2.snd(Bt.Vars.has(vs, Ma.Run(), 1), L.Has.all(V.Un(Con{V.Fact{G.Stage(), A.Num{9}}, Ip.Decides(s, me, b, pc, en, rd, lt)}, W.Areas(links)), vs), ha)))(al)(aw)(e)(rw)(hw))),
          halts(k, Re.Loop(), n, us, bs, run.is(ws, rw)))),
      closes(us, bs, n, wd, width.is(ws, wd, rw, hd), lt2))

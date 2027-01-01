# X2: one dispatch of the first module
# ====================================
#
# The state of the first module (First of ./lanes_x2.bend) has the buffers m of a machine alone. Here that machine ends in the turns of this dispatch, with the buffers u. LEMMA goes: then the host ends its dispatch too, what it has is like u, and
# of the turns that are enough at least one is gone. What the program did is not said here.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as Le
import ../../Shader/proofs/shader.bend as Ss
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/wait.bend as Wa
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Machine/proofs/wait_word.bend as Ww
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together_law.bend as Lw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/code_kept.bend as Ck
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/once.bend as Oe
import ../../Machine/proofs/host/fine.bend as Hf
import ../../Machine/proofs/host/fresh.bend as Fr
import ../../Machine/proofs/host/may.bend as May
import ../../Machine/proofs/host/settle.bend as Se
import ../../Model/proofs/up.bend as Up
import ./lanes_control_zero.bend as Ze
import ./lanes_state.bend as S
import ./lanes_boots_host.bend as Bh
import ./lanes_wait_starts.bend as Wt
import ./lanes_x2.bend as X
import ./lanes_x2_wait.bend as Xw

def MU() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# the turns of this dispatch, as the machine reads them, and the first buffers
def Turns(+ts: X.Rounds()) -> Nat:
  Wt.Seen(Sv.Spirv.turn(ts))

def Buf(+bs: Mm.Buffers, +ts: X.Rounds()) -> Mm.Buffers:
  Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts)))

# What the machine alone says
# ---------------------------

def one.if(z: Bool, +c: U32, +y: Md.Cfg, +q: X.Fixed, +e: {U32.is_eq(c, 0) == z : Bool}, h: X.One.fine(Bool.pick(Md.Cfg, z, y, Md.Cfg.bad{}), q)) -> {c == 0 : U32}:
  match z:
    case True{}:
      U.u32.eq(c, 0, e)
    case False{}:
      Empty.absurd({c == 0 : U32}, h)

# a next dispatch is no end
def on.end(x: Maybe<&2, Me.St>, +b: Nat, +r: Md.Rest) -> {X.Cfg.is_end(Md.On(x, b, r)) == False{} : Bool}:
  match x:
    case None{}:
      {==}
    case Some{Me.St{_, _}}:
      {==}

def next.end(z: Bool, +x: Maybe<&2, Me.St>, +b: Nat, +r: Md.Rest) -> {X.Cfg.is_end(Bool.pick(Md.Cfg, z, Md.On(x, b, r), Md.Cfg.bad{})) == False{} : Bool}:
  match z:
    case True{}:
      on.end(x, b, r)
    case False{}:
      {==}

# at least one turn is gone
def Gone(c: Maybe<&2, Nat>, +f: Nat, +k: Nat, +n: Nat) -> Data:
  match c:
    case Some{_}:
      Li.Le(1n+X.Less(Nat.add(f, k), n), X.Less(f, n))
    case None{}:
      Unit

def less.zero(f: Nat) -> {X.Less(f, 0n) == 0n : Nat}:
  match f:
    case 0n:
      {==}
    case 1n+g:
      less.zero(g)

def less.le(f: Nat, +n: Nat) -> Li.Le(X.Less(f, n), n):
  match f n:
    case 0n +n0:
      K.le.refl(n0)
    case 1n+g 0n:
      less.le(g, 0n)
    case 1n++g 1n++p:
      K.le.trans(X.Less(g, p), p, 1n+p, less.le(g, p), K.le.succ(p, p, K.le.refl(p)))

def less.add(f: Nat, +k: Nat, +n: Nat) -> {X.Less(Nat.add(f, k), n) == X.Less(k, X.Less(f, n)) : Nat}:
  match f:
    case 0n:
      {==}
    case 1n+g:
      less.add(g, k, X.Pred(n))

def less.one(p: Nat, +k: Nat, +x: Md.Cfg, +most: U32, +no: {X.Cfg.is_end(x) == False{} : Bool}, h: {X.Cfg.is_end(Md.Steps(p, x, most)) == True{} : Bool}) -> Li.Le(1n+X.Less(1n+k, p), p):
  match p h:
    case 0n h0:
      K.ft(Li.Le(1n+X.Less(1n+k, 0n), 0n), Equal.trans(Bool, True{}, X.Cfg.is_end(x), False{}, Equal.sym(Bool, X.Cfg.is_end(x), True{}, h0), no))
    case 1n++q _:
      less.le(k, q)

def gone(c: Maybe<&2, Nat>, +f: Nat, +k: Nat, +n: Nat, +x: Md.Cfg, +most: U32, +no: {X.Cfg.is_end(x) == False{} : Bool}, h: X.One.stops(c, X.Less(f, n), x, most)) -> Gone(c, f, 1n+k, n):
  match c h:
    case None{} _:
      Unit{}
    case Some{_} h0:
      %Equal.sym(Nat, X.Less(Nat.add(f, 1n+k), n), X.Less(1n+k, X.Less(f, n)), less.add(f, 1n+k, n)) : Li.Le(1n+_, X.Less(f, n))
      less.one(X.Less(f, n), k, x, most, no, h0)

# what one instance of the rest gives, for a dispatch of 1 + t turns
def Alone(+c: Maybe<&2, Nat>, +f: Nat, +n: Nat, +m: Mm.Buffers, +t: Nat, +ws: List<&2, U32>, +u: Mm.Buffers) -> Data:
  K.P2({Sv.Spirv.control(m, 1) == 0 : U32}, K.P2(Gone(c, f, 1n+Oe.Long(m, t), n), Sc.Yes(Wa.Touches.are_fine(Wa.Touched(1n+t, Md.Ready(m, t)), Wa.Asks()))))

def alone.of(+c: Maybe<&2, Nat>, +f: Nat, +n: Nat, +m: Mm.Buffers, +t: Nat, +ws: List<&2, U32>, +u: Mm.Buffers, +z: X.Fixed, +xs: X.Bs(), +qs: X.Bs(), +run: Oe.EndsIn(m, t, ws, u),
  h: (@+j: Nat -> X.One.fine(Md.Steps(j, Md.Next(m, Oe.Begin(t, Nil{}, Nil{}, xs, qs)), X.Fixed.most(z)), z)) & X.One.stops(c, X.Less(f, n), Md.Next(m, Oe.Begin(t, Nil{}, Nil{}, xs, qs)), X.Fixed.most(z)) & (@+j: Nat -> {May.Steps.may(j, Md.Next(m, Oe.Begin(t, Nil{}, Nil{}, xs, qs)), X.Fixed.most(z)) == True{} : Bool})) -> Alone(c, f, n, m, t, ws, u):
  match h:
    case Tuple{fine, Tuple{+st, may}}:
      +one = {one.if(U32.is_eq(Sv.Spirv.control(m, 1), 0), Sv.Spirv.control(m, 1), Md.On(Md.Load(Md.Ready(m, t)), 1n+t, Md.Rest{Nil{}, Nil{}, xs, qs}), z, {==}, fine(0n)) : {Sv.Spirv.control(m, 1) == 0 : U32}}
      (one, (gone(c, f, Oe.Long(m, t), n, Md.Next(m, Oe.Begin(t, Nil{}, Nil{}, xs, qs)), X.Fixed.most(z), next.end(U32.is_eq(Sv.Spirv.control(m, 1), 0), Md.Load(Md.Ready(m, t)), 1n+t, Md.Rest{Nil{}, Nil{}, xs, qs}), st),
        Hf.ended(1n+t, Md.Ready(m, t), ws, u, 1n+t, Md.Rest{Nil{}, Nil{}, xs, qs}, X.Fixed.most(z), K.le.refl(1n+t), run,
          (%Oe.next.is(m, t, Nil{}, Nil{}, xs, qs, one) : {May.Steps.may(1n+t, _, X.Fixed.most(z)) == True{} : Bool}; may(1n+t)))))

# no grants are fine for each driver
def grants.nil(free: Bool) -> X.Grants(free, Nil{}):
  match free:
    case True{}:
      {==}
    case False{}:
      Unit{}

def alone(+c: Maybe<&2, Nat>, +f: Nat, +n: Nat, +m: Mm.Buffers, +t: Nat, +ws: List<&2, U32>, +u: Mm.Buffers, +z: X.Fixed, +xs: X.Bs(), +qs: X.Bs(), +run: Oe.EndsIn(m, t, ws, u), rest: X.Rest.one(True{}, c, X.Less(f, n), z, xs, qs, m)) -> Alone(c, f, n, m, t, ws, u):
  alone.of(c, f, n, m, t, ws, u, z, xs, qs, run, rest([Sv.Spirv.Round{t, N.from(Nu.n16(), 0n), False{}}])(Nil{})(grants.nil(X.Run.free(X.Fixed.run(z)))))

# The turns that the host wrote
# -----------------------------

def sizes(a: Bool, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, h: Wa.Start(w, m, size, a)) -> K.P2({W.Size(w, 0) == Some{Gr.U(size)} : MU()}, {W.Size(m, 0) == Some{Gr.U(size)} : MU()}):
  match a h:
    case False{} Tuple{Tuple{_, Tuple{+x, Tuple{+y, _}}}, _}:
      (x, y)
    case True{} Tuple{Tuple{_, Tuple{+x, Tuple{+y, _}}}, _}:
      (x, y)

def two(a: Bool, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +x: U32, +fits: Sc.Yes(N.fits(Nu.n32(), size)), h: Wa.Start(w, m, size, a), +e: {Me.Read(m, 0, 2) == Some{x} : MU()}) -> {Me.Read(w, 0, 2) == Some{x} : MU()}:
  match a h:
    case False{} Tuple{l, _}:
      Wa.like.read(w, m, size, Wa.Asks(), 2, x, fits, l, {==}, e)
    case True{} Tuple{l, _}:
      Wa.like.read(w, m, size, Con{4, Con{3, Wa.Asks()}}, 2, x, fits, l, {==}, e)

def back(+size: Nat, +bs: Mm.Buffers, +t: Nat, +es: {W.Size(Mm.Buffers.settle(On.Fresh(bs, t)), 0) == Some{Gr.U(size)} : MU()}) -> {W.Size(On.Fresh(bs, t), 0) == Some{Gr.U(size)} : MU()}:
  Equal.trans(MU(), W.Size(On.Fresh(bs, t), 0), W.Size(Mm.Buffers.settle(On.Fresh(bs, t)), 0), Some{Gr.U(size)}, Equal.sym(MU(), W.Size(Mm.Buffers.settle(On.Fresh(bs, t)), 0), W.Size(On.Fresh(bs, t), 0), Fr.settled(On.Fresh(bs, t), 0)), es)

# what the state says with the number n, it says with that of this dispatch
def same(+size: Nat, +rm: Wa.Room(size), +a: Bool, +bs: Mm.Buffers, +ts: X.Rounds(), +m: Mm.Buffers, +n: Nat, +st: Wa.Start(Buf(bs, ts), Md.Ready(m, n), size, a)) -> {U32.from_nat(n) == U32.from_nat(Turns(ts)) : U32}:
  +t = {Sv.Spirv.turn(ts) : Nat}
  +sz = {sizes(a, Buf(bs, ts), Md.Ready(m, n), size, st) : K.P2({W.Size(Buf(bs, ts), 0) == Some{Gr.U(size)} : MU()}, {W.Size(Md.Ready(m, n), 0) == Some{Gr.U(size)} : MU()})}
  +s1 = {K.p2.fst({W.Size(Buf(bs, ts), 0) == Some{Gr.U(size)} : MU()}, {W.Size(Md.Ready(m, n), 0) == Some{Gr.U(size)} : MU()}, sz) : {W.Size(Buf(bs, ts), 0) == Some{Gr.U(size)} : MU()}}
  +s2 = {K.p2.snd({W.Size(Buf(bs, ts), 0) == Some{Gr.U(size)} : MU()}, {W.Size(Md.Ready(m, n), 0) == Some{Gr.U(size)} : MU()}, sz) : {W.Size(Md.Ready(m, n), 0) == Some{Gr.U(size)} : MU()}}
  +e1 = {two(a, Buf(bs, ts), Md.Ready(m, n), size, U32.from_nat(n), N.fits.more(Nu.n30(), 2n, size, K.p2.fst(Sc.Yes(N.fits(Nu.n30(), size)), {Nat.is_le(64n, size) == True{} : Bool}, rm)), st, Fr.turns(size, m, n, rm, s2)) : {Me.Read(Buf(bs, ts), 0, 2) == Some{U32.from_nat(n)} : MU()}}
  +e2 = {Equal.trans(MU(), Me.Read(Buf(bs, ts), 0, 2), Me.Read(On.Fresh(bs, t), 0, 2), Some{U32.from_nat(t)}, Lw.read(On.Fresh(bs, t), 0, 2), Fr.turns(size, bs, t, rm, back(size, bs, t, s1))) : {Me.Read(Buf(bs, ts), 0, 2) == Some{U32.from_nat(t)} : MU()}}
  +e3 = {K.some.inj(U32, U32.from_nat(n), U32.from_nat(t), Equal.trans(MU(), Some{U32.from_nat(n)}, Me.Read(Buf(bs, ts), 0, 2), Some{U32.from_nat(t)}, Equal.sym(MU(), Me.Read(Buf(bs, ts), 0, 2), Some{U32.from_nat(n)}, e1), e2)) : {U32.from_nat(n) == U32.from_nat(t) : U32}}
  Equal.trans(U32, U32.from_nat(n), U32.from_nat(t), U32.from_nat(U32.to_nat(U32.from_nat(t))), e3, Equal.sym(U32, U32.from_nat(U32.to_nat(U32.from_nat(t))), U32.from_nat(t), Na.from.to(U32.from_nat(t))))

def start(+size: Nat, +rm: Wa.Room(size), +a: Bool, +bs: Mm.Buffers, +ts: X.Rounds(), +m: Mm.Buffers, +n: Nat, +st: Wa.Start(Buf(bs, ts), Md.Ready(m, n), size, a)) -> Wa.Start(Buf(bs, ts), Md.Ready(m, Turns(ts)), size, a):
  %same(size, rm, a, bs, ts, m, n, st) : Wa.Start(Buf(bs, ts), Sv.Spirv.with_control(Sv.Spirv.with_control(m, 0, 0), 2, _), size, a)
  st

# What the dispatch leaves
# ------------------------

def zero.right(x: U32) -> {U32.and(x, 0) == 0 : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(Nu.n32()), U32, y => U32{y}, Word.and(Nu.n32(), w, Word.zero(Nu.n32())), Word.zero(Nu.n32()), Wd.and.zero(Nu.n32(), w))

def no.slices(+x: U32, +c: U32) -> {U32.is_ne(U32.and(x, U32.and(0, Me.Bit(U32.is_eq(U32.and(c, 7), 0)))), 0) == False{} : Bool}:
  %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_eq(U32.and(c, 7), 0))), 0, Wa.zero.and(Me.Bit(U32.is_eq(U32.and(c, 7), 0)))) : {U32.is_ne(U32.and(x, _), 0) == False{} : Bool}
  %Equal.sym(U32, U32.and(x, 0), 0, zero.right(x)) : {U32.is_ne(_, 0) == False{} : Bool}
  {==}

# the module asks only when control has a slice for each lane
def wide.if(b: Bool, +s: U32, +r: U32, +w: U32, +c: U32, +e: {U32.is_eq(w, 0) == b : Bool}, +h: {Wa.Is.asking(s, r, w, c) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      +x = {U32.and(Me.Bit(U32.is_eq(s, 0)), Me.Bit(U32.is_eq(r, 0))) : U32}
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_ne(U32.and(x, U32.and(0, Me.Bit(U32.is_eq(U32.and(c, 7), 0)))), 0), False{},
        Equal.sym(Bool, U32.is_ne(U32.and(x, U32.and(0, Me.Bit(U32.is_eq(U32.and(c, 7), 0)))), 0), True{}, (%U.u32.eq(w, 0, e) : {Wa.Is.asking(s, r, _, c) == True{} : Bool}; h)), no.slices(x, c)))
    case False{}:
      {==}

# and only when it goes on itself
def same.if(b: Bool, +s: U32, +r: U32, +w: U32, +c: U32, +e: {U32.is_eq(r, 0) == b : Bool}, +h: {Wa.Is.asking(s, r, w, c) == True{} : Bool}) -> {r == 0 : U32}:
  match b:
    case True{}:
      U.u32.eq(r, 0, e)
    case False{}:
      +x = {Me.Bit(U32.is_eq(s, 0)) : U32}
      +y = {U32.and(w, Me.Bit(U32.is_eq(U32.and(c, 7), 0))) : U32}
      +g = {(%e : {U32.is_ne(U32.and(U32.and(x, Me.Bit(_)), y), 0) == True{} : Bool}; h) : {U32.is_ne(U32.and(U32.and(x, 0), y), 0) == True{} : Bool}}
      +g1 = {(%zero.right(x) : {U32.is_ne(U32.and(_, y), 0) == True{} : Bool}; g) : {U32.is_ne(U32.and(0, y), 0) == True{} : Bool}}
      K.ff({r == 0 : U32}, (%Wa.zero.and(y) : {U32.is_ne(_, 0) == True{} : Bool}; g1))

# the word that names the next module: 0, or the 1 that the host said
def Names(+b: Bool, +w2: Mm.Buffers) -> Data:
  Gc.Alt(Wa.Has(w2, 1, 0), Gc.And(Wa.Has(w2, 1, 1), {b == True{} : Bool}))

def names(a: Bool, +b: Bool, +w: Mm.Buffers, +w2: Mm.Buffers, +zero: S.Control.is(w, 1, 0), said: X.Word.said(a, b, w), +e: {Me.Read(w2, 0, 1) == Me.Read(w, 0, Ww.From(a)) : MU()}) -> Names(b, w2):
  match a said e:
    case False{} _ +e0:
      Inl{Equal.trans(MU(), Me.Read(w2, 0, 1), Me.Read(w, 0, 1), Some{0}, e0, zero)}
    case True{} Inl{+h} +e0:
      Inl{Equal.trans(MU(), Me.Read(w2, 0, 1), Me.Read(w, 0, 4), Some{0}, e0, h)}
    case True{} Inr{Tuple{+h, +t}} +e0:
      Inr{Tuple{Equal.trans(MU(), Me.Read(w2, 0, 1), Me.Read(w, 0, 4), Some{1}, e0, h), t}}

def left.asks(+b: Bool, +w2: Mm.Buffers, +u: Mm.Buffers, +size: Nat, +wd: U32, +hw: Wa.Has(u, G.Wait.wide(), wd), +h: Wa.Asked(w2, u, size), one: Gc.And({U32.is_eq(wd, 0) == False{} : Bool}, Wa.Has(w2, 1, 0))) -> X.Word.next(b, w2, u, size):
  match one:
    case Tuple{+f, +g}:
      Inl{Tuple{h, Tuple{Tuple{wd, Tuple{hw, f}}, g}}}

def left.if(k: Bool, +b: Bool, +w2: Mm.Buffers, +u: Mm.Buffers, +size: Nat, +ts: T.Touches(), +wd: U32, +hw: Wa.Has(u, G.Wait.wide(), wd), one: {k == True{} : Bool} -> Gc.And({U32.is_eq(wd, 0) == False{} : Bool}, Wa.Has(w2, 1, 0)), +nm: Names(b, w2), h: Wa.Ends.if(k, w2, u, size, Con{G.Wait.count(), Wa.Touches.left(ts, Wa.Asks())})) -> X.Word.next(b, w2, u, size):
  match k h:
    case True{} h0:
      left.asks(b, w2, u, size, wd, hw, h0, one({==}))
    case False{} Tuple{l, z}:
      Inr{Tuple{Tuple{Wh.ends.like(w2, u, size, ts, l), z}, nm}}

def left(+b: Bool, +w: Mm.Buffers, +w2: Mm.Buffers, +u: Mm.Buffers, +size: Nat, +ts: T.Touches(), +nm: Names(b, w2), h: Wa.Ends(w, w2, u, size, ts)) -> X.Word.next(b, w2, u, size):
  match h:
    case (+c, (+s, (+r, (+wd, (_, (_, (_, (+hr, (+hw, +k))))))))):
      left.if(Wa.Is.asking(s, r, wd, U32.add(c, 1)), b, w2, u, size, ts, wd, hw, +e => Tuple{wide.if(U32.is_eq(wd, 0), s, r, wd, U32.add(c, 1), {==}, e), (%same.if(U32.is_eq(r, 0), s, r, wd, U32.add(c, 1), {==}, e) : Wa.Has(w2, 1, _); hr)}, nm, k)

# what the host writes for the next dispatch is before the end of control
def ready(+size: Nat, +m: Mm.Buffers, +n: Nat, +rm: Wa.Room(size), +es: {W.Size(Md.Ready(m, n), 0) == Some{Gr.U(size)} : MU()}, z: Ze.Zeros(m)) -> Ze.Zeros(Md.Ready(m, n)):
  +m1 = {Sv.Spirv.with_control(m, 0, 0) : Mm.Buffers}
  +e1 = {Equal.trans(MU(), W.Size(m1, 0), W.Size(Md.Ready(m, n), 0), Some{Gr.U(size)}, Equal.sym(MU(), W.Size(Md.Ready(m, n), 0), W.Size(m1, 0), Fr.size(m1, 2, U32.from_nat(n))), es) : {W.Size(m1, 0) == Some{Gr.U(size)} : MU()}}
  +e0 = {Equal.trans(MU(), W.Size(m, 0), W.Size(m1, 0), Some{Gr.U(size)}, Equal.sym(MU(), W.Size(m1, 0), W.Size(m, 0), Fr.size(m, 0, 0)), e1) : {W.Size(m, 0) == Some{Gr.U(size)} : MU()}}
  Ze.write(m1, 0, 2, U32.from_nat(n), Md.Ready(m, n), Wh.puts(m1, 2, U32.from_nat(n), Wa.room.in(m1, 2n, size, rm, e1, {==}, {==}, {==})),
    Ze.write(m, 0, 0, 0, m1, Wh.puts(m, 0, 0, Wa.room.in(m, 0n, size, rm, e0, {==}, {==}, {==})), z))

# nobody writes the code
def coded(+z: X.Fixed, +m: Mm.Buffers, +t: Nat, +ws: List<&2, U32>, +u: Mm.Buffers, +run: Oe.EndsIn(m, t, ws, u), +h: X.Coded(z, m)) -> X.Coded(z, u):
  +m1 = {Sv.Spirv.with_control(m, 0, 0) : Mm.Buffers}
  Equal.trans(MB(), Mm.Buffers.at(u, 3), Mm.Buffers.at(Md.Ready(m, t), 3), Mm.Buffers.at(Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), 3), Ck.machine(1n+t, 0, Md.Ready(m, t), Me.St{ws, u}, run),
    Equal.trans(MB(), Mm.Buffers.at(Md.Ready(m, t), 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), 3), Bh.other(m1, 2, U32.from_nat(t), 3, {==}), Equal.trans(MB(), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), Mm.Buffers.at(Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), 3), Bh.other(m, 0, 0, 3, {==}), h)))

# the host leaves no marks
def flat(+z: X.Fixed, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers, +w2: Mm.Buffers, h: Xw.Served(z, order, ts, gs, xs, qs, bs, w2)) -> {Mm.Buffers.settle(w2) == w2 : Mm.Buffers} & Xw.Served(z, order, ts, gs, xs, qs, bs, w2):
  match h:
    case Tuple{+c, Tuple{+u, Tuple{+ds, Tuple{Tuple{+le, +en}, go}}}}:
      Tuple{(%en : {Mm.Buffers.settle(_) == _ : Mm.Buffers}; Se.twice(ds)), Tuple{c, Tuple{u, Tuple{ds, Tuple{Tuple{le, en}, go}}}}}

# What a dispatch leaves: the host has w2, and the machine alone has u
def Left(+z: X.Fixed, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers, +b: Bool, +c: Maybe<&2, Nat>, +n: Nat, +hs: X.Hops(), +m: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers) -> Type:
  Sigma<Mm.Buffers, w2 => Xw.Served(z, order, ts, gs, xs, qs, bs, w2) & Gc.And(X.One.like(False{}, b, Mm.Buffers.settle(w2), u), Gc.And(X.Coded(z, u), Gc.And(X.Came(False{}, c, n, Con{X.Hop.ran{Turns(ts), m, ws}, hs}, z, xs, qs, u), Gone(c, X.Way.steps(hs), 1n+Oe.Long(m, Turns(ts)), n))))>

def left.flat(+z: X.Fixed, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers, +b: Bool, +c: Maybe<&2, Nat>, +n: Nat, +hs: X.Hops(), +m: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +w2: Mm.Buffers, +lk: X.One.like(False{}, b, w2, u), +cd: X.Coded(z, u), +cm: X.Came(False{}, c, n, Con{X.Hop.ran{Turns(ts), m, ws}, hs}, z, xs, qs, u), +go: Gone(c, X.Way.steps(hs), 1n+Oe.Long(m, Turns(ts)), n),
  h: {Mm.Buffers.settle(w2) == w2 : Mm.Buffers} & Xw.Served(z, order, ts, gs, xs, qs, bs, w2)) -> Left(z, order, ts, gs, xs, qs, bs, b, c, n, hs, m, ws, u):
  match h:
    case Tuple{+f, s}:
      Tuple{w2, Tuple{s, Tuple{(%Equal.sym(Mm.Buffers, Mm.Buffers.settle(w2), w2, f) : X.One.like(False{}, b, _, u); lk), Tuple{cd, Tuple{cm, go}}}}}

def came(+c: Maybe<&2, Nat>, +n: Nat, +hs: X.Hops(), +z: X.Fixed, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +t: Nat, +ws: List<&2, U32>, +u: Mm.Buffers, +one: {Sv.Spirv.control(m, 1) == 0 : U32}, +run: Oe.EndsIn(m, t, ws, u), h: X.Came(True{}, c, n, hs, z, xs, qs, m)) -> X.Came(False{}, c, n, Con{X.Hop.ran{t, m, ws}, hs}, z, xs, qs, u):
  match h:
    case Tuple{+en, +way}:
      Tuple{en, Tuple{way, Tuple{one, run}}}

def goes.on(+z: X.Fixed, +fine: X.Fixed.fine(z), +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers, +b: Bool, +c: Maybe<&2, Nat>, +n: Nat, +hs: X.Hops(), +m: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +zero: S.Control.is(Buf(bs, ts), 1, 0), +cd: X.Coded(z, m), +cm: X.Came(True{}, c, n, hs, z, xs, qs, m), +run: Oe.EndsIn(m, Turns(ts), ws, u), +zb: Ze.Zeros(Buf(bs, ts)), +zm: Ze.Zeros(m),
  +size: Nat, +rm: Wa.Room(size), +pg: Up.Paged(Gr.U(size)), +a: Bool, +st: Wa.Start(Buf(bs, ts), Md.Ready(m, Turns(ts)), size, a), +sd: X.Word.said(a, b, Buf(bs, ts)), +one: {Sv.Spirv.control(m, 1) == 0 : U32}, +go: Gone(c, X.Way.steps(hs), 1n+Oe.Long(m, Turns(ts)), n), +fi: Sc.Yes(Wa.Touches.are_fine(Wa.Touched(1n+Turns(ts), Md.Ready(m, Turns(ts))), Wa.Asks())),
  h: Sigma<&2, &2, Mm.Buffers, w2 => K.P2({Ss.Shader.run(G.Wait.shader(), 1n+Turns(ts), 0, Buf(bs, ts)) == Some{Me.St{ws, w2}} : Maybe<&2, Me.St>}, Wa.Ends(Buf(bs, ts), w2, u, size, Wa.Touched(1n+Turns(ts), Md.Ready(m, Turns(ts)))))>) -> Left(z, order, ts, gs, xs, qs, bs, b, c, n, hs, m, ws, u):
  match h:
    case (+w2, (+e, +en)):
      +t = {Turns(ts) : Nat}
      +nm = {names(a, b, Buf(bs, ts), w2, zero, sd, Ww.word(1n+t, Buf(bs, ts), Md.Ready(m, t), size, a, ws, u, w2, rm, st, fi, run, e)) : Names(b, w2)}
      +es = {K.p2.fst({W.Size(Buf(bs, ts), 0) == Some{Gr.U(size)} : MU()}, {W.Size(Md.Ready(m, t), 0) == Some{Gr.U(size)} : MU()}, sizes(a, Buf(bs, ts), Md.Ready(m, t), size, st)) : {W.Size(Buf(bs, ts), 0) == Some{Gr.U(size)} : MU()}}
      +em = {K.p2.snd({W.Size(Buf(bs, ts), 0) == Some{Gr.U(size)} : MU()}, {W.Size(Md.Ready(m, t), 0) == Some{Gr.U(size)} : MU()}, sizes(a, Buf(bs, ts), Md.Ready(m, t), size, st)) : {W.Size(Md.Ready(m, t), 0) == Some{Gr.U(size)} : MU()}}
      left.flat(z, order, ts, gs, xs, qs, bs, b, c, n, hs, m, ws, u, w2, Tuple{Tuple{Ze.run(G.Wait.shader(), 1n+t, 0, Buf(bs, ts), Me.St{ws, w2}, e, zb), Ze.run(Ma.Machine.shader(), 1n+t, 0, Md.Ready(m, t), Me.St{ws, u}, run, ready(size, m, t, rm, em, zm))}, Tuple{size, Tuple{Tuple{rm, pg}, left(b, Buf(bs, ts), w2, u, size, Wa.Touched(1n+t, Md.Ready(m, t)), nm, en)}}}, coded(z, m, t, ws, u, run, cd), came(c, n, hs, z, xs, qs, m, t, ws, u, one, run, cm), go,
        flat(z, order, ts, gs, xs, qs, bs, w2, Xw.served(z, order, ts, gs, xs, qs, bs, size, 1n+t, ws, w2, fine, rm, es, zero, K.le.refl(1n+t), e)))

def goes.of(+z: X.Fixed, +fine: X.Fixed.fine(z), +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers, +b: Bool, +c: Maybe<&2, Nat>, +n: Nat, +hs: X.Hops(), +m: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +zero: S.Control.is(Buf(bs, ts), 1, 0), +cd: X.Coded(z, m), +cm: X.Came(True{}, c, n, hs, z, xs, qs, m), +run: Oe.EndsIn(m, Turns(ts), ws, u), +zb: Ze.Zeros(Buf(bs, ts)), +zm: Ze.Zeros(m),
  +size: Nat, +rm: Wa.Room(size), +pg: Up.Paged(Gr.U(size)), +a: Bool, +st: Wa.Start(Buf(bs, ts), Md.Ready(m, Turns(ts)), size, a), +sd: X.Word.said(a, b, Buf(bs, ts)), al: Alone(c, X.Way.steps(hs), n, m, Turns(ts), ws, u)) -> Left(z, order, ts, gs, xs, qs, bs, b, c, n, hs, m, ws, u):
  match al:
    case (+one, (+go, +fi)):
      goes.on(z, fine, order, ts, gs, xs, qs, bs, b, c, n, hs, m, ws, u, zero, cd, cm, run, zb, zm, size, rm, pg, a, st, sd, one, go, fi, Wa.wait(1n+Turns(ts), Buf(bs, ts), Md.Ready(m, Turns(ts)), size, a, ws, u, K.p2.fst(Sc.Yes(N.fits(Nu.n30(), size)), {Nat.is_le(64n, size) == True{} : Bool}, rm), K.p2.snd(Sc.Yes(N.fits(Nu.n30(), size)), {Nat.is_le(64n, size) == True{} : Bool}, rm), st, fi, run))

# LEMMA
def goes(+z: X.Fixed, +fine: X.Fixed.fine(z), +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers, +b: Bool, +c: Maybe<&2, Nat>, +n: Nat, +hs: X.Hops(), +m: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +zero: S.Control.is(Buf(bs, ts), 1, 0), +cd: X.Coded(z, m), +cm: X.Came(True{}, c, n, hs, z, xs, qs, m), +run: Oe.EndsIn(m, Turns(ts), ws, u),
  lk: X.One.like(True{}, b, Buf(bs, ts), m), rest: X.Rest.one(True{}, c, X.Less(X.Way.steps(hs), n), z, xs, qs, m)) -> Left(z, order, ts, gs, xs, qs, bs, b, c, n, hs, m, ws, u):
  match lk:
    case Tuple{Tuple{+zb, +zm}, Tuple{+size, Tuple{Tuple{+rm, +pg}, Tuple{+n0, Tuple{+a, Tuple{+st, +sd}}}}}}:
      goes.of(z, fine, order, ts, gs, xs, qs, bs, b, c, n, hs, m, ws, u, zero, cd, cm, run, zb, zm, size, rm, pg, a, start(size, rm, a, bs, ts, m, n0, st), sd, alone(c, X.Way.steps(hs), n, m, Turns(ts), ws, u, z, xs, qs, run, rest))

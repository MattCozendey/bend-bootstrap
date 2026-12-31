# The last code of the lane machine has a meaning
# ===============================================
#
# LEMMA ends, G3 of handover/lane-law-split.txt: the last code of the shader runs on the lane l from what it knows after its loop (Ending): its slice, the bank b, f <= 8 offers, and, when it failed, that the records of
# its offers and its own record are in the memory.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./floats/numbers.bend as Fn
import ./floats/mul.bend as Fm
import ./operand.bend as O
import ./words.bend as Wo
import ./writes.bend as W
import ./stores.bend as St
import ./lets.bend as Le
import ./passes_step.bend as Ps
import ./passes_count.bend as Pc
import ./park_words.bend as Pw
import ../peers.bend as Pr
import ./assign.bend as A
import ./board_text.bend as Bt
import ./banks_text.bend as T
import ./banks_run.bend as Rn
import ./banks_peers.bend as Pe
import ./banks_hears.bend as He
import ./begins.bend as Bg
import ./places.bend as P
import ./search.bend as Se
import ./width_text.bend as Wt
import ./width.bend as Wd
import ./passes.bend as Pa
import ./passes_code.bend as Pd
import ./park_pass.bend as Pp
import ./park_kept.bend as Pt
import ./sure.bend as Su
import ./rooms.bend as Rs
import ./touched.bend as To
import ./start_means.bend as Sm
import ./park_turn.bend as Tu
import ./park_rows.bend as Pro
import ./start_run.bend as Sr
import ./start_far.bend as Sf
import ./end_quits.bend as Eq
import ./park_twin.bend as Tw

def Vals() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The text
# --------

def Save() -> Sh.Code:
  Ps.First(Eq.Rest1())

def Works() -> Sh.Code:
  Pd.Rest(1n, Eq.Rest1())

def Tells() -> Sh.Code:
  Ps.First(Works())

def Report() -> Sh.Code:
  Ps.First(Tells())

def Holds7() -> Sh.Code:
  Pd.Rest(1n, Tells())

def Counts.code() -> Sh.Code:
  Ps.First(Pd.Rest(7n, Holds7()))

def Owner() -> Sh.Code:
  Ps.Second(Pd.Rest(7n, Holds7()))

def Skips() -> Sh.Code:
  Ps.First(Report())

def Four() -> Sh.Code:
  Pd.Rest(1n, Report())

def Bits4() -> Sh.Code:
  Ps.First(Pd.Rest(4n, Four()))

def Boards() -> Sh.Code:
  Pd.Rest(5n, Four())

def Shows() -> Sh.Code:
  Pd.Rest(2n, Boards())

def Owned() -> Sh.Code:
  Pd.Rest(1n, Owner())

def rest1.is() -> {Eq.Rest1() == Sh.Code.if{Sh.Exp.k{1}, Save(), Ma.End(), Sh.Code.if{G.V(G.On()), Tells(), Ma.End(), Ma.End()}} : Sh.Code}:
  {==}

def tells.is() -> {Tells() == Sh.Code.if{Sh.Exp.k{1}, Report(), Ma.End(), Holds7()} : Sh.Code}:
  {==}

def report.is() -> {Report() == Sh.Code.if{Sh.Exp.k{1}, Skips(), Ma.End(), Four()} : Sh.Code}:
  {==}

def four.is() -> {Pd.Rest(4n, Four()) == Sh.Code.if{Sh.Exp.k{1}, Bits4(), Ma.End(), Boards()} : Sh.Code}:
  {==}

def Set.exp(c: Sh.Code) -> Sh.Exp:
  match c:
    case Sh.Code.set{_, e, _}:
      e
    case _:
      Sh.Exp.k{0}

def Free8() -> Sh.Exp:
  Set.exp(Boards())

def JExp() -> Sh.Exp:
  Ma.Add(Ma.Mul(G.Later(), G.K(5)), G.K(109))

def boards.is() -> {Boards() == Ma.Let(G.U0(), Free8(), Ma.Let(G.J(), JExp(), Shows())) : Sh.Code}:
  {==}

def holds.is() -> {Pd.Rest(7n, Holds7()) == Sh.Code.if{G.V(G.Me()), Counts.code(), Owner(), Ma.End()} : Sh.Code}:
  {==}

def owner.is() -> {Owner() == Ma.Let(G.T(), G.Later(), Owned()) : Sh.Code}:
  {==}

def Skip.in() -> Sh.Code:
  Ps.First(Skips())

def Skip.ask() -> Sh.Exp:
  Ma.And(Ma.Lt(G.V(G.Fc()), G.V(G.Ripe())), Ma.Lt(G.V(G.Fc()), G.K(8)))

def Skip.rec() -> Sh.Exp:
  T.X(Ma.Eq(G.Entry.rec(G.V(G.Fc())), G.K(0)))

def More() -> Sh.Code:
  Ma.Let(G.Fc(), Ma.Add(G.V(G.Fc()), G.K(1)), Ma.End())

def skips.is() -> {Skips() == G.When(Skip.ask(), G.When(Skip.rec(), More())) : Sh.Code}:
  {==}

# where the word of the counts is
def Count.exp() -> Sh.Exp:
  Ma.Add(G.V(G.Base()), Ma.Sub(Ma.Add(G.Counts(), G.V(G.Me())), G.V(G.Base())))

def count.is() -> {Counts.code() == Ma.Put(0, Count.exp(), Sr.Links.word(88), Ma.End()) : Sh.Code}:
  {==}

# What is calm for each number of offers
# --------------------------------------

# the place of the board in the other bank
def Jay(b: Bool) -> Nat:
  match b:
    case True{}:
      109n
    case False{}:
      114n

def Ef(+b: Bool, +f: Nat) -> Su.Env:
  Su.Env{True{}, [Su.Num{G.Bank(), A.One(b)}, Su.Num{G.Fc(), f}], False{}}

def Ej(+b: Bool, +f: Nat) -> Su.Env:
  Su.Env{True{}, [Su.Num{G.J(), Jay(b)}, Su.Num{G.Bank(), A.One(b)}, Su.Num{G.Fc(), f}], False{}}

# the names that stay
def Ns() -> Vals():
  [G.Fc(), G.Bank(), G.Vars(), G.Me(), Ma.Two()]

# four values, and then the four offers
def Fines(j: Nat, c: Sh.Code, +kr: Su.Env) -> Bool:
  match j c:
    case 0n _:
      True{}
    case 1n+p Sh.Code.set{i, e, d}:
      Su.Sure(e, kr) && (To.Other(i, Con{G.Base(), Con{G.Rel(), Ns()}}) && Fines(p, d, kr))
    case 1n+_ _:
      False{}

def Good(+b: Bool, +f: Nat) -> Bool:
  Fines(4n, Four(), Ef(b, f)) && (Su.Calm(Bits4(), Ef(b, f), Su.Free{}, Ns()) && (Fines(1n, Boards(), Ef(b, f)) && (Su.Calm(Shows(), Ej(b, f), Su.Free{}, Ns()) && Su.Sure(Skip.rec(), Ef(b, f)))))

def Goods(k: Nat, +b: Bool) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+(+p):
      Good(b, p) && Goods(p, b)

def goods(b: Bool) -> Yes(Goods(10n, b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def good.pick(q: Bool, +p: Nat, +f: Nat, +b: Bool, +e: {Nat.is_eq(f, p) == q : Bool}, +a: Yes(Good(b, p) && Goods(p, b)), h: Li.Le(1n+f, 1n+p), next: Yes(Goods(p, b)) -> Li.Le(1n+f, p) -> Yes(Good(b, f))) -> Yes(Good(b, f)):
  match q:
    case True{}:
      %Equal.sym(Nat, f, p, K.eq.nat(f, p, e)) : Yes(Good(b, _))
      K.and.l(Good(b, p), Goods(p, b), a)
    case False{}:
      next(K.and.r(Good(b, p), Goods(p, b), a))(K.lt.le(f, p, K.lt.before(f, p, K.le.lt(f, 1n+p, h), e)))

def good.in(k: Nat, +f: Nat, +b: Bool, a: Yes(Goods(k, b)), h: Li.Le(1n+f, k)) -> Yes(Good(b, f)):
  match k:
    case 0n:
      K.ff(Yes(Good(b, f)), h)
    case 1n+(+p):
      good.pick(Nat.is_eq(f, p), p, f, b, {==}, a, h, x => g => good.in(p, f, b, x, g))

def good(+f: Nat, +b: Bool, +h: Li.Le(1n+f, 10n)) -> Yes(Good(b, f)):
  good.in(10n, f, b, goods(b), h)

def Good1(+b: Bool, +f: Nat) -> Bool:
  Su.Calm(Bits4(), Ef(b, f), Su.Free{}, Ns()) && (Fines(1n, Boards(), Ef(b, f)) && (Su.Calm(Shows(), Ej(b, f), Su.Free{}, Ns()) && Su.Sure(Skip.rec(), Ef(b, f))))

def Good2(+b: Bool, +f: Nat) -> Bool:
  Fines(1n, Boards(), Ef(b, f)) && (Su.Calm(Shows(), Ej(b, f), Su.Free{}, Ns()) && Su.Sure(Skip.rec(), Ef(b, f)))

def Good3(+b: Bool, +f: Nat) -> Bool:
  Su.Calm(Shows(), Ej(b, f), Su.Free{}, Ns()) && Su.Sure(Skip.rec(), Ef(b, f))

def good.four(+b: Bool, +f: Nat, g: Yes(Good(b, f))) -> Yes(Fines(4n, Four(), Ef(b, f))):
  K.and.l(Fines(4n, Four(), Ef(b, f)), Good1(b, f), g)

def good1(+b: Bool, +f: Nat, g: Yes(Good(b, f))) -> Yes(Good1(b, f)):
  K.and.r(Fines(4n, Four(), Ef(b, f)), Good1(b, f), g)

def good2(+b: Bool, +f: Nat, g: Yes(Good(b, f))) -> Yes(Good2(b, f)):
  K.and.r(Su.Calm(Bits4(), Ef(b, f), Su.Free{}, Ns()), Good2(b, f), good1(b, f, g))

def good3(+b: Bool, +f: Nat, g: Yes(Good(b, f))) -> Yes(Good3(b, f)):
  K.and.r(Fines(1n, Boards(), Ef(b, f)), Good3(b, f), good2(b, f, g))

def good.bits(+b: Bool, +f: Nat, g: Yes(Good(b, f))) -> Yes(Su.Calm(Bits4(), Ef(b, f), Su.Free{}, Ns())):
  K.and.l(Su.Calm(Bits4(), Ef(b, f), Su.Free{}, Ns()), Good2(b, f), good1(b, f, g))

def good.free(+b: Bool, +f: Nat, g: Yes(Good(b, f))) -> Yes(Fines(1n, Boards(), Ef(b, f))):
  K.and.l(Fines(1n, Boards(), Ef(b, f)), Good3(b, f), good2(b, f, g))

def good.shows(+b: Bool, +f: Nat, g: Yes(Good(b, f))) -> Yes(Su.Calm(Shows(), Ej(b, f), Su.Free{}, Ns())):
  K.and.l(Su.Calm(Shows(), Ej(b, f), Su.Free{}, Ns()), Su.Sure(Skip.rec(), Ef(b, f)), good3(b, f, g))

def good.rec(+b: Bool, +f: Nat, g: Yes(Good(b, f))) -> Yes(Su.Sure(Skip.rec(), Ef(b, f))):
  K.and.r(Su.Calm(Shows(), Ej(b, f), Su.Free{}, Ns()), Su.Sure(Skip.rec(), Ef(b, f)), good3(b, f, g))

# The same state, with the values in the text
# -------------------------------------------

def one.word(b: Bool) -> {Me.Bit(b) == Gr.U(A.One(b)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def env.ef(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Sr.Knows(Eq.Ke(l, two, w, b, f), l, two, vs, bs)) -> Su.Here(Ef(b, f), l, two, vs, bs):
  ((hv, ((hb, (hr, _)), hm)), (hf, (hbk, _))) = k
  (hv, ((hb, (hr, ((%one.word(b) : Ps.Held(vs, G.Bank(), _); hbk), (hf, Unit{})))), hm))

def env.ej(+l: Nat, +two: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, h: Su.Here(Ef(b, f), l, two, vs, bs), hj: Ps.Held(vs, G.J(), Gr.U(Jay(b)))) -> Su.Here(Ej(b, f), l, two, vs, bs):
  (hv, ((hb, (hr, hx)), hm)) = h
  (hv, ((hb, (hr, (hj, hx))), hm))

def on.of(+kr: Su.Nums(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, h: Su.Here(Su.Env{True{}, kr, False{}}, l, two, vs, bs)) -> Su.Here(Su.On(), l, two, vs, bs):
  (hv, ((hb, (hr, _)), hm)) = h
  (hv, ((hb, (hr, Unit{})), hm))

def ran.env(+c: Sh.Code, +xs: Su.Nums(), +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, hu: Le.Has.all(us, vs), r: Su.Runs(c, Gr.U(l), Su.Env{True{}, xs, False{}}, l, two, Su.Free{}, Sr.Names(us), vs, bs)) -> Eq.Ran(c, us, l, two, vs, bs):
  (+ws, (+ds, (+e, (h, (sm, _))))) = r
  (ws, (ds, (e, (on.of(xs, l, two, ws, ds, h), Sr.has.same(us, vs, ws, hu, sm)))))

# a calm code with these values
def calm.env(+c: Sh.Code, +xs: Su.Nums(), +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +hu: Le.Has.all(us, vs), +h: Su.Here(Su.Env{True{}, xs, False{}}, l, two, vs, bs), +o: Yes(Su.Calm(c, Su.Env{True{}, xs, False{}}, Su.Free{}, Sr.Names(us)))) -> Eq.Ran(c, us, l, two, vs, bs):
  ran.env(c, xs, us, l, two, vs, bs, hu, Su.calm(c, Gr.U(l), Su.Env{True{}, xs, False{}}, l, two, Su.Free{}, Sr.Names(us), vs, bs, h, Unit{}, o))

# first c, and then d
def ran.then(+c: Sh.Code, +d: Sh.Code, +us: Le.Sets(), +ut: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, r: Eq.Ran(c, us, l, two, vs, bs), next: @+ws: Vals() -> @+ds: Mm.Buffers -> Sr.Knows(us, l, two, ws, ds) -> Eq.Ran(d, ut, l, two, ws, ds)) -> Eq.Ran(Sh.Code.if{Sh.Exp.k{1}, c, Ma.End(), d}, ut, l, two, vs, bs):
  (+ws, (+ds, (+e, h))) = r
  Eq.ran.eq(Sh.Code.if{Sh.Exp.k{1}, c, Ma.End(), d}, d, ut, l, two, vs, bs, ws, ds, Le.seq(c, d, Gr.U(l), vs, bs, ws, ds, e), next(ws)(ds)(h))

# Skip: one offer more
# --------------------

# the lane knows f offers or one more
def Skipped(+c: Sh.Code, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers) -> Data:
  Either<&2, &2, Eq.Ran(c, Eq.Ke(l, two, w, b, f), l, two, vs, bs), Eq.Ran(c, Eq.Ke(l, two, w, b, 1n+f), l, two, vs, bs)>

def skipped.eq(+c: Sh.Code, +d: Sh.Code, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +e: {Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Me.Code.run(d, Gr.U(l), 0, 0, vs, bs) : Maybe<&2, Me.St>}, r: Skipped(d, l, two, w, b, f, vs, bs)) -> Skipped(c, l, two, w, b, f, vs, bs):
  match r:
    case Inl{g}:
      Inl{Eq.ran.eq(c, d, Eq.Ke(l, two, w, b, f), l, two, vs, bs, vs, bs, e, g)}
    case Inr{g}:
      Inr{Eq.ran.eq(c, d, Eq.Ke(l, two, w, b, 1n+f), l, two, vs, bs, vs, bs, e, g)}

def skipped.arm(q: Bool, +a: Sh.Code, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Eq.Ke(l, two, w, b, f), l, two, vs, bs), r: Skipped(a, l, two, w, b, f, vs, bs)) -> Skipped(Ps.Arm(q, a, Ma.End()), l, two, w, b, f, vs, bs):
  match q:
    case True{}:
      r
    case False{}:
      Inl{(vs, (bs, ({==}, k)))}

def skipped.when(+t: Sh.Exp, +a: Sh.Code, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Eq.Ke(l, two, w, b, f), l, two, vs, bs), s: Su.Some.of(Me.Exp.eval(t, Gr.U(l), vs, bs)), r: Skipped(a, l, two, w, b, f, vs, bs)) -> Skipped(G.When(t, a), l, two, w, b, f, vs, bs):
  (+x, +ex) = s
  +q = U32.is_ne(x, 0)
  skipped.eq(G.When(t, a), Ps.Arm(q, a, Ma.End()), l, two, w, b, f, vs, bs, Pw.way(t, a, Ma.End(), Gr.U(l), vs, bs, x, q, ex, {==}), skipped.arm(q, a, l, two, w, b, f, vs, bs, k, r))

def fc.of(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Sr.Knows(Eq.Ke(l, two, w, b, f), l, two, vs, bs)) -> K.P2(Ps.Held(vs, G.Fc(), Gr.U(f)), Sr.Knows(Eq.Kv(l, two, w, b), l, two, vs, bs)):
  (h, (hf, hu)) = k
  (hf, (h, hu))

def more(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, k: K.P2(Ps.Held(vs, G.Fc(), Gr.U(f)), Sr.Knows(Eq.Kv(l, two, w, b), l, two, vs, bs))) -> Eq.Ran(More(), Eq.Ke(l, two, w, b, 1n+f), l, two, vs, bs):
  (+hf, +kv) = k
  +x = Gr.U(1n+f)
  +e = {(%K.add.comm(f, 1n) : {Me.Bin.eval(Sh.Bin.add{}, Gr.U(f), 1) == Some{Gr.U(_)} : Maybe<&2, U32>}; Pw.sum(f, 1n)) : {Me.Bin.eval(Sh.Bin.add{}, Gr.U(f), 1) == Some{x} : Maybe<&2, U32>}}
  (Me.With(U32, vs, G.Fc(), 0, x), (bs, (Tu.set.of(G.Fc(), Ma.Add(G.V(G.Fc()), G.K(1)), Ma.End(), Gr.U(l), vs, bs, x, Pw.op(Sh.Bin.add{}, G.V(G.Fc()), G.K(1), Gr.U(l), vs, bs, Gr.U(f), 1, x, hf, {==}, e)), Sr.knows.more(Eq.Kv(l, two, w, b), l, two, vs, bs, G.Fc(), x, kv, {==}, {==}))))

def skip(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Eq.Ke(l, two, w, b, f), l, two, vs, bs), +g: Yes(Good(b, f))) -> Skipped(Skips(), l, two, w, b, f, vs, bs):
  +us = Eq.Ke(l, two, w, b, f)
  +h = {env.ef(l, two, w, b, f, vs, bs, k) : Su.Here(Ef(b, f), l, two, vs, bs)}
  skipped.when(Skip.ask(), G.When(Skip.rec(), More()), l, two, w, b, f, vs, bs, k, Su.sure(Skip.ask(), Gr.U(l), vs, bs, Su.On(), l, two, Sr.here.of(us, l, two, vs, bs, k), {==}),
    skipped.when(Skip.rec(), More(), l, two, w, b, f, vs, bs, k, Su.sure(Skip.rec(), Gr.U(l), vs, bs, Ef(b, f), l, two, h, good.rec(b, f, g)), Inr{more(l, two, w, b, f, vs, bs, fc.of(l, two, w, b, f, vs, bs, k))}))

# The board
# ---------

# j values that are set
def Setted(+j: Nat, +c: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Vals(), ws => K.P2({Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Me.Code.run(Pd.Rest(j, c), Gr.U(l), 0, 0, ws, bs) : Maybe<&2, Me.St>}, Sr.Knows(us, l, two, ws, bs))>

def setted.join(+p: Nat, +i: U32, +e: Sh.Exp, +d: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +x: U32, +ex: {Me.Exp.eval(e, Gr.U(l), vs, bs) == Some{x} : Maybe<&2, U32>}, r: Setted(p, d, us, l, two, Me.With(U32, vs, i, 0, x), bs)) -> Setted(1n+p, Sh.Code.set{i, e, d}, us, l, two, vs, bs):
  (+zs, (+f, k)) = r
  +n = Gr.U(l)
  (zs, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Sh.Code.set{i, e, d}, n, 0, 0, vs, bs), Me.Code.run(d, n, 0, 0, Me.With(U32, vs, i, 0, x), bs), Me.Code.run(Pd.Rest(p, d), n, 0, 0, zs, bs), Tu.set.of(i, e, d, n, vs, bs, x, ex), f), k))

def setted.go(+p: Nat, +i: U32, +e: Sh.Exp, +d: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(us, l, two, vs, bs), s: Su.Some.of(Me.Exp.eval(e, Gr.U(l), vs, bs)), +o: Yes(To.Other(i, Sr.Kept.names(us))), next: @+ws: Vals() -> Sr.Knows(us, l, two, ws, bs) -> Setted(p, d, us, l, two, ws, bs)) -> Setted(1n+p, Sh.Code.set{i, e, d}, us, l, two, vs, bs):
  (+x, +ex) = s
  +ws = Me.With(U32, vs, i, 0, x)
  setted.join(p, i, e, d, us, l, two, vs, bs, x, ex, next(ws)(Sr.knows.set(us, l, two, vs, bs, i, x, k, o)))

def sets(j: Nat, c: Sh.Code, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Eq.Ke(l, two, w, b, f), l, two, vs, bs), h: Yes(Fines(j, c, Ef(b, f)))) -> Setted(j, c, Eq.Ke(l, two, w, b, f), l, two, vs, bs):
  match j c:
    case 0n +c0:
      (vs, ({==}, k))
    case 1n+(+p) Sh.Code.set{+i, +e, +d}:
      +g = h
      +m = To.Other(i, Con{G.Base(), Con{G.Rel(), Ns()}})
      +g1 = K.and.r(Su.Sure(e, Ef(b, f)), m && Fines(p, d, Ef(b, f)), g)
      +g2 = K.and.r(m, Fines(p, d, Ef(b, f)), g1)
      setted.go(p, i, e, d, Eq.Ke(l, two, w, b, f), l, two, vs, bs, k, Su.sure(e, Gr.U(l), vs, bs, Ef(b, f), l, two, env.ef(l, two, w, b, f, vs, bs, k), K.and.l(Su.Sure(e, Ef(b, f)), m && Fines(p, d, Ef(b, f)), g)), K.and.l(m, Fines(p, d, Ef(b, f)), g1), +ws => kw => sets(p, d, l, two, w, b, f, ws, bs, kw, g2))
    case 1n+(+p) Sh.Code.end{}:
      K.ff(Setted(1n+p, Sh.Code.end{}, Eq.Ke(l, two, w, b, f), l, two, vs, bs), h)
    case 1n+(+p) Sh.Code.put{+a1, +a2, +a3, +a4}:
      K.ff(Setted(1n+p, Sh.Code.put{a1, a2, a3, a4}, Eq.Ke(l, two, w, b, f), l, two, vs, bs), h)
    case 1n+(+p) Sh.Code.if{+a1, +a2, +a3, +a4}:
      K.ff(Setted(1n+p, Sh.Code.if{a1, a2, a3, a4}, Eq.Ke(l, two, w, b, f), l, two, vs, bs), h)
    case 1n+(+p) Sh.Code.switch{+a1, +a2, +a3}:
      K.ff(Setted(1n+p, Sh.Code.switch{a1, a2, a3}, Eq.Ke(l, two, w, b, f), l, two, vs, bs), h)
    case 1n+(+p) Sh.Code.case{+a1, +a2}:
      K.ff(Setted(1n+p, Sh.Code.case{a1, a2}, Eq.Ke(l, two, w, b, f), l, two, vs, bs), h)

def setted.ran(+j: Nat, +c: Sh.Code, +us: Le.Sets(), +ut: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, r: Setted(j, c, us, l, two, vs, bs), next: @+ws: Vals() -> Sr.Knows(us, l, two, ws, bs) -> Eq.Ran(Pd.Rest(j, c), ut, l, two, ws, bs)) -> Eq.Ran(c, ut, l, two, vs, bs):
  (+ws, (+e, k)) = r
  Eq.ran.eq(c, Pd.Rest(j, c), ut, l, two, vs, bs, ws, bs, e, next(ws)(k))

def jay(b: Bool) -> {U32.add(U32.mul(Eq.Other(b), 5), 109) == Gr.U(Jay(b)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def jay.at(+n: U32, +vs: Vals(), +bs: Mm.Buffers, +b: Bool, hb: Ps.Held(vs, G.Bank(), Me.Bit(b))) -> {Me.Exp.eval(JExp(), n, vs, bs) == Some{Gr.U(Jay(b))} : Maybe<&2, U32>}:
  %jay(b) : {Me.Exp.eval(JExp(), n, vs, bs) == Some{_} : Maybe<&2, U32>}
  +o = Eq.Other(b)
  Pw.op(Sh.Bin.add{}, Ma.Mul(G.Later(), G.K(5)), G.K(109), n, vs, bs, U32.mul(o, 5), 109, U32.add(U32.mul(o, 5), 109), Pw.op(Sh.Bin.mul{}, G.Later(), G.K(5), n, vs, bs, o, 5, U32.mul(o, 5), Eq.other.at(n, vs, bs, b, hb), {==}, {==}), {==}, {==})

def shows(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Eq.Ke(l, two, w, b, f), l, two, vs, bs), hb: K.P2(Ps.Held(vs, G.Fc(), Gr.U(f)), Ps.Held(vs, G.Bank(), Me.Bit(b))), +g: Yes(Good(b, f))) -> Eq.Ran(Pd.Rest(1n, Boards()), Eq.Ke(l, two, w, b, f), l, two, vs, bs):
  (_, +ba) = hb
  +us = Eq.Ke(l, two, w, b, f)
  +x = Gr.U(Jay(b))
  +ws = Me.With(U32, vs, G.J(), 0, x)
  +kw = {Sr.knows.set(us, l, two, vs, bs, G.J(), x, k, {==}) : Sr.Knows(us, l, two, ws, bs)}
  Eq.ran.eq(Pd.Rest(1n, Boards()), Shows(), us, l, two, vs, bs, ws, bs, Tu.set.of(G.J(), JExp(), Shows(), Gr.U(l), vs, bs, x, jay.at(Gr.U(l), vs, bs, b, ba)),
    calm.env(Shows(), Su.Env.xs(Ej(b, f)), us, l, two, ws, bs, Sr.has.of(us, l, two, ws, bs, kw), env.ej(l, two, b, f, ws, bs, env.ef(l, two, w, b, f, ws, bs, kw), Le.with.same(vs, G.J(), 0, x, Le.there(vs, G.J(), Sr.room.vars(us, l, two, vs, bs, k), {==}))), good.shows(b, f, g)))

def boards(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Eq.Ke(l, two, w, b, f), l, two, vs, bs), +g: Yes(Good(b, f))) -> Eq.Ran(Boards(), Eq.Ke(l, two, w, b, f), l, two, vs, bs):
  +us = Eq.Ke(l, two, w, b, f)
  setted.ran(1n, Boards(), us, us, l, two, vs, bs, sets(1n, Boards(), l, two, w, b, f, vs, bs, k, good.free(b, f, g)), +ws => +kw => shows(l, two, w, b, f, ws, bs, kw, Eq.bank.at(l, two, w, b, f, ws, Sr.has.of(us, l, two, ws, bs, kw)), g))

def four(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Eq.Ke(l, two, w, b, f), l, two, vs, bs), +g: Yes(Good(b, f))) -> Eq.Ran(Four(), Eq.Ke(l, two, w, b, f), l, two, vs, bs):
  +us = Eq.Ke(l, two, w, b, f)
  setted.ran(4n, Four(), us, us, l, two, vs, bs, sets(4n, Four(), l, two, w, b, f, vs, bs, k, good.four(b, f, g)),
    +ws => +kw => ran.then(Bits4(), Boards(), us, us, l, two, ws, bs, calm.env(Bits4(), Su.Env.xs(Ef(b, f)), us, l, two, ws, bs, Sr.has.of(us, l, two, ws, bs, kw), env.ef(l, two, w, b, f, ws, bs, kw), good.bits(b, f, g)), +xs => +ds => +kx => boards(l, two, w, b, f, xs, ds, kx, g)))

# the lane forgets how many offers there were
def less(+c: Sh.Code, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, r: Eq.Ran(c, Eq.Ke(l, two, w, b, f), l, two, vs, bs)) -> Eq.Ran(c, Eq.Kv(l, two, w, b), l, two, vs, bs):
  (+ws, (+ds, (+e, (h, (_, hu))))) = r
  (ws, (ds, (e, (h, hu))))

def report.pick(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +hf: Li.Le(f, 8n), r: Skipped(Skips(), l, two, w, b, f, vs, bs)) -> Eq.Ran(Report(), Eq.Kv(l, two, w, b), l, two, vs, bs):
  match r:
    case Inl{q}:
      ran.then(Skips(), Four(), Eq.Ke(l, two, w, b, f), Eq.Kv(l, two, w, b), l, two, vs, bs, q, +ws => +ds => +k => less(Four(), l, two, w, b, f, ws, ds, four(l, two, w, b, f, ws, ds, k, good(f, b, K.le.trans(1n+f, 9n, 10n, hf, {==})))))
    case Inr{q}:
      ran.then(Skips(), Four(), Eq.Ke(l, two, w, b, 1n+f), Eq.Kv(l, two, w, b), l, two, vs, bs, q, +ws => +ds => +k => less(Four(), l, two, w, b, 1n+f, ws, ds, four(l, two, w, b, 1n+f, ws, ds, k, good(1n+f, b, hf))))

# LEMMA: the lane says what it has on the board
def report(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Eq.Ke(l, two, w, b, f), l, two, vs, bs), +hf: Li.Le(f, 8n)) -> Eq.Ran(Report(), Eq.Kv(l, two, w, b), l, two, vs, bs):
  report.pick(l, two, w, b, f, vs, bs, hf, skip(l, two, w, b, f, vs, bs, k, good(f, b, K.le.trans(1n+f, 9n, 10n, hf, {==}))))

# The end of a lane
# -----------------

# j writes to the own slice
def Puts(j: Nat, c: Sh.Code) -> Bool:
  match j c:
    case 0n _:
      True{}
    case 1n+p Sh.Code.put{b, a, e, d}:
      (U32.is_eq(b, 0) && Su.Is.own(a, Su.On())) && (Su.Sure(e, Su.On()) && Puts(p, d))
    case 1n+_ _:
      False{}

def Putted(+j: Nat, +c: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, ds => K.P2({Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Me.Code.run(Pd.Rest(j, c), Gr.U(l), 0, 0, vs, ds) : Maybe<&2, Me.St>}, Sr.Knows(us, l, two, vs, ds))>

def putted.join(+p: Nat, +c: Sh.Code, +d: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ec: {Pd.Rest(1n+p, c) == Pd.Rest(p, d) : Sh.Code}, +e: {Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Me.Code.run(d, Gr.U(l), 0, 0, vs, cs) : Maybe<&2, Me.St>}, r: Putted(p, d, us, l, two, vs, cs)) -> Putted(1n+p, c, us, l, two, vs, bs):
  (+ds, (+f, k)) = r
  %Equal.sym(Sh.Code, Pd.Rest(1n+p, c), Pd.Rest(p, d), ec) : Sigma<&2, &2, Mm.Buffers, es => K.P2({Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Me.Code.run(_, Gr.U(l), 0, 0, vs, es) : Maybe<&2, Me.St>}, Sr.Knows(us, l, two, vs, es))>
  (ds, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c, Gr.U(l), 0, 0, vs, bs), Me.Code.run(d, Gr.U(l), 0, 0, vs, cs), Me.Code.run(Pd.Rest(p, d), Gr.U(l), 0, 0, vs, ds), e, f), k))

def knows.put(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +j: U32, +x: U32, k: Sr.Knows(us, l, two, vs, bs), +hi: W.In(bs, 0, j)) -> Sr.Knows(us, l, two, vs, St.Do(bs, 0, j, x)):
  (h, hu) = k
  (Su.here.do(Su.On(), l, two, vs, bs, j, x, h, hi), hu)

def putted.go(+p: Nat, +b: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +eb: {b == 0 : U32}, +k: Sr.Knows(us, l, two, vs, bs), o: Su.Own.of(a, Gr.U(l), vs, bs), s: Su.Some.of(Me.Exp.eval(e, Gr.U(l), vs, bs)), next: @+ds: Mm.Buffers -> Sr.Knows(us, l, two, vs, ds) -> Putted(p, d, us, l, two, vs, ds)) -> Putted(1n+p, Sh.Code.put{b, a, e, d}, us, l, two, vs, bs):
  (+j, (+ea, +hi)) = o
  (+x, +ex) = s
  +cs = St.Do(bs, 0, j, x)
  putted.join(p, Sh.Code.put{b, a, e, d}, d, us, l, two, vs, bs, cs, {==}, (%Equal.sym(U32, b, 0, eb) : {Me.Code.run(Sh.Code.put{_, a, e, d}, Gr.U(l), 0, 0, vs, bs) == Me.Code.run(d, Gr.U(l), 0, 0, vs, cs) : Maybe<&2, Me.St>}; Tu.put.of(0, a, e, d, Gr.U(l), vs, bs, j, x, ea, ex, hi)), next(cs)(knows.put(us, l, two, vs, bs, j, x, k, hi)))

def puts(j: Nat, c: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(us, l, two, vs, bs), h: Yes(Puts(j, c))) -> Putted(j, c, us, l, two, vs, bs):
  match j c:
    case 0n +c0:
      (bs, ({==}, k))
    case 1n+(+p) Sh.Code.put{+b, +a, +e, +d}:
      +g = h
      +m = U32.is_eq(b, 0) && Su.Is.own(a, Su.On())
      +gm = K.and.l(m, Su.Sure(e, Su.On()) && Puts(p, d), g)
      +g1 = K.and.r(m, Su.Sure(e, Su.On()) && Puts(p, d), g)
      +g2 = K.and.r(Su.Sure(e, Su.On()), Puts(p, d), g1)
      +hh = {Sr.here.of(us, l, two, vs, bs, k) : Su.Here(Su.On(), l, two, vs, bs)}
      putted.go(p, b, a, e, d, us, l, two, vs, bs, Q.eq.of(b, 0, K.and.l(U32.is_eq(b, 0), Su.Is.own(a, Su.On()), gm)), k, Su.is.own(a, Gr.U(l), vs, bs, Su.On(), l, two, hh, K.and.r(U32.is_eq(b, 0), Su.Is.own(a, Su.On()), gm)), Su.sure(e, Gr.U(l), vs, bs, Su.On(), l, two, hh, K.and.l(Su.Sure(e, Su.On()), Puts(p, d), g1)), +ds => kd => puts(p, d, us, l, two, vs, ds, kd, g2))
    case 1n+(+p) Sh.Code.end{}:
      K.ff(Putted(1n+p, Sh.Code.end{}, us, l, two, vs, bs), h)
    case 1n+(+p) Sh.Code.set{+a1, +a2, +a3}:
      K.ff(Putted(1n+p, Sh.Code.set{a1, a2, a3}, us, l, two, vs, bs), h)
    case 1n+(+p) Sh.Code.if{+a1, +a2, +a3, +a4}:
      K.ff(Putted(1n+p, Sh.Code.if{a1, a2, a3, a4}, us, l, two, vs, bs), h)
    case 1n+(+p) Sh.Code.switch{+a1, +a2, +a3}:
      K.ff(Putted(1n+p, Sh.Code.switch{a1, a2, a3}, us, l, two, vs, bs), h)
    case 1n+(+p) Sh.Code.case{+a1, +a2}:
      K.ff(Putted(1n+p, Sh.Code.case{a1, a2}, us, l, two, vs, bs), h)

# the first lane
def Et(b: Bool, +w: Nat) -> Su.Nums():
  match b:
    case True{}:
      [Su.Num{G.T(), 0n}, Su.Num{G.Bank(), 1n}, Su.Num{G.Vars(), w}]
    case False{}:
      [Su.Num{G.T(), 1n}, Su.Num{G.Bank(), 0n}, Su.Num{G.Vars(), w}]

def Kb(+l: Nat, +two: Nat) -> Le.Sets():
  [Le.Known{G.Me(), Gr.U(l)}, Le.Known{Ma.Two(), Gr.U(two)}]

def owned.calm(b: Bool, +w: Nat) -> Yes(Su.Calm(Owned(), Su.Env{True{}, Et(b, w), False{}}, Su.Free{}, Sr.Names(Kb(0n, 0n)))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def owned.here(b: Bool, +l: Nat, +two: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Sr.Knows(Con{Le.Known{G.T(), Eq.Other(b)}, Eq.Kv(l, two, w, b)}, l, two, vs, bs)) -> Su.Here(Su.Env{True{}, Et(b, w), False{}}, l, two, vs, bs):
  match b k:
    case True{} Tuple{Tuple{hv, Tuple{Tuple{hb, Tuple{hr, _}}, hm}}, Tuple{ht, Tuple{hk, Tuple{hw, _}}}}:
      (hv, ((hb, (hr, (ht, (hk, (hw, Unit{}))))), hm))
    case False{} Tuple{Tuple{hv, Tuple{Tuple{hb, Tuple{hr, _}}, hm}}, Tuple{ht, Tuple{hk, Tuple{hw, _}}}}:
      (hv, ((hb, (hr, (ht, (hk, (hw, Unit{}))))), hm))

def me.two(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), h: Le.Has.all(Eq.Kv(l, two, w, b), vs)) -> Le.Has.all(Kb(l, two), vs):
  (_, (_, (h3, (h4, _)))) = h
  (h3, (h4, Unit{}))

def bank.kv(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), h: Le.Has.all(Eq.Kv(l, two, w, b), vs)) -> Ps.Held(vs, G.Bank(), Me.Bit(b)):
  (h1, _) = h
  h1

def owner(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Eq.Kv(l, two, w, b), l, two, vs, bs)) -> Eq.Ran(Owner(), Kb(l, two), l, two, vs, bs):
  +x = Eq.Other(b)
  +us = Eq.Kv(l, two, w, b)
  +ws = Me.With(U32, vs, G.T(), 0, x)
  +ks = {Sr.knows.set(us, l, two, vs, bs, G.T(), x, k, {==}) : Sr.Knows(us, l, two, ws, bs)}
  Eq.ran.eq(Owner(), Owned(), Kb(l, two), l, two, vs, bs, ws, bs, Tu.set.of(G.T(), G.Later(), Owned(), Gr.U(l), vs, bs, x, Eq.other.at(Gr.U(l), vs, bs, b, bank.kv(l, two, w, b, vs, Sr.has.of(us, l, two, vs, bs, k)))),
    calm.env(Owned(), Et(b, w), Kb(l, two), l, two, ws, bs, me.two(l, two, w, b, ws, Sr.has.of(us, l, two, ws, bs, ks)), owned.here(b, l, two, w, ws, bs, Sr.knows.more(us, l, two, vs, bs, G.T(), x, k, {==}, {==})), owned.calm(b, w)))

# another lane: how often it collected
def Count.word(+l: Nat, +two: Nat) -> Nat:
  Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l)

def count.word(+l: Nat, +two: Nat) -> {U32.add(U32.mul(64, P.Size(two)), Gr.U(l)) == Gr.U(Count.word(l, two)) : U32}:
  %Equal.sym(U32, U32.mul(Gr.U(64n), P.Size(two)), Gr.U(Nat.mul(64n, Sl.Slice.size(two))), P.start(64n, two, {==})) : {U32.add(_, Gr.U(l)) == Gr.U(Count.word(l, two)) : U32}
  Gr.add.nat(Nat.mul(64n, Sl.Slice.size(two)), l)

def back(+a: U32, +x: U32) -> {U32.add(a, U32.sub(x, a)) == x : U32}:
  Gr.eq(Nil{}, [a, x], Gr.G.a{Gr.G.v{0n}, Gr.G.s{Gr.G.v{1n}, Gr.G.v{0n}}}, Gr.G.v{1n}, {==})

def count.at(+n: U32, +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +hb: Ps.Held(vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))), hu: Le.Has.all(Kb(l, two), vs)) -> {Me.Exp.eval(Count.exp(), n, vs, bs) == Some{Gr.U(Count.word(l, two))} : Maybe<&2, U32>}:
  (+hm, (+ht, _)) = hu
  +a = Gr.U(Nat.mul(l, Sl.Slice.size(two)))
  +c = U32.mul(64, P.Size(two))
  +x = U32.add(c, Gr.U(l))
  %count.word(l, two) : {Me.Exp.eval(Count.exp(), n, vs, bs) == Some{_} : Maybe<&2, U32>}
  Pw.op(Sh.Bin.add{}, G.V(G.Base()), Ma.Sub(Ma.Add(G.Counts(), G.V(G.Me())), G.V(G.Base())), n, vs, bs, a, U32.sub(x, a), x, hb,
    Pw.op(Sh.Bin.sub{}, Ma.Add(G.Counts(), G.V(G.Me())), G.V(G.Base()), n, vs, bs, x, a, U32.sub(x, a), Pw.op(Sh.Bin.add{}, G.Counts(), G.V(G.Me()), n, vs, bs, c, Gr.U(l), x, Pw.op(Sh.Bin.mul{}, G.K(64), G.Pitch(), n, vs, bs, 64, P.Size(two), c, {==}, Sr.size.at(n, vs, bs, two, ht), {==}), hm, {==}), hb, {==}), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.add(a, U32.sub(x, a)), x, back(a, x)))

def count.of(+l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Kb(l, two), l, two, vs, bs), +hl: Li.Le(1n+l, 64n), s: Su.Some.of(Me.Exp.eval(Sr.Links.word(88), Gr.U(l), vs, bs))) -> Eq.Ran(Counts.code(), Kb(l, two), l, two, vs, bs):
  (+x, +ex) = s
  +us = Kb(l, two)
  +j = Gr.U(Count.word(l, two))
  +hi = {Pw.room.in(bs, 0, Su.Need(two), Sr.room.bufs(us, l, two, vs, bs, k), Count.word(l, two), Tw.inner(64n, Nat.mul(64n, Sl.Slice.size(two)), l, hl)) : W.In(bs, 0, j)}
  (vs, (St.Do(bs, 0, j, x), (Tu.put.of(0, Count.exp(), Sr.Links.word(88), Ma.End(), Gr.U(l), vs, bs, j, x, count.at(Gr.U(l), l, two, vs, bs, Sr.base.of(us, l, two, vs, bs, k), Sr.has.of(us, l, two, vs, bs, k)), ex, hi), knows.put(us, l, two, vs, bs, j, x, k, hi))))

def count(+l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Kb(l, two), l, two, vs, bs)) -> Eq.Ran(Counts.code(), Kb(l, two), l, two, vs, bs):
  count.of(l, two, vs, bs, k, Sr.lane.of(Kb(l, two), l, two, vs, bs, k), Eq.lent.sure(l, two, Kb(l, two), vs, bs, k, Sr.Links.word(88), {==}))

def last.arm(q: Bool, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Eq.Kv(l, two, w, b), l, two, vs, bs)) -> Eq.Ran(Ps.Arm(q, Counts.code(), Owner()), Kb(l, two), l, two, vs, bs):
  match q:
    case True{}:
      count(l, two, vs, bs, (Sr.here.of(Eq.Kv(l, two, w, b), l, two, vs, bs, k), me.two(l, two, w, b, vs, Sr.has.of(Eq.Kv(l, two, w, b), l, two, vs, bs, k))))
    case False{}:
      owner(l, two, w, b, vs, bs, k)

def last.me(+l: Nat, +two: Nat, +vs: Vals(), h: Le.Has.all(Kb(l, two), vs)) -> Ps.Held(vs, G.Me(), Gr.U(l)):
  (h1, _) = h
  h1

def last(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Eq.Kv(l, two, w, b), l, two, vs, bs)) -> Eq.Ran(Pd.Rest(7n, Holds7()), Kb(l, two), l, two, vs, bs):
  +q = U32.is_ne(Gr.U(l), 0)
  Eq.ran.eq(Pd.Rest(7n, Holds7()), Ps.Arm(q, Counts.code(), Owner()), Kb(l, two), l, two, vs, bs, vs, bs, Pw.way(G.V(G.Me()), Counts.code(), Owner(), Gr.U(l), vs, bs, Gr.U(l), q, last.me(l, two, vs, me.two(l, two, w, b, vs, Sr.has.of(Eq.Kv(l, two, w, b), l, two, vs, bs, k))), {==}), last.arm(q, l, two, w, b, vs, bs, k))

def putted.ran(+j: Nat, +c: Sh.Code, +us: Le.Sets(), +ut: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, r: Putted(j, c, us, l, two, vs, bs), next: @+ds: Mm.Buffers -> Sr.Knows(us, l, two, vs, ds) -> Eq.Ran(Pd.Rest(j, c), ut, l, two, vs, ds)) -> Eq.Ran(c, ut, l, two, vs, bs):
  (+ds, (+e, k)) = r
  Eq.ran.eq(c, Pd.Rest(j, c), ut, l, two, vs, bs, vs, ds, e, next(ds)(k))

def holds(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Eq.Kv(l, two, w, b), l, two, vs, bs)) -> Eq.Ran(Holds7(), Kb(l, two), l, two, vs, bs):
  putted.ran(7n, Holds7(), Eq.Kv(l, two, w, b), Kb(l, two), l, two, vs, bs, puts(7n, Holds7(), Eq.Kv(l, two, w, b), l, two, vs, bs, k, {==}), +ds => +kd => last(l, two, w, b, vs, ds, kd))

def tells(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Eq.Ke(l, two, w, b, f), l, two, vs, bs), +hf: Li.Le(f, 8n)) -> Eq.Ran(Tells(), Kb(l, two), l, two, vs, bs):
  ran.then(Report(), Holds7(), Eq.Kv(l, two, w, b), Kb(l, two), l, two, vs, bs, report(l, two, w, b, f, vs, bs, k, hf), +ws => +ds => +kd => holds(l, two, w, b, ws, ds, kd))

# The whole
# ---------

def ok.of(+c: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, r: Eq.Ran(c, us, l, two, vs, bs)) -> Sm.Ok(Me.Code.run(c, Gr.U(l), 0, 0, vs, bs)):
  (+ws, (+ds, (+e, _))) = r
  Sm.ok.some(Me.Code.run(c, Gr.U(l), 0, 0, vs, bs), Me.St{ws, ds}, e)

def ok.then(+c: Sh.Code, +d: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, r: Eq.Ran(c, us, l, two, vs, bs), next: @+ws: Vals() -> @+ds: Mm.Buffers -> Sr.Knows(us, l, two, ws, ds) -> Sm.Ok(Me.Code.run(d, Gr.U(l), 0, 0, ws, ds))) -> Sm.Ok(Me.Code.run(Sh.Code.if{Sh.Exp.k{1}, c, Ma.End(), d}, Gr.U(l), 0, 0, vs, bs)):
  (+ws, (+ds, (+e, k))) = r
  Sm.ok.eq(Me.Code.run(Sh.Code.if{Sh.Exp.k{1}, c, Ma.End(), d}, Gr.U(l), 0, 0, vs, bs), Me.Code.run(d, Gr.U(l), 0, 0, ws, ds), Le.seq(c, d, Gr.U(l), vs, bs, ws, ds, e), next(ws)(ds)(k))

def works(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Eq.Ke(l, two, w, b, f), l, two, vs, bs), +hf: Li.Le(f, 8n)) -> Sm.Ok(Me.Code.run(Works(), Gr.U(l), 0, 0, vs, bs)):
  Sr.when.ok(G.V(G.On()), Tells(), Gr.U(l), vs, bs, Eq.lent.sure(l, two, Eq.Ke(l, two, w, b, f), vs, bs, k, G.V(G.On()), {==}), ok.of(Tells(), Kb(l, two), l, two, vs, bs, tells(l, two, w, b, f, vs, bs, k, hf)))

def rest1(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Eq.Ke(l, two, w, b, f), l, two, vs, bs), +hf: Li.Le(f, 8n)) -> Sm.Ok(Me.Code.run(Eq.Rest1(), Gr.U(l), 0, 0, vs, bs)):
  +us = Eq.Ke(l, two, w, b, f)
  ok.then(Save(), Works(), us, l, two, vs, bs, Eq.calm(Save(), us, l, two, vs, bs, k, {==}), +ws => +ds => +kd => works(l, two, w, b, f, ws, ds, kd, hf))

def e0.pick(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +hf: Li.Le(f, 8n), r: Eq.Quitted(l, two, w, b, f, vs, bs)) -> Sm.Ok(Me.Code.run(Eq.E0(), Gr.U(l), 0, 0, vs, bs)):
  match r:
    case Inl{q}:
      ok.then(Eq.Quits(), Eq.Rest1(), Eq.Ke(l, two, w, b, f), l, two, vs, bs, q, +ws => +ds => +kd => rest1(l, two, w, b, f, ws, ds, kd, hf))
    case Inr{q}:
      ok.then(Eq.Quits(), Eq.Rest1(), Eq.Ke(l, two, w, b, 0n), l, two, vs, bs, q, +ws => +ds => +kd => rest1(l, two, w, b, 0n, ws, ds, kd, {==}))

# what the lane l knows after its loop. w: how many lanes take part; f: how many offers it has
def Ending(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers) -> Data:
  K.P2(Sr.Knows(Eq.Ke(l, two, w, b, f), l, two, vs, bs), K.P2(Li.Le(f, 8n), Eq.Quit(l, two, b, f, vs, bs)))

def Last.code() -> Sh.Code:
  G.When(Ma.Lt(Sh.Exp.lane{}, G.Width()), G.Group.slice(G.Group.end()))

# it is the last code of the shader
def last.is() -> {G.Group.shader() == Sh.Shader{G.Vars(), Pa.Start(), Pa.Test(), Pa.Pass(), Last.code()} : Sh.Shader}:
  {==}

def width.of(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), h: Le.Has.all(Eq.Ke(l, two, w, b, f), vs)) -> Ps.Held(vs, G.Vars(), Gr.U(w)):
  (_, (_, (h3, _))) = h
  h3

# LEMMA G3: the last code of the shader runs
def ends(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, h: Ending(l, two, w, b, f, vs, bs)) -> Sm.Ok(Me.Code.run(Last.code(), Gr.U(l), 0, 0, vs, bs)):
  (+k, (+hf, +hq)) = h
  +us = Eq.Ke(l, two, w, b, f)
  +x = Me.Bit(U32.is_lt(Gr.U(l), Gr.U(w)))
  Sr.when.ok(Ma.Lt(Sh.Exp.lane{}, G.Width()), Eq.E0(), Gr.U(l), vs, bs, (x, Pw.op(Sh.Bin.lt{}, Sh.Exp.lane{}, G.Width(), Gr.U(l), vs, bs, Gr.U(l), Gr.U(w), x, {==}, width.of(l, two, w, b, f, vs, Sr.has.of(us, l, two, vs, bs, k)), {==})),
    e0.pick(l, two, w, b, f, vs, bs, hf, Eq.quits(l, two, w, b, f, vs, bs, k, hq, N.fits.le(Nu.n32(), f, 8n, hf, {==}))))

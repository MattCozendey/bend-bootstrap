# The first code of the lane machine has a meaning: the run
# =========================================================
#
# The parts of Group.start of ../group.bend, from the last one back. A lane but the first one finds the bank, hears of the epoch, says a word again and reads how large its piece is; the first lane reads its own words. Then a
# lane that is free begins to read the board.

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

def Vals() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The text
# --------

def S0() -> Sh.Code:
  G.Group.slice(G.Group.start())

def Resume() -> Sh.Code:
  Ps.First(S0())

def Goes.on() -> Sh.Code:
  Ps.First(Pd.Rest(2n, S0()))

def Br() -> Sh.Code:
  Pd.Rest(9n, Goes.on())

def Far() -> Sh.Code:
  Ps.First(Br())

def Near() -> Sh.Code:
  Ps.Second(Br())

def Tail() -> Sh.Code:
  Pd.Rest(1n, Br())

def Far1() -> Sh.Code:
  Pd.Rest(1n, Far())

def Far2() -> Sh.Code:
  Pd.Rest(1n, Far1())

def Far3() -> Sh.Code:
  Pd.Rest(1n, Far2())

def Say() -> Sh.Code:
  Ps.First(Far2())

def Say1() -> Sh.Code:
  Ps.First(Say())

def Begin() -> Sh.Code:
  G.Group.slice(G.Board.begin())

# a fixed word of the links
def Mine(+i: U32) -> Sh.Exp:
  Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.K(i)))

def Links.word(+i: U32) -> Sh.Exp:
  Sh.Exp.at{0, Mine(i)}

# a word of the first lane, in the bank
def Bank.word(+i: U32) -> Sh.Exp:
  T.X(G.First(Ma.Add(G.K(i), G.V(G.Bank()))))

def Piece.exp() -> Sh.Exp:
  Ma.Shift(Sh.Bin.shr{}, G.K(64), Ma.Shr(Bank.word(52), 24))

def Board.exp() -> Sh.Exp:
  T.X(G.Board(G.V(G.Me()), G.K(0)))

def br.is() -> {Br() == Sh.Code.if{G.V(G.Me()), Far(), Near(), Sh.Code.if{G.V(G.T()), Begin(), Ma.End(), Ma.End()}} : Sh.Code}:
  {==}

def far.is() -> {Far() == Ma.Let(G.Bank(), Rn.Bank.exp(), Sh.Code.if{Sh.Exp.k{1}, G.Group.slice(G.Epoch.see()), Ma.End(), Sh.Code.if{Sh.Exp.k{1}, Say(), Ma.End(), Far3()}}) : Sh.Code}:
  {==}

def far3.is() -> {Far3() == Ma.Let(G.Piece(), Piece.exp(), Ma.Let(G.T(), Ma.And(Board.exp(), G.K(29)), Ma.End())) : Sh.Code}:
  {==}

def say.is() -> {Say() == Sh.Code.if{Links.word(104), Ma.Put(1, Ma.Shr(Links.word(104), 2), Links.word(105), Ma.Put(0, Mine(104), G.K(0), Ma.End())), Ma.End(), Ma.End()} : Sh.Code}:
  {==}

# What a lane knows
# -----------------

def Names(us: Le.Sets()) -> Vals():
  match us:
    case Nil{}:
      Nil{}
    case Con{Le.Known{i, _}, rest}:
      Con{i, Names(rest)}

def Knows(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers) -> Data:
  K.P2(Su.Here(Su.On(), l, two, vs, bs), Le.Has.all(us, vs))

def has.kept(us: Le.Sets(), +vs: Vals(), +ws: Vals(), h: Le.Has.all(us, vs), s: To.Kept(Names(us), vs, ws)) -> Le.Has.all(us, ws):
  match us h s:
    case Nil{} _ _:
      Unit{}
    case Con{Le.Known{+i, +x}, +rest} Tuple{e, es} Tuple{+f, fs}:
      ((%f : {_ == Some{x} : Maybe<&2, U32>}; e), has.kept(rest, vs, ws, es, fs))

def kept.with(+ks: Vals(), +vs: Vals(), +i: U32, +x: U32, h: Yes(To.Other(i, ks))) -> To.Kept(ks, vs, Me.With(U32, vs, i, 0, x)):
  To.kept.set(ks, vs, vs, i, x, h, To.kept.all(ks, vs))

# the variables Base and Rel, and those of us
def Kept.names(+us: Le.Sets()) -> Vals():
  Con{G.Base(), Con{G.Rel(), Names(us)}}

# after a code that sets none of them, on buffers that still have all slices
def knows.kept(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +ws: Vals(), +cs: Mm.Buffers, k: Knows(us, l, two, vs, bs), rw: Le.Room(ws), s: To.Kept(Kept.names(us), vs, ws), r: Pw.Room(cs, 0, Su.Need(two)), t: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> Knows(us, l, two, ws, cs):
  (((hl, _), ((hb, (hr, _)), _)), hu) = k
  (+e1, (+e2, es)) = s
  (((hl, rw), (((%e1 : {_ == Some{Gr.U(Nat.mul(l, Sl.Slice.size(two)))} : Maybe<&2, U32>}; hb), ((%e2 : {_ == Some{Gr.U(Sl.Slice.links(two))} : Maybe<&2, U32>}; hr), Unit{})), (r, t))), has.kept(us, vs, ws, hu, es))

def room.vars(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Knows(us, l, two, vs, bs)) -> Le.Room(vs):
  (((_, r), _), _) = k
  r

def room.bufs(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Knows(us, l, two, vs, bs)) -> Pw.Room(bs, 0, Su.Need(two)):
  ((_, (_, (r, _))), _) = k
  r

def two.bufs(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Knows(us, l, two, vs, bs)) -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}:
  ((_, (_, (_, t))), _) = k
  t

# one value more
def knows.set(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +i: U32, +x: U32, +k: Knows(us, l, two, vs, bs), o: Yes(To.Other(i, Kept.names(us)))) -> Knows(us, l, two, Me.With(U32, vs, i, 0, x), bs):
  knows.kept(us, l, two, vs, bs, Me.With(U32, vs, i, 0, x), bs, k, Le.room.puts([Le.Known{i, x}], vs, room.vars(us, l, two, vs, bs, k)), kept.with(Kept.names(us), vs, i, x, o), room.bufs(us, l, two, vs, bs, k), two.bufs(us, l, two, vs, bs, k))

def knows.join(+us: Le.Sets(), +l: Nat, +two: Nat, +ws: Vals(), +bs: Mm.Buffers, +i: U32, +x: U32, k: Knows(us, l, two, ws, bs), e: Ps.Held(ws, i, x)) -> Knows(Con{Le.Known{i, x}, us}, l, two, ws, bs):
  (h, hu) = k
  (h, (e, hu))

def knows.more(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +i: U32, +x: U32, +k: Knows(us, l, two, vs, bs), o: Yes(To.Other(i, Kept.names(us))), g: Yes(Le.Ok(i))) -> Knows(Con{Le.Known{i, x}, us}, l, two, Me.With(U32, vs, i, 0, x), bs):
  knows.join(us, l, two, Me.With(U32, vs, i, 0, x), bs, i, x, knows.set(us, l, two, vs, bs, i, x, k, o), Le.with.same(vs, i, 0, x, Le.there(vs, i, room.vars(us, l, two, vs, bs, k), g)))

# Words that it reads
# -------------------

def here.of(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Knows(us, l, two, vs, bs)) -> Su.Here(Su.On(), l, two, vs, bs):
  (h, _) = k
  h

def has.of(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Knows(us, l, two, vs, bs)) -> Le.Has.all(us, vs):
  (_, h) = k
  h

def base.of(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Knows(us, l, two, vs, bs)) -> Ps.Held(vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))):
  ((_, ((h, _), _)), _) = k
  h

def rel.of(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Knows(us, l, two, vs, bs)) -> Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))):
  ((_, ((_, (h, _)), _)), _) = k
  h

def lane.of(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Knows(us, l, two, vs, bs)) -> Li.Le(1n+l, 64n):
  (((h, _), _), _) = k
  h

def mine.at(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +n: U32, +k: Knows(us, l, two, vs, bs), +i: Nat) -> {Me.Exp.eval(Mine(Gr.U(i)), n, vs, bs) == Some{Gr.U(Sm.Spot(l, two, i))} : Maybe<&2, U32>}:
  +b = Nat.mul(l, Sl.Slice.size(two))
  +e = Sl.Slice.links(two)
  Pw.op(Sh.Bin.add{}, G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.K(Gr.U(i))), n, vs, bs, Gr.U(b), Gr.U(Nat.add(e, i)), Gr.U(Sm.Spot(l, two, i)), base.of(us, l, two, vs, bs, k),
    Pw.op(Sh.Bin.add{}, G.V(G.Rel()), G.K(Gr.U(i)), n, vs, bs, Gr.U(e), Gr.U(i), Gr.U(Nat.add(e, i)), rel.of(us, l, two, vs, bs, k), {==}, Pw.sum(e, i)), Pw.sum(b, Nat.add(e, i)))

def at.of(+e: Sh.Exp, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +b: U32, +j: U32, +x: U32, h: {Me.Exp.eval(e, n, vs, bs) == Some{j} : Maybe<&2, U32>}, g: {Me.Read(bs, b, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Exp.eval(Sh.Exp.at{b, e}, n, vs, bs) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, bs), Some{j}, h) : {Maybe.bind(&2, U32, U32, _, z => Me.Read(bs, b, z)) == Some{x} : Maybe<&2, U32>}
  g

def word.at(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +n: U32, +k: Knows(us, l, two, vs, bs), +i: Nat, +x: U32, h: Bt.Slot.is(bs, two, l, i, x)) -> {Me.Exp.eval(Links.word(Gr.U(i)), n, vs, bs) == Some{x} : Maybe<&2, U32>}:
  at.of(Mine(Gr.U(i)), n, vs, bs, 0, Gr.U(Sm.Spot(l, two, i)), x, mine.at(us, l, two, vs, bs, n, k, i), h)

def bank.sum(+i: Nat, b: Bool) -> {U32.add(Gr.U(i), Me.Bit(b)) == Gr.U(Nat.add(i, A.One(b))) : U32}:
  match b:
    case True{}:
      Gr.add.nat(i, 1n)
    case False{}:
      Gr.add.nat(i, 0n)

def bank.end(+bs: Mm.Buffers, +n: U32, +vs: Vals(), +two: Nat, +base: U32, +j: Nat, +e: Sh.Exp, he: {Me.Exp.eval(e, n, vs, bs) == Some{P.First(base, two, Gr.U(j))} : Maybe<&2, U32>}, s: Sigma<&2, &2, U32, x => Bt.Slot.is(bs, two, 0n, j, x)>) -> Su.Some.of(Me.Exp.eval(Sh.Exp.at{0, e}, n, vs, bs)):
  (+x, +h) = s
  (x, at.of(e, n, vs, bs, 0, P.First(base, two, Gr.U(j)), x, he, P.read.at(bs, P.First(base, two, Gr.U(j)), P.At(0n, two, j), x, P.first(base, two, j), h)))

# a word of the first lane in the bank b is there
def bank.some(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +n: U32, +k: Knows(us, l, two, vs, bs), +b: Bool, +i: Nat, +hb: Ps.Held(vs, G.Bank(), Me.Bit(b)), +hi: Li.Le(2n+i, 128n)) -> Su.Some.of(Me.Exp.eval(Bank.word(Gr.U(i)), n, vs, bs)):
  +base = Gr.U(Nat.mul(l, Sl.Slice.size(two)))
  +rel = Gr.U(Sl.Slice.links(two))
  +j = Nat.add(i, A.One(b))
  +e = Ma.Add(G.K(Gr.U(i)), G.V(G.Bank()))
  +s = Ma.Sub(e, G.V(G.Base()))
  +hs = base.of(us, l, two, vs, bs, k)
  bank.end(bs, n, vs, two, base, j, Sh.Exp.op{Sh.Bin.add{}, G.V(G.Base()), Ma.Add(G.V(G.Rel()), s)},
    Pw.op(Sh.Bin.add{}, G.V(G.Base()), Ma.Add(G.V(G.Rel()), s), n, vs, bs, base, U32.add(rel, U32.sub(Gr.U(j), base)), P.First(base, two, Gr.U(j)), hs,
      Pw.op(Sh.Bin.add{}, G.V(G.Rel()), s, n, vs, bs, rel, U32.sub(Gr.U(j), base), U32.add(rel, U32.sub(Gr.U(j), base)), rel.of(us, l, two, vs, bs, k),
        Pw.op(Sh.Bin.sub{}, e, G.V(G.Base()), n, vs, bs, Gr.U(j), base, U32.sub(Gr.U(j), base), Pw.op(Sh.Bin.add{}, G.K(Gr.U(i)), G.V(G.Bank()), n, vs, bs, Gr.U(i), Me.Bit(b), Gr.U(j), {==}, hb, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.add(Gr.U(i), Me.Bit(b)), Gr.U(j), bank.sum(i, b))), hs, {==}), {==}), {==}),
    Sm.slot.some(0n, two, j, bs, room.bufs(us, l, two, vs, bs, k), {==}, Sm.one.lt(i, b, hi)))

def size.at(+n: U32, +vs: Vals(), +bs: Mm.Buffers, +two: Nat, h: Ps.Held(vs, Ma.Two(), Gr.U(two))) -> {Me.Exp.eval(G.Pitch(), n, vs, bs) == Some{P.Size(two)} : Maybe<&2, U32>}:
  Pw.op(Sh.Bin.add{}, G.K(256), Ma.Shl(G.V(Ma.Two()), 5), n, vs, bs, 256, O.Left(Gr.U(two), 5n), P.Size(two), {==}, Pw.op(Sh.Bin.shl{}, G.V(Ma.Two()), G.K(5), n, vs, bs, Gr.U(two), 5, O.Left(Gr.U(two), 5n), h, {==}, Wo.shl(Gr.U(two), 5)), {==})

def place.lt(b: Bool) -> Li.Le(1n+Bt.Place(b, 0n), 128n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def small(+l: Nat, h: Li.Le(1n+l, 64n)) -> Se.Small(l):
  K.le.trans(l, 1n+l, 448n, K.le.succ(l, l, K.le.refl(l)), K.le.trans(1n+l, 64n, 448n, h, {==}))

def board.end(+bs: Mm.Buffers, +n: U32, +vs: Vals(), +two: Nat, +base: U32, +l: Nat, +b: Bool, +e: Sh.Exp, +sl: Se.Small(l), he: {Me.Exp.eval(e, n, vs, bs) == Some{P.Board(base, Gr.U(l), two, b, 0)} : Maybe<&2, U32>}, s: Sigma<&2, &2, U32, x => Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), x)>) -> Su.Some.of(Me.Exp.eval(Sh.Exp.at{0, e}, n, vs, bs)):
  (+x, +h) = s
  (x, at.of(e, n, vs, bs, 0, P.Board(base, Gr.U(l), two, b, 0), x, he, P.read.at(bs, P.Board(base, Gr.U(l), two, b, 0), P.At(l, two, Bt.Place(b, 0n)), x, P.board(base, l, two, b, 0n, sl), h)))

# and its own board
def board.some(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +n: U32, +k: Knows(us, l, two, vs, bs), +b: Bool, +hb: Ps.Held(vs, G.Bank(), Me.Bit(b)), +hm: Ps.Held(vs, G.Me(), Gr.U(l)), +ht: Ps.Held(vs, Ma.Two(), Gr.U(two))) -> Su.Some.of(Me.Exp.eval(Board.exp(), n, vs, bs)):
  +base = Gr.U(Nat.mul(l, Sl.Slice.size(two)))
  +rel = Gr.U(Sl.Slice.links(two))
  +ma = Ma.Mul(G.V(G.Me()), G.Pitch())
  +ba = Ma.Add(Ma.Add(Ma.Mul(G.V(G.Bank()), G.K(5)), G.K(109)), G.K(0))
  +e = Ma.Add(ma, ba)
  +s = Ma.Sub(e, G.V(G.Base()))
  +vm = U32.mul(Gr.U(l), P.Size(two))
  +vb = U32.add(U32.add(U32.mul(Me.Bit(b), 5), 109), 0)
  +j = U32.add(vm, vb)
  +hs = base.of(us, l, two, vs, bs, k)
  +hl = lane.of(us, l, two, vs, bs, k)
  board.end(bs, n, vs, two, base, l, b, Sh.Exp.op{Sh.Bin.add{}, G.V(G.Base()), Ma.Add(G.V(G.Rel()), s)}, small(l, hl),
    Pw.op(Sh.Bin.add{}, G.V(G.Base()), Ma.Add(G.V(G.Rel()), s), n, vs, bs, base, U32.add(rel, U32.sub(j, base)), P.Board(base, Gr.U(l), two, b, 0), hs,
      Pw.op(Sh.Bin.add{}, G.V(G.Rel()), s, n, vs, bs, rel, U32.sub(j, base), U32.add(rel, U32.sub(j, base)), rel.of(us, l, two, vs, bs, k),
        Pw.op(Sh.Bin.sub{}, e, G.V(G.Base()), n, vs, bs, j, base, U32.sub(j, base), Pw.op(Sh.Bin.add{}, ma, ba, n, vs, bs, vm, vb, j, Pw.op(Sh.Bin.mul{}, G.V(G.Me()), G.Pitch(), n, vs, bs, Gr.U(l), P.Size(two), vm, hm, size.at(n, vs, bs, two, ht), {==}),
          Pw.op(Sh.Bin.add{}, Ma.Add(Ma.Mul(G.V(G.Bank()), G.K(5)), G.K(109)), G.K(0), n, vs, bs, U32.add(U32.mul(Me.Bit(b), 5), 109), 0, vb, Pw.op(Sh.Bin.add{}, Ma.Mul(G.V(G.Bank()), G.K(5)), G.K(109), n, vs, bs, U32.mul(Me.Bit(b), 5), 109, U32.add(U32.mul(Me.Bit(b), 5), 109), Pw.op(Sh.Bin.mul{}, G.V(G.Bank()), G.K(5), n, vs, bs, Me.Bit(b), 5, U32.mul(Me.Bit(b), 5), hb, {==}, {==}), {==}, {==}), {==}, {==}), {==}), hs, {==}), {==}), {==}),
    Sm.slot.some(l, two, Bt.Place(b, 0n), bs, room.bufs(us, l, two, vs, bs, k), hl, place.lt(b)))

# Two arms
# --------

# the arm that runs leaves ws and ds, and then d runs
def if.pick(q: Bool, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +s: Me.St, e: {Me.Code.run(Ps.Arm(q, a, b), n, 0, 0, vs, bs) == Some{s} : Maybe<&2, Me.St>}) -> {Bool.pick(Maybe<&2, Me.St>, q, Me.Code.run(a, n, 0, 0, vs, bs), Me.Code.run(b, n, 0, 0, vs, bs)) == Some{s} : Maybe<&2, Me.St>}:
  match q:
    case True{}:
      e
    case False{}:
      e

def if.then(+q: Bool, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vals(), +bs: Mm.Buffers, +x: U32, +ex: {Me.Exp.eval(t, n, vs, bs) == Some{x} : Maybe<&2, U32>}, +ws: Vals(), +ds: Mm.Buffers, +eq: {U32.is_ne(x, 0) == q : Bool}, e: {Me.Code.run(Ps.Arm(q, a, b), n, 0, 0, vs, bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}) ->
  {Me.Code.run(Sh.Code.if{t, a, b, d}, n, 0, 0, vs, bs) == Me.Code.run(d, n, 0, 0, ws, ds) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, bs), Some{x}, ex) : {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), Me.Code.run(a, n, 0, 0, vs, bs), Me.Code.run(b, n, 0, 0, vs, bs)), us => es => Me.Code.run(d, n, 0, 0, us, es))) == Me.Code.run(d, n, 0, 0, ws, ds) : Maybe<&2, Me.St>}
  %Equal.sym(Bool, U32.is_ne(x, 0), q, eq) : {Me.St.then(Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, vs, bs), Me.Code.run(b, n, 0, 0, vs, bs)), us => es => Me.Code.run(d, n, 0, 0, us, es)) == Me.Code.run(d, n, 0, 0, ws, ds) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Me.St>, Bool.pick(Maybe<&2, Me.St>, q, Me.Code.run(a, n, 0, 0, vs, bs), Me.Code.run(b, n, 0, 0, vs, bs)), Some{Me.St{ws, ds}}, if.pick(q, t, a, b, n, vs, bs, Me.St{ws, ds}, e)) : {Me.St.then(_, us => es => Me.Code.run(d, n, 0, 0, us, es)) == Me.Code.run(d, n, 0, 0, ws, ds) : Maybe<&2, Me.St>}
  {==}

def when.arm(q: Bool, +a: Sh.Code, +n: U32, +vs: Vals(), +bs: Mm.Buffers, h: Sm.Ok(Me.Code.run(a, n, 0, 0, vs, bs))) -> Sm.Ok(Me.Code.run(Ps.Arm(q, a, Ma.End()), n, 0, 0, vs, bs)):
  match q:
    case True{}:
      h
    case False{}:
      {==}

def when.ok(+t: Sh.Exp, +a: Sh.Code, +n: U32, +vs: Vals(), +bs: Mm.Buffers, s: Su.Some.of(Me.Exp.eval(t, n, vs, bs)), h: Sm.Ok(Me.Code.run(a, n, 0, 0, vs, bs))) -> Sm.Ok(Me.Code.run(Sh.Code.if{t, a, Ma.End(), Ma.End()}, n, 0, 0, vs, bs)):
  (+x, +ex) = s
  +q = U32.is_ne(x, 0)
  Sm.ok.eq(Me.Code.run(Sh.Code.if{t, a, Ma.End(), Ma.End()}, n, 0, 0, vs, bs), Me.Code.run(Ps.Arm(q, a, Ma.End()), n, 0, 0, vs, bs), Pw.way(t, a, Ma.End(), n, vs, bs, x, q, ex, {==}), when.arm(q, a, n, vs, bs, h))

# The last part: whether the lane reads the board
# -----------------------------------------------

def Kr(+l: Nat, +two: Nat, +w: Nat) -> Le.Sets():
  [Le.Known{Ma.Run(), 1}, Le.Known{G.Vars(), Gr.U(w)}, Le.Known{Ma.Two(), Gr.U(two)}, Le.Known{G.Me(), Gr.U(l)}, Le.Known{Pr.Peer.parent_bit(), T.Highest(l)}]

def Kz(+l: Nat, +two: Nat, +w: Nat, +x: U32) -> Le.Sets():
  Con{Le.Known{G.Bank(), x}, Kr(l, two, w)}

def Says(+two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers) -> Data:
  Bt.Slot.is(bs, two, 0n, Nat.add(82n, A.One(b)), Gr.U(u))

def begins.known(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Knows(Kz(l, two, w, Me.Bit(b)), l, two, vs, bs)) -> K.P2(Le.Has.all(Bg.Known(l, two, b), vs), Bt.Vars.has(vs, G.Vars(), Gr.U(w))):
  ((_, ((hb, (hr, _)), _)), (h1, (h2, (h3, _)))) = k
  ((hb, (hr, (h1, (h2, Unit{})))), h3)

def begin.end(+l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, -A: Vals() -> Data, -B: Vals() -> Data, -C: Vals() -> Type, s: Sigma<Vals(), ws => {Me.Code.run(Begin(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>} & A(ws) & B(ws) & C(ws)>) -> Sm.Ok(Me.Code.run(Begin(), Gr.U(l), 0, 0, vs, bs)):
  match s:
    case (+ws, (+e, _)):
      Sm.ok.some(Me.Code.run(Begin(), Gr.U(l), 0, 0, vs, bs), Me.St{ws, bs}, e)

def begin.ok(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +r: Le.Room(vs), k: K.P2(Le.Has.all(Bg.Known(l, two, b), vs), Bt.Vars.has(vs, G.Vars(), Gr.U(w))), +su: Se.Small(u), +sw: Se.Small(w), +hu: Says(two, b, u, bs)) -> Sm.Ok(Me.Code.run(Begin(), Gr.U(l), 0, 0, vs, bs)):
  (+kn, +hw) = k
  begin.end(l, two, vs, bs, ws => Bt.Cleared(ws), ws => Bt.Vars.has(ws, G.J(), Gr.U(Nat.min(u, w))), ws => Bt.Vars.but(Con{G.J(), Bt.Read.vars()}, vs, ws), Bg.begins.of(vs, bs, l, two, b, u, w, r, kn, su, sw, hw, hu))

def tail.ok(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Knows(Kz(l, two, w, Me.Bit(b)), l, two, vs, bs), +su: Se.Small(u), +sw: Se.Small(w), +hu: Says(two, b, u, bs)) -> Sm.Ok(Me.Code.run(Tail(), Gr.U(l), 0, 0, vs, bs)):
  +r = room.vars(Kz(l, two, w, Me.Bit(b)), l, two, vs, bs, k)
  when.ok(G.V(G.T()), Begin(), Gr.U(l), vs, bs, Su.var.sure(Me.At(U32, vs, G.T(), 0), Le.there(vs, G.T(), r, {==})), begin.ok(l, two, b, u, w, vs, bs, r, begins.known(l, two, b, w, vs, bs, k), su, sw, hu))

# The first lane
# --------------

# a code ran, and the lane knows us then
def Came(+c: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +b: Bool, +u: Nat, +vs: Vals(), +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Vals(), ws => Sigma<&2, &2, Mm.Buffers, ds => K.P2({Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, K.P2(Knows(us, l, two, ws, ds), Says(two, b, u, ds)))>>

def has.same(us: Le.Sets(), +vs: Vals(), +ws: Vals(), h: Le.Has.all(us, vs), s: Su.Same(Names(us), vs, ws)) -> Le.Has.all(us, ws):
  match us h s:
    case Nil{} _ _:
      Unit{}
    case Con{Le.Known{+i, +x}, +rest} Tuple{e, es} Tuple{+f, fs}:
      (Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), Some{x}, f, e), has.same(rest, vs, ws, es, fs))

def near.end(+us: Le.Sets(), +l: Nat, +two: Nat, +b: Bool, +u: Nat, +vs: Vals(), +bs: Mm.Buffers, h: Le.Has.all(us, vs), +hu: Says(two, b, u, bs), r: Su.Runs(Near(), Gr.U(l), Su.On(), l, two, False{}, Names(us), vs, bs)) -> Came(Near(), us, l, two, b, u, vs, bs):
  (+ws, (+ds, (+e, (+he, (sm, +wr))))) = r
  (ws, (ds, (e, ((he, has.same(us, vs, ws, h, sm)), (%Equal.sym(Mm.Buffers, ds, bs, wr) : Says(two, b, u, _); hu)))))

def near(+two: Nat, +b: Bool, +u: Nat, +l: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Knows(Kz(l, two, w, Me.Bit(b)), l, two, vs, bs), +hu: Says(two, b, u, bs)) -> Came(Near(), Kz(l, two, w, Me.Bit(b)), l, two, b, u, vs, bs):
  +us = Kz(l, two, w, Me.Bit(b))
  near.end(us, l, two, b, u, vs, bs, has.of(us, l, two, vs, bs, k), hu, Su.calm(Near(), Gr.U(l), Su.On(), l, two, False{}, Names(us), vs, bs, here.of(us, l, two, vs, bs, k), {==}))

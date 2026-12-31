# The last code of the lane machine has a meaning: a lane that gives up
# =====================================================================
#
# The first part of Group.end of ../group.bend. When the lane failed and works for another one, it drops its offers and says so in its own record. LEMMA quits: this part runs, when the records of its offers and its own
# record are in the memory (Recs, Own), or the lane did not fail.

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

def Vals() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The text
# --------

def E0() -> Sh.Code:
  Pd.Rest(1n, G.Group.slice(G.Group.end()))

def Quits() -> Sh.Code:
  Ps.First(E0())

def Rest1() -> Sh.Code:
  Pd.Rest(1n, E0())

# what the lane does when it gives up
def Gives() -> Sh.Code:
  Ps.First(Quits())

def Ask() -> Sh.Exp:
  T.X(Ma.And(G.V(G.Fail()), Ma.Ne(G.Lent(), G.K(0))))

def quits.is() -> {Quits() == Sh.Code.if{Ask(), Gives(), Ma.End(), Ma.End()} : Sh.Code}:
  {==}

def e0.is() -> {E0() == Sh.Code.if{Sh.Exp.k{1}, Quits(), Ma.End(), Rest1()} : Sh.Code}:
  {==}

def Later() -> Sh.Exp:
  G.Later()

# an offer
def Rec.word(+i: Nat) -> Sh.Exp:
  T.X(G.Entry.rec(G.K(Gr.U(i))))

def Cond1(+i: Nat) -> Sh.Exp:
  Ma.And(Ma.Ge(G.K(Gr.U(i)), G.V(G.T2())), Ma.Lt(G.K(Gr.U(i)), G.V(G.Fc())))

def Cond2(+i: Nat) -> Sh.Exp:
  T.X(Ma.And(Ma.Ne(G.Entry.phase(G.K(Gr.U(i))), G.K(3)), Ma.And(Ma.Ne(G.Entry.rec(G.K(Gr.U(i))), G.K(0)), Ma.Eq(G.Entry.done(G.K(Gr.U(i))), G.K(0)))))

def Write(+i: Nat) -> Sh.Code:
  Ma.Put(1, Ma.Add(Ma.Shr(Rec.word(i), 2), Ma.Add(G.K(9), Later())), G.K(1), Ma.End())

def One(+i: Nat) -> Sh.Code:
  G.When(Cond1(i), G.When(Cond2(i), Write(i)))

def Offers(n: Nat, +i: Nat) -> Sh.Code:
  match n:
    case 0n:
      Ma.End()
    case 1n+p:
      Sh.Code.if{Sh.Exp.k{1}, One(i), Ma.End(), Offers(p, 1n+i)}

def Drops() -> Sh.Code:
  Ma.Let(G.T2(), G.K(0), Offers(8n, 0n))

def Forgets() -> Sh.Code:
  Pd.Rest(1n, Gives())

def Said() -> Sh.Code:
  Pd.Rest(4n, Forgets())

def Links() -> Sh.Code:
  Pd.Rest(1n, Said())

def gives.is() -> {Gives() == Sh.Code.if{Sh.Exp.k{1}, Drops(), Ma.End(), Forgets()} : Sh.Code}:
  {==}

def forgets.is() -> {Forgets() == Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Fc(), G.K(0), Ma.Let(G.Ripe(), G.K(0), Ma.Let(G.Join(), G.K(0), Said())))) : Sh.Code}:
  {==}

def said.is() -> {Said() == Ma.Put(1, Ma.Add(Ma.Shr(Sr.Links.word(102), 2), Ma.Add(G.K(2), Later())), G.K(3), Links()) : Sh.Code}:
  {==}

# What the lane knows
# -------------------

# f offers; w lanes in the dispatch
def Kv(+l: Nat, +two: Nat, +w: Nat, +b: Bool) -> Le.Sets():
  [Le.Known{G.Bank(), Me.Bit(b)}, Le.Known{G.Vars(), Gr.U(w)}, Le.Known{G.Me(), Gr.U(l)}, Le.Known{Ma.Two(), Gr.U(two)}]

def Ke(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat) -> Le.Sets():
  Con{Le.Known{G.Fc(), Gr.U(f)}, Kv(l, two, w, b)}

# the other bank
def Other(+b: Bool) -> U32:
  U32.xor(Me.Bit(b), 1)

def other.at(+n: U32, +vs: Vals(), +bs: Mm.Buffers, +b: Bool, hb: Ps.Held(vs, G.Bank(), Me.Bit(b))) -> {Me.Exp.eval(Later(), n, vs, bs) == Some{Other(b)} : Maybe<&2, U32>}:
  Pw.op(Sh.Bin.xor{}, G.V(G.Bank()), G.K(1), n, vs, bs, Me.Bit(b), 1, Other(b), hb, {==}, {==})

# the word k + the other bank of the record x is in the memory
def Record(+bs: Mm.Buffers, +x: U32, +k: U32, +b: Bool) -> Data:
  W.In(bs, 1, U32.add(O.Right(x, 2n), U32.add(k, Other(b))))

# the record of the offer i
def Rec.at(+bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +i: Nat) -> Data:
  Sigma<&2, &2, U32, x => K.P2(Bt.Slot.is(bs, two, l, Nat.add(64n, Ps.Two(i)), x), Record(bs, x, 9, b))>

# those of the n offers from i on, of which there are f
def Recs(n: Nat, +i: Nat, +f: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      K.P2(Either<&2, &2, {Nat.is_lt(i, f) == False{} : Bool}, Rec.at(bs, two, l, b, i)>, Recs(p, 1n+i, f, bs, two, l, b))

def Own(+bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool) -> Data:
  Sigma<&2, &2, U32, x => K.P2(Bt.Slot.is(bs, two, l, 102n, x), Record(bs, x, 2, b))>

# a write to the memory
# ---------------------

def slot.same(+bs: Mm.Buffers, +j: U32, +y: U32, +hj: W.In(bs, 1, j), +two: Nat, +l: Nat, +i: Nat) -> {Bt.Slot(St.Do(bs, 1, j, y), two, l, i) == Bt.Slot(bs, two, l, i) : Maybe<&2, U32>}:
  Pp.stays(bs, 1, j, y, 0, Gr.U(Sm.Spot(l, two, i)), hj, {==})

def record.do(+bs: Mm.Buffers, +j: U32, +y: U32, +hj: W.In(bs, 1, j), +x: U32, +k: U32, +b: Bool, h: Record(bs, x, k, b)) -> Record(St.Do(bs, 1, j, y), x, k, b):
  W.in.move(bs, St.Do(bs, 1, j, y), 1, U32.add(O.Right(x, 2n), U32.add(k, Other(b))), St.do.size(bs, 1, j, y, 1, hj), h)

def rec.do(+bs: Mm.Buffers, +j: U32, +y: U32, +hj: W.In(bs, 1, j), +two: Nat, +l: Nat, +b: Bool, +i: Nat, h: Rec.at(bs, two, l, b, i)) -> Rec.at(St.Do(bs, 1, j, y), two, l, b, i):
  (+x, (ex, r)) = h
  +m = Nat.add(64n, Ps.Two(i))
  (x, (Equal.trans(Maybe<&2, U32>, Bt.Slot(St.Do(bs, 1, j, y), two, l, m), Bt.Slot(bs, two, l, m), Some{x}, slot.same(bs, j, y, hj, two, l, m), ex), record.do(bs, j, y, hj, x, 9, b, r)))

def rec.any(+bs: Mm.Buffers, +j: U32, +y: U32, +hj: W.In(bs, 1, j), +two: Nat, +l: Nat, +b: Bool, +i: Nat, +f: Nat, h: Either<&2, &2, {Nat.is_lt(i, f) == False{} : Bool}, Rec.at(bs, two, l, b, i)>) -> Either<&2, &2, {Nat.is_lt(i, f) == False{} : Bool}, Rec.at(St.Do(bs, 1, j, y), two, l, b, i)>:
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{g}:
      Inr{rec.do(bs, j, y, hj, two, l, b, i, g)}

def recs.do(n: Nat, +i: Nat, +f: Nat, +bs: Mm.Buffers, +j: U32, +y: U32, +hj: W.In(bs, 1, j), +two: Nat, +l: Nat, +b: Bool, h: Recs(n, i, f, bs, two, l, b)) -> Recs(n, i, f, St.Do(bs, 1, j, y), two, l, b):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{g, more}:
      (rec.any(bs, j, y, hj, two, l, b, i, f, g), recs.do(p, 1n+i, f, bs, j, y, hj, two, l, b, more))

def own.do(+bs: Mm.Buffers, +j: U32, +y: U32, +hj: W.In(bs, 1, j), +two: Nat, +l: Nat, +b: Bool, h: Own(bs, two, l, b)) -> Own(St.Do(bs, 1, j, y), two, l, b):
  (+x, (ex, r)) = h
  (x, (Equal.trans(Maybe<&2, U32>, Bt.Slot(St.Do(bs, 1, j, y), two, l, 102n), Bt.Slot(bs, two, l, 102n), Some{x}, slot.same(bs, j, y, hj, two, l, 102n), ex), record.do(bs, j, y, hj, x, 2, b, r)))

def knows.do(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +j: U32, +y: U32, +hj: W.In(bs, 1, j), k: Sr.Knows(us, l, two, vs, bs)) -> Sr.Knows(us, l, two, vs, St.Do(bs, 1, j, y)):
  ((hv, (hk, (r, t))), hu) = k
  ((hv, (hk, (Pw.room.do(bs, 1, j, y, 0, Su.Need(two), r, hj), Equal.trans(Maybe<&2, U32>, Me.Read(St.Do(bs, 1, j, y), 3, 4), Me.Read(bs, 3, 4), Some{Gr.U(two)}, Pp.stays(bs, 1, j, y, 3, 4, hj, {==}), t)))), hu)

# One offer
# ---------

# what a lane that gives up has: n offers from i on are still to drop
def Has(+n: Nat, +i: Nat, +f: Nat, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), +bs: Mm.Buffers) -> Data:
  K.P2(Sr.Knows(Ke(l, two, w, b, f), l, two, vs, bs), K.P2(Recs(n, i, f, bs, two, l, b), Own(bs, two, l, b)))

def has.do(+n: Nat, +i: Nat, +f: Nat, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), +bs: Mm.Buffers, +j: U32, +y: U32, +hj: W.In(bs, 1, j), h: Has(n, i, f, l, two, w, b, vs, bs)) -> Has(n, i, f, l, two, w, b, vs, St.Do(bs, 1, j, y)):
  (k, (r, o)) = h
  (knows.do(Ke(l, two, w, b, f), l, two, vs, bs, j, y, hj, k), (recs.do(n, i, f, bs, j, y, hj, two, l, b, r), own.do(bs, j, y, hj, two, l, b, o)))

def bank.at(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), h: Le.Has.all(Ke(l, two, w, b, f), vs)) -> K.P2(Ps.Held(vs, G.Fc(), Gr.U(f)), Ps.Held(vs, G.Bank(), Me.Bit(b))):
  (h1, (h2, _)) = h
  (h1, h2)

def rec.word(+us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +n: U32, +k: Sr.Knows(us, l, two, vs, bs), +i: Nat, +x: U32, +h: Bt.Slot.is(bs, two, l, Nat.add(64n, Ps.Two(i)), x)) -> {Me.Exp.eval(Rec.word(i), n, vs, bs) == Some{x} : Maybe<&2, U32>}:
  +a = Nat.mul(l, Sl.Slice.size(two))
  +e = Sl.Slice.links(two)
  +m = Nat.add(64n, Ps.Two(i))
  +s = Ma.Add(G.K(64), Ma.Shl(G.K(Gr.U(i)), 1))
  Sr.at.of(Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), s)), n, vs, bs, 0, Gr.U(Sm.Spot(l, two, m)), x,
    Pw.op(Sh.Bin.add{}, G.V(G.Base()), Ma.Add(G.V(G.Rel()), s), n, vs, bs, Gr.U(a), Gr.U(Nat.add(e, m)), Gr.U(Sm.Spot(l, two, m)), Sr.base.of(us, l, two, vs, bs, k),
      Pw.op(Sh.Bin.add{}, G.V(G.Rel()), s, n, vs, bs, Gr.U(e), Gr.U(m), Gr.U(Nat.add(e, m)), Sr.rel.of(us, l, two, vs, bs, k), Pw.op(Sh.Bin.add{}, G.K(64), Ma.Shl(G.K(Gr.U(i)), 1), n, vs, bs, Gr.U(64n), Gr.U(Ps.Two(i)), Gr.U(m), {==}, Pw.op(Sh.Bin.shl{}, G.K(Gr.U(i)), G.K(1), n, vs, bs, Gr.U(i), 1, Gr.U(Ps.Two(i)), {==}, {==}, Pw.twice(i)), Pw.sum(64n, Ps.Two(i))), Pw.sum(e, m)), Pw.sum(a, Nat.add(e, m))), h)

# a run that leaves the variables
def Dropped(+c: Sh.Code, +n: Nat, +i: Nat, +f: Nat, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, ds => K.P2({Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>}, Has(n, i, f, l, two, w, b, vs, ds))>

def dropped.eq(+c: Sh.Code, +d: Sh.Code, +n: Nat, +i: Nat, +f: Nat, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), +bs: Mm.Buffers, e: {Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Me.Code.run(d, Gr.U(l), 0, 0, vs, bs) : Maybe<&2, Me.St>}, r: Dropped(d, n, i, f, l, two, w, b, vs, bs)) -> Dropped(c, n, i, f, l, two, w, b, vs, bs):
  (+ds, (+g, h)) = r
  (ds, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c, Gr.U(l), 0, 0, vs, bs), Me.Code.run(d, Gr.U(l), 0, 0, vs, bs), Some{Me.St{vs, ds}}, e, g), h))

def dropped.arm(q: Bool, +a: Sh.Code, +n: Nat, +i: Nat, +f: Nat, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), +bs: Mm.Buffers, +h: Has(n, i, f, l, two, w, b, vs, bs), r: Yes(q) -> Dropped(a, n, i, f, l, two, w, b, vs, bs)) -> Dropped(Ps.Arm(q, a, Ma.End()), n, i, f, l, two, w, b, vs, bs):
  match q:
    case True{}:
      r({==})
    case False{}:
      (bs, ({==}, h))

def dropped.when(+t: Sh.Exp, +a: Sh.Code, +n: Nat, +i: Nat, +f: Nat, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), +bs: Mm.Buffers, +x: U32, ex: {Me.Exp.eval(t, Gr.U(l), vs, bs) == Some{x} : Maybe<&2, U32>}, +h: Has(n, i, f, l, two, w, b, vs, bs), r: Yes(U32.is_ne(x, 0)) -> Dropped(a, n, i, f, l, two, w, b, vs, bs)) -> Dropped(G.When(t, a), n, i, f, l, two, w, b, vs, bs):
  +q = U32.is_ne(x, 0)
  dropped.eq(G.When(t, a), Ps.Arm(q, a, Ma.End()), n, i, f, l, two, w, b, vs, bs, Pw.way(t, a, Ma.End(), Gr.U(l), vs, bs, x, q, ex, {==}), dropped.arm(q, a, n, i, f, l, two, w, b, vs, bs, h, r))

def write.of(+n: Nat, +i: Nat, +f: Nat, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), +bs: Mm.Buffers, +h: Has(n, i, f, l, two, w, b, vs, bs), +m: Nat, +k: Sr.Knows(Ke(l, two, w, b, f), l, two, vs, bs), hb: K.P2(Ps.Held(vs, G.Fc(), Gr.U(f)), Ps.Held(vs, G.Bank(), Me.Bit(b))), r: Rec.at(bs, two, l, b, m)) -> Dropped(Write(m), n, i, f, l, two, w, b, vs, bs):
  (_, +ba) = hb
  (+x, (+ex, +hj)) = r
  +c = Gr.U(l)
  +s = O.Right(x, 2n)
  +z = U32.add(9, Other(b))
  +j = U32.add(s, z)
  (St.Do(bs, 1, j, 1), (Tu.put.of(1, Ma.Add(Ma.Shr(Rec.word(m), 2), Ma.Add(G.K(9), Later())), G.K(1), Ma.End(), c, vs, bs, j, 1,
    Pw.op(Sh.Bin.add{}, Ma.Shr(Rec.word(m), 2), Ma.Add(G.K(9), Later()), c, vs, bs, s, z, j, Pw.op(Sh.Bin.shr{}, Rec.word(m), G.K(2), c, vs, bs, x, 2, s, rec.word(Ke(l, two, w, b, f), l, two, vs, bs, c, k, m, x, ex), {==}, Wo.shr(x, 2)), Pw.op(Sh.Bin.add{}, G.K(9), Later(), c, vs, bs, 9, Other(b), z, {==}, other.at(c, vs, bs, b, ba), {==}), {==}), {==}, hj),
    has.do(n, i, f, l, two, w, b, vs, bs, j, 1, hj, h)))

def and.right(p: Bool, q: Bool, h: Yes(U32.is_ne(U32.and(Me.Bit(p), Me.Bit(q)), 0))) -> Yes(q):
  match p q:
    case True{} True{}:
      {==}
    case True{} False{}:
      h
    case False{} True{}:
      {==}
    case False{} False{}:
      h

def lt.of(+i: Nat, +f: Nat, +fi: Pc.Fits(i), +ff: Pc.Fits(f), h: Yes(U32.is_lt(Gr.U(i), Gr.U(f)))) -> Yes(Nat.is_lt(i, f)):
  %K.lt.cmp(i, f) : Yes(_)
  %Q.cmp(Nu.n32(), i, f, fi, ff) : Yes(Cmp.is_lt(_))
  h

# the question before each offer
def Asked(+i: Nat, +f: Nat, +t: U32) -> U32:
  U32.and(Me.Bit(U32.is_ge(Gr.U(i), t)), Me.Bit(U32.is_lt(Gr.U(i), Gr.U(f))))

def one.rec(+n: Nat, +i: Nat, +f: Nat, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), +bs: Mm.Buffers, +h: Has(n, 1n+i, f, l, two, w, b, vs, bs), +k: Sr.Knows(Ke(l, two, w, b, f), l, two, vs, bs), g: Either<&2, &2, {Nat.is_lt(i, f) == False{} : Bool}, Rec.at(bs, two, l, b, i)>, +hf: Yes(Nat.is_lt(i, f)), s: Su.Some.of(Me.Exp.eval(Cond2(i), Gr.U(l), vs, bs))) -> Dropped(G.When(Cond2(i), Write(i)), n, 1n+i, f, l, two, w, b, vs, bs):
  match g s:
    case Inl{e} _:
      K.ft(Dropped(G.When(Cond2(i), Write(i)), n, 1n+i, f, l, two, w, b, vs, bs), Equal.trans(Bool, True{}, Nat.is_lt(i, f), False{}, Equal.sym(Bool, Nat.is_lt(i, f), True{}, hf), e))
    case Inr{+r} Tuple{+x, +ex}:
      dropped.when(Cond2(i), Write(i), n, 1n+i, f, l, two, w, b, vs, bs, x, ex, h, _ => write.of(n, 1n+i, f, l, two, w, b, vs, bs, h, i, k, bank.at(l, two, w, b, f, vs, Sr.has.of(Ke(l, two, w, b, f), l, two, vs, bs, k)), r))

def one(+n: Nat, +i: Nat, +f: Nat, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), +bs: Mm.Buffers, +h: Has(n, 1n+i, f, l, two, w, b, vs, bs), +k: Sr.Knows(Ke(l, two, w, b, f), l, two, vs, bs), hb: K.P2(Ps.Held(vs, G.Fc(), Gr.U(f)), Ps.Held(vs, G.Bank(), Me.Bit(b))), st: Su.Some.of(Me.At(U32, vs, G.T2(), 0)), g: Either<&2, &2, {Nat.is_lt(i, f) == False{} : Bool}, Rec.at(bs, two, l, b, i)>, +fi: Pc.Fits(i), +ff: Pc.Fits(f), s: Su.Some.of(Me.Exp.eval(Cond2(i), Gr.U(l), vs, bs))) -> Dropped(One(i), n, 1n+i, f, l, two, w, b, vs, bs):
  (+hc, _) = hb
  (+t, +ht) = st
  +c = Gr.U(l)
  +y = Gr.U(i)
  dropped.when(Cond1(i), G.When(Cond2(i), Write(i)), n, 1n+i, f, l, two, w, b, vs, bs, Asked(i, f, t),
    Pw.op(Sh.Bin.and{}, Ma.Ge(G.K(y), G.V(G.T2())), Ma.Lt(G.K(y), G.V(G.Fc())), c, vs, bs, Me.Bit(U32.is_ge(y, t)), Me.Bit(U32.is_lt(y, Gr.U(f))), Asked(i, f, t), Pw.op(Sh.Bin.ge{}, G.K(y), G.V(G.T2()), c, vs, bs, y, t, Me.Bit(U32.is_ge(y, t)), {==}, ht, {==}), Pw.op(Sh.Bin.lt{}, G.K(y), G.V(G.Fc()), c, vs, bs, y, Gr.U(f), Me.Bit(U32.is_lt(y, Gr.U(f))), {==}, hc, {==}), {==}),
    h, q => one.rec(n, i, f, l, two, w, b, vs, bs, h, k, g, lt.of(i, f, fi, ff, and.right(U32.is_ge(y, t), U32.is_lt(y, Gr.U(f)), q)), s))

# All offers
# ----------

# each second question has a value
def Asks(n: Nat, +i: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Su.Sure(Cond2(i), Su.On()) && Asks(p, 1n+i)

def dropped.join(+c: Sh.Code, +d: Sh.Code, +n: Nat, +i: Nat, +f: Nat, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), +bs: Mm.Buffers, +cs: Mm.Buffers, +e: {Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}, r: Dropped(d, n, i, f, l, two, w, b, vs, cs)) -> Dropped(Sh.Code.if{Sh.Exp.k{1}, c, Ma.End(), d}, n, i, f, l, two, w, b, vs, bs):
  (+ds, (+g, h)) = r
  +n0 = Gr.U(l)
  (ds, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Sh.Code.if{Sh.Exp.k{1}, c, Ma.End(), d}, n0, 0, 0, vs, bs), Me.Code.run(d, n0, 0, 0, vs, cs), Some{Me.St{vs, ds}}, Le.seq(c, d, n0, vs, bs, vs, cs, e), g), h))

def dropped.then(+c: Sh.Code, +d: Sh.Code, +m: Nat, +j: Nat, +n: Nat, +i: Nat, +f: Nat, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), +bs: Mm.Buffers, r: Dropped(c, m, j, f, l, two, w, b, vs, bs), next: @+ds: Mm.Buffers -> Has(m, j, f, l, two, w, b, vs, ds) -> Dropped(d, n, i, f, l, two, w, b, vs, ds)) -> Dropped(Sh.Code.if{Sh.Exp.k{1}, c, Ma.End(), d}, n, i, f, l, two, w, b, vs, bs):
  (+ds, (+e, h)) = r
  dropped.join(c, d, n, i, f, l, two, w, b, vs, bs, ds, e, next(ds)(h))

def offers(n: Nat, +i: Nat, +f: Nat, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +vs: Vals(), +bs: Mm.Buffers, h: Has(n, i, f, l, two, w, b, vs, bs), +ff: Pc.Fits(f), +fi: Pc.Fits(Nat.add(n, i)), o: Yes(Asks(n, i))) -> Dropped(Offers(n, i), 0n, 0n, f, l, two, w, b, vs, bs):
  match n h:
    case 0n Tuple{k, Tuple{_, ow}}:
      (bs, ({==}, (k, (Unit{}, ow))))
    case 1n+(+p) Tuple{+k, Tuple{Tuple{+g, +more}, +ow}}:
      +go = o
      +us = Ke(l, two, w, b, f)
      +h1 = {(k, (more, ow)) : Has(p, 1n+i, f, l, two, w, b, vs, bs)}
      dropped.then(One(i), Offers(p, 1n+i), p, 1n+i, 0n, 0n, f, l, two, w, b, vs, bs,
        one(p, i, f, l, two, w, b, vs, bs, h1, k, bank.at(l, two, w, b, f, vs, Sr.has.of(us, l, two, vs, bs, k)), Su.var.sure(Me.At(U32, vs, G.T2(), 0), Le.there(vs, G.T2(), Sr.room.vars(us, l, two, vs, bs, k), {==})), g, N.fits.part(1n+p, Nu.n32(), i, fi), ff, Su.sure(Cond2(i), Gr.U(l), vs, bs, Su.On(), l, two, Sr.here.of(us, l, two, vs, bs, k), K.and.l(Su.Sure(Cond2(i), Su.On()), Asks(p, 1n+i), go))),
        +ds => hd => offers(p, 1n+i, f, l, two, w, b, vs, ds, hd, ff, (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : Pc.Fits(_); fi), K.and.r(Su.Sure(Cond2(i), Su.On()), Asks(p, 1n+i), go)))

# The own record
# --------------

# this part ran, and the lane still knows us
def Ran(+c: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Vals(), ws => Sigma<&2, &2, Mm.Buffers, ds => K.P2({Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, Sr.Knows(us, l, two, ws, ds))>>

def ran.eq(+c: Sh.Code, +d: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +ws: Vals(), +cs: Mm.Buffers, +e: {Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Me.Code.run(d, Gr.U(l), 0, 0, ws, cs) : Maybe<&2, Me.St>}, r: Ran(d, us, l, two, ws, cs)) -> Ran(c, us, l, two, vs, bs):
  (+xs, (+ds, (+f, h))) = r
  (xs, (ds, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c, Gr.U(l), 0, 0, vs, bs), Me.Code.run(d, Gr.U(l), 0, 0, ws, cs), Some{Me.St{xs, ds}}, e, f), h)))

def ran.calm(+c: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, hu: Le.Has.all(us, vs), r: Su.Runs(c, Gr.U(l), Su.On(), l, two, Su.Free{}, Sr.Names(us), vs, bs)) -> Ran(c, us, l, two, vs, bs):
  (+ws, (+ds, (+e, (h, (sm, _))))) = r
  (ws, (ds, (e, (h, Sr.has.same(us, vs, ws, hu, sm)))))

# LEMMA: a code that is calm, and sets no name of us
def calm(+c: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(us, l, two, vs, bs), +o: Yes(Su.Calm(c, Su.On(), Su.Free{}, Sr.Names(us)))) -> Ran(c, us, l, two, vs, bs):
  ran.calm(c, us, l, two, vs, bs, Sr.has.of(us, l, two, vs, bs, k), Su.calm(c, Gr.U(l), Su.On(), l, two, Su.Free{}, Sr.Names(us), vs, bs, Sr.here.of(us, l, two, vs, bs, k), Unit{}, o))

def said(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Ke(l, two, w, b, f), l, two, vs, bs), hb: K.P2(Ps.Held(vs, G.Fc(), Gr.U(f)), Ps.Held(vs, G.Bank(), Me.Bit(b))), o: Own(bs, two, l, b)) -> Ran(Said(), Ke(l, two, w, b, f), l, two, vs, bs):
  (_, +ba) = hb
  (+x, (+ex, +hj)) = o
  +c = Gr.U(l)
  +us = Ke(l, two, w, b, f)
  +s = O.Right(x, 2n)
  +z = U32.add(2, Other(b))
  +j = U32.add(s, z)
  +cs = St.Do(bs, 1, j, 3)
  ran.eq(Said(), Links(), us, l, two, vs, bs, vs, cs, Tu.put.of(1, Ma.Add(Ma.Shr(Sr.Links.word(102), 2), Ma.Add(G.K(2), Later())), G.K(3), Links(), c, vs, bs, j, 3,
    Pw.op(Sh.Bin.add{}, Ma.Shr(Sr.Links.word(102), 2), Ma.Add(G.K(2), Later()), c, vs, bs, s, z, j, Pw.op(Sh.Bin.shr{}, Sr.Links.word(102), G.K(2), c, vs, bs, x, 2, s, Sr.word.at(us, l, two, vs, bs, c, k, 102n, x, ex), {==}, Wo.shr(x, 2)), Pw.op(Sh.Bin.add{}, G.K(2), Later(), c, vs, bs, 2, Other(b), z, {==}, other.at(c, vs, bs, b, ba), {==}), {==}), {==}, hj),
    calm(Links(), us, l, two, vs, cs, knows.do(us, l, two, vs, bs, j, 3, hj, k), {==}))

# the lane forgets its work
def zero.fc(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +r: Le.Room(vs), k: Sr.Knows(Ke(l, two, w, b, f), l, two, vs, bs)) -> Sr.Knows(Ke(l, two, w, b, 0n), l, two, Me.With(U32, vs, G.Fc(), 0, 0), bs):
  (h, (_, hu)) = k
  Sr.knows.more(Kv(l, two, w, b), l, two, vs, bs, G.Fc(), 0, (h, hu), {==}, {==})

def forgets(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Ke(l, two, w, b, f), l, two, vs, bs), +o: Own(bs, two, l, b)) -> Ran(Forgets(), Ke(l, two, w, b, 0n), l, two, vs, bs):
  +us = Ke(l, two, w, b, f)
  +ut = Ke(l, two, w, b, 0n)
  +v1 = Me.With(U32, vs, G.Ent(), 0, 0)
  +k1 = {Sr.knows.set(us, l, two, vs, bs, G.Ent(), 0, k, {==}) : Sr.Knows(us, l, two, v1, bs)}
  +v2 = Me.With(U32, v1, G.Fc(), 0, 0)
  +k2 = {zero.fc(l, two, w, b, f, v1, bs, Sr.room.vars(us, l, two, v1, bs, k1), k1) : Sr.Knows(ut, l, two, v2, bs)}
  +v3 = Me.With(U32, v2, G.Ripe(), 0, 0)
  +v4 = Me.With(U32, v3, G.Join(), 0, 0)
  +k4 = {Sr.knows.set(ut, l, two, v3, bs, G.Join(), 0, Sr.knows.set(ut, l, two, v2, bs, G.Ripe(), 0, k2, {==}), {==}) : Sr.Knows(ut, l, two, v4, bs)}
  ran.eq(Forgets(), Said(), ut, l, two, vs, bs, v4, bs, {==}, said(l, two, w, b, 0n, v4, bs, k4, bank.at(l, two, w, b, 0n, v4, Sr.has.of(ut, l, two, v4, bs, k4)), o))

def gives.end(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +zs: Vals(), +bs: Mm.Buffers, +e: {Me.Code.run(Drops(), Gr.U(l), 0, 0, vs, bs) == Me.Code.run(Offers(8n, 0n), Gr.U(l), 0, 0, zs, bs) : Maybe<&2, Me.St>}, r: Dropped(Offers(8n, 0n), 0n, 0n, f, l, two, w, b, zs, bs)) -> Ran(Gives(), Ke(l, two, w, b, 0n), l, two, vs, bs):
  (+ds, (+g, (+k, (_, +o)))) = r
  ran.eq(Gives(), Forgets(), Ke(l, two, w, b, 0n), l, two, vs, bs, zs, ds, Le.seq(Drops(), Forgets(), Gr.U(l), vs, bs, zs, ds, Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Drops(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(Offers(8n, 0n), Gr.U(l), 0, 0, zs, bs), Some{Me.St{zs, ds}}, e, g)), forgets(l, two, w, b, f, zs, ds, k, o))

def gives(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Ke(l, two, w, b, f), l, two, vs, bs), +rs: Recs(8n, 0n, f, bs, two, l, b), +o: Own(bs, two, l, b), +ff: Pc.Fits(f)) -> Ran(Gives(), Ke(l, two, w, b, 0n), l, two, vs, bs):
  +zs = Me.With(U32, vs, G.T2(), 0, 0)
  gives.end(l, two, w, b, f, vs, zs, bs, {==}, offers(8n, 0n, f, l, two, w, b, zs, bs, (Sr.knows.set(Ke(l, two, w, b, f), l, two, vs, bs, G.T2(), 0, k, {==}), (rs, o)), ff, {==}, {==}))

# The question
# ------------

# the lane did not fail, or all its records are there
def Quit(+l: Nat, +two: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers) -> Data:
  Either<&2, &2, Ps.Held(vs, G.Fail(), 0), K.P2(Recs(8n, 0n, f, bs, two, l, b), Own(bs, two, l, b))>

# after it the lane has f offers, or none
def Quitted(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers) -> Data:
  Either<&2, &2, Ran(Quits(), Ke(l, two, w, b, f), l, two, vs, bs), Ran(Quits(), Ke(l, two, w, b, 0n), l, two, vs, bs)>

def quits.arm(q: Bool, +l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Ke(l, two, w, b, f), l, two, vs, bs), +rs: Recs(8n, 0n, f, bs, two, l, b), +o: Own(bs, two, l, b), +ff: Pc.Fits(f), +e: {Me.Code.run(Quits(), Gr.U(l), 0, 0, vs, bs) == Me.Code.run(Ps.Arm(q, Gives(), Ma.End()), Gr.U(l), 0, 0, vs, bs) : Maybe<&2, Me.St>}) -> Quitted(l, two, w, b, f, vs, bs):
  match q:
    case True{}:
      Inr{ran.eq(Quits(), Gives(), Ke(l, two, w, b, 0n), l, two, vs, bs, vs, bs, e, gives(l, two, w, b, f, vs, bs, k, rs, o, ff))}
    case False{}:
      Inl{(vs, (bs, (e, k)))}

def lent.sure(+l: Nat, +two: Nat, +us: Le.Sets(), +vs: Vals(), +bs: Mm.Buffers, k: Sr.Knows(us, l, two, vs, bs), +x: Sh.Exp, +o: Yes(Su.Sure(x, Su.On()))) -> Su.Some.of(Me.Exp.eval(x, Gr.U(l), vs, bs)):
  (+h, _) = k
  Su.sure(x, Gr.U(l), vs, bs, Su.On(), l, two, h, o)

def Lending() -> Sh.Exp:
  T.X(G.Lent())

def none.and(q: Bool) -> {U32.is_ne(U32.and(0, Me.Bit(q)), 0) == False{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def quits.if(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Ke(l, two, w, b, f), l, two, vs, bs), h: Quit(l, two, b, f, vs, bs), +ff: Pc.Fits(f), sl: Su.Some.of(Me.Exp.eval(Lending(), Gr.U(l), vs, bs)), sa: Su.Some.of(Me.Exp.eval(Ask(), Gr.U(l), vs, bs))) -> Quitted(l, two, w, b, f, vs, bs):
  match h sl sa:
    case Inl{+hf} Tuple{+y, +hy} _:
      +c = Gr.U(l)
      +q = U32.is_ne(y, 0)
      Inl{(vs, (bs, (Pw.way(Ask(), Gives(), Ma.End(), c, vs, bs, U32.and(0, Me.Bit(q)), False{}, Pw.op(Sh.Bin.and{}, G.V(G.Fail()), Ma.Ne(Lending(), G.K(0)), c, vs, bs, 0, Me.Bit(q), U32.and(0, Me.Bit(q)), hf, Pw.op(Sh.Bin.ne{}, Lending(), G.K(0), c, vs, bs, y, 0, Me.Bit(q), hy, {==}, {==}), {==}), none.and(q)), k)))}
    case Inr{Tuple{+rs, +o}} _ Tuple{+x, +ex}:
      quits.arm(U32.is_ne(x, 0), l, two, w, b, f, vs, bs, k, rs, o, ff, Pw.way(Ask(), Gives(), Ma.End(), Gr.U(l), vs, bs, x, U32.is_ne(x, 0), ex, {==}))

# LEMMA: the first part runs
def quits(+l: Nat, +two: Nat, +w: Nat, +b: Bool, +f: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Ke(l, two, w, b, f), l, two, vs, bs), +h: Quit(l, two, b, f, vs, bs), +ff: Pc.Fits(f)) -> Quitted(l, two, w, b, f, vs, bs):
  quits.if(l, two, w, b, f, vs, bs, k, h, ff, lent.sure(l, two, Ke(l, two, w, b, f), vs, bs, k, Lending(), {==}), lent.sure(l, two, Ke(l, two, w, b, f), vs, bs, k, Ask(), {==}))

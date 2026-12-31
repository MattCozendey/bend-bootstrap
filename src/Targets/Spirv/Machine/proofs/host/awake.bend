import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../../../Shared/proofs/nat.bend as N
import ../../../../../Shared/proofs/num.bend as Nm
import ../../../../../Shared/proofs/u32.bend as U
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Shader/proofs/lane.bend as L
import ../tail.bend as T
import ../step.bend as S
import ../writes.bend as W
import ./model.bend as Md
import ./live.bend as Li
import ./low.bend as Lo
import ./over.bend as Ov
import ./act.bend as Ac
import ../answers.bend as Tr
import ./sure.bend as Su
import ../../../../../Shared/proofs/nums.bend as Nu

# The machine from turn to turn
# =============================
#
# A program does not see where a dispatch ends: from each state between two turns, the machine comes to its
# next turn in at most one step, and only the first words of control are not what they were.

# control has a page, asks for nothing and names the module 0; two is the size of a frame
def Calm(+m: Mm.Buffers, +two: U32) -> Data:
  K.P2(Lo.Big(m), K.P2(Ov.Reads(m, 0, 0, 0), K.P2(Ov.Reads(m, 0, 1, 0), Ov.Reads(m, 3, 4, two))))

# in a turn that comes: there are turns left for each one that the machine counts
def Up(-c: Md.Cfg, +m: Mm.Buffers, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, -b: Nat, -r: Md.Rest) -> Data:
  K.P2(Li.Live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, b, r), L.Le(1n+U32.to_nat(left), b))

# between two turns, in a dispatch or at its end; the host still has the answers gs, the input xs and the requests qs
def At(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes()) -> Data:
  Sigma<&2, &2, Bool, up => Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts =>
    K.P2(Li.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}), Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit))>>>>

# after k steps, at most one, it is in a turn that comes, with the buffers m2
def Woke(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws => Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts =>
    K.P2(L.Le(k, 1n), K.P2(Lo.Lows(ws, m, m2), Up(Su.Steps(k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs})))>>>>>>

# Waking up
# ---------

def word.of(+m: Mm.Buffers, +i: U32, h: Sigma<&2, &2, Mm.Buffer, d => K.P2({Mm.Buffers.at(m, 0) == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, i) == True{} : Bool})>) -> Sigma<&2, &2, U32, x => Ov.Reads(m, 0, i, x)>:
  (+d, h1) = h
  (a, g) = h1
  (U32{Mm.Buffer.word(d, i)}, (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 0), Some{d}, a) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)) == Some{U32{Mm.Buffer.word(d, i)}} : Maybe<&2, U32>};
    %Equal.sym(Bool, Me.Has(d, i), True{}, g) : {Bool.pick(Maybe<&2, U32>, _, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == Some{U32{Mm.Buffer.word(d, i)}} : Maybe<&2, U32>};
    {==}))

def word.in(+m: Mm.Buffers, +i: U32, h: W.In(m, 0, i)) -> Sigma<&2, &2, U32, x => Ov.Reads(m, 0, i, x)>:
  (+n, h1) = h
  (e, l) = h1
  word.of(m, i, W.in.of(Mm.Buffers.at(m, 0), i, n, e, l))

# control has the word i
def word(+m: Mm.Buffers, +i: U32, g: Lo.Big(m), l: Ov.Yes(U32.is_lt(i, 127))) -> Sigma<&2, &2, U32, x => Ov.Reads(m, 0, i, x)>:
  word.in(m, i, Lo.big.in(m, i, g, l))

def kept.move(+c: Md.Cfg, +d: Md.Cfg, +z: T.Kept, +b: Nat, +q: Md.Rest, e: {c == d : Md.Cfg}, l: Li.Live(d, z, b, q)) -> Li.Live(c, z, b, q):
  %Equal.sym(Md.Cfg, c, d, e) : Li.Live(_, z, b, q)
  l

def idle.of(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  +m5: Mm.Buffers, e: {Su.Step(c, most) == Md.Serve(0, m5, a, n, Md.Rest{ts, gs, xs, qs}, most) : Md.Cfg}, k: Ov.Kept(m5, pc, fp, alt, sp, acc), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) ->
  Woke(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  +t = Sv.Spirv.turn(ts)
  +g5 = Lo.big.move(m, m5, g, Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 0, l))
  (1n, (Md.Ready(m5, t), (List.append(&2, Lo.Low, Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t)), (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Sv.Spirv.Round, ts),
    ({==}, (Lo.join(Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t), m, m5, Md.Ready(m5, t), l, Ov.ready(m5, t, g5)),
      (kept.move(Su.Step(c, most), Md.Next(m5, Md.Rest{ts, gs, xs, qs}), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, gs, xs, qs), e,
        Ov.next(m5, ts, gs, xs, qs, pc, fp, alt, sp, two, acc, g5, nz, Ov.low(m, m5, pc, fp, alt, sp, acc, 1, 0, l, {==}, one),
          Equal.trans(Maybe<&2, U32>, Me.Read(m5, 3, 4), Me.Read(m, 3, 4), Some{two}, Lo.other(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 3, 4, l, {==}), r4), k)),
        N.bits.le(t))))))))))

def idle.in(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  h: Ac.Served(c, m, pc, fp, alt, sp, acc, Md.Rest{ts, gs, xs, qs}, most, 0, a, n)) -> Woke(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  (+m5, h1) = h
  (e, h2) = h1
  (k, l) = h2
  idle.of(c, m, pc, fp, alt, sp, two, acc, ts, gs, xs, qs, most, a, n, g, nz, one, r4, m5, e, k, l)

def idle.at(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  l: Li.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}), h3: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 3, x)>, h4: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 4, x)>) -> Woke(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  (+a, i) = h3
  (+n, j) = h4
  idle.in(c, m, pc, fp, alt, sp, two, acc, ts, gs, xs, qs, most, a, n, g, nz, one, r4, Ac.over(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}, most, 0, a, n, g, l, st, i, j))

def wake.of(up: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +g: Lo.Big(m), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two), nz: Ov.Yes(U32.is_ne(fp, 0)),
  l: Li.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}), h: Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit)) -> Woke(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  match up:
    case True{}:
      (0n, (m, (Nil{}, (left, (b, (ts, ({==}, ({==}, (l, h)))))))))
    case False{}:
      idle.at(c, m, pc, fp, alt, sp, two, acc, left, b, ts, gs, xs, qs, most, g, nz, st, one, r4, l, word(m, 3, g, {==}), word(m, 4, g, {==}))

# LAW: from each state between two turns
def wake(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, k: Calm(m, two), nz: Ov.Yes(U32.is_ne(fp, 0)), h: At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) -> Woke(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  (g, k1) = k
  (st, k2) = k1
  (one, r4) = k2
  (+up, h1) = h
  (+left, h2) = h1
  (+b, h3) = h2
  (+ts, h4) = h3
  (l, h5) = h4
  wake.of(up, c, m, pc, fp, alt, sp, two, acc, left, b, ts, gs, xs, qs, most, g, st, one, r4, nz, l, h5)

# A turn that is not the last one
# -------------------------------

def from(+left: U32, +n: Nat, e: {U32.to_nat(left) == n : Nat}) -> {U32.from_nat(n) == left : U32}:
  %e : {U32.from_nat(_) == left : U32}
  N.from.to(left)

def down.of(+n: Nat, +left: U32, +e: {U32.to_nat(left) == 1n+n : Nat}) -> {1n+U32.to_nat(U32.sub(left, 1)) == U32.to_nat(left) : Nat}:
  %Equal.sym(Nat, U32.to_nat(left), 1n+n, e) : {1n+U32.to_nat(U32.sub(left, 1)) == _ : Nat}
  Equal.cong(Nat, Nat, x => 1n+x, U32.to_nat(U32.sub(left, 1)), n, Equal.trans(Nat, U32.to_nat(U32.sub(left, 1)), U32.to_nat(U32.from_nat(n)), n,
    Equal.cong(U32, Nat, x => U32.to_nat(x), U32.sub(left, 1), U32.from_nat(n), (%from(left, 1n+n, e) : {U32.sub(_, 1) == U32.from_nat(n) : U32}; U.succ.pred(n))),
    U.to.from(n, Nm.fits.pred(Nu.n32(), n, (%e : {Nm.fits(Nu.n32(), _) == True{} : Bool}; N.to.fits(left))))))

# one turn less for the machine and for the driver
def fewer(n: Nat, +left: U32, +b: Nat, +e: {U32.to_nat(left) == n : Nat}, h: L.Le(1n+U32.to_nat(left), 1n+b), nz: Ov.Yes(U32.is_ne(left, 0))) -> L.Le(1n+U32.to_nat(U32.sub(left, 1)), b):
  match n:
    case 0n:
      K.ff(L.Le(1n+U32.to_nat(U32.sub(left, 1)), b), (%Equal.sym(U32, U32.from_nat(0n), left, from(left, 0n, e)) : Ov.Yes(U32.is_ne(_, 0)); nz))
    case 1n++k:
      %Equal.sym(Nat, 1n+U32.to_nat(U32.sub(left, 1)), U32.to_nat(left), down.of(k, left, e)) : L.Le(_, b)
      h

def going.if(on: Bool, -c: Md.Cfg, +left: U32, +two: U32, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +e: {U32.is_ne(left, 0) == on : Bool}, h: L.Le(1n+U32.to_nat(left), 1n+b),
  l: Li.Live(c, T.Kept{Bool.pick(U32, on, 1, 0), Bool.pick(U32, on, U32.sub(left, 1), left), pc2, fp2, alt2, sp2, two, acc2, m2}, b, Md.Rest{ts, gs, xs, qs})) -> At(c, m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  match on:
    case True{}:
      (True{}, (U32.sub(left, 1), (b, (ts, (l, fewer(U32.to_nat(left), left, b, {==}, h, e))))))
    case False{}:
      (False{}, (left, (b, (ts, (l, Unit{})))))

def going.of(b: Nat, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: S.Turns(two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2)) -> At(Su.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  match b u:
    case 0n Tuple{_, h}:
      K.ff(At(Su.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), h)
    case 1n++p Tuple{l, h}:
      going.if(U32.is_ne(left, 0), Su.Step(c, most), left, two, pc2, fp2, alt2, sp2, acc2, m2, p, ts, gs, xs, qs, {==}, h,
        Ac.act(c, left, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2, p, Md.Rest{ts, gs, xs, qs}, most, l, t))

# LAW: a turn that is not the last one is one step, and leads between two turns
def going(+c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: S.Turns(two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2)) -> At(Su.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  going.of(b, c, left, two, pc, fp, alt, sp, acc, m, pc2, fp2, alt2, sp2, acc2, m2, ts, gs, xs, qs, most, u, t)

# A turn that reads the answer of the host
# ----------------------------------------

# as Up, and no turn of this dispatch was taken yet
def First(-c: Md.Cfg, +m: Mm.Buffers, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, -b: Nat, -r: Md.Rest) -> Data:
  K.P2(Li.Fresh(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, b, r), L.Le(1n+U32.to_nat(left), b))

# as At, right after the host has served
def Begun(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes()) -> Data:
  Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts => First(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs})>>>

def begun.at(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), h: Begun(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) -> At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs):
  (+left, (+b, (+ts, (l, g)))) = h
  (True{}, (left, (b, (ts, (Li.fresh.live(c, T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}, l), g)))))

def fresh.move(+c: Md.Cfg, +d: Md.Cfg, +z: T.Kept, +b: Nat, +q: Md.Rest, e: {c == d : Md.Cfg}, l: Li.Fresh(d, z, b, q)) -> Li.Fresh(c, z, b, q):
  %Equal.sym(Md.Cfg, c, d, e) : Li.Fresh(_, z, b, q)
  l

# LAW: as the first turn of a dispatch
def going.first.of(b: Nat, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: First(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: Tr.step_Turns(two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2)) -> At(Su.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  match b u:
    case 0n Tuple{_, h}:
      K.ff(At(Su.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), h)
    case 1n++p Tuple{l, h}:
      going.if(U32.is_ne(left, 0), Su.Step(c, most), left, two, pc2, fp2, alt2, sp2, acc2, m2, p, ts, gs, xs, qs, {==}, h,
        Ac.act.fresh(c, left, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2, p, Md.Rest{ts, gs, xs, qs}, most, l, t))

def going.first(+c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: First(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: Tr.step_Turns(two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2)) -> At(Su.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  going.first.of(b, c, left, two, pc, fp, alt, sp, acc, m, pc2, fp2, alt2, sp2, acc2, m2, ts, gs, xs, qs, most, u, t)

# LAW: as long as the program has said no request
def going.begins.of(b: Nat, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +q: {Su.is.none(qs) == True{} : Bool}, u: Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: Tr.step_Turns(two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2)) -> At(Su.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  match b u:
    case 0n Tuple{_, h}:
      K.ff(At(Su.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), h)
    case 1n++p Tuple{l, h}:
      going.if(U32.is_ne(left, 0), Su.Step(c, most), left, two, pc2, fp2, alt2, sp2, acc2, m2, p, ts, gs, xs, qs, {==}, h,
        Ac.act.begins(c, left, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2, p, Md.Rest{ts, gs, xs, qs}, most, q, l, t))

def going.begins(+c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +q: {Su.is.none(qs) == True{} : Bool}, u: Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: Tr.step_Turns(two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2)) -> At(Su.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  going.begins.of(b, c, left, two, pc, fp, alt, sp, acc, m, pc2, fp2, alt2, sp2, acc2, m2, ts, gs, xs, qs, most, q, u, t)

# The last turn of a dispatch
# ---------------------------

# the machine has stopped and asks the host for something
def Stopped(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes()) -> Data:
  Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts => Li.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs})>>>

def pick.same(b: Bool, +x: U32) -> {Bool.pick(U32, b, x, x) == x : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ending.of(b: Nat, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: S.Turns(two, pc, fp, alt, sp, acc, m, True{}, pc2, fp2, alt2, sp2, acc2, m2)) -> Stopped(Su.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  match b u:
    case 0n Tuple{_, h}:
      K.ff(Stopped(Su.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), h)
    case 1n++p Tuple{l, h}:
      (T.Go.left(left), (p, (ts, (%pick.same(U32.is_ne(left, 0), 0) : Li.Live(Su.Step(c, most), T.Kept{_, T.Go.left(left), pc2, fp2, alt2, sp2, two, acc2, m2}, p, Md.Rest{ts, gs, xs, qs});
        Ac.act(c, left, two, pc, fp, alt, sp, acc, m, True{}, pc2, fp2, alt2, sp2, acc2, m2, p, Md.Rest{ts, gs, xs, qs}, most, l, t)))))

# LAW: a turn that asks the host for something is one step, and the machine stops
def ending(+c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: S.Turns(two, pc, fp, alt, sp, acc, m, True{}, pc2, fp2, alt2, sp2, acc2, m2)) -> Stopped(Su.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  ending.of(b, c, left, two, pc, fp, alt, sp, acc, m, pc2, fp2, alt2, sp2, acc2, m2, ts, gs, xs, qs, most, u, t)

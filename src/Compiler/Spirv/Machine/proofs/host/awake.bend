import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Spirv/shared/memory.bend as Mm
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
import ../../../../../Shared/proofs/split.bend as By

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
  Sigma<&2, &2, Bool, up => Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Nat>, ts =>
    K.P2(Li.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}), Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit))>>>>

# control has the word i
def word(+m: Mm.Buffers, +i: U32, g: Lo.Big(m), l: Ov.Yes(U32.is_lt(i, 16383))) -> Sigma<&2, &2, U32, x => Ov.Reads(m, 0, i, x)>:
  {\{Tuple: +n => \{Tuple: e => l2 => {\{Tuple: +d => \{Tuple: a => g2 => (U32{Mm.Buffer.word(d, i)}, (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 0), Some{d}, a) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)) == Some{U32{Mm.Buffer.word(d, i)}} : Maybe<&2, U32>}; %Equal.sym(Bool, Me.Has(d, i), True{}, g2) : {Bool.pick(Maybe<&2, U32>, _, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == Some{U32{Mm.Buffer.word(d, i)}} : Maybe<&2, U32>}; {==})); \{}}; \{}} : @h2: Sigma<&2, &2, Mm.Buffer, d2 => K.P2({Mm.Buffers.at(m, 0) == Some{d2} : Maybe<&2, Mm.Buffer>}, {Me.Has(d2, i) == True{} : Bool})> -> Sigma<&2, &2, U32, x3 => Ov.Reads(m, 0, i, x3)>}(W.in.of(Mm.Buffers.at(m, 0), i, n, e, l2)); \{}}; \{}} : @h3: W.In(m, 0, i) -> Sigma<&2, &2, U32, x4 => Ov.Reads(m, 0, i, x4)>}(Lo.big.in(m, i, g, l))

def kept.move(+c: Md.Cfg, +d: Md.Cfg, +z: T.Kept, +b: Nat, +q: Md.Rest, e: {c == d : Md.Cfg}, l: Li.Live(d, z, b, q)) -> Li.Live(c, z, b, q):
  %Equal.sym(Md.Cfg, c, d, e) : Li.Live(_, z, b, q)
  l

# A turn that is not the last one
# -------------------------------

def from(+left: U32, +n: Nat, e: {U32.to_nat(left) == n : Nat}) -> {U32.from_nat(n) == left : U32}:
  %e : {U32.from_nat(_) == left : U32}
  N.from.to(left)

# LAW: a turn that is not the last one is one step, and leads between two turns
def going(+c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: S.Turns(two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2)) -> At(Md.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  match b u:
    case 0n Tuple{_, h}:
      K.ff(At(Md.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), h)
    case 1n++p Tuple{l, h}:
      By.bool.of(U32.is_ne(left, 0), on => @l2: Li.Live(Md.Step(c, most), T.Kept{Bool.pick(U32, on, 1, 0), Bool.pick(U32, on, U32.sub(left, 1), left), pc2, fp2, alt2, sp2, two, acc2, m2}, p, Md.Rest{ts, gs, xs, qs}) -> At(Md.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), +e => l2 => (True{}, (U32.sub(left, 1), (p, (ts, (l2, By.nat.of(U32.to_nat(left), n => L.Le(1n+U32.to_nat(U32.sub(left, 1)), p), +e2 => K.ff(L.Le(1n+U32.to_nat(U32.sub(left, 1)), p), (%Equal.sym(U32, U32.from_nat(0n), left, from(left, 0n, e2)) : Ov.Yes(U32.is_ne(_, 0)); e)), +k => +e2 => (%Equal.sym(Nat, 1n+U32.to_nat(U32.sub(left, 1)), U32.to_nat(left), (%Equal.sym(Nat, U32.to_nat(left), 1n+k, e2) : {1n+U32.to_nat(U32.sub(left, 1)) == _ : Nat}; Equal.cong(Nat, Nat, x => 1n+x, U32.to_nat(U32.sub(left, 1)), k, Equal.trans(Nat, U32.to_nat(U32.sub(left, 1)), U32.to_nat(U32.from_nat(k)), k, Equal.cong(U32, Nat, x => U32.to_nat(x), U32.sub(left, 1), U32.from_nat(k), (%from(left, 1n+k, e2) : {U32.sub(_, 1) == U32.from_nat(k) : U32}; U.succ.pred(k))), U.to.from(k, Nm.fits.pred(32n, k, (%e2 : {Nm.fits(32n, _) == True{} : Bool}; N.to.fits(left)))))))) : L.Le(_, p); h))))))), +e => l2 => (False{}, (left, (p, (ts, (l2, Unit{}))))))(Ac.act(c, left, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp2, alt2, sp2, acc2, m2, p, Md.Rest{ts, gs, xs, qs}, most, l, t))

# The last turn of a dispatch
# ---------------------------

# the machine has stopped and asks the host for something
def Stopped(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes()) -> Data:
  Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Nat>, ts => Li.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs})>>>

# LAW: a turn that asks the host for something is one step, and the machine stops
def ending(+c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers, +b: Nat, +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, u: Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: S.Turns(two, pc, fp, alt, sp, acc, m, True{}, pc2, fp2, alt2, sp2, acc2, m2)) -> Stopped(Md.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs):
  match b u:
    case 0n Tuple{_, h}:
      K.ff(Stopped(Md.Step(c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs), h)
    case 1n++p Tuple{l, _}:
      (T.Go.left(left), (p, (ts, (%By.bool(U32.is_ne(left, 0), b2 => {Bool.pick(U32, b2, 0, 0) == 0 : U32}, {==}, {==}) : Li.Live(Md.Step(c, most), T.Kept{_, T.Go.left(left), pc2, fp2, alt2, sp2, two, acc2, m2}, p, Md.Rest{ts, gs, xs, qs});
        Ac.act(c, left, two, pc, fp, alt, sp, acc, m, True{}, pc2, fp2, alt2, sp2, acc2, m2, p, Md.Rest{ts, gs, xs, qs}, most, l, t)))))
